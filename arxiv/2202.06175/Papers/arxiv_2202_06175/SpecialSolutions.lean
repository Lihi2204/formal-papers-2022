module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.EquationsOfMotion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed and Relative Equilibrium Configurations on the Klein Bottle (Section 4)

Formalization of the explicit fixed and relative equilibrium configurations in Section 4 of
`main.tex` (`arXiv:2202.06175v1`, lines 838–843):

- `oddAlternatingLine_fixedEquilibrium`: fixed equilibria consisting of an odd number
  $N = 2m + 1$ of equally spaced vortices at $z_k = x_0 + \frac{k\pi}{2m + 1} + i y_0$ on
  $y_0 = 0$ or $y_0 = \pi/2$ with alternating strengths $\Gamma_k = (-1)^k \Gamma$.
- `nRing_relativeEquilibrium`: relative equilibria inherited from an $N$-ring on the torus at
  $z_k = x_0 + \frac{2\pi k}{N} + i y_0$ with $y_0 \in (0, \pi/2)$ and equal strengths
  $\Gamma \neq 0$ (forming aligned double rings for even $N$ and staggered double rings shifted
  horizontally by $\pi/N$ for odd $N$).
- `erratum_oddAlternatingLine_unequal_counterexample`: compiling counterexample showing that
  unequal alternating-sign strengths $\Gamma = (10, -1, 10)$ admit no fixed equilibrium on
  $y_0 = 0$ or $y_0 = \pi/2$.

## Main declarations

- `oddAlternatingLine_fixedEquilibrium`
- `nRing_relativeEquilibrium`
- `erratum_oddAlternatingLine_unequal_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 4 (lines 838–843).

## Source discrepancies

- Verified counterexample (`erratum_oddAlternatingLine_unequal_counterexample`) showing that the
  unnumbered claim at Section 4, line 840 requires strength constraints (e.g., equal magnitudes)
  and fails for $\Gamma = (10, -1, 10)$ on both $y_0 = 0$ and $y_0 = \pi/2$; see
  `Papers/arxiv-2202.06175/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### Fixed and Relative Equilibrium Configurations -/

private lemma coordToTorus_eq_re_im {z w : ℂ} (h : coordToTorus z = coordToTorus w) :
    ∃ p q : ℤ, z.re - w.re = (p : ℝ) * (2 * π) ∧ z.im - w.im = (q : ℝ) * π := by
  rw [coordToTorus_eq_iff] at h
  obtain ⟨p, q, hpq⟩ := h
  rw [show (2 : ℂ) * (π : ℂ) * (p : ℂ) + Complex.I * ((π : ℂ) * (q : ℂ)) =
      (((p : ℝ) * (2 * π) : ℝ) : ℂ) + Complex.I * (((q : ℝ) * π : ℝ) : ℂ) by push_cast; ring]
    at hpq
  refine ⟨p, q, ?_, ?_⟩
  · have hre := congrArg Complex.re hpq
    simpa using hre
  · have him := congrArg Complex.im hpq
    simpa using him

private lemma eq_coordToTorus_of_re_im {z w : ℂ} (p q : ℤ)
    (hre : z.re - w.re = (p : ℝ) * (2 * π)) (him : z.im - w.im = (q : ℝ) * π) :
    coordToTorus z = coordToTorus w := by
  rw [coordToTorus_eq_iff]
  refine ⟨p, q, ?_⟩
  rw [show (2 : ℂ) * (π : ℂ) * (p : ℂ) + Complex.I * ((π : ℂ) * (q : ℂ)) =
      (((p : ℝ) * (2 * π) : ℝ) : ℂ) + Complex.I * (((q : ℝ) * π : ℝ) : ℂ) by push_cast; ring]
  refine Complex.ext ?_ ?_
  · simpa using hre
  · simpa using him

private lemma logDeriv_thetaOne_real_im_eq_zero (x : ℝ) :
    (logDeriv tauHalf.thetaOne (x : ℂ)).im = 0 := by
  have hconj := logDeriv_thetaOne_conj tauHalf (x : ℂ)
  rw [conjTau_of_re_eq_zero re_tauHalf] at hconj
  simp only [Complex.star_def, Complex.conj_ofReal] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

private lemma logDeriv_thetaTwo_real_im_eq_zero (x : ℝ) :
    (logDeriv tauHalf.thetaTwo (x : ℂ)).im = 0 := by
  have hconj := logDeriv_thetaTwo_conj tauHalf (x : ℂ)
  rw [conjTau_of_re_eq_zero re_tauHalf] at hconj
  simp only [Complex.star_def, Complex.conj_ofReal] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

private lemma logDeriv_thetaOne_half_pi_shift (w : ℂ) :
    logDeriv tauHalf.thetaOne (w + π / 2) = logDeriv tauHalf.thetaTwo w := by
  have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) = tauHalf.thetaTwo :=
    funext fun u ↦ (UpperHalfPlane.thetaTwo_def tauHalf u).symm
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaOne tauHalf (w + π / 2)).hasDerivAt.scomp w
      ((hasDerivAt_id' w).add_const ((π : ℂ) / 2))
  rw [hfun, one_smul] at hcomp
  have hderiv : deriv tauHalf.thetaOne (w + π / 2) = deriv tauHalf.thetaTwo w :=
    hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf w).hasDerivAt
  rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]

private lemma logDeriv_thetaTwo_half_pi_shift (w : ℂ) :
    logDeriv tauHalf.thetaTwo (w + π / 2) = logDeriv tauHalf.thetaOne w := by
  have hfun : (tauHalf.thetaTwo ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) =
      fun u : ℂ ↦ -tauHalf.thetaOne u :=
    funext fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [UpperHalfPlane.thetaTwo_def, show u + (π : ℂ) / 2 + (π : ℂ) / 2 = u + (π : ℂ) by ring,
        UpperHalfPlane.thetaOne_add_pi]
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaTwo tauHalf (w + π / 2)).hasDerivAt.scomp w
      ((hasDerivAt_id' w).add_const ((π : ℂ) / 2))
  rw [hfun, one_smul] at hcomp
  have hderiv : deriv tauHalf.thetaTwo (w + π / 2) = -deriv tauHalf.thetaOne w :=
    hcomp.unique (UpperHalfPlane.differentiable_thetaOne tauHalf w).hasDerivAt.neg
  rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def,
    show w + (π : ℂ) / 2 + (π : ℂ) / 2 = w + (π : ℂ) by ring, UpperHalfPlane.thetaOne_add_pi,
    neg_div_neg_eq]

private lemma logDeriv_thetaOne_add_int_mul_pi (w : ℂ) (p : ℤ) :
    logDeriv tauHalf.thetaOne (w + (p : ℂ) * π) = logDeriv tauHalf.thetaOne w := by
  induction p using Int.induction_on with
  | zero => simp
  | succ a ih =>
    rw [show w + ((a + 1 : ℤ) : ℂ) * π =
          ((w + ((a : ℤ) : ℂ) * π) + (π : ℂ) / 2) + (π : ℂ) / 2 by push_cast; ring,
      logDeriv_thetaOne_half_pi_shift, logDeriv_thetaTwo_half_pi_shift, ih]
  | pred a ih =>
    have hs : logDeriv tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π) =
        logDeriv tauHalf.thetaOne (w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) := by
      rw [show w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π =
          ((w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π) + (π : ℂ) / 2) + (π : ℂ) / 2 by ring,
        logDeriv_thetaOne_half_pi_shift, logDeriv_thetaTwo_half_pi_shift]
    rw [show w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * π + π = w + ((-(a : ℤ) : ℤ) : ℂ) * π by
      push_cast; ring] at hs
    exact hs.symm.trans ih

private lemma logDeriv_thetaTwo_add_int_mul_pi (w : ℂ) (p : ℤ) :
    logDeriv tauHalf.thetaTwo (w + (p : ℂ) * π) = logDeriv tauHalf.thetaTwo w := by
  rw [← logDeriv_thetaOne_half_pi_shift,
    show w + (p : ℂ) * π + (π : ℂ) / 2 = (w + (π : ℂ) / 2) + (p : ℂ) * π by ring,
    logDeriv_thetaOne_add_int_mul_pi, logDeriv_thetaOne_half_pi_shift]

private lemma logDeriv_thetaTwo_add_pi_mul_tau (τ : ℍ) {w : ℂ} (hw : τ.thetaTwo w ≠ 0) :
    logDeriv τ.thetaTwo (w + (π : ℂ) * (τ : ℂ)) =
      -2 * Complex.I + logDeriv τ.thetaTwo w := by
  have hfun : (τ.thetaTwo ∘ fun u : ℂ ↦ u + (π : ℂ) * (τ : ℂ)) =
      fun u : ℂ ↦
        -cexp (-2 * Complex.I * (u + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ)) *
          τ.thetaTwo u :=
    funext fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [UpperHalfPlane.thetaTwo_def, UpperHalfPlane.thetaTwo_def,
        show u + (π : ℂ) * (τ : ℂ) + (π : ℂ) / 2 =
          (u + (π : ℂ) / 2) + (π : ℂ) * (τ : ℂ) by ring,
        UpperHalfPlane.thetaOne_add_pi_mul_tau]
  have hd_lhs :=
    (UpperHalfPlane.differentiable_thetaTwo τ (w + (π : ℂ) * (τ : ℂ))).hasDerivAt.scomp w
      ((hasDerivAt_id' w).add_const ((π : ℂ) * (τ : ℂ)))
  rw [hfun, one_smul] at hd_lhs
  have hd_exp : HasDerivAt
      (fun u : ℂ ↦ -cexp (-2 * Complex.I * (u + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ)))
      (-(cexp (-2 * Complex.I * (w + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ)) *
        (-2 * Complex.I))) w := by
    have hlin : HasDerivAt
        (fun u : ℂ ↦ -2 * Complex.I * (u + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ))
        (-2 * Complex.I * 1) w :=
      (((hasDerivAt_id' w).add_const ((π : ℂ) / 2)).const_mul (-2 * Complex.I)).sub_const
        ((π : ℂ) * Complex.I * (τ : ℂ))
    rw [mul_one] at hlin
    exact (hlin.cexp).neg
  have hd_rhs : HasDerivAt (fun u : ℂ ↦
        -cexp (-2 * Complex.I * (u + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ)) *
          τ.thetaTwo u)
      (-(cexp (-2 * Complex.I * (w + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ)) *
          (-2 * Complex.I)) * τ.thetaTwo w +
        (-cexp (-2 * Complex.I * (w + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ))) *
          deriv τ.thetaTwo w) w :=
    hd_exp.mul (UpperHalfPlane.differentiable_thetaTwo τ w).hasDerivAt
  have hderiv := hd_lhs.unique hd_rhs
  have hexp_ne :
      cexp (-2 * Complex.I * (w + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hval : τ.thetaTwo (w + (π : ℂ) * (τ : ℂ)) =
      -cexp (-2 * Complex.I * (w + (π : ℂ) / 2) - (π : ℂ) * Complex.I * (τ : ℂ)) *
        τ.thetaTwo w := by
    rw [UpperHalfPlane.thetaTwo_def, UpperHalfPlane.thetaTwo_def,
      show w + (π : ℂ) * (τ : ℂ) + (π : ℂ) / 2 =
        (w + (π : ℂ) / 2) + (π : ℂ) * (τ : ℂ) by ring,
      UpperHalfPlane.thetaOne_add_pi_mul_tau]
  rw [logDeriv_apply, logDeriv_apply, hderiv, hval]
  field_simp [hexp_ne, hw]
  ring

private lemma odd_antiperiodic_alternating_sum_eq_zero (m : ℕ) (F : ℝ → ℝ)
    (hodd : ∀ x, F (-x) = -F x) (hanti : ∀ x, F (x + π) = -F x) (k : Fin (2 * m + 1)) :
    let N := 2 * m + 1
    ∑ j ∈ Finset.univ.erase k,
      (-1 : ℝ) ^ j.1 * F ((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N) = 0 := by
  intro N
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let idx : ℕ → Fin N := fun r ↦ ⟨(k.1 + r) % N, Nat.mod_lt _ (by positivity)⟩
  have hsum_eq : (∑ r ∈ Finset.Icc 1 (2 * m),
        (-1 : ℝ) ^ (idx r).1 * F ((((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N)) =
      ∑ j ∈ Finset.univ.erase k,
        (-1 : ℝ) ^ j.1 * F ((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N) := by
    refine Finset.sum_bij (fun r _ ↦ idx r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hr
      rw [Finset.mem_erase, ne_eq, Fin.ext_iff]
      refine ⟨?_, Finset.mem_univ _⟩
      dsimp only [idx]
      have hk : k.1 < 2 * m + 1 := k.2
      by_cases hlt : k.1 + r < N
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hge : N ≤ k.1 + r := by omega
        have hlt' : k.1 + r - N < N := by dsimp only [N]; omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']; dsimp only [N]; omega
    · rw [Finset.mem_Icc] at hr₁ hr₂
      have hv := congrArg Fin.val heq
      dsimp only [idx] at hv
      have hk : k.1 < 2 * m + 1 := k.2
      by_cases h1 : k.1 + r₁ < N <;> by_cases h2 : k.1 + r₂ < N
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · have hge2 : N ≤ k.1 + r₂ := by omega
        have hlt2 : k.1 + r₂ - N < N := by dsimp only [N]; omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2] at hv
        dsimp only [N] at hv; omega
      · have hge1 : N ≤ k.1 + r₁ := by omega
        have hlt1 : k.1 + r₁ - N < N := by dsimp only [N]; omega
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt h2] at hv
        dsimp only [N] at hv; omega
      · have hge1 : N ≤ k.1 + r₁ := by omega
        have hlt1 : k.1 + r₁ - N < N := by dsimp only [N]; omega
        have hge2 : N ≤ k.1 + r₂ := by omega
        have hlt2 : k.1 + r₂ - N < N := by dsimp only [N]; omega
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge2,
          Nat.mod_eq_of_lt hlt2] at hv
        omega
    · rw [Finset.mem_erase, ne_eq, Fin.ext_iff] at hj
      have hk : k.1 < 2 * m + 1 := k.2
      have hjlt := j.2
      by_cases hkj : k.1 ≤ j.1
      · refine ⟨j.1 - k.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
        dsimp only [idx]
        rw [show k.1 + (j.1 - k.1) = j.1 by omega, Nat.mod_eq_of_lt hjlt]
      · refine ⟨j.1 + N - k.1,
          Finset.mem_Icc.mpr ⟨by dsimp only [N]; omega, by dsimp only [N]; omega⟩, Fin.ext ?_⟩
        dsimp only [idx]
        have hsum : k.1 + (j.1 + N - k.1) = j.1 + N := by omega
        rw [hsum, Nat.mod_eq_sub_mod (by omega), Nat.add_sub_cancel, Nat.mod_eq_of_lt hjlt]
  rw [← hsum_eq]
  have hsub_pi : ∀ u : ℝ, F (u - π) = -F u := fun u ↦ by
    have hs := hanti (u - π)
    rw [sub_add_cancel] at hs
    linarith
  have hpair : ∀ r ∈ Finset.Icc 1 (2 * m),
      (-1 : ℝ) ^ (idx r).1 * F ((((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N) +
        (-1 : ℝ) ^ (idx (2 * m + 1 - r)).1 *
          F ((((k.1 : ℤ) - ((idx (2 * m + 1 - r)).1 : ℤ) : ℤ) : ℝ) * π / N) = 0 := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    have hk_lt : k.1 < 2 * m + 1 := k.2
    have hr_le : r ≤ 2 * m + 1 := by omega
    by_cases hwrap1 : k.1 + r < 2 * m + 1 <;>
      by_cases hwrap2 : k.1 + (2 * m + 1 - r) < 2 * m + 1
    · have h1_val : (idx r).1 = k.1 + r := Nat.mod_eq_of_lt hwrap1
      have h2_val : (idx (2 * m + 1 - r)).1 = k.1 + (2 * m + 1 - r) := by
        dsimp only [idx, N]; exact Nat.mod_eq_of_lt hwrap2
      have harg1 : (((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N = -(r : ℝ) * π / N := by
        rw [h1_val]; push_cast; ring
      have harg2 : (((k.1 : ℤ) - ((idx (2 * m + 1 - r)).1 : ℤ) : ℤ) : ℝ) * π / N =
          (r : ℝ) * π / N - π := by
        rw [h2_val]; dsimp only [N]; push_cast [hr_le]; field_simp [hNne]; ring
      have hsgn : (-1 : ℝ) ^ (idx (2 * m + 1 - r)).1 = -(-1 : ℝ) ^ (idx r).1 := by
        rw [h1_val, h2_val]
        have hodd_sum : Odd ((k.1 + (2 * m + 1 - r)) + (k.1 + r)) :=
          ⟨k.1 + m, by omega⟩
        have hpow1 := hodd_sum.neg_one_pow (α := ℝ)
        rw [pow_add] at hpow1
        have hbb : -(-1 : ℝ) ^ (k.1 + r) * (-1 : ℝ) ^ (k.1 + r) = -1 := by
          rw [neg_mul, ← pow_add, Even.neg_one_pow ⟨k.1 + r, rfl⟩]
        exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (hpow1.trans hbb.symm)
      rw [harg1, harg2, show -(r : ℝ) * π / N = -((r : ℝ) * π / N) by ring, hodd, hsub_pi, hsgn]
      ring
    · have hge2 : 2 * m + 1 ≤ k.1 + (2 * m + 1 - r) := by omega
      have hlt2 : k.1 + (2 * m + 1 - r) - (2 * m + 1) < 2 * m + 1 := by omega
      have h1_val : (idx r).1 = k.1 + r := Nat.mod_eq_of_lt hwrap1
      have h2_val : (idx (2 * m + 1 - r)).1 = k.1 + (2 * m + 1 - r) - (2 * m + 1) := by
        dsimp only [idx, N]; rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
      have harg1 : (((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N = -(r : ℝ) * π / N := by
        rw [h1_val]; push_cast; ring
      have harg2 : (((k.1 : ℤ) - ((idx (2 * m + 1 - r)).1 : ℤ) : ℤ) : ℝ) * π / N =
          (r : ℝ) * π / N := by
        rw [h2_val]; dsimp only [N]; push_cast [hge2, hr_le]; field_simp [hNne]; ring
      have hsgn : (-1 : ℝ) ^ (idx (2 * m + 1 - r)).1 = (-1 : ℝ) ^ (idx r).1 := by
        rw [h1_val, h2_val]
        have hev : Even ((k.1 + (2 * m + 1 - r) - (2 * m + 1)) + (k.1 + r)) :=
          ⟨k.1, by omega⟩
        have hpow1 := hev.neg_one_pow (α := ℝ)
        rw [pow_add] at hpow1
        have hbb : (-1 : ℝ) ^ (k.1 + r) * (-1 : ℝ) ^ (k.1 + r) = 1 := by
          rw [← pow_add]; exact Even.neg_one_pow ⟨k.1 + r, rfl⟩
        exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (hpow1.trans hbb.symm)
      rw [harg1, harg2, show -(r : ℝ) * π / N = -((r : ℝ) * π / N) by ring, hodd, hsgn]
      ring
    · have hge1 : 2 * m + 1 ≤ k.1 + r := by omega
      have hlt1 : k.1 + r - (2 * m + 1) < 2 * m + 1 := by omega
      have h1_val : (idx r).1 = k.1 + r - (2 * m + 1) := by
        dsimp only [idx, N]; rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]
      have h2_val : (idx (2 * m + 1 - r)).1 = k.1 + (2 * m + 1 - r) := by
        dsimp only [idx, N]; exact Nat.mod_eq_of_lt hwrap2
      have harg1 : (((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N =
          (-(r : ℝ) * π / N) + π := by
        rw [h1_val]; dsimp only [N]; push_cast [hge1]; field_simp [hNne]; ring
      have harg2 : (((k.1 : ℤ) - ((idx (2 * m + 1 - r)).1 : ℤ) : ℤ) : ℝ) * π / N =
          (r : ℝ) * π / N - π := by
        rw [h2_val]; dsimp only [N]; push_cast [hr_le]; field_simp [hNne]; ring
      have hsgn : (-1 : ℝ) ^ (idx (2 * m + 1 - r)).1 = (-1 : ℝ) ^ (idx r).1 := by
        rw [h1_val, h2_val]
        have hev : Even ((k.1 + (2 * m + 1 - r)) + (k.1 + r - (2 * m + 1))) :=
          ⟨k.1, by omega⟩
        have hpow1 := hev.neg_one_pow (α := ℝ)
        rw [pow_add] at hpow1
        have hbb :
            (-1 : ℝ) ^ (k.1 + r - (2 * m + 1)) * (-1 : ℝ) ^ (k.1 + r - (2 * m + 1)) = 1 := by
          rw [← pow_add]; exact Even.neg_one_pow ⟨k.1 + r - (2 * m + 1), rfl⟩
        exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (hpow1.trans hbb.symm)
      rw [harg1, harg2, hanti, show -(r : ℝ) * π / N = -((r : ℝ) * π / N) by ring, hodd,
        hsub_pi, hsgn]
      ring
    · have hge1 : 2 * m + 1 ≤ k.1 + r := by omega
      have hlt1 : k.1 + r - (2 * m + 1) < 2 * m + 1 := by omega
      have hge2 : 2 * m + 1 ≤ k.1 + (2 * m + 1 - r) := by omega
      have hlt2 : k.1 + (2 * m + 1 - r) - (2 * m + 1) < 2 * m + 1 := by omega
      have h1_val : (idx r).1 = k.1 + r - (2 * m + 1) := by
        dsimp only [idx, N]; rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1]
      have h2_val : (idx (2 * m + 1 - r)).1 = k.1 + (2 * m + 1 - r) - (2 * m + 1) := by
        dsimp only [idx, N]; rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
      have harg1 : (((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N =
          (-(r : ℝ) * π / N) + π := by
        rw [h1_val]; dsimp only [N]; push_cast [hge1]; field_simp [hNne]; ring
      have harg2 : (((k.1 : ℤ) - ((idx (2 * m + 1 - r)).1 : ℤ) : ℤ) : ℝ) * π / N =
          (r : ℝ) * π / N := by
        rw [h2_val]; dsimp only [N]; push_cast [hge2, hr_le]; field_simp [hNne]; ring
      have hsgn : (-1 : ℝ) ^ (idx (2 * m + 1 - r)).1 = -(-1 : ℝ) ^ (idx r).1 := by
        rw [h1_val, h2_val]
        have hodd_sum : Odd ((k.1 + (2 * m + 1 - r) - (2 * m + 1)) + (k.1 + r - (2 * m + 1))) :=
          ⟨k.1 - m - 1, by omega⟩
        have hpow1 := hodd_sum.neg_one_pow (α := ℝ)
        rw [pow_add] at hpow1
        have hbb :
            -(-1 : ℝ) ^ (k.1 + r - (2 * m + 1)) * (-1 : ℝ) ^ (k.1 + r - (2 * m + 1)) = -1 := by
          rw [neg_mul, ← pow_add, Even.neg_one_pow ⟨k.1 + r - (2 * m + 1), rfl⟩]
        exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (hpow1.trans hbb.symm)
      rw [harg1, harg2, hanti, show -(r : ℝ) * π / N = -((r : ℝ) * π / N) by ring, hodd, hsgn]
      ring
  have hdouble : (∑ r ∈ Finset.Icc 1 (2 * m),
        (-1 : ℝ) ^ (idx r).1 * F ((((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N)) +
      (∑ r ∈ Finset.Icc 1 (2 * m),
        (-1 : ℝ) ^ (idx r).1 * F ((((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N)) = 0 := by
    have href : (∑ r ∈ Finset.Icc 1 (2 * m),
          (-1 : ℝ) ^ (idx r).1 * F ((((k.1 : ℤ) - ((idx r).1 : ℤ) : ℤ) : ℝ) * π / N)) =
        ∑ r ∈ Finset.Icc 1 (2 * m),
          (-1 : ℝ) ^ (idx (2 * m + 1 - r)).1 *
            F ((((k.1 : ℤ) - ((idx (2 * m + 1 - r)).1 : ℤ) : ℤ) : ℝ) * π / N) := by
      refine Finset.sum_bij (fun r _ ↦ 2 * m + 1 - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
        (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · rw [Finset.mem_Icc] at hr ⊢; omega
      · rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · rw [Finset.mem_Icc] at hr
        exact ⟨2 * m + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hr
        have hrr : 2 * m + 1 - (2 * m + 1 - r) = r := by omega
        rw [hrr]
    conv_lhs => rhs; rw [href]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r hr ↦ hpair r hr
  linarith

/-- Fixed equilibrium configuration of an odd number $N = 2m + 1$ of equally spaced point vortices
on $y = 0$ or $y = \pi/2$ with alternating strengths $\Gamma_k = (-1)^k \Gamma$
(Section 4, line 840). -/
theorem oddAlternatingLine_fixedEquilibrium (m : ℕ) (b : Bool) (x₀ Γ : ℝ) :
    let N := 2 * m + 1
    let y₀ : ℝ := if b then π / 2 else 0
    let z : Fin N → ℂ := fun k ↦ (x₀ + (k.1 : ℝ) * π / N : ℝ) + Complex.I * y₀
    let Γs : Fin N → ℝ := fun k ↦ (-1 : ℝ) ^ k.1 * Γ
    NonCollidingKleinComplex z ∧ ∀ k : Fin N, vortexVelX Γs z k = 0 ∧ vortexVelY Γs z k = 0 := by
  intro N y₀ z Γs
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hy0_cases : y₀ = 0 ∨ y₀ = π / 2 := by
    dsimp only [y₀]; cases b <;> simp
  have hnc : NonCollidingKleinComplex z := by
    rw [nonCollidingKleinComplex_iff]
    intro i j hij
    have hre_diff : (z i).re - (z j).re = (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N := by
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · intro heq
      obtain ⟨p, q, hre, _⟩ := coordToTorus_eq_re_im heq
      rw [hre_diff] at hre
      have hmul : (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π = ((2 * p * (N : ℤ) : ℤ) : ℝ) * π := by
        push_cast
        have hNmul := congrArg (· * (N : ℝ)) hre
        rw [div_mul_cancel₀ _ hNne] at hNmul
        push_cast at hNmul
        linear_combination hNmul
      have hint : (i.1 : ℤ) - (j.1 : ℤ) = 2 * p * (N : ℤ) := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
      have hi_lt : (i.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr i.2
      have hj_lt : (j.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr j.2
      have hij' : (i.1 : ℤ) ≠ (j.1 : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hij
      have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (by positivity)
      have hp0 : p = 0 := by nlinarith
      subst hp0
      omega
    · rw [muTorus_coordToTorus]
      intro heq
      obtain ⟨p, q, hre, _⟩ := coordToTorus_eq_re_im heq
      rw [muComplex_re] at hre
      have hre_sub : (z i).re - (z j).re - π = (p : ℝ) * (2 * π) := by linarith
      rw [hre_diff] at hre_sub
      have hmul :
          (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π = (((2 * p + 1) * (N : ℤ) : ℤ) : ℝ) * π := by
        push_cast
        have hNmul := congrArg (· * (N : ℝ)) hre_sub
        rw [sub_mul, div_mul_cancel₀ _ hNne] at hNmul
        push_cast at hNmul
        linear_combination hNmul
      have hint : (i.1 : ℤ) - (j.1 : ℤ) = (2 * p + 1) * (N : ℤ) := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
      have hi_lt : (i.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr i.2
      have hj_lt : (j.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr j.2
      have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (by positivity)
      by_cases hp : 0 ≤ p
      · nlinarith
      · nlinarith
  have hnc_th := (nonCollidingKleinComplex_iff_theta z).mp hnc
  refine ⟨hnc, fun k ↦ ⟨?_, ?_⟩⟩
  · have hrob : oneVortexVelX (Γs k) (z k).im = 0 := by
      have himk : (z k).im = y₀ := by simp [z]
      rw [himk]
      by_cases hΓ0 : Γs k = 0
      · simp [oneVortexVelX_def, hΓ0]
      · have hlo : -(π / 2) ≤ y₀ :=
          hy0_cases.elim (fun h ↦ by simp only [h, Left.neg_nonpos_iff]; positivity)
            (fun h ↦ by simp only [h]; linarith [Real.pi_pos])
        have hhi : y₀ ≤ π / 2 :=
          hy0_cases.elim (fun h ↦ by simp only [h]; positivity)
            (fun h ↦ by simp only [h, le_refl])
        rw [oneVortexVelX_eq_zero_iff_mem_Icc hΓ0 hlo hhi]
        rcases hy0_cases with hy0 | hy0
        · left; exact hy0
        · right; right; right; left; exact hy0
    rw [vortexVelX_def, hrob, add_zero]
    rcases hy0_cases with hy0 | hy0
    · have him_zero : ∀ j : Fin N, (z j).im = 0 := fun j ↦ by simp [z, hy0]
      have hterm1 : ∑ j ∈ Finset.univ.erase k, Γs j *
          ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).im -
            (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).im) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hkj := (Finset.ne_of_mem_erase hj).symm
        have hd1 : (z k - z j) / 2 = (((((z k).re - (z j).re) / 2 : ℝ)) : ℂ) := by
          apply Complex.ext <;> simp [him_zero]
        have hd2 : (z k - star (z j)) / 2 = (((((z k).re - (z j).re) / 2 : ℝ)) : ℂ) := by
          apply Complex.ext <;> simp [him_zero]
        have h1 := logDeriv_thetaOne_real_im_eq_zero (((z k).re - (z j).re) / 2)
        have h2 := logDeriv_thetaTwo_real_im_eq_zero (((z k).re - (z j).re) / 2)
        rw [hd1, hd2, h1, h2]
        ring
      rw [hterm1]
      simp [him_zero]
    · have him_half : ∀ j : Fin N, (z j).im = π / 2 := fun j ↦ by simp [z, hy0]
      have him_diff : ∀ j ∈ Finset.univ.erase k,
          (logDeriv tauHalf.thetaOne ((z k - z j) / 2)).im -
            (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).im = 2 := by
        intro j hj
        have hkj := (Finset.ne_of_mem_erase hj).symm
        set u : ℝ := ((z k).re - (z j).re) / 2
        have hd1 : (z k - z j) / 2 = (u : ℂ) := by
          apply Complex.ext <;> simp [u, him_half]
        have hd2 : (z k - star (z j)) / 2 = (u : ℂ) + (π : ℂ) * (tauHalf : ℂ) := by
          apply Complex.ext
          · simp [u, coe_tauHalf]
          · simp [u, him_half, coe_tauHalf]; ring
        have hne_u : tauHalf.thetaTwo (u : ℂ) ≠ 0 := by
          intro h0
          apply (hnc_th k j hkj).2
          rw [hd2, UpperHalfPlane.thetaTwo_def,
            show (u : ℂ) + (π : ℂ) * (tauHalf : ℂ) + (π : ℂ) / 2 =
              ((u : ℂ) + (π : ℂ) / 2) + (π : ℂ) * (tauHalf : ℂ) by ring,
            UpperHalfPlane.thetaOne_add_pi_mul_tau, ← UpperHalfPlane.thetaTwo_def, h0]
          ring
        have h1 := logDeriv_thetaOne_real_im_eq_zero (((z k).re - (z j).re) / 2)
        have h2 := logDeriv_thetaTwo_real_im_eq_zero u
        rw [hd1, hd2, logDeriv_thetaTwo_add_pi_mul_tau tauHalf hne_u, h1, Complex.add_im, h2]
        simp
      have hsum_eq : ∑ j ∈ Finset.univ.erase k, Γs j *
          ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).im -
            (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).im) =
          2 * ∑ j ∈ Finset.univ.erase k, Γs j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [him_diff j hj]
        ring
      have hsum_y : ∑ j ∈ Finset.univ.erase k, Γs j * (z j).im =
          (π / 2) * ∑ j ∈ Finset.univ.erase k, Γs j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [him_half j]
        ring
      rw [hsum_eq, hsum_y]
      have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
  · rw [vortexVelY_def]
    refine mul_eq_zero_of_right _ ?_
    let F : ℝ → ℝ := fun u ↦
      (logDeriv tauHalf.thetaOne (u / 2)).re - (logDeriv tauHalf.thetaTwo (u / 2)).re
    have hF_odd : ∀ u : ℝ, F (-u) = -F u := fun u ↦ by
      dsimp only [F]
      push_cast
      rw [show -(u : ℂ) / 2 = -((u : ℂ) / 2) by ring, logDeriv_thetaOne_odd,
        logDeriv_thetaTwo_odd, Complex.neg_re, Complex.neg_re]
      ring
    have hF_anti : ∀ u : ℝ, F (u + π) = -F u := fun u ↦ by
      dsimp only [F]
      rw [show ((u + π : ℝ) : ℂ) / 2 = ((u : ℂ) / 2) + (π : ℂ) / 2 by push_cast; ring,
        logDeriv_thetaOne_half_pi_shift, logDeriv_thetaTwo_half_pi_shift]
      ring
    have hterm : ∑ j ∈ Finset.univ.erase k, Γs j *
        ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).re -
          (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re) =
        Γ * ∑ j ∈ Finset.univ.erase k,
          (-1 : ℝ) ^ j.1 * F ((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj := (Finset.ne_of_mem_erase hj).symm
      have hu : (((z k).re - (z j).re : ℝ) : ℂ) =
          (((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) := by
        congr 1
        simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im]
        push_cast
        ring
      have harg1 : (z k - z j) / 2 = (((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) / 2 := by
        rw [← hu]
        apply Complex.ext <;> simp [z]
      have hre2 : (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re =
          (logDeriv tauHalf.thetaTwo
            ((((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) / 2)).re := by
        rcases hy0_cases with hy0 | hy0
        · have harg2 : (z k - star (z j)) / 2 =
              (((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) / 2 := by
            rw [← hu]
            apply Complex.ext <;> simp [z, hy0]
          rw [harg2]
        · have harg2 : (z k - star (z j)) / 2 =
              (((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) / 2 +
                (π : ℂ) * (tauHalf : ℂ) := by
            rw [← hu]
            apply Complex.ext
            · simp [z, hy0, coe_tauHalf]
            · simp [z, hy0, coe_tauHalf]; ring
          have hne_half :
              tauHalf.thetaTwo ((((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) / 2) ≠
                0 := by
            intro h0
            apply (hnc_th k j hkj).2
            rw [harg2, UpperHalfPlane.thetaTwo_def,
              show ((((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) / 2) +
                  (π : ℂ) * (tauHalf : ℂ) + (π : ℂ) / 2 =
                ((((((k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * π / N : ℝ) : ℂ) / 2 + (π : ℂ) / 2) +
                  (π : ℂ) * (tauHalf : ℂ) by ring,
              UpperHalfPlane.thetaOne_add_pi_mul_tau, ← UpperHalfPlane.thetaTwo_def, h0]
            ring
          rw [harg2, logDeriv_thetaTwo_add_pi_mul_tau tauHalf hne_half, Complex.add_re]
          simp
      rw [harg1, hre2]
      dsimp only [Γs, F]
      ring
    rw [hterm, odd_antiperiodic_alternating_sum_eq_zero m F hF_odd hF_anti k, mul_zero]

private def finRot (N : ℕ) [NeZero N] (j : Fin N) : Fin N :=
  ⟨(j.1 + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

private lemma finRot_bijective (N : ℕ) [NeZero N] : Function.Bijective (finRot N) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · have hv := congrArg Fin.val hab
    dsimp only [finRot] at hv
    have ha := a.2
    have hb := b.2
    by_cases h1 : a.1 + 1 < N <;> by_cases h2 : b.1 + 1 < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · have hge2 : N ≤ b.1 + 1 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
    · have hge1 : N ≤ a.1 + 1 := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv
      exact Fin.ext (by omega)
    · have hge1 : N ≤ a.1 + 1 := by omega
      have hge2 : N ≤ b.1 + 1 := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod hge2,
        Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
  · refine ⟨⟨(b.1 + N - 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN0)⟩, Fin.ext ?_⟩
    dsimp only [finRot]
    have hb := b.2
    by_cases hb0 : b.1 = 0
    · have hN1 : N - 1 < N := by omega
      rw [hb0, Nat.zero_add, Nat.mod_eq_of_lt hN1, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have hge : N ≤ b.1 + N - 1 := by omega
      have hlt : b.1 + N - 1 - N < N := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt,
        show b.1 + N - 1 - N + 1 = b.1 by omega, Nat.mod_eq_of_lt hb]

/-- Relative equilibrium configuration inherited from an $N$-ring on the torus at height
$y_0 \in (0, \pi/2)$ with equal strengths $\Gamma \neq 0$ (Section 4, line 841):
- For even $N = 2m$, the double cover forms two aligned rings at $y = \pm y_0$.
- For odd $N = 2m + 1$, the double cover forms two staggered rings shifted horizontally by $\pi/N$.
- In both cases, all vortices have zero vertical velocity ($\dot{y}_k = 0$) and identical
  horizontal velocity ($\dot{x}_k = \dot{x}_l$), moving rigidly around the Klein bottle. -/
theorem nRing_relativeEquilibrium (N : ℕ) [NeZero N] {y₀ : ℝ} (hy₀1 : 0 < y₀) (hy₀2 : y₀ < π / 2)
    (x₀ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    let z : Fin N → ℂ := fun k ↦ (x₀ + 2 * π * (k.1 : ℝ) / N : ℝ) + Complex.I * y₀
    let Γs : Fin N → ℝ := fun _ ↦ Γ
    NonCollidingKleinComplex z ∧
      (Even N → ∀ k : Fin N, ∃ j : Fin N,
        coordToTorus (muComplex (z k)) = coordToTorus ((z j).re - Complex.I * y₀)) ∧
      (Odd N → ∀ k : Fin N, ∃ j : Fin N,
        coordToTorus (muComplex (z k)) = coordToTorus (((z j).re + π / N : ℝ) - Complex.I * y₀)) ∧
      (∀ k : Fin N, vortexVelY Γs z k = 0) ∧
      (∀ k l : Fin N, vortexVelX Γs z k = vortexVelX Γs z l) := by
  intro z Γs
  have hN_ne_nat : N ≠ 0 := NeZero.ne N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne_nat)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hnc : NonCollidingKleinComplex z := by
    rw [nonCollidingKleinComplex_iff]
    intro i j hij
    have hre_diff : (z i).re - (z j).re = 2 * π * (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) / N := by
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · intro heq
      obtain ⟨p, q, hre, _⟩ := coordToTorus_eq_re_im heq
      rw [hre_diff] at hre
      have hmul :
          (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * (2 * π) = ((p * (N : ℤ) : ℤ) : ℝ) * (2 * π) := by
        push_cast
        have hNmul := congrArg (· * (N : ℝ)) hre
        rw [div_mul_cancel₀ _ hNne] at hNmul
        push_cast at hNmul
        linear_combination hNmul
      have hint : (i.1 : ℤ) - (j.1 : ℤ) = p * (N : ℤ) := by
        exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hmul
      have hi_lt : (i.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr i.2
      have hj_lt : (j.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr j.2
      have hij' : (i.1 : ℤ) ≠ (j.1 : ℤ) := by exact_mod_cast Fin.val_ne_of_ne hij
      have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (by positivity)
      have hp0 : p = 0 := by nlinarith
      subst hp0
      omega
    · rw [muTorus_coordToTorus]
      intro heq
      obtain ⟨p, q, _, him⟩ := coordToTorus_eq_re_im heq
      rw [muComplex_im] at him
      have him_z : (z i).im = y₀ ∧ (z j).im = y₀ := ⟨by simp [z], by simp [z]⟩
      rw [him_z.1, him_z.2] at him
      have hq1 : (0 : ℝ) < (q : ℝ) * π := by linarith
      have hq2 : (q : ℝ) * π < 1 * π := by linarith
      have hq_gt : (0 : ℤ) < q := by exact_mod_cast pos_of_mul_pos_left hq1 Real.pi_pos.le
      have hq_lt : q < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hq2 Real.pi_pos.le
      omega
  have hrot_bij := finRot_bijective N
  have hdiff_rot : ∀ a b : Fin N, ∃ p : ℤ,
      (z (finRot N a) - z (finRot N b)) / 2 = (z a - z b) / 2 + (p : ℂ) * π ∧
      (z (finRot N a) - star (z (finRot N b))) / 2 =
        (z a - star (z b)) / 2 + (p : ℂ) * π := by
    intro a b
    let pa : ℤ := if a.1 + 1 < N then 0 else -1
    let pb : ℤ := if b.1 + 1 < N then 0 else -1
    have hstep_z : ∀ c : Fin N, ∀ pc : ℤ, pc = (if c.1 + 1 < N then 0 else -1) →
        z (finRot N c) = z c + (2 * π / N : ℝ) + 2 * (pc : ℂ) * π := by
      intro c pc hpc
      subst hpc
      dsimp only [finRot, z]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
      · have hge : N ≤ c.1 + 1 := by omega
        have hlt' : c.1 + 1 - N < N := by have := c.2; omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
        push_cast [hge]; field_simp [hNne]; ring
    refine ⟨pa - pb, ?_, ?_⟩
    · rw [hstep_z a pa rfl, hstep_z b pb rfl]; push_cast; ring
    · have hb0 := hstep_z b pb rfl
      have hsb : star (z (finRot N b)) = star (z b) + (2 * π / N : ℝ) + 2 * (pb : ℂ) * π := by
        rw [hb0]
        simp only [Complex.star_def, map_add, map_mul, map_ofNat, map_intCast,
          Complex.conj_ofReal]
      rw [hstep_z a pa rfl, hsb]; push_cast; ring
  refine ⟨hnc, ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, rfl⟩ k
    have hm_ne_nat : m ≠ 0 := by rintro rfl; simp at *
    have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne_nat
    have hm_ne : ((m + m : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (NeZero.ne (m + m))
    refine ⟨⟨(k.1 + m) % (m + m), Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne (m + m)))⟩, ?_⟩
    let q : ℤ := if k.1 + m < m + m then 0 else 1
    refine eq_coordToTorus_of_re_im q 0 ?_ ?_
    · simp only [muComplex_re, z, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      dsimp only [q]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; field_simp [hm_ne, hm_r]; ring
      · have hge : m + m ≤ k.1 + m := by omega
        have hlt2 : k.1 + m - (m + m) < m + m := by have := k.2; omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        push_cast [hge]; field_simp [hm_ne, hm_r]; ring
    · simp only [muComplex_im, z, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
      ring
  · rintro ⟨m, rfl⟩ k
    have hm_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine ⟨⟨(k.1 + m) % (2 * m + 1), Nat.mod_lt _ (by positivity)⟩, ?_⟩
    let q : ℤ := if k.1 + m < 2 * m + 1 then 0 else 1
    refine eq_coordToTorus_of_re_im q 0 ?_ ?_
    · simp only [muComplex_re, z, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      dsimp only [q]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; field_simp [hm_ne]; ring
      · have hge : 2 * m + 1 ≤ k.1 + m := by omega
        have hlt2 : k.1 + m - (2 * m + 1) < 2 * m + 1 := by have := k.2; omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        push_cast [hge]; field_simp [hm_ne]; ring
    · simp only [muComplex_im, z, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
      ring
  · have hvy_rot : ∀ k : Fin N, vortexVelY Γs z (finRot N k) = vortexVelY Γs z k := by
      intro k
      rw [vortexVelY_def, vortexVelY_def]
      congr 1
      symm
      refine Finset.sum_bij (fun j _ ↦ finRot N j)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hj) (hrot_bij.1 h),
          Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ hrot_bij.1 h)
        (fun j' hj' ↦ ?_)
        (fun j _ ↦ ?_)
      · obtain ⟨j, rfl⟩ := hrot_bij.2 j'
        exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hj') (congrArg _ h),
          Finset.mem_univ _⟩, rfl⟩
      · obtain ⟨p, hp1, hp2⟩ := hdiff_rot k j
        rw [hp1, hp2, logDeriv_thetaOne_add_int_mul_pi, logDeriv_thetaTwo_add_int_mul_pi]
    have hvy_const : ∀ k : Fin N, vortexVelY Γs z k = vortexVelY Γs z 0 := by
      intro k
      rcases k with ⟨kv, hkv⟩
      induction kv with
      | zero => rfl
      | succ kv ih =>
        have hrot_k : finRot N ⟨kv, by omega⟩ = ⟨kv + 1, hkv⟩ := by
          ext; dsimp only [finRot]; exact Nat.mod_eq_of_lt hkv
        rw [← hrot_k, hvy_rot, ih (by omega)]
    have hsum := sum_mul_vortexVelY_eq_zero Γs z
    simp_rw [hvy_const] at hsum
    dsimp only [Γs] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hv0 : vortexVelY Γs z 0 = 0 := by
      have hmul0 : ((N : ℝ) * Γ) * vortexVelY Γs z 0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hNne hΓ)
    intro k
    rw [hvy_const k, hv0]
  · have hvx_rot : ∀ k : Fin N, vortexVelX Γs z (finRot N k) = vortexVelX Γs z k := by
      intro k
      rw [vortexVelX_def, vortexVelX_def]
      dsimp only [Γs]
      have him_eq : ∀ j : Fin N, (z j).im = y₀ := fun j ↦ by simp [z]
      congr 1
      · congr 1
        · congr 1
          symm
          refine Finset.sum_bij (fun j _ ↦ finRot N j)
            (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hj) (hrot_bij.1 h),
              Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ hrot_bij.1 h)
            (fun j' hj' ↦ ?_)
            (fun j _ ↦ ?_)
          · obtain ⟨j, rfl⟩ := hrot_bij.2 j'
            exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hj') (congrArg _ h),
              Finset.mem_univ _⟩, rfl⟩
          · obtain ⟨p, hp1, hp2⟩ := hdiff_rot k j
            rw [hp1, hp2, logDeriv_thetaOne_add_int_mul_pi, logDeriv_thetaTwo_add_int_mul_pi]
        · congr 1
          symm
          refine Finset.sum_bij (fun j _ ↦ finRot N j)
            (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hj) (hrot_bij.1 h),
              Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ hrot_bij.1 h)
            (fun j' hj' ↦ ?_)
            (fun j _ ↦ ?_)
          · obtain ⟨j, rfl⟩ := hrot_bij.2 j'
            exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase hj') (congrArg _ h),
              Finset.mem_univ _⟩, rfl⟩
          · simp [him_eq]
    have hvx_const : ∀ k : Fin N, vortexVelX Γs z k = vortexVelX Γs z 0 := by
      intro k
      rcases k with ⟨kv, hkv⟩
      induction kv with
      | zero => rfl
      | succ kv ih =>
        have hrot_k : finRot N ⟨kv, by omega⟩ = ⟨kv + 1, hkv⟩ := by
          ext; dsimp only [finRot]; exact Nat.mod_eq_of_lt hkv
        rw [← hrot_k, hvx_rot, ih (by omega)]
    intro k l
    rw [hvx_const k, hvx_const l]

private def lineKernel (u : ℝ) : ℝ :=
  (logDeriv tauHalf.thetaOne ((u : ℂ) / 2)).re -
    (logDeriv tauHalf.thetaTwo ((u : ℂ) / 2)).re

private lemma lineKernel_neg (u : ℝ) : lineKernel (-u) = -lineKernel u := by
  dsimp only [lineKernel]
  push_cast
  rw [show -(u : ℂ) / 2 = -((u : ℂ) / 2) by ring, logDeriv_thetaOne_odd,
    logDeriv_thetaTwo_odd, Complex.neg_re, Complex.neg_re]
  ring

private lemma lineKernel_add_pi (u : ℝ) : lineKernel (u + π) = -lineKernel u := by
  dsimp only [lineKernel]
  rw [show ((u + π : ℝ) : ℂ) / 2 = ((u : ℂ) / 2) + (π : ℂ) / 2 by push_cast; ring,
    logDeriv_thetaOne_half_pi_shift, logDeriv_thetaTwo_half_pi_shift]
  ring

private lemma lineKernel_add_int_mul_pi (u : ℝ) (q : ℤ) :
    lineKernel (u + (q : ℝ) * π) = (-1 : ℝ) ^ q * lineKernel u := by
  induction q using Int.induction_on with
  | zero => simp
  | succ a ih =>
    rw [show u + ((a + 1 : ℤ) : ℝ) * π = (u + ((a : ℤ) : ℝ) * π) + π by push_cast; ring,
      lineKernel_add_pi, ih, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    ring
  | pred a ih =>
    have hs : lineKernel (u + ((-a - 1 : ℤ) : ℝ) * π + π) =
        -lineKernel (u + ((-a - 1 : ℤ) : ℝ) * π) :=
      lineKernel_add_pi _
    rw [show u + ((-a - 1 : ℤ) : ℝ) * π + π = u + ((-a : ℤ) : ℝ) * π by
      push_cast; ring] at hs
    have hz : (-1 : ℝ) ^ (-a - 1 : ℤ) = -(-1 : ℝ) ^ (-a : ℤ) := by
      rw [show (-a - 1 : ℤ) = (-a : ℤ) + (-1 : ℤ) by ring,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg_one]
      norm_num
    rw [hz]
    linarith [ih]

private lemma exp_neg_pi_lt : Real.exp (-π) < 1 / 16 := by
  have hpi : 3 < π := Real.pi_gt_three
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (16 : ℝ) < Real.exp 3 := by
    have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hexp : Real.exp 3 < Real.exp π := Real.exp_lt_exp.mpr hpi
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma lineKernel_bounds {u : ℝ} (hu0 : 0 < u) (huπ : u < π) :
    2 / Real.sin u ≤ lineKernel u ∧ lineKernel u ≤ 3 / Real.sin u := by
  let Q : ℝ := Real.exp (-π)
  have hQ_pos : 0 < Q := Real.exp_pos (-π)
  have hQ_lt : Q < 1 / 16 := exp_neg_pi_lt
  have hQ_lt1 : Q < 1 := by linarith
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 huπ
  have hsin_le1 : Real.sin u ≤ 1 := Real.sin_le_one u
  have hu2_pos : 0 < u / 2 := half_pos hu0
  have hu2_lt : u / 2 < π / 2 := by linarith
  have hsin2_pos : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hu2_pos (by linarith [Real.pi_pos])
  have hcos2_pos : 0 < Real.cos (u / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu2_lt⟩
  have hth1 : tauHalf.thetaOne ((u / 2 : ℝ) : ℂ) ≠ 0 := by
    have h := UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (t := 1 / 2) (u := u / 2)
      (v := 0) (by norm_num) hu2_pos (by linarith [Real.pi_pos])
    rw [← tauHalf_def] at h
    simpa using h
  have hth2 : tauHalf.thetaOne (((u / 2 + π / 2 : ℝ) : ℂ)) ≠ 0 := by
    have h := UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (t := 1 / 2)
      (u := u / 2 + π / 2) (v := 0) (by norm_num) (by linarith [Real.pi_pos]) (by linarith)
    rw [← tauHalf_def] at h
    simpa using h
  let d1 : ℕ → ℝ := fun n ↦ Q ^ (2 * (n + 1)) - 2 * Q ^ (n + 1) * Real.cos u + 1
  let d2 : ℕ → ℝ := fun n ↦ Q ^ (2 * (n + 1)) + 2 * Q ^ (n + 1) * Real.cos u + 1
  have hd_lo : ∀ n : ℕ, (1 - Q) ^ 2 ≤ d1 n ∧ (1 - Q) ^ 2 ≤ d2 n := fun n ↦ by
    have hQn_le : Q ^ (n + 1) ≤ Q := pow_le_of_le_one hQ_pos.le hQ_lt1.le (Nat.succ_ne_zero n)
    have hQn_nn : 0 ≤ Q ^ (n + 1) := pow_nonneg hQ_pos.le _
    have h1Q : (1 - Q) ^ 2 ≤ (1 - Q ^ (n + 1)) ^ 2 := by
      have ha : 0 ≤ 1 - Q := by linarith
      have hb : 1 - Q ≤ 1 - Q ^ (n + 1) := by linarith
      nlinarith
    have hpow2 : Q ^ (2 * (n + 1)) = (Q ^ (n + 1)) ^ 2 := by
      rw [show 2 * (n + 1) = (n + 1) * 2 by ring, pow_mul]
    have hsq1 : (1 - Q ^ (n + 1)) ^ 2 ≤ d1 n := by
      dsimp only [d1]
      rw [hpow2]
      have hcos : Real.cos u ≤ 1 := Real.cos_le_one u
      nlinarith
    have hsq2 : (1 - Q ^ (n + 1)) ^ 2 ≤ d2 n := by
      dsimp only [d2]
      rw [hpow2]
      have hcos : -1 ≤ Real.cos u := Real.neg_one_le_cos u
      nlinarith
    exact ⟨h1Q.trans hsq1, h1Q.trans hsq2⟩
  have hcexp_n : ∀ n : ℕ,
      cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) =
        ((Q ^ (n + 1) : ℝ) : ℂ) := fun n ↦ by
    rw [coe_tauHalf]
    have harg : 2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (Complex.I * (1 / 2 : ℝ)) =
        ((((n + 1 : ℕ) : ℝ) * (-π) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [harg, ← Complex.ofReal_exp, Real.exp_nat_mul]
  have hcexp_2n : ∀ n : ℕ,
      cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) =
        ((Q ^ (2 * (n + 1)) : ℝ) : ℂ) := fun n ↦ by
    rw [coe_tauHalf]
    have harg : 4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (Complex.I * (1 / 2 : ℝ)) =
        ((((2 * (n + 1) : ℕ) : ℝ) * (-π) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [harg, ← Complex.ofReal_exp, Real.exp_nat_mul]
  have hs1_c := UpperHalfPlane.hasSum_logDeriv_thetaOne_sub_cot tauHalf hth1
  have hs2_c := UpperHalfPlane.hasSum_logDeriv_thetaOne_sub_cot tauHalf hth2
  have hs1 : HasSum (fun n : ℕ ↦ 4 * (Q ^ (n + 1) * Real.sin u / d1 n))
      ((logDeriv tauHalf.thetaOne ((u : ℂ) / 2)).re -
        (Complex.cot ((u / 2 : ℝ) : ℂ)).re) := by
    have hre := hs1_c.map Complex.reCLM Complex.continuous_re
    have hlim : Complex.reCLM (logDeriv tauHalf.thetaOne ((u / 2 : ℝ) : ℂ) -
        Complex.cot ((u / 2 : ℝ) : ℂ)) =
        (logDeriv tauHalf.thetaOne ((u : ℂ) / 2)).re -
          (Complex.cot ((u / 2 : ℝ) : ℂ)).re := by
      simp only [Complex.reCLM_apply, Complex.sub_re]
      push_cast; rfl
    rw [hlim] at hre
    refine hre.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    have hsin : Complex.sin (2 * ((u / 2 : ℝ) : ℂ)) = (Real.sin u : ℂ) := by
      rw [show 2 * ((u / 2 : ℝ) : ℂ) = (u : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
    have hcos : Complex.cos (2 * ((u / 2 : ℝ) : ℂ)) = (Real.cos u : ℂ) := by
      rw [show 2 * ((u / 2 : ℝ) : ℂ) = (u : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
    rw [hcexp_n n, hcexp_2n n, hsin, hcos]
    dsimp only [d1]
    norm_cast
  have hs2 : HasSum (fun n : ℕ ↦ -(4 * (Q ^ (n + 1) * Real.sin u / d2 n)))
      ((logDeriv tauHalf.thetaTwo ((u : ℂ) / 2)).re -
        (Complex.cot (((u / 2 + π / 2 : ℝ) : ℂ))).re) := by
    have hre := hs2_c.map Complex.reCLM Complex.continuous_re
    have hlim : Complex.reCLM (logDeriv tauHalf.thetaOne ((u / 2 + π / 2 : ℝ) : ℂ) -
        Complex.cot ((u / 2 + π / 2 : ℝ) : ℂ)) =
        (logDeriv tauHalf.thetaTwo ((u : ℂ) / 2)).re -
          (Complex.cot (((u / 2 + π / 2 : ℝ) : ℂ))).re := by
      have hld : logDeriv tauHalf.thetaOne ((u / 2 + π / 2 : ℝ) : ℂ) =
          logDeriv tauHalf.thetaTwo ((u : ℂ) / 2) := by
        rw [show ((u / 2 + π / 2 : ℝ) : ℂ) = ((u : ℂ) / 2) + (π : ℂ) / 2 by push_cast; ring,
          logDeriv_thetaOne_half_pi_shift]
      simp only [Complex.reCLM_apply, Complex.sub_re, hld]
    rw [hlim] at hre
    refine hre.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    have hsin : Complex.sin (2 * ((u / 2 + π / 2 : ℝ) : ℂ)) = -(Real.sin u : ℂ) := by
      rw [show 2 * ((u / 2 + π / 2 : ℝ) : ℂ) = ((u + π : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_add_pi]
      push_cast; ring
    have hcos : Complex.cos (2 * ((u / 2 + π / 2 : ℝ) : ℂ)) = -(Real.cos u : ℂ) := by
      rw [show 2 * ((u / 2 + π / 2 : ℝ) : ℂ) = ((u + π : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Real.cos_add_pi]
      push_cast; ring
    rw [hcexp_n n, hcexp_2n n, hsin, hcos]
    dsimp only [d2]
    norm_cast
    ring_nf
  have hcot_diff : (Complex.cot ((u / 2 : ℝ) : ℂ)).re -
      (Complex.cot (((u / 2 + π / 2 : ℝ) : ℂ))).re = 2 / Real.sin u := by
    have h1 : Complex.cot ((u / 2 : ℝ) : ℂ) =
        ((Real.cos (u / 2) / Real.sin (u / 2) : ℝ) : ℂ) := by
      rw [Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; rfl
    have h2 : Complex.cot (((u / 2 + π / 2 : ℝ) : ℂ)) =
        ((-Real.sin (u / 2) / Real.cos (u / 2) : ℝ) : ℂ) := by
      rw [Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      push_cast; ring
    rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
    have hsin_eq : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      have h := Real.sin_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h
      exact h
    have hcs : Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (u / 2)
    rw [hsin_eq]
    field_simp [hsin2_pos.ne', hcos2_pos.ne']
    linarith
  have hkernel_sum : HasSum (fun n : ℕ ↦
        4 * (Q ^ (n + 1) * Real.sin u / d1 n) + 4 * (Q ^ (n + 1) * Real.sin u / d2 n))
      (lineKernel u - 2 / Real.sin u) := by
    have hdiff := hs1.sub hs2
    have hlim : (logDeriv tauHalf.thetaOne ((u : ℂ) / 2)).re -
        (Complex.cot ((u / 2 : ℝ) : ℂ)).re -
        ((logDeriv tauHalf.thetaTwo ((u : ℂ) / 2)).re -
          (Complex.cot (((u / 2 + π / 2 : ℝ) : ℂ))).re) = lineKernel u - 2 / Real.sin u := by
      dsimp only [lineKernel]
      linarith [hcot_diff]
    rw [hlim] at hdiff
    exact hdiff.congr_fun fun n ↦ by ring
  have hd1_pos : ∀ n : ℕ, 0 < d1 n := fun n ↦
    lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (hd_lo n).1
  have hd2_pos : ∀ n : ℕ, 0 < d2 n := fun n ↦
    lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (hd_lo n).2
  have hterm_nn : ∀ n : ℕ,
      0 ≤ 4 * (Q ^ (n + 1) * Real.sin u / d1 n) + 4 * (Q ^ (n + 1) * Real.sin u / d2 n) :=
    fun n ↦ add_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (pow_nonneg hQ_pos.le _)
      hsin_pos.le) (hd1_pos n).le))
      (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (pow_nonneg hQ_pos.le _)
        hsin_pos.le) (hd2_pos n).le))
  have hlo : 2 / Real.sin u ≤ lineKernel u := by
    have hnn : 0 ≤ lineKernel u - 2 / Real.sin u := hkernel_sum.nonneg hterm_nn
    linarith
  have hgeom : HasSum (fun n : ℕ ↦ (8 * Real.sin u * Q / (1 - Q) ^ 2) * Q ^ n)
      ((8 * Real.sin u * Q / (1 - Q) ^ 2) / (1 - Q)) := by
    have h := (hasSum_geometric_of_lt_one hQ_pos.le hQ_lt1).mul_left
      (8 * Real.sin u * Q / (1 - Q) ^ 2)
    simpa [div_eq_mul_inv] using h
  have hterm_le : ∀ n : ℕ,
      4 * (Q ^ (n + 1) * Real.sin u / d1 n) + 4 * (Q ^ (n + 1) * Real.sin u / d2 n) ≤
        (8 * Real.sin u * Q / (1 - Q) ^ 2) * Q ^ n := fun n ↦ by
    have h1Q_pos : 0 < (1 - Q) ^ 2 := sq_pos_of_pos (by linarith)
    have h1 : 4 * (Q ^ (n + 1) * Real.sin u / d1 n) ≤
        4 * (Q ^ (n + 1) * Real.sin u / (1 - Q) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (mul_nonneg (pow_nonneg hQ_pos.le _) hsin_pos.le) h1Q_pos (hd_lo n).1) (by norm_num)
    have h2 : 4 * (Q ^ (n + 1) * Real.sin u / d2 n) ≤
        4 * (Q ^ (n + 1) * Real.sin u / (1 - Q) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (mul_nonneg (pow_nonneg hQ_pos.le _) hsin_pos.le) h1Q_pos (hd_lo n).2) (by norm_num)
    have heq : 4 * (Q ^ (n + 1) * Real.sin u / (1 - Q) ^ 2) +
        4 * (Q ^ (n + 1) * Real.sin u / (1 - Q) ^ 2) =
        (8 * Real.sin u * Q / (1 - Q) ^ 2) * Q ^ n := by
      rw [pow_succ']
      ring
    linarith
  have hsum_le : lineKernel u - 2 / Real.sin u ≤ (8 * Real.sin u * Q / (1 - Q) ^ 2) / (1 - Q) :=
    hasSum_le hterm_le hkernel_sum hgeom
  have h8Q : 8 * Q / (1 - Q) ^ 3 ≤ 1 := by
    have h1 : (1 - Q) ^ 3 > (15 / 16 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h2 : 8 * Q < (1 - Q) ^ 3 := by nlinarith
    exact div_le_one_of_le₀ h2.le (pow_nonneg (by linarith) 3)
  have hsin_le_inv : Real.sin u ≤ 1 / Real.sin u := by
    rw [le_div_iff₀ hsin_pos]
    nlinarith
  have hhi_term : (8 * Real.sin u * Q / (1 - Q) ^ 2) / (1 - Q) ≤ 1 / Real.sin u := by
    have heq : (8 * Real.sin u * Q / (1 - Q) ^ 2) / (1 - Q) =
        (8 * Q / (1 - Q) ^ 3) * Real.sin u := by
      rw [div_div, show (1 - Q) ^ 2 * (1 - Q) = (1 - Q) ^ 3 by ring]
      ring
    rw [heq]
    exact (mul_le_of_le_one_left hsin_pos.le h8Q).trans hsin_le_inv
  have h23 : 2 / Real.sin u + 1 / Real.sin u = 3 / Real.sin u := by ring
  exact ⟨hlo, by linarith⟩

private lemma sin_abs_sub_le (a b c : ℝ) (ha0 : 0 ≤ a) (haπ : a < π)
    (hb0 : 0 ≤ b) (hbπ : b < π) (hc0 : 0 ≤ c) (hcπ : c < π) :
    Real.sin |a - c| ≤ Real.sin |a - b| + Real.sin |b - c| := by
  have hnorm : ∀ u v : ℝ, 0 ≤ u → u < π → 0 ≤ v → v < π →
      ‖cexp (2 * Complex.I * (u : ℂ)) - cexp (2 * Complex.I * (v : ℂ))‖ =
        2 * Real.sin |u - v| := by
    intro u v hu0 huπ hv0 hvπ
    have hexp_eq : cexp (2 * Complex.I * (u : ℂ)) - cexp (2 * Complex.I * (v : ℂ)) =
        cexp (Complex.I * ((u + v : ℝ) : ℂ)) *
          (cexp (Complex.I * ((u - v : ℝ) : ℂ)) - cexp (-Complex.I * ((u - v : ℝ) : ℂ))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> push_cast <;> ring
    have hsin_c : cexp (Complex.I * ((u - v : ℝ) : ℂ)) - cexp (-Complex.I * ((u - v : ℝ) : ℂ)) =
        2 * Complex.I * Complex.sin ((u - v : ℝ) : ℂ) := by
      rw [Complex.sin]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hexp_eq, hsin_c, norm_mul, norm_mul, norm_mul,
      show Complex.I * ((u + v : ℝ) : ℂ) = (((u + v : ℝ) : ℂ) * Complex.I) by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    have habs_lt : |u - v| < π := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hsin_abs : |Real.sin (u - v)| = Real.sin |u - v| := by
      rcases le_or_gt 0 (u - v) with h | h
      · have hle_pi : u - v ≤ π := by rw [← abs_of_nonneg h]; exact habs_lt.le
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle_pi)]
      · have hle_pi : -(u - v) ≤ π := by rw [← abs_of_neg h]; exact habs_lt.le
        have hsin_eq : Real.sin (u - v) = -Real.sin (-(u - v)) := by
          rw [Real.sin_neg, neg_neg]
        rw [abs_of_neg h, hsin_eq, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_pos.mpr h).le hle_pi)]
    rw [hsin_abs]
  have htri : ‖cexp (2 * Complex.I * (a : ℂ)) - cexp (2 * Complex.I * (c : ℂ))‖ ≤
      ‖cexp (2 * Complex.I * (a : ℂ)) - cexp (2 * Complex.I * (b : ℂ))‖ +
        ‖cexp (2 * Complex.I * (b : ℂ)) - cexp (2 * Complex.I * (c : ℂ))‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [hnorm a c ha0 haπ hc0 hcπ, hnorm a b ha0 haπ hb0 hbπ, hnorm b c hb0 hbπ hc0 hcπ] at htri
  linarith

/-- Compiling counterexample for Section 4 (line 840): an odd number ($N = 3$) of point vortices
with unequal alternating-sign strengths $\Gamma = (10, -1, 10)$ placed on the invariant lines
$y_0 = 0$ or $y_0 = \pi/2$ admits no non-colliding fixed equilibrium. -/
theorem erratum_oddAlternatingLine_unequal_counterexample (b : Bool) :
    let y₀ : ℝ := if b then π / 2 else 0
    let Γs : Fin 3 → ℝ := ![10, -1, 10]
    ¬ ∃ x : Fin 3 → ℝ,
      let z : Fin 3 → ℂ := fun k ↦ (x k : ℂ) + Complex.I * y₀
      NonCollidingKleinComplex z ∧
        ∀ k : Fin 3, vortexVelX Γs z k = 0 ∧ vortexVelY Γs z k = 0 := by
  intro y₀ Γs
  rintro ⟨x, hnc, hvel⟩
  let z : Fin 3 → ℂ := fun k ↦ (x k : ℂ) + Complex.I * y₀
  have hpi : 0 < π := Real.pi_pos
  have hy0_cases : y₀ = 0 ∨ y₀ = π / 2 := by
    dsimp only [y₀]; cases b <;> simp
  let q : Fin 3 → ℤ := fun k ↦ ⌊x k / π⌋
  let u : Fin 3 → ℝ := fun k ↦ x k - (q k : ℝ) * π
  have hu_mem : ∀ k : Fin 3, 0 ≤ u k ∧ u k < π := fun k ↦ by
    have hle : (q k : ℝ) ≤ x k / π := Int.floor_le _
    have hlt : x k / π < (q k : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · have h1 := (le_div_iff₀ hpi).mp hle
      dsimp only [u]; linarith
    · have h2 := (div_lt_iff₀ hpi).mp hlt
      dsimp only [u]; linarith
  have hu_ne : ∀ {i j : Fin 3}, i ≠ j → u i ≠ u j := fun {i j} hij heq ↦ by
    have hre : (z i).re - (z j).re = ((q i - q j : ℤ) : ℝ) * π := by
      have h1 : x i - x j = ((q i - q j : ℤ) : ℝ) * π := by
        dsimp only [u] at heq; push_cast; linarith
      simpa [z] using h1
    rcases Int.even_or_odd (q i - q j) with ⟨p, hp⟩ | ⟨p, hp⟩
    · have htor : coordToTorus (z i) = coordToTorus (z j) := by
        refine eq_coordToTorus_of_re_im p 0 ?_ ?_
        · rw [hre, hp]; push_cast; ring
        · simp [z]
      exact ((nonCollidingKleinComplex_iff z).mp hnc i j hij).1 htor
    · have him : (z i).im - (muComplex (z j)).im =
          ((if b then (1 : ℤ) else (0 : ℤ) : ℤ) : ℝ) * π := by
        rcases hy0_cases with h | h
        · have hb : b = false := by
            by_contra hbt
            have : b = true := Bool.eq_true_of_not_eq_false hbt
            dsimp only [y₀] at h; rw [this] at h; simp only [↓reduceIte] at h
            linarith
          simp [z, muComplex_im, h, hb]
        · have hb : b = true := by
            by_contra hbf
            have : b = false := Bool.eq_false_of_not_eq_true hbf
            dsimp only [y₀] at h; rw [this] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            linarith
          simp [z, muComplex_im, h, hb]
      have htor : coordToTorus (z i) = muTorus (coordToTorus (z j)) := by
        rw [muTorus_coordToTorus]
        refine eq_coordToTorus_of_re_im p (if b then 1 else 0) ?_ him
        rw [muComplex_re]
        have hre_z : (z i).re - ((z j).re + π) = (p : ℝ) * (2 * π) := by
          have := hre
          rw [hp] at this
          push_cast at this
          linarith
        exact hre_z
      exact ((nonCollidingKleinComplex_iff z).mp hnc i j hij).2 htor
  have hnc_th := (nonCollidingKleinComplex_iff_theta z).mp hnc
  have hker_eq : ∀ {k j : Fin 3}, k ≠ j →
      (logDeriv tauHalf.thetaOne ((z k - z j) / 2)).re -
        (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re =
        lineKernel (x k - x j) := fun {k j} hkj ↦ by
    have h1 : (z k - z j) / 2 = (((x k - x j : ℝ) : ℂ) / 2) := by
      apply Complex.ext <;> simp [z]
    rcases hy0_cases with hy0 | hy0
    · have h2 : (z k - star (z j)) / 2 = (((x k - x j : ℝ) : ℂ) / 2) := by
        apply Complex.ext <;> simp [z, hy0]
      rw [h1, h2]; rfl
    · have h2 : (z k - star (z j)) / 2 =
          (((x k - x j : ℝ) : ℂ) / 2) + (π : ℂ) * (tauHalf : ℂ) := by
        apply Complex.ext
        · simp [z, hy0, coe_tauHalf]
        · simp [z, hy0, coe_tauHalf]; ring
      have hne_u : tauHalf.thetaTwo (((x k - x j : ℝ) : ℂ) / 2) ≠ 0 := by
        intro h0
        apply (hnc_th k j hkj).2
        rw [h2, UpperHalfPlane.thetaTwo_def,
          show (((x k - x j : ℝ) : ℂ) / 2) + (π : ℂ) * (tauHalf : ℂ) + (π : ℂ) / 2 =
            ((((x k - x j : ℝ) : ℂ) / 2) + (π : ℂ) / 2) + (π : ℂ) * (tauHalf : ℂ) by ring,
          UpperHalfPlane.thetaOne_add_pi_mul_tau, ← UpperHalfPlane.thetaTwo_def, h0]
        ring
      rw [h1, h2, logDeriv_thetaTwo_add_pi_mul_tau tauHalf hne_u]
      simp [lineKernel]
  have hker_shift : ∀ {k j : Fin 3}, k ≠ j →
      lineKernel (x k - x j) = (-1 : ℝ) ^ (q k - q j) * lineKernel (u k - u j) := by
    intro k j _
    have hx : x k - x j = (u k - u j) + ((q k - q j : ℤ) : ℝ) * π := by
      dsimp only [u]; push_cast; ring
    rw [hx, lineKernel_add_int_mul_pi]
  have hvy0 : vortexVelY Γs z 0 = 0 := (hvel 0).2
  have hvy2 : vortexVelY Γs z 2 = 0 := (hvel 2).2
  have hsum0 : Γs 1 * lineKernel (x 0 - x 1) + Γs 2 * lineKernel (x 0 - x 2) = 0 := by
    have hs : ∑ j ∈ Finset.univ.erase (0 : Fin 3), Γs j *
        ((logDeriv tauHalf.thetaOne ((z 0 - z j) / 2)).re -
          (logDeriv tauHalf.thetaTwo ((z 0 - star (z j)) / 2)).re) = 0 := by
      rw [vortexVelY_def] at hvy0
      exact (mul_eq_zero.mp hvy0).resolve_left (by positivity)
    have her : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    rw [her, Finset.sum_pair (by decide), hker_eq (by decide), hker_eq (by decide)] at hs
    exact hs
  have hsum2 : Γs 0 * lineKernel (x 2 - x 0) + Γs 1 * lineKernel (x 2 - x 1) = 0 := by
    have hs : ∑ j ∈ Finset.univ.erase (2 : Fin 3), Γs j *
        ((logDeriv tauHalf.thetaOne ((z 2 - z j) / 2)).re -
          (logDeriv tauHalf.thetaTwo ((z 2 - star (z j)) / 2)).re) = 0 := by
      rw [vortexVelY_def] at hvy2
      exact (mul_eq_zero.mp hvy2).resolve_left (by positivity)
    have her : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
    rw [her, Finset.sum_pair (by decide), hker_eq (by decide), hker_eq (by decide)] at hs
    exact hs
  have habs_ker : ∀ {i j : Fin 3}, i ≠ j →
      |lineKernel (x i - x j)| = lineKernel |u i - u j| := fun {i j} hij ↦ by
    rw [hker_shift hij, abs_mul]
    have hp : |(-1 : ℝ) ^ (q i - q j)| = 1 := by
      rcases Int.even_or_odd (q i - q j) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have he : (-1 : ℝ) ^ (q i - q j) = 1 := by
          rw [hm, show m + m = 2 * m by ring, zpow_mul]
          norm_num
        rw [he]; norm_num
      · have ho : (-1 : ℝ) ^ (q i - q j) = -1 := by
          rw [hm, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, zpow_one]
          norm_num
        rw [ho]; norm_num
    rw [hp, one_mul]
    have hpos_lk : 0 < lineKernel |u i - u j| := by
      have h0 : 0 < |u i - u j| := abs_pos.mpr (sub_ne_zero.mpr (hu_ne hij))
      have hπ : |u i - u j| < π := abs_sub_lt_iff.mpr
        ⟨by linarith [(hu_mem i).2, (hu_mem j).1], by linarith [(hu_mem i).1, (hu_mem j).2]⟩
      have hsin_pos : 0 < Real.sin |u i - u j| := Real.sin_pos_of_pos_of_lt_pi h0 hπ
      linarith [(lineKernel_bounds h0 hπ).1, show 0 < 2 / Real.sin |u i - u j| by positivity]
    rcases le_or_gt 0 (u i - u j) with h | h
    · rw [abs_of_nonneg h] at hpos_lk ⊢
      exact abs_of_pos hpos_lk
    · have heq_abs : |u i - u j| = -(u i - u j) := abs_of_neg h
      have hlk_eq : lineKernel (u i - u j) = -lineKernel |u i - u j| := by
        rw [heq_abs, lineKernel_neg, neg_neg]
      rw [hlk_eq, abs_neg, abs_of_pos hpos_lk]
  have heq01 : 10 * lineKernel |u 0 - u 2| = lineKernel |u 0 - u 1| := by
    have h1 : Γs 2 * lineKernel (x 0 - x 2) = -(Γs 1 * lineKernel (x 0 - x 1)) := by linarith
    have ha := congrArg abs h1
    rw [abs_neg, abs_mul, abs_mul, habs_ker (by decide), habs_ker (by decide)] at ha
    dsimp only [Γs] at ha
    norm_num at ha
    exact ha
  have heq12 : 10 * lineKernel |u 0 - u 2| = lineKernel |u 1 - u 2| := by
    have h1 : Γs 0 * lineKernel (x 2 - x 0) = -(Γs 1 * lineKernel (x 2 - x 1)) := by linarith
    have ha := congrArg abs h1
    rw [abs_neg, abs_mul, abs_mul, habs_ker (by decide), habs_ker (by decide),
      abs_sub_comm (u 2) (u 0), abs_sub_comm (u 2) (u 1)] at ha
    dsimp only [Γs] at ha
    norm_num at ha
    exact ha
  have hlt_pi : ∀ {i j : Fin 3}, i ≠ j → 0 < |u i - u j| ∧ |u i - u j| < π :=
    fun {i j} hij ↦ ⟨abs_pos.mpr (sub_ne_zero.mpr (hu_ne hij)),
      abs_sub_lt_iff.mpr
        ⟨by linarith [(hu_mem i).2, (hu_mem j).1], by linarith [(hu_mem i).1, (hu_mem j).2]⟩⟩
  obtain ⟨h02_0, h02_π⟩ := hlt_pi (by decide : (0 : Fin 3) ≠ 2)
  obtain ⟨h01_0, h01_π⟩ := hlt_pi (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨h12_0, h12_π⟩ := hlt_pi (by decide : (1 : Fin 3) ≠ 2)
  have hsin02 : 0 < Real.sin |u 0 - u 2| := Real.sin_pos_of_pos_of_lt_pi h02_0 h02_π
  have hsin01 : 0 < Real.sin |u 0 - u 1| := Real.sin_pos_of_pos_of_lt_pi h01_0 h01_π
  have hsin12 : 0 < Real.sin |u 1 - u 2| := Real.sin_pos_of_pos_of_lt_pi h12_0 h12_π
  have hb01 : 20 * Real.sin |u 0 - u 1| ≤ 3 * Real.sin |u 0 - u 2| := by
    have hle : 20 / Real.sin |u 0 - u 2| ≤ 3 / Real.sin |u 0 - u 1| := by
      have h1 : 20 / Real.sin |u 0 - u 2| ≤ 10 * lineKernel |u 0 - u 2| := by
        have h0 := (lineKernel_bounds h02_0 h02_π).1
        rw [show (20 : ℝ) / Real.sin |u 0 - u 2| = 10 * (2 / Real.sin |u 0 - u 2|) by ring]
        linarith
      have h2 := (lineKernel_bounds h01_0 h01_π).2
      linarith [heq01]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hsin02.le) hsin01.le
    field_simp [hsin02.ne', hsin01.ne'] at hmul
    linarith
  have hb12 : 20 * Real.sin |u 1 - u 2| ≤ 3 * Real.sin |u 0 - u 2| := by
    have hle : 20 / Real.sin |u 0 - u 2| ≤ 3 / Real.sin |u 1 - u 2| := by
      have h1 : 20 / Real.sin |u 0 - u 2| ≤ 10 * lineKernel |u 0 - u 2| := by
        have h0 := (lineKernel_bounds h02_0 h02_π).1
        rw [show (20 : ℝ) / Real.sin |u 0 - u 2| = 10 * (2 / Real.sin |u 0 - u 2|) by ring]
        linarith
      have h2 := (lineKernel_bounds h12_0 h12_π).2
      linarith [heq12]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hsin02.le) hsin12.le
    field_simp [hsin02.ne', hsin12.ne'] at hmul
    linarith
  have htri := sin_abs_sub_le (u 0) (u 1) (u 2) (hu_mem 0).1 (hu_mem 0).2
    (hu_mem 1).1 (hu_mem 1).2 (hu_mem 2).1 (hu_mem 2).2
  linarith

end Papers.arxiv_2202_06175

end
