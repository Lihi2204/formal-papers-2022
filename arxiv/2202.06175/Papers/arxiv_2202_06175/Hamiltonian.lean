module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Torus and Klein Bottle Point-Vortex Hamiltonians (Sections 2.2–2.3)

Point-vortex Hamiltonians, periodicities, involution invariance, and Green/Robin reductions
(`main.tex`, Sections 2.2–2.3):
- **Torus (Section 2.2)**: `torusGeneralHamiltonian`, `torusHorizHamiltonian`,
  `torusHorizCorrection`, `torusVertHamiltonian`,
  `torusHorizHamiltonian_add_const_eq_torusVertHamiltonian` (Remarks L599/L621, Lemma L626).
- **Naive and alternative models (Section 2.3)**: `naiveVertKleinHamiltonian`,
  `naiveVertKleinHamiltonian_muComplex_shift` (Lemma L666), `NonCollidingAltKleinComplex`,
  `altKleinHamiltonian`, `altKleinHamiltonian_muAltComplex_single` (L684).
- **Canonical square model (Section 2.3)**: `kleinTorusGreen`, `kleinGreen`, `kleinRobinTerm`,
  `kleinRobin`, `kleinRobinRemark` (Remark L773 opposite sign), `kleinHamiltonian`,
  `kleinHamiltonian_eq_doubleCoverHamiltonian`, `kleinHamiltonian_muComplex_single` (L720),
  `kleinRobinTerm_eq_thetaFour` (L727), `kleinHamiltonian_two_witness_muComplex`,
  `naiveVertKleinHamiltonian_two_witness`. -/

@[expose] public section
noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Classical Theta Shift, Imaginary Transform, and Sum Helpers -/
private lemma int_shift_eq (F : ℤ → ℝ) (hstep : ∀ r : ℤ, F (r + 1) = F r) (m : ℤ) :
    F m = F 0 := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih => simpa [Int.natCast_add] using (hstep k).trans ih
  | pred k ih =>
    have hs := hstep (-(k : ℤ) - 1)
    rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring] at hs; exact hs.symm.trans ih
private lemma norm_thetaOne_add_int_mul_pi (τ : ℍ) (z : ℂ) (m : ℤ) :
    ‖τ.thetaOne (z + (m : ℂ) * π)‖ = ‖τ.thetaOne z‖ := by
  simpa using int_shift_eq (fun r ↦ ‖τ.thetaOne (z + (r : ℂ) * π)‖) (fun r ↦ by
    rw [show z + ((r + 1 : ℤ) : ℂ) * π = (z + (r : ℂ) * π) + π by push_cast; ring,
      UpperHalfPlane.thetaOne_add_pi, norm_neg]) m
private lemma nonCollidingTorusComplex_pair {a b : ℂ} (hab : coordToTorus a ≠ coordToTorus b) :
    NonCollidingTorusComplex ![a, b] := by
  rw [nonCollidingTorusComplex_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hab | exact hab.symm
private lemma thetaOne_half_sub_ne_zero {a b : ℂ} (hab : coordToTorus a ≠ coordToTorus b) :
    tauHalf.thetaOne ((a - b) / 2) ≠ 0 :=
  (nonCollidingTorusComplex_iff_thetaOne _).mp (nonCollidingTorusComplex_pair hab) 0 1 (by decide)
private lemma thetaOne_vert_sub_ne_zero {a b : ℂ} (hab : coordToTorus a ≠ coordToTorus b) :
    tauTwo.thetaOne (Complex.I * (a - b)) ≠ 0 :=
  (nonCollidingTorusComplex_iff_thetaOne_vert _).mp
    (nonCollidingTorusComplex_pair hab) 0 1 (by decide)
private lemma log_norm_thetaOne_add_pi_mul_tau (τ : ℍ) {w : ℂ} (hw : τ.thetaOne w ≠ 0) :
    Real.log ‖τ.thetaOne (w + (π : ℂ) * (τ : ℂ))‖ =
      Real.log ‖τ.thetaOne w‖ + (-2 * Complex.I * w - (π : ℂ) * Complex.I * (τ : ℂ)).re := by
  rw [UpperHalfPlane.thetaOne_add_pi_mul_tau, norm_mul, norm_neg, Complex.norm_exp,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hw), Real.log_exp]; ring
private lemma log_norm_thetaOne_tauTwo_shift {w : ℂ} (hw : tauTwo.thetaOne w ≠ 0) :
    Real.log ‖tauTwo.thetaOne (w + 2 * (π : ℂ) * Complex.I)‖ =
      Real.log ‖tauTwo.thetaOne w‖ + 2 * π + 2 * w.im := by
  rw [show w + 2 * (π : ℂ) * Complex.I = w + (π : ℂ) * (tauTwo : ℂ) by
      rw [coe_tauTwo]; push_cast; ring, log_norm_thetaOne_add_pi_mul_tau tauTwo hw, coe_tauTwo]
  simp [Complex.mul_re]; ring
private lemma log_norm_thetaOne_imag_transform_two {w : ℂ} (hw : tauHalf.thetaOne (w / 2) ≠ 0) :
    Real.log ‖tauTwo.thetaOne (Complex.I * w)‖ =
      Real.log ‖tauHalf.thetaOne (w / 2)‖ + (w ^ 2 / (2 * (π : ℂ))).re - Real.log 2 / 2 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog := congrArg Real.log (congrArg norm (thetaOne_imag_transform_two w))
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp,
    show ‖(Real.sqrt 2 : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt.le],
    Real.log_mul (mul_ne_zero (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _))
      (norm_ne_zero_iff.mpr hw), Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt (by norm_num), Real.log_exp] at hlog; linarith
private lemma sum_lt_eq_half_sum_ne {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ k l, F k l = F l k) :
    (∑ k : Fin N, ∑ l : Fin N, if k < l then F k l else 0) =
      (1 / 2 : ℝ) * ∑ k : Fin N, ∑ l : Fin N, if k ≠ l then F k l else 0 := by
  have hsplit : ∀ k l : Fin N, (if k ≠ l then F k l else 0) =
      (if k < l then F k l else 0) + (if l < k then F k l else 0) := fun k l ↦ by
    rcases lt_trichotomy k l with h | rfl | h <;> simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
  have hsym : (∑ k : Fin N, ∑ l : Fin N, if l < k then F k l else 0) =
      ∑ k : Fin N, ∑ l : Fin N, if k < l then F k l else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> [exact hF l k; rfl]
  simp_rw [hsplit, Finset.sum_add_distrib]; rw [hsym]; ring
private lemma sum_ne_split_at {N : ℕ} (F : Fin N → Fin N → ℝ) (a : Fin N) :
    (∑ k : Fin N, ∑ l : Fin N, if k ≠ l then F k l else 0) =
      (∑ k ∈ Finset.univ.erase a, (F a k + F k a)) +
        ∑ k ∈ Finset.univ.erase a, ∑ l ∈ Finset.univ.erase a, if k ≠ l then F k l else 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    show (∑ l : Fin N, if a ≠ l then F a l else 0) = ∑ l ∈ Finset.univ.erase a, F a l by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.ne_of_mem_erase hl).symm],
    show (∑ k ∈ Finset.univ.erase a, ∑ l : Fin N, if k ≠ l then F k l else 0) =
        (∑ k ∈ Finset.univ.erase a, F k a) + ∑ k ∈ Finset.univ.erase a,
          ∑ l ∈ Finset.univ.erase a, if k ≠ l then F k l else 0 by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp [Finset.ne_of_mem_erase hk], Finset.sum_add_distrib]; ring
private lemma sum_lt_update_congr {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (k : Fin N) (w : ℂ)
    (K : ℂ → ℂ → ℝ) (hKsymm : ∀ a b, K a b = K b a)
    (hKw : ∀ j : Fin N, j ≠ k → K w (z j) = K (z k) (z j)) :
    (∑ i : Fin N, ∑ j : Fin N,
      if i < j then Γ i * Γ j * K (Function.update z k w i) (Function.update z k w j) else 0) =
    ∑ i : Fin N, ∑ j : Fin N, if i < j then Γ i * Γ j * K (z i) (z j) else 0 :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hij
    · by_cases hik : i = k <;> by_cases hjk : j = k <;>
        [exact absurd (hik.trans hjk.symm) hij.ne;
         (subst hik; rw [Function.update_self, Function.update_of_ne hjk, hKw j hjk]);
         (subst hjk; rw [Function.update_of_ne hik, Function.update_self, hKsymm, hKw i hik,
           hKsymm]);
         rw [Function.update_of_ne hik, Function.update_of_ne hjk]]
    · rfl
private lemma doubleCoverHamiltonian_congr {N : ℕ} (K : ℂ → ℂ → ℝ) (τ : ℂ → ℂ)
    (Γ : Fin N → ℝ) (z w : Fin N → ℂ)
    (hG : ∀ i j, i < j → twistedGreen K τ (z i) (z j) = twistedGreen K τ (w i) (w j))
    (hR : ∀ j, twistedRobin K (fun _ ↦ 0) τ (z j) = twistedRobin K (fun _ ↦ 0) τ (w j)) :
    doubleCoverHamiltonian K (fun _ ↦ 0) τ Γ z = doubleCoverHamiltonian K (fun _ ↦ 0) τ Γ w := by
  rw [doubleCoverHamiltonian_def, doubleCoverHamiltonian_def]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hij <;> [rw [hG i j hij]; rfl]
  · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hR j]
private lemma doubleCoverHamiltonian_update_congr {N : ℕ} (K : ℂ → ℂ → ℝ) (τ : ℂ → ℂ)
    (Γ : Fin N → ℝ) (z : Fin N → ℂ) (k : Fin N) (w : ℂ)
    (hG1 : ∀ j, j ≠ k → twistedGreen K τ w (z j) = twistedGreen K τ (z k) (z j))
    (hG2 : ∀ i, i ≠ k → twistedGreen K τ (z i) w = twistedGreen K τ (z i) (z k))
    (hR : twistedRobin K (fun _ ↦ 0) τ w = twistedRobin K (fun _ ↦ 0) τ (z k)) :
    doubleCoverHamiltonian K (fun _ ↦ 0) τ Γ (Function.update z k w) =
      doubleCoverHamiltonian K (fun _ ↦ 0) τ Γ z := by
  refine doubleCoverHamiltonian_congr K τ Γ _ z (fun i j hij ↦ ?_) fun j ↦ ?_
  · by_cases hik : i = k <;> by_cases hjk : j = k <;>
      [exact absurd (hik.trans hjk.symm) hij.ne;
       (subst hik; rw [Function.update_self, Function.update_of_ne hjk, hG1 j hjk]);
       (subst hjk; rw [Function.update_of_ne hik, Function.update_self, hG2 i hik]);
       rw [Function.update_of_ne hik, Function.update_of_ne hjk]]
  · by_cases hjk : j = k <;>
      [(subst hjk; rw [Function.update_self, hR]); rw [Function.update_of_ne hjk]]
private lemma doubleCoverHamiltonian_expand {X : Type*} {Gtilde : X → X → ℝ}
    {Rtilde : X → ℝ} {τ : X → X} {A B C : X → X → ℝ} {R : X → ℝ} {c1 c2 : ℝ}
    (hG : ∀ x y, twistedGreen Gtilde τ x y = c1 * A x y - c1 * B x y + c2 * C x y)
    (hR : ∀ x, twistedRobin Gtilde Rtilde τ x = -(1 / (2 * π)) * R x) {N : ℕ} (Γ : Fin N → ℝ)
    (p : Fin N → X) : doubleCoverHamiltonian Gtilde Rtilde τ Γ p =
      -c1 * (∑ α : Fin N, ∑ β : Fin N, if α < β then Γ α * Γ β * A (p α) (p β) else 0) +
        c1 * (∑ α : Fin N, ∑ β : Fin N, if α < β then Γ α * Γ β * B (p α) (p β) else 0) -
        c2 * (∑ α : Fin N, ∑ β : Fin N, if α < β then Γ α * Γ β * C (p α) (p β) else 0) +
        (1 / (4 * π)) * ∑ α : Fin N, (Γ α) ^ 2 * R (p α) := by
  rw [doubleCoverHamiltonian_def]; simp_rw [hG, hR]
  simp_rw [show ∀ α β : Fin N, (if α < β then Γ α * Γ β *
      (c1 * A (p α) (p β) - c1 * B (p α) (p β) + c2 * C (p α) (p β)) else 0) =
      c1 * (if α < β then Γ α * Γ β * A (p α) (p β) else 0) - c1 * (if α < β then
        Γ α * Γ β * B (p α) (p β) else 0) + c2 * (if α < β then Γ α * Γ β * C (p α) (p β)
      else 0) by intro _ _; split_ifs <;> ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (1 / 2 : ℝ) * ∑ j : Fin N, (Γ j) ^ 2 * (-(1 / (2 * π)) * R (p j)) =
      -(1 / (4 * π)) * ∑ α : Fin N, (Γ α) ^ 2 * R (p α) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
private lemma doubleCoverHamiltonian_flip_inv_of_kernel {X : Type*} {Gtilde : X → X → ℝ}
    {Rtilde : X → ℝ} {τ : X → X} (hsymm : ∀ a b, Gtilde a b = Gtilde b a)
    (hinv : ∀ a b, Gtilde (τ a) (τ b) = Gtilde a b)
    (hright : ∀ a b, Gtilde a (τ (τ b)) = Gtilde a b) (hR : ∀ a, Rtilde (τ a) = Rtilde a)
    {N : ℕ} (Γ : Fin N → ℝ) (p : Fin N → X) (k : Fin N) :
    doubleCoverHamiltonian Gtilde Rtilde τ (Function.update Γ k (-Γ k))
        (Function.update p k (τ (p k))) = doubleCoverHamiltonian Gtilde Rtilde τ Γ p := by
  rw [doubleCoverHamiltonian_def, doubleCoverHamiltonian_def]
  have hrt : ∀ a b, twistedGreen Gtilde τ a (τ b) = -twistedGreen Gtilde τ a b := fun a b ↦ by
    rw [twistedGreen_def, twistedGreen_def, hright a b]; ring
  have hlt : ∀ a b, twistedGreen Gtilde τ (τ a) b = -twistedGreen Gtilde τ a b := fun a b ↦ by
    rw [twistedGreen_def, twistedGreen_def, hinv a b, ← hright (τ a) b, hinv a (τ b)]; ring
  have hR' : ∀ a, twistedRobin Gtilde Rtilde τ (τ a) = twistedRobin Gtilde Rtilde τ a := fun a ↦ by
    rw [twistedRobin_def, twistedRobin_def, hR a, hright (τ a) a, hsymm (τ a) a]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hij <;> [by_cases hik : i = k <;> by_cases hjk : j = k <;>
        [exact absurd (hik.trans hjk.symm) hij.ne;
         (subst hik; simp [Function.update_of_ne hjk, hlt]);
         (subst hjk; simp [Function.update_of_ne hik, hrt]);
         simp [Function.update_of_ne hik, Function.update_of_ne hjk]]; rfl]
  · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hjk : j = k <;> [(subst hjk; simp [hR']); simp [Function.update_of_ne hjk]]

/-! ### 2. Section 2.2: Torus Hamiltonians and Periodicity -/

/-- General Hamiltonian on a $\pi$-by-$\tau\pi$ flat torus (`\label{eq: Ham for torus}`). -/
def torusGeneralHamiltonian (τ : ℍ) {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, if k < l then Γ k * Γ l *
    (Real.log ‖τ.thetaOne (z k - z l)‖ - (z k - z l).im ^ 2 / (π * (τ : ℂ).im)) else 0
/-- Definitional unfolding of `torusGeneralHamiltonian`. -/
theorem torusGeneralHamiltonian_def (τ : ℍ) {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    torusGeneralHamiltonian τ Γ z = -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, if k < l then
      Γ k * Γ l * (Real.log ‖τ.thetaOne (z k - z l)‖ - (z k - z l).im ^ 2 / (π * (τ : ℂ).im))
      else 0 := rfl

/-- Flat-torus Green's function $\widetilde{G}(z, w)$ on the $2\pi$-by-$\pi$ double cover. -/
def kleinTorusGreen (z w : ℂ) : ℝ :=
  (1 / (2 * π)) * (Real.log ‖tauHalf.thetaOne ((z - w) / 2)‖ - (z - w).im ^ 2 / (2 * π))
/-- Definitional unfolding of `kleinTorusGreen`. -/
theorem kleinTorusGreen_def (z w : ℂ) : kleinTorusGreen z w =
    (1 / (2 * π)) * (Real.log ‖tauHalf.thetaOne ((z - w) / 2)‖ - (z - w).im ^ 2 / (2 * π)) := rfl
private lemma kleinTorusGreen_symm (a b : ℂ) : kleinTorusGreen a b = kleinTorusGreen b a := by
  rw [kleinTorusGreen_def, kleinTorusGreen_def, show (b - a) / 2 = -((a - b) / 2) by ring,
    UpperHalfPlane.thetaOne_neg, norm_neg, show (b - a).im = -(a - b).im by simp, neg_sq]
private lemma kleinTorusGreen_add_xShift (a b : ℂ) (m : ℤ) :
    kleinTorusGreen (a + 2 * (π : ℂ) * (m : ℂ)) b = kleinTorusGreen a b := by
  rw [kleinTorusGreen_def, kleinTorusGreen_def,
    show (a + 2 * (π : ℂ) * (m : ℂ) - b) / 2 = (a - b) / 2 + (m : ℂ) * π by ring,
    norm_thetaOne_add_int_mul_pi]; simp
private lemma kleinTorusGreen_add_yShift {a b : ℂ} (hab : coordToTorus a ≠ coordToTorus b)
    (n : ℤ) : kleinTorusGreen (a + Complex.I * ((π : ℂ) * (n : ℂ))) b = kleinTorusGreen a b := by
  simpa using int_shift_eq (fun r ↦ kleinTorusGreen (a + Complex.I * ((π : ℂ) * (r : ℂ))) b)
    (fun r ↦ by
      set c := a + Complex.I * ((π : ℂ) * (r : ℂ))
      have hcb : coordToTorus c ≠ coordToTorus b := by
        rw [show coordToTorus c = coordToTorus a by rw [coordToTorus_eq_iff]; exact ⟨0, r, by ring⟩]
        exact hab
      rw [show a + Complex.I * ((π : ℂ) * ((r + 1 : ℤ) : ℂ)) = c + Complex.I * (π : ℂ) by
          push_cast; ring, kleinTorusGreen_def, kleinTorusGreen_def,
        show (c + Complex.I * (π : ℂ) - b) / 2 = (c - b) / 2 + (π : ℂ) * (tauHalf : ℂ) by
          rw [coe_tauHalf]; push_cast; ring,
        log_norm_thetaOne_add_pi_mul_tau tauHalf (thetaOne_half_sub_ne_zero hcb), coe_tauHalf,
        show (-2 * Complex.I * ((c - b) / 2) - (π : ℂ) * Complex.I *
            (Complex.I * (1 / 2 : ℝ))).re = (c - b).im + π / 2 by simp [Complex.mul_re]; ring,
        show (c + Complex.I * (π : ℂ) - b).im = (c - b).im + π by simp; ring]
      have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring) n
private lemma kleinTorusGreen_eq_of_coordToTorus_eq {a b a' b' : ℂ}
    (hab : coordToTorus a ≠ coordToTorus b) (ha : coordToTorus a = coordToTorus a')
    (hb : coordToTorus b = coordToTorus b') : kleinTorusGreen a b = kleinTorusGreen a' b' := by
  obtain ⟨m₁, n₁, h₁⟩ := (coordToTorus_eq_iff a' a).mp ha.symm
  obtain ⟨m₂, n₂, h₂⟩ := (coordToTorus_eq_iff b' b).mp hb.symm
  rw [← kleinTorusGreen_add_yShift hab n₁, show kleinTorusGreen (a + Complex.I * (π * n₁)) b =
      kleinTorusGreen a' b by rw [show a' = a + Complex.I * (π * n₁) + 2 * π * m₁ by
        linear_combination h₁, kleinTorusGreen_add_xShift],
    kleinTorusGreen_symm, ← kleinTorusGreen_add_yShift (by rw [← ha]; exact hab.symm) n₂,
    show kleinTorusGreen (b + Complex.I * (π * n₂)) a' = kleinTorusGreen b' a' by
      rw [show b' = b + Complex.I * (π * n₂) + 2 * π * m₂ by linear_combination h₂,
        kleinTorusGreen_add_xShift], kleinTorusGreen_symm]

/-- Horizontal-first torus Hamiltonian $\mathcal{H}_1^T$
(`\label{eq: Ham torus horizontal periodizing}`). -/
def torusHorizHamiltonian {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, if k < l then
    Γ k * Γ l * (Real.log ‖tauHalf.thetaOne ((z k - z l) / 2)‖ - (z k - z l).im ^ 2 / (2 * π))
    else 0
/-- Definitional unfolding of `torusHorizHamiltonian`. -/
theorem torusHorizHamiltonian_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    torusHorizHamiltonian Γ z = -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, if k < l then
      Γ k * Γ l * (Real.log ‖tauHalf.thetaOne ((z k - z l) / 2)‖ - (z k - z l).im ^ 2 / (2 * π))
      else 0 := rfl
private lemma torusHorizHamiltonian_eq_kernel {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    torusHorizHamiltonian Γ z = -(∑ k : Fin N, ∑ l : Fin N,
      if k < l then Γ k * Γ l * kleinTorusGreen (z k) (z l) else 0) := by
  rw [torusHorizHamiltonian_def, neg_mul, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
      split_ifs <;> [(rw [kleinTorusGreen_def]; ring); ring]

/-- Descent of `torusHorizHamiltonian` to `Torus^N \ Δ` on non-colliding configurations. -/
theorem torusHorizHamiltonian_eq_of_coordToTorus_eq {N : ℕ} (Γ : Fin N → ℝ) {z w : Fin N → ℂ}
    (hz : NonCollidingTorusComplex z) (hzw : ∀ j, coordToTorus (z j) = coordToTorus (w j)) :
    torusHorizHamiltonian Γ z = torusHorizHamiltonian Γ w := by
  rw [nonCollidingTorusComplex_iff] at hz
  rw [torusHorizHamiltonian_eq_kernel, torusHorizHamiltonian_eq_kernel]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hij <;>
      [rw [kleinTorusGreen_eq_of_coordToTorus_eq (hz i j hij.ne) (hzw i) (hzw j)]; rfl]

/-- Horizontal $2\pi$-periodicity of `torusHorizHamiltonian` on non-colliding configurations. -/
theorem torusHorizHamiltonian_xShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingTorusComplex z) (k : Fin N) (m : ℤ) :
    torusHorizHamiltonian Γ (Function.update z k (z k + 2 * (π : ℂ) * (m : ℂ))) =
      torusHorizHamiltonian Γ z := by
  symm
  refine torusHorizHamiltonian_eq_of_coordToTorus_eq Γ hz fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; symm; rw [Function.update_self, coordToTorus_eq_iff]; exact ⟨m, 0, by ring⟩
  · rw [Function.update_of_ne hjk]

/-- Vertical $\pi$-periodicity of `torusHorizHamiltonian` on non-colliding configurations. -/
theorem torusHorizHamiltonian_yShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingTorusComplex z) (k : Fin N) (n : ℤ) :
    torusHorizHamiltonian Γ (Function.update z k (z k + Complex.I * ((π : ℂ) * (n : ℂ)))) =
      torusHorizHamiltonian Γ z := by
  rw [nonCollidingTorusComplex_iff] at hz
  rw [torusHorizHamiltonian_eq_kernel, torusHorizHamiltonian_eq_kernel]; congr 1
  exact sum_lt_update_congr Γ z k _ kleinTorusGreen kleinTorusGreen_symm
    fun j hjk ↦ kleinTorusGreen_add_yShift (hz k j hjk.symm) n

/-- Quadratic background correction term $\frac{(\mathrm{Im}(z - w))^2}{4\pi^2}$ (Remark L599). -/
def torusHorizCorrection (z w : ℂ) : ℝ := (z.im - w.im) ^ 2 / (4 * π ^ 2)
/-- Definitional unfolding of `torusHorizCorrection`. -/
theorem torusHorizCorrection_def (z w : ℂ) :
    torusHorizCorrection z w = (z.im - w.im) ^ 2 / (4 * π ^ 2) := rfl

/-- Vanishing of $\partial_x^2 ((\mathrm{Im}(z - w))^2 / (4\pi^2)) = 0$ (Remark L599). -/
theorem deriv_deriv_x_torusHorizCorrection (z w : ℂ) :
    deriv (fun x : ℝ ↦
      deriv (fun u : ℝ ↦ torusHorizCorrection (u + Complex.I * z.im) w) x) z.re = 0 := by
  have hfn : (fun u : ℝ ↦ torusHorizCorrection ((u : ℂ) + Complex.I * (z.im : ℂ)) w) =
      fun _ ↦ (z.im - w.im) ^ 2 / (4 * π ^ 2) := by ext u; rw [torusHorizCorrection_def]; simp
  rw [show (fun x : ℝ ↦ deriv (fun u : ℝ ↦ torusHorizCorrection ((u : ℂ) + Complex.I *
      (z.im : ℂ)) w) x) = fun _ ↦ 0 by ext x; rw [hfn, deriv_const], deriv_const]

/-- Constant second $y$-derivative $\partial_y^2 ((\mathrm{Im}(z - w))^2 / (4\pi^2)) =
(2\pi^2)^{-1}$ (Remark L599). -/
theorem deriv_deriv_y_torusHorizCorrection (z w : ℂ) :
    deriv (fun y : ℝ ↦
      deriv (fun v : ℝ ↦ torusHorizCorrection (z.re + Complex.I * v) w) y) z.im =
      1 / (2 * π ^ 2) := by
  have hfn : (fun v : ℝ ↦ torusHorizCorrection ((z.re : ℂ) + Complex.I * (v : ℂ)) w) =
      fun v : ℝ ↦ (v - w.im) ^ 2 / (4 * π ^ 2) := by ext v; rw [torusHorizCorrection_def]; simp
  have hd1 : ∀ y : ℝ, HasDerivAt (fun v : ℝ ↦ (v - w.im) ^ 2 / (4 * π ^ 2))
      ((y - w.im) / (2 * π ^ 2)) y := fun y ↦ by
    convert (((hasDerivAt_id' y).sub_const w.im).pow 2).div_const (4 * π ^ 2) using 1; simp; ring
  rw [show (fun y : ℝ ↦ deriv (fun v : ℝ ↦ torusHorizCorrection ((z.re : ℂ) + Complex.I *
      (v : ℂ)) w) y) = fun y : ℝ ↦ (y - w.im) / (2 * π ^ 2) by
    ext y; rw [hfn]; exact (hd1 y).deriv]
  exact (by convert ((hasDerivAt_id' z.im).sub_const w.im).div_const (2 * π ^ 2) using 1 :
    HasDerivAt (fun y : ℝ ↦ (y - w.im) / (2 * π ^ 2)) (1 / (2 * π ^ 2)) z.im).deriv
private def vertGreenKernel (a b : ℂ) : ℝ :=
  (1 / (2 * π)) * (Real.log ‖tauTwo.thetaOne (Complex.I * (a - b))‖ - (a - b).re ^ 2 / (2 * π))
private lemma vertGreenKernel_symm (a b : ℂ) : vertGreenKernel a b = vertGreenKernel b a := by
  rw [vertGreenKernel, vertGreenKernel, show Complex.I * (b - a) = -(Complex.I * (a - b)) by ring,
    UpperHalfPlane.thetaOne_neg, norm_neg, show (b - a).re = -(a - b).re by simp, neg_sq]
private lemma vertGreenKernel_add_yShift (a b : ℂ) (n : ℤ) :
    vertGreenKernel (a + Complex.I * ((π : ℂ) * (n : ℂ))) b = vertGreenKernel a b := by
  rw [vertGreenKernel, vertGreenKernel, show Complex.I * (a + Complex.I * ((π : ℂ) * (n : ℂ)) - b)
      = Complex.I * (a - b) + ((-n : ℤ) : ℂ) * π by push_cast; ring_nf; rw [Complex.I_sq]; ring,
    norm_thetaOne_add_int_mul_pi]; simp
private lemma kleinTorusGreen_sub_const_eq_vertGreenKernel {a b : ℂ}
    (hab : coordToTorus a ≠ coordToTorus b) :
    kleinTorusGreen a b - Real.log 2 / (4 * π) = vertGreenKernel a b := by
  have hlog := log_norm_thetaOne_imag_transform_two (thetaOne_half_sub_ne_zero hab)
  have hre : ((a - b) ^ 2 / (2 * (π : ℂ))).re = ((a - b).re ^ 2 - (a - b).im ^ 2) / (2 * π) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_re, sq, Complex.mul_re]; ring
  rw [hre] at hlog; rw [kleinTorusGreen_def, vertGreenKernel, hlog]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
private lemma vertGreenKernel_eq_of_coordToTorus_eq {a b a' b' : ℂ}
    (hab : coordToTorus a ≠ coordToTorus b) (ha : coordToTorus a = coordToTorus a')
    (hb : coordToTorus b = coordToTorus b') : vertGreenKernel a b = vertGreenKernel a' b' := by
  rw [← kleinTorusGreen_sub_const_eq_vertGreenKernel hab,
    ← kleinTorusGreen_sub_const_eq_vertGreenKernel (by rwa [← ha, ← hb]),
    kleinTorusGreen_eq_of_coordToTorus_eq hab ha hb]

/-- Vertical-first torus Hamiltonian $\mathcal{H}_2^T$ (`\label{eq: Ham torus vertical}`). -/
def torusVertHamiltonian {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, if k < l then Γ k * Γ l *
    (Real.log ‖tauTwo.thetaOne (Complex.I * (z k - z l))‖ - (z k - z l).re ^ 2 / (2 * π)) else 0
/-- Definitional unfolding of `torusVertHamiltonian`. -/
theorem torusVertHamiltonian_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    torusVertHamiltonian Γ z = -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, if k < l then
      Γ k * Γ l *
        (Real.log ‖tauTwo.thetaOne (Complex.I * (z k - z l))‖ - (z k - z l).re ^ 2 / (2 * π))
      else 0 := rfl
private lemma torusVertHamiltonian_eq_kernel {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    torusVertHamiltonian Γ z = -(∑ k : Fin N, ∑ l : Fin N,
      if k < l then Γ k * Γ l * vertGreenKernel (z k) (z l) else 0) := by
  rw [torusVertHamiltonian_def, neg_mul, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> [(rw [vertGreenKernel]; ring); ring]

/-- Rotation $z \mapsto iz$ identifies `torusVertHamiltonian` with
`torusGeneralHamiltonian tauTwo` (Remark L621). -/
theorem torusVertHamiltonian_eq_torusGeneralHamiltonian {N : ℕ} (Γ : Fin N → ℝ)
    (z : Fin N → ℂ) :
    torusVertHamiltonian Γ z = torusGeneralHamiltonian tauTwo Γ (fun k ↦ Complex.I * z k) := by
  rw [torusVertHamiltonian_def, torusGeneralHamiltonian_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs
  · rw [show Complex.I * z k - Complex.I * z l = Complex.I * (z k - z l) by ring,
      show (Complex.I * (z k - z l)).im = (z k - z l).re by simp,
      show (tauTwo : ℂ).im = 2 by rw [coe_tauTwo]; simp]; ring_nf
  · rfl

/-- Descent of `torusVertHamiltonian` to `Torus^N \ Δ` on non-colliding configurations. -/
theorem torusVertHamiltonian_eq_of_coordToTorus_eq {N : ℕ} (Γ : Fin N → ℝ) {z w : Fin N → ℂ}
    (hz : NonCollidingTorusComplex z) (hzw : ∀ j, coordToTorus (z j) = coordToTorus (w j)) :
    torusVertHamiltonian Γ z = torusVertHamiltonian Γ w := by
  rw [nonCollidingTorusComplex_iff] at hz
  rw [torusVertHamiltonian_eq_kernel, torusVertHamiltonian_eq_kernel]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hij <;>
      [rw [vertGreenKernel_eq_of_coordToTorus_eq (hz i j hij.ne) (hzw i) (hzw j)]; rfl]

/-- Horizontal $2\pi$-periodicity of `torusVertHamiltonian` on non-colliding configurations. -/
theorem torusVertHamiltonian_xShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingTorusComplex z) (k : Fin N) (m : ℤ) :
    torusVertHamiltonian Γ (Function.update z k (z k + 2 * (π : ℂ) * (m : ℂ))) =
      torusVertHamiltonian Γ z := by
  rw [nonCollidingTorusComplex_iff] at hz
  rw [torusVertHamiltonian_eq_kernel, torusVertHamiltonian_eq_kernel]; congr 1
  exact sum_lt_update_congr Γ z k _ vertGreenKernel vertGreenKernel_symm fun j hjk ↦
    (vertGreenKernel_eq_of_coordToTorus_eq (hz k j hjk.symm)
      (by symm; rw [coordToTorus_eq_iff]; exact ⟨m, 0, by ring⟩) rfl).symm

/-- Vertical $\pi$-periodicity of `torusVertHamiltonian` on non-colliding configurations. -/
theorem torusVertHamiltonian_yShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingTorusComplex z) (k : Fin N) (n : ℤ) :
    torusVertHamiltonian Γ (Function.update z k (z k + Complex.I * ((π : ℂ) * (n : ℂ)))) =
      torusVertHamiltonian Γ z := by
  symm
  refine torusVertHamiltonian_eq_of_coordToTorus_eq Γ hz fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; symm; rw [Function.update_self, coordToTorus_eq_iff]; exact ⟨0, n, by ring⟩
  · rw [Function.update_of_ne hjk]

/-- Constant-shift equivalence $\mathcal{H}_1^T + \frac{\log 2}{4\pi}\sum_{k<l}\Gamma_k\Gamma_l =
\mathcal{H}_2^T$ (Lemma L626). -/
theorem torusHorizHamiltonian_add_const_eq_torusVertHamiltonian {N : ℕ} (Γ : Fin N → ℝ)
    {z : Fin N → ℂ} (hz : NonCollidingTorusComplex z) :
    torusHorizHamiltonian Γ z +
        (Real.log 2 / (4 * π)) * (∑ k : Fin N, ∑ l : Fin N, if k < l then Γ k * Γ l else 0) =
      torusVertHamiltonian Γ z := by
  rw [nonCollidingTorusComplex_iff] at hz
  rw [torusHorizHamiltonian_eq_kernel, torusVertHamiltonian_eq_kernel]
  have hsum : (∑ k : Fin N, ∑ l : Fin N, if k < l then Γ k * Γ l * kleinTorusGreen (z k) (z l)
        else 0) - (Real.log 2 / (4 * π)) *
          (∑ k : Fin N, ∑ l : Fin N, if k < l then Γ k * Γ l else 0) =
      ∑ k : Fin N, ∑ l : Fin N, if k < l then Γ k * Γ l * vertGreenKernel (z k) (z l) else 0 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      split_ifs with hkl <;>
        [(rw [← kleinTorusGreen_sub_const_eq_vertGreenKernel (hz k l hkl.ne)]; ring); ring]
  linear_combination -hsum

/-! ### 3. Section 2.3: Naive $\mathcal{H}_0$ and Alternative $2\pi$-by-$\pi/2$ Model -/

/-- Naive vertically periodized Klein-bottle Hamiltonian $\mathcal{H}_0$
(`\label{eq: Ham the wromg one}`, line 659). -/
def naiveVertKleinHamiltonian {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, (if k < l then Γ k * Γ l *
      Real.log ‖tauTwo.thetaOne (Complex.I * (z k - z l))‖ else 0) +
    (1 / (4 * π)) * ∑ k : Fin N, ∑ l : Fin N, (if k ≠ l then Γ k * Γ l *
      Real.log ‖tauTwo.thetaOne (Complex.I * (z k - star (z l) - π))‖ else 0) +
    (1 / (4 * π)) * ∑ k : Fin N, (Γ k) ^ 2 * Real.log ‖tauTwo.thetaOne (2 * (z k).im)‖
/-- Definitional unfolding of `naiveVertKleinHamiltonian`. -/
theorem naiveVertKleinHamiltonian_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    naiveVertKleinHamiltonian Γ z = -(1 / (2 * π)) * ∑ k : Fin N, ∑ l : Fin N, (if k < l then
        Γ k * Γ l * Real.log ‖tauTwo.thetaOne (Complex.I * (z k - z l))‖ else 0) +
      (1 / (4 * π)) * ∑ k : Fin N, ∑ l : Fin N, (if k ≠ l then Γ k * Γ l *
        Real.log ‖tauTwo.thetaOne (Complex.I * (z k - star (z l) - π))‖ else 0) +
      (1 / (4 * π)) * ∑ k : Fin N, (Γ k) ^ 2 * Real.log ‖tauTwo.thetaOne (2 * (z k).im)‖ := rfl
private def naiveVertPair (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  Γ₁ * Γ₂ * (Real.log ‖tauTwo.thetaOne (Complex.I * (z₁ - star z₂ - π))‖ -
    Real.log ‖tauTwo.thetaOne (Complex.I * (z₁ - z₂))‖)
private lemma naiveVertKleinHamiltonian_eq_split {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    naiveVertKleinHamiltonian Γ z = (1 / (4 * π)) * (∑ k : Fin N, ∑ l : Fin N,
        if k ≠ l then naiveVertPair (Γ k) (Γ l) (z k) (z l) else 0) +
      (1 / (4 * π)) * ∑ k : Fin N, (Γ k) ^ 2 * Real.log ‖tauTwo.thetaOne (2 * (z k).im)‖ := by
  rw [naiveVertKleinHamiltonian_def, sum_lt_eq_half_sum_ne _ fun k l ↦ by
    rw [show Complex.I * (z l - z k) = -(Complex.I * (z k - z l)) by ring,
      UpperHalfPlane.thetaOne_neg, norm_neg]; ring]
  congr 1; rw [← mul_assoc, show -(1 / (2 * π)) * (1 / 2 : ℝ) = -(1 / (4 * π)) by ring,
    neg_mul, neg_add_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> [(rw [naiveVertPair]; ring); ring]
private lemma naiveVertKlein_pairSum_update {N : ℕ} (Γ Γ' : Fin N → ℝ) (z z' : Fin N → ℂ)
    (a : Fin N) (hΓ : ∀ k, k ≠ a → Γ' k = Γ k) (hz : ∀ k, k ≠ a → z' k = z k) (c : ℝ)
    (hpair : ∀ k, k ≠ a → naiveVertPair (Γ' a) (Γ' k) (z' a) (z' k) +
      naiveVertPair (Γ' k) (Γ' a) (z' k) (z' a) = naiveVertPair (Γ a) (Γ k) (z a) (z k) +
      naiveVertPair (Γ k) (Γ a) (z k) (z a) + c * (Γ a * Γ k)) :
    (∑ k : Fin N, ∑ l : Fin N, if k ≠ l then naiveVertPair (Γ' k) (Γ' l) (z' k) (z' l) else 0) =
      (∑ k : Fin N, ∑ l : Fin N, if k ≠ l then naiveVertPair (Γ k) (Γ l) (z k) (z l) else 0) +
        c * ∑ k ∈ Finset.univ.erase a, Γ a * Γ k := by
  rw [sum_ne_split_at _ a, sum_ne_split_at _ a,
    show (∑ k ∈ Finset.univ.erase a, (naiveVertPair (Γ' a) (Γ' k) (z' a) (z' k) +
        naiveVertPair (Γ' k) (Γ' a) (z' k) (z' a))) = (∑ k ∈ Finset.univ.erase a,
        (naiveVertPair (Γ a) (Γ k) (z a) (z k) + naiveVertPair (Γ k) (Γ a) (z k) (z a))) +
        c * ∑ k ∈ Finset.univ.erase a, Γ a * Γ k by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ hpair k (Finset.ne_of_mem_erase hk),
    Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ by
      rw [hΓ _ (Finset.ne_of_mem_erase hk), hΓ _ (Finset.ne_of_mem_erase hl),
        hz _ (Finset.ne_of_mem_erase hk), hz _ (Finset.ne_of_mem_erase hl)]]; ring
private lemma log_norm_thetaOne_vert_sub_symm (a b : ℂ) :
    Real.log ‖tauTwo.thetaOne (Complex.I * (b - a))‖ =
      Real.log ‖tauTwo.thetaOne (Complex.I * (a - b))‖ := by
  rw [show Complex.I * (b - a) = -(Complex.I * (a - b)) by ring, UpperHalfPlane.thetaOne_neg,
    norm_neg]
private lemma log_norm_thetaOne_vert_sub_add_two_pi {a b : ℂ}
    (hab : coordToTorus a ≠ coordToTorus b) :
    Real.log ‖tauTwo.thetaOne (Complex.I * (a + 2 * (π : ℂ) - b))‖ =
      Real.log ‖tauTwo.thetaOne (Complex.I * (a - b))‖ + 2 * π + 2 * (a.re - b.re) := by
  rw [show Complex.I * (a + 2 * (π : ℂ) - b) = Complex.I * (a - b) + 2 * (π : ℂ) * Complex.I by
      ring, log_norm_thetaOne_tauTwo_shift (thetaOne_vert_sub_ne_zero hab)]; simp [sub_eq_add_neg]
private lemma log_norm_thetaOne_vert_conj_swap {a b : ℂ}
    (hab : coordToTorus a ≠ muTorus (coordToTorus b)) :
    Real.log ‖tauTwo.thetaOne (Complex.I * (b - star a - π))‖ =
      Real.log ‖tauTwo.thetaOne (Complex.I * (a - star b - π))‖ + 2 * (a.re - b.re) := by
  have hne : tauTwo.thetaOne (Complex.I * (a - star b - π)) ≠ 0 := by
    rw [show a - star b - (π : ℂ) = a - muComplex b by rw [muComplex_def]; ring]
    exact thetaOne_vert_sub_ne_zero (by rwa [← muTorus_coordToTorus])
  rw [show tauTwo.thetaOne (Complex.I * (b - star a - π)) =
      star (tauTwo.thetaOne (Complex.I * (a - star b - π) + 2 * (π : ℂ) * Complex.I)) by
    rw [UpperHalfPlane.thetaOne_conj_of_re_eq_zero re_tauTwo]; congr 1
    simp only [Complex.star_def, map_add, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat, starRingEnd_self_apply]; ring,
    norm_star, log_norm_thetaOne_tauTwo_shift hne,
    show (Complex.I * (a - star b - π)).im = a.re - b.re - π by simp]; ring
private lemma naiveVertPair_xShift_add_pair {a b : ℂ} {Γa Γb : ℝ}
    (hab₁ : coordToTorus a ≠ coordToTorus b) (hab₂ : coordToTorus a ≠ muTorus (coordToTorus b)) :
    naiveVertPair Γa Γb (a + 2 * (π : ℂ)) b + naiveVertPair Γb Γa b (a + 2 * (π : ℂ)) =
      naiveVertPair Γa Γb a b + naiveVertPair Γb Γa b a + 0 * (Γa * Γb) := by
  have hne2 : tauTwo.thetaOne (Complex.I * (a - star b - π)) ≠ 0 := by
    rw [show a - star b - (π : ℂ) = a - muComplex b by rw [muComplex_def]; ring]
    exact thetaOne_vert_sub_ne_zero (by rwa [← muTorus_coordToTorus])
  have hne3 : tauTwo.thetaOne (Complex.I * (b - star a - π)) ≠ 0 := by
    rw [show b - star a - (π : ℂ) = b - muComplex a by rw [muComplex_def]; ring]
    exact thetaOne_vert_sub_ne_zero (by
      rw [← muTorus_coordToTorus]; exact fun h ↦ hab₂ (by rw [h, muTorus_involutive]))
  rw [naiveVertPair, naiveVertPair, naiveVertPair, naiveVertPair,
    log_norm_thetaOne_vert_sub_add_two_pi hab₁, log_norm_thetaOne_vert_sub_symm (a + 2 * π) b,
    log_norm_thetaOne_vert_sub_add_two_pi hab₁,
    show Real.log ‖tauTwo.thetaOne (Complex.I * (a + 2 * (π : ℂ) - star b - π))‖ =
        Real.log ‖tauTwo.thetaOne (Complex.I * (a - star b - π))‖ + 2 * (a.re - b.re) by
      rw [show Complex.I * (a + 2 * (π : ℂ) - star b - π) = Complex.I * (a - star b - π) +
          2 * (π : ℂ) * Complex.I by ring, log_norm_thetaOne_tauTwo_shift hne2,
        show (Complex.I * (a - star b - π)).im = a.re - b.re - π by simp]; ring,
    show Real.log ‖tauTwo.thetaOne (Complex.I * (b - star (a + 2 * (π : ℂ)) - π))‖ =
        Real.log ‖tauTwo.thetaOne (Complex.I * (b - star a - π))‖ + 4 * π + 2 * (a.re - b.re) by
      rw [show Complex.I * (b - star (a + 2 * (π : ℂ)) - π) = -(-(Complex.I * (b - star a - π)) +
            2 * (π : ℂ) * Complex.I) by
          simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofNat]
          ring, UpperHalfPlane.thetaOne_neg, norm_neg,
        log_norm_thetaOne_tauTwo_shift (by rwa [UpperHalfPlane.thetaOne_neg, neg_ne_zero]),
        UpperHalfPlane.thetaOne_neg, norm_neg,
        show (-(Complex.I * (b - star a - π))).im = a.re - b.re + π by simp; ring]; ring,
    log_norm_thetaOne_vert_sub_symm a b]; ring

private lemma thetaOne_vert_self_ne_zero {y : ℝ} (hy : ∀ m : ℤ, 2 * y ≠ (m : ℝ) * π) :
    tauTwo.thetaOne ((2 * y : ℝ) : ℂ) ≠ 0 := by
  intro h0
  rw [UpperHalfPlane.thetaOne_eq_zero_iff] at h0
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp h0
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hpq
  have him := congrArg Complex.im hpq
  have hp0 : p = 0 := by
    have him' : (0 : ℝ) = (p : ℝ) * 2 := by simpa [coe_tauTwo] using him
    exact_mod_cast (by linarith : (p : ℝ) = 0)
  subst hp0
  have hre := congrArg Complex.re hpq
  have hre' : 2 * y / π = q := by
    have hdiv : (((2 * y : ℝ) : ℂ) / (π : ℂ)).re = 2 * y / π := by
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    simpa [hdiv] using hre.symm
  exact hy q (by have hq := congrArg (· * π) hre'; rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at hq)
private lemma log_norm_thetaOne_vert_add_int_mul_pi {w : ℂ} (hw : tauTwo.thetaOne w ≠ 0)
    (m : ℤ) : Real.log ‖tauTwo.thetaOne (w + (m : ℂ) * π)‖ = Real.log ‖tauTwo.thetaOne w‖ := by
  have hw' : tauTwo.thetaOne (w + (m : ℂ) * π) ≠ 0 := fun h ↦ by
    have hnorm := norm_thetaOne_add_int_mul_pi tauTwo w m
    rw [h, norm_zero] at hnorm
    exact hw (norm_eq_zero.mp hnorm.symm)
  exact Real.exp_injective (by
    rw [Real.exp_log (norm_pos_iff.mpr hw'), Real.exp_log (norm_pos_iff.mpr hw),
      norm_thetaOne_add_int_mul_pi])

/-- Horizontal $2\pi$-periodicity of `naiveVertKleinHamiltonian` on non-colliding configurations
avoiding self-term poles $2 y_i \in \pi\mathbb{Z}$. -/
theorem naiveVertKleinHamiltonian_xShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (hz_self : ∀ i : Fin N, ∀ m : ℤ, 2 * (z i).im ≠ (m : ℝ) * π)
    (k : Fin N) (m : ℤ) :
    naiveVertKleinHamiltonian Γ (Function.update z k (z k + 2 * (π : ℂ) * (m : ℂ))) =
      naiveVertKleinHamiltonian Γ z := by
  have hx : ∀ r : ℤ,
      NonCollidingKleinComplex (Function.update z k (z k + 2 * (π : ℂ) * (r : ℂ))) := fun r ↦ by
    rw [nonCollidingKleinComplex_iff] at hz ⊢
    have hc : coordToTorus (z k + 2 * (π : ℂ) * (r : ℂ)) = coordToTorus (z k) := by
      rw [coordToTorus_eq_iff]; exact ⟨r, 0, by ring⟩
    intro i j hij; by_cases hik : i = k <;> by_cases hjk : j = k <;>
      [exact absurd (hik.trans hjk.symm) hij;
       (subst hik; simpa [Function.update_of_ne hjk, hc] using hz i j hij);
       (subst hjk; simpa [Function.update_of_ne hik, hc] using hz i j hij);
       (simp only [Function.update_of_ne hik, Function.update_of_ne hjk]; exact hz i j hij)]
  have hx_self : ∀ r : ℤ, ∀ i : Fin N, ∀ q : ℤ,
      2 * (Function.update z k (z k + 2 * (π : ℂ) * (r : ℂ)) i).im ≠ (q : ℝ) * π :=
    fun r i q ↦ by
      by_cases hik : i = k
      · subst hik; simpa using hz_self i q
      · simpa [Function.update_of_ne hik] using hz_self i q
  simpa using int_shift_eq (fun r ↦
    naiveVertKleinHamiltonian Γ (Function.update z k (z k + 2 * (π : ℂ) * (r : ℂ)))) (fun r ↦ by
      set w := Function.update z k (z k + 2 * (π : ℂ) * (r : ℂ))
      have hw := hx r; rw [nonCollidingKleinComplex_iff] at hw
      rw [show Function.update z k (z k + 2 * (π : ℂ) * ((r + 1 : ℤ) : ℂ)) =
          Function.update w k (w k + 2 * (π : ℂ)) by
        ext i; by_cases hik : i = k <;> [(subst hik; simp [w]; ring); simp [w, hik]],
        naiveVertKleinHamiltonian_eq_split, naiveVertKleinHamiltonian_eq_split,
        naiveVertKlein_pairSum_update Γ Γ w (Function.update w k (w k + 2 * (π : ℂ))) k
          (fun _ _ ↦ rfl) (fun j hjk ↦ Function.update_of_ne hjk _ _) 0 (fun i hi ↦ by
            rw [Function.update_self, Function.update_of_ne hi]
            exact naiveVertPair_xShift_add_pair (hw k i hi.symm).1 (hw k i hi.symm).2),
        show (∑ x : Fin N, (Γ x) ^ 2 *
            Real.log ‖tauTwo.thetaOne (2 * (Function.update w k (w k + 2 * ↑π) x).im)‖) =
          ∑ x : Fin N, (Γ x) ^ 2 * Real.log ‖tauTwo.thetaOne (2 * (w x).im)‖ by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hne_i : tauTwo.thetaOne ((2 * (w i).im : ℝ) : ℂ) ≠ 0 :=
            thetaOne_vert_self_ne_zero (hx_self r i)
          have harg_im : (Function.update w k (w k + 2 * (π : ℂ)) i).im = (w i).im := by
            by_cases hik : i = k <;> simp [hik]
          have hlog : Real.log ‖tauTwo.thetaOne
              (2 * ((Function.update w k (w k + 2 * (π : ℂ)) i).im : ℂ))‖ =
              Real.log ‖tauTwo.thetaOne (2 * ((w i).im : ℂ))‖ := Real.exp_injective (by
            have hne' : tauTwo.thetaOne
                (2 * ((Function.update w k (w k + 2 * (π : ℂ)) i).im : ℂ)) ≠ 0 := by
              rw [harg_im]; simpa using hne_i
            rw [Real.exp_log (norm_pos_iff.mpr hne'),
              Real.exp_log (norm_pos_iff.mpr (by simpa using hne_i)), harg_im])
          rw [hlog]]; ring) m

/-- Vertical $\pi$-periodicity of `naiveVertKleinHamiltonian` on non-colliding configurations
avoiding self-term poles $2 y_i \in \pi\mathbb{Z}$. -/
theorem naiveVertKleinHamiltonian_yShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (hz_self : ∀ i : Fin N, ∀ m : ℤ, 2 * (z i).im ≠ (m : ℝ) * π)
    (k : Fin N) (n : ℤ) :
    naiveVertKleinHamiltonian Γ (Function.update z k (z k + Complex.I * ((π : ℂ) * (n : ℂ)))) =
      naiveVertKleinHamiltonian Γ z := by
  rw [nonCollidingKleinComplex_iff] at hz
  set z' := Function.update z k (z k + Complex.I * ((π : ℂ) * (n : ℂ)))
  rw [naiveVertKleinHamiltonian_def, naiveVertKleinHamiltonian_def,
    sum_lt_update_congr Γ z k _ (fun a b ↦ Real.log ‖tauTwo.thetaOne (Complex.I * (a - b))‖)
      (fun a b ↦ (log_norm_thetaOne_vert_sub_symm a b).symm) fun j hjk ↦ by
        rw [show Complex.I * (z k + Complex.I * ((π : ℂ) * (n : ℂ)) - z j) =
            Complex.I * (z k - z j) + ((-n : ℤ) : ℂ) * π by
            push_cast; ring_nf; rw [Complex.I_sq]; ring]
        exact log_norm_thetaOne_vert_add_int_mul_pi
          (thetaOne_vert_sub_ne_zero (hz k j hjk.symm).1) (-n)]
  have hsum2 : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then Γ i * Γ j *
        Real.log ‖tauTwo.thetaOne (Complex.I * (z' i - star (z' j) - π))‖ else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then Γ i * Γ j *
        Real.log ‖tauTwo.thetaOne (Complex.I * (z i - star (z j) - π))‖ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · have hz' : ∀ p : Fin N, z' p = z p + (if p = k then (n : ℤ) else 0 : ℤ) * (Complex.I * π) :=
        fun p ↦ by by_cases hp : p = k <;> [(subst hp; simp [z']; ring); simp [z', hp]]
      have hstar' : ∀ p : Fin N, star (z' p) =
          star (z p) - (if p = k then (n : ℤ) else 0 : ℤ) * (Complex.I * π) := fun p ↦ by
        rw [hz' p]; simp only [Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_I,
          Complex.conj_ofReal]; ring
      have hne_ij : tauTwo.thetaOne (Complex.I * (z i - star (z j) - π)) ≠ 0 := by
        rw [show z i - star (z j) - (π : ℂ) = z i - muComplex (z j) by rw [muComplex_def]; ring]
        exact thetaOne_vert_sub_ne_zero (by rw [← muTorus_coordToTorus]; exact (hz i j hij).2)
      rw [hz' i, hstar' j, show Complex.I * (z i + ↑(if i = k then n else 0) * (Complex.I * ↑π) -
          (star (z j) - ↑(if j = k then n else 0) * (Complex.I * ↑π)) - ↑π) =
          Complex.I * (z i - star (z j) - ↑π) +
            ((-(if i = k then n else 0) - (if j = k then n else 0) : ℤ) : ℂ) * ↑π by
        push_cast; ring_nf; rw [Complex.I_sq]; ring,
        log_norm_thetaOne_vert_add_int_mul_pi hne_ij _]
    · rfl
  have hsum3 : (∑ i : Fin N, (Γ i) ^ 2 * Real.log ‖tauTwo.thetaOne (2 * (z' i).im)‖) =
      ∑ i : Fin N, (Γ i) ^ 2 * Real.log ‖tauTwo.thetaOne (2 * (z i).im)‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      have hne_i : tauTwo.thetaOne (2 * ((z i).im : ℂ)) ≠ 0 := by
        simpa using thetaOne_vert_self_ne_zero (hz_self i)
      rw [show (z' i).im = (z i).im + π * (n : ℝ) by simp [z'],
        show (2 : ℂ) * (((z i).im + π * (n : ℝ) : ℝ) : ℂ) = 2 * ((z i).im : ℂ) +
          ((2 * n : ℤ) : ℂ) * π by push_cast; ring,
        log_norm_thetaOne_vert_add_int_mul_pi hne_i (2 * n)]
    · simp only [z', Function.update_of_ne hik]
  rw [hsum2, hsum3]
private lemma naiveVertPair_muComplex_add_pair {a b : ℂ} {Γa Γb : ℝ}
    (hab₁ : coordToTorus a ≠ coordToTorus b) (hab₂ : coordToTorus a ≠ muTorus (coordToTorus b)) :
    naiveVertPair (-Γa) Γb (muComplex a) b + naiveVertPair Γb (-Γa) b (muComplex a) =
      naiveVertPair Γa Γb a b + naiveVertPair Γb Γa b a - 2 * π * (Γa * Γb) := by
  rw [naiveVertPair, naiveVertPair, naiveVertPair, naiveVertPair,
    show Real.log ‖tauTwo.thetaOne (Complex.I * (muComplex a - star b - π))‖ =
        Real.log ‖tauTwo.thetaOne (Complex.I * (a - b))‖ by
      rw [show tauTwo.thetaOne (Complex.I * (muComplex a - star b - π)) =
          star (tauTwo.thetaOne (-(Complex.I * (a - b)))) by
        rw [UpperHalfPlane.thetaOne_conj_of_re_eq_zero re_tauTwo, muComplex_def]; congr 1
        simp only [Complex.star_def, map_neg, map_mul, Complex.conj_I, map_sub]; ring,
        norm_star, UpperHalfPlane.thetaOne_neg, norm_neg],
    show Real.log ‖tauTwo.thetaOne (Complex.I * (b - star (muComplex a) - π))‖ =
        Real.log ‖tauTwo.thetaOne (Complex.I * (a - b))‖ + 2 * π + 2 * (a.re - b.re) by
      rw [muComplex_def, show b - star (star a + (π : ℂ)) - π = b - (a + 2 * (π : ℂ)) by
          simp only [Complex.star_def, map_add, Complex.conj_ofReal, starRingEnd_self_apply]; ring,
        log_norm_thetaOne_vert_sub_symm (a + 2 * (π : ℂ)) b,
        log_norm_thetaOne_vert_sub_add_two_pi hab₁],
    ← log_norm_thetaOne_vert_sub_symm (muComplex a) b,
    show Real.log ‖tauTwo.thetaOne (Complex.I * (b - muComplex a))‖ =
        Real.log ‖tauTwo.thetaOne (Complex.I * (a - star b - π))‖ + 2 * (a.re - b.re) by
      rw [muComplex_def, show b - (star a + (π : ℂ)) = b - star a - π by ring]
      exact log_norm_thetaOne_vert_conj_swap hab₂,
    log_norm_thetaOne_vert_sub_symm a b, log_norm_thetaOne_vert_conj_swap hab₂]; ring

/-- Failure of $\mu$-invariance for $\mathcal{H}_0$ (Lemma L666) on non-colliding configurations
avoiding self-term poles $2 y_i \in \pi\mathbb{Z}$:
$\mathcal{H}_0(\mu(z_a), \dots; -\Gamma_a, \dots)
  = \mathcal{H}_0(z; \Gamma) - \frac{1}{2}\sum_{k \neq a} \Gamma_a \Gamma_k$. -/
theorem naiveVertKleinHamiltonian_muComplex_shift {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (hz_self : ∀ i : Fin N, ∀ m : ℤ, 2 * (z i).im ≠ (m : ℝ) * π)
    (a : Fin N) : naiveVertKleinHamiltonian
      (Function.update Γ a (-Γ a)) (Function.update z a (muComplex (z a))) =
      naiveVertKleinHamiltonian Γ z - (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase a, Γ a * Γ k := by
  rw [nonCollidingKleinComplex_iff] at hz
  rw [naiveVertKleinHamiltonian_eq_split, naiveVertKleinHamiltonian_eq_split,
    naiveVertKlein_pairSum_update Γ (Function.update Γ a (-Γ a)) z
      (Function.update z a (muComplex (z a))) a (fun k h ↦ Function.update_of_ne h (-Γ a) Γ)
      (fun k h ↦ Function.update_of_ne h (muComplex (z a)) z) (-2 * π) (fun k hka ↦ by
        rw [Function.update_self, Function.update_self, Function.update_of_ne hka,
          Function.update_of_ne hka]
        linarith [naiveVertPair_muComplex_add_pair (Γa := Γ a) (Γb := Γ k)
          (hz a k hka.symm).1 (hz a k hka.symm).2]),
    show (∑ k : Fin N, (Function.update Γ a (-Γ a) k) ^ 2 *
        Real.log ‖tauTwo.thetaOne (2 * (Function.update z a (muComplex (z a)) k).im)‖) =
      ∑ k : Fin N, (Γ k) ^ 2 * Real.log ‖tauTwo.thetaOne (2 * (z k).im)‖ by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hka : k = a
      · subst hka; simp only [Function.update_self, neg_sq, muComplex_im]
        have hne_k : tauTwo.thetaOne (2 * ((z k).im : ℂ)) ≠ 0 := by
          simpa using thetaOne_vert_self_ne_zero (hz_self k)
        have hneg : tauTwo.thetaOne (2 * ((-(z k).im : ℝ) : ℂ)) =
            -tauTwo.thetaOne (2 * ((z k).im : ℂ)) := by
          rw [show (2 * ((-(z k).im : ℝ) : ℂ)) = -(2 * ((z k).im : ℂ)) by push_cast; ring,
            UpperHalfPlane.thetaOne_neg]
        have hlog : Real.log ‖tauTwo.thetaOne (2 * ((-(z k).im : ℝ) : ℂ))‖ =
            Real.log ‖tauTwo.thetaOne (2 * ((z k).im : ℂ))‖ := Real.exp_injective (by
          rw [Real.exp_log (norm_pos_iff.mpr (by rw [hneg]; exact neg_ne_zero.mpr hne_k)),
            Real.exp_log (norm_pos_iff.mpr hne_k), hneg, norm_neg])
        rw [hlog]
      · simp [Function.update_of_ne hka]]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Non-collision predicate for the alternative $2\pi$-by-$\pi/2$ Klein-bottle model (L684). -/
def NonCollidingAltKleinComplex {N : ℕ} (z : Fin N → ℂ) : Prop :=
  ∀ i j : Fin N, i ≠ j →
    altKleinDoubleCover (coordToTorus (z i)) ≠ altKleinDoubleCover (coordToTorus (z j))
theorem nonCollidingAltKleinComplex_iff {N : ℕ} (z : Fin N → ℂ) : NonCollidingAltKleinComplex z ↔
    ∀ i j : Fin N, i ≠ j → coordToTorus (z i) ≠ coordToTorus (z j) ∧
      coordToTorus (z i) ≠ muAltTorus (coordToTorus (z j)) := by
  refine forall₃_congr fun i j _ ↦ ?_; rw [ne_eq, ne_eq, ne_eq, altKleinDoubleCover_eq_iff, not_or]

/-- Hamiltonian for the alternative $2\pi$-by-$\pi/2$ Klein-bottle model (L684). -/
def altKleinHamiltonian {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  -(1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
      Real.log ‖tauTwo.thetaOne (Complex.I * (z α - z β))‖ else 0) +
    (1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
      Real.log ‖tauTwo.thetaTwo (Complex.I * (z α + star (z β)))‖ else 0) -
    (1 / π ^ 2) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β * ((z α).re * (z β).re)
      else 0) + (1 / (4 * π)) * ∑ α : Fin N,
        (Γ α) ^ 2 * (Real.log ‖tauTwo.thetaTwo (2 * Complex.I * (z α).re)‖ - 2 * (z α).re ^ 2 / π)
/-- Definitional unfolding of `altKleinHamiltonian`. -/
theorem altKleinHamiltonian_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    altKleinHamiltonian Γ z = -(1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then
        Γ α * Γ β * Real.log ‖tauTwo.thetaOne (Complex.I * (z α - z β))‖ else 0) +
      (1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
        Real.log ‖tauTwo.thetaTwo (Complex.I * (z α + star (z β)))‖ else 0) -
      (1 / π ^ 2) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β * ((z α).re * (z β).re)
        else 0) + (1 / (4 * π)) * ∑ α : Fin N, (Γ α) ^ 2 *
        (Real.log ‖tauTwo.thetaTwo (2 * Complex.I * (z α).re)‖ - 2 * (z α).re ^ 2 / π) := rfl
private lemma altKleinHamiltonian_eq_doubleCoverHamiltonian {N : ℕ} (Γ : Fin N → ℝ)
    (z : Fin N → ℂ) : altKleinHamiltonian Γ z =
      doubleCoverHamiltonian vertGreenKernel (fun _ ↦ 0) muAltComplex Γ z := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hG : ∀ a b : ℂ, twistedGreen vertGreenKernel muAltComplex a b =
      (1 / (2 * π)) * Real.log ‖tauTwo.thetaOne (Complex.I * (a - b))‖ -
        (1 / (2 * π)) * Real.log ‖tauTwo.thetaTwo (Complex.I * (a + star b))‖ +
        (1 / π ^ 2) * (a.re * b.re) := fun a b ↦ by
    rw [twistedGreen_def, vertGreenKernel, vertGreenKernel, muAltComplex_def,
      UpperHalfPlane.thetaTwo_def,
      show Complex.I * (a - (-star b + Complex.I * ((π / 2 : ℝ) : ℂ))) =
        Complex.I * (a + star b) + π / 2 by push_cast; ring_nf; rw [Complex.I_sq]; ring,
      show (a - b).re = a.re - b.re by simp,
      show (a - (-star b + Complex.I * ((π / 2 : ℝ) : ℂ))).re = a.re + b.re by simp]
    field_simp [hpi]; ring
  have hR : ∀ a : ℂ, twistedRobin vertGreenKernel (fun _ ↦ 0) muAltComplex a = -(1 / (2 * π)) *
      (Real.log ‖tauTwo.thetaTwo (2 * Complex.I * a.re)‖ - 2 * a.re ^ 2 / π) := fun a ↦ by
    rw [twistedRobin_def, vertGreenKernel, muAltComplex_def, UpperHalfPlane.thetaTwo_def,
      show Complex.I * (a - (-star a + Complex.I * ((π / 2 : ℝ) : ℂ))) =
        2 * Complex.I * (a.re : ℂ) + π / 2 by
        have hre2 : a + star a = 2 * (a.re : ℂ) := by
          rw [Complex.star_def, Complex.add_conj]; push_cast; ring
        rw [show a - (-star a + Complex.I * ((π / 2 : ℝ) : ℂ)) =
          (a + star a) - Complex.I * ((π / 2 : ℝ) : ℂ) by ring, hre2]
        push_cast; ring_nf; rw [Complex.I_sq]; ring,
      show (a - (-star a + Complex.I * ((π / 2 : ℝ) : ℂ))).re = 2 * a.re by simp; ring]
    field_simp [hpi]; ring
  rw [doubleCoverHamiltonian_expand hG hR, altKleinHamiltonian_def]
private lemma vertGreenKernel_muAltComplex (a b : ℂ) :
    vertGreenKernel (muAltComplex a) (muAltComplex b) = vertGreenKernel a b := by
  rw [vertGreenKernel, vertGreenKernel, muAltComplex_def, muAltComplex_def,
    show tauTwo.thetaOne (Complex.I * (-star a + Complex.I * ((π / 2 : ℝ) : ℂ) -
        (-star b + Complex.I * ((π / 2 : ℝ) : ℂ)))) =
      star (tauTwo.thetaOne (Complex.I * (a - b))) by
      rw [UpperHalfPlane.thetaOne_conj_of_re_eq_zero re_tauTwo]
      congr 1; simp only [Complex.star_def, map_mul, Complex.conj_I, map_sub]; ring, norm_star,
    show (-star a + Complex.I * ((π / 2 : ℝ) : ℂ) - (-star b + Complex.I * ((π / 2 : ℝ) : ℂ))).re
      = -(a - b).re by simp; ring, neg_sq]
private lemma vertGreenKernel_muAltComplex_invol_right (a b : ℂ) :
    vertGreenKernel a (muAltComplex (muAltComplex b)) = vertGreenKernel a b := by
  rw [show muAltComplex (muAltComplex b) = b + Complex.I * ((π : ℂ) * ((1 : ℤ) : ℂ)) by
    rw [muAltComplex_def, muAltComplex_def]; simp only [Complex.star_def, map_add, map_neg,
      map_mul, Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply]; push_cast; ring,
    vertGreenKernel_symm, vertGreenKernel_add_yShift, vertGreenKernel_symm]

/-- Horizontal $2\pi$-periodicity of `altKleinHamiltonian` on non-colliding configurations. -/
theorem altKleinHamiltonian_xShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingAltKleinComplex z) (k : Fin N) (m : ℤ) : altKleinHamiltonian Γ
      (Function.update z k (z k + 2 * (π : ℂ) * (m : ℂ))) = altKleinHamiltonian Γ z := by
  rw [nonCollidingAltKleinComplex_iff] at hz
  rw [altKleinHamiltonian_eq_doubleCoverHamiltonian, altKleinHamiltonian_eq_doubleCoverHamiltonian]
  have hx : coordToTorus (z k + 2 * (π : ℂ) * (m : ℂ)) = coordToTorus (z k) := by
    rw [coordToTorus_eq_iff]; exact ⟨m, 0, by ring⟩
  have hmu : coordToTorus (muAltComplex (z k + 2 * (π : ℂ) * (m : ℂ))) =
      coordToTorus (muAltComplex (z k)) := by
    rw [← muAltTorus_coordToTorus, hx, muAltTorus_coordToTorus]
  refine doubleCoverHamiltonian_update_congr vertGreenKernel muAltComplex Γ z k _
    (fun j hjk ↦ by
      have h2 := (hz k j hjk.symm).2; rw [muAltTorus_coordToTorus] at h2
      rw [twistedGreen_def, twistedGreen_def,
        ← vertGreenKernel_eq_of_coordToTorus_eq (hz k j hjk.symm).1 hx.symm rfl,
        ← vertGreenKernel_eq_of_coordToTorus_eq h2 hx.symm rfl])
    (fun i hik ↦ by
      have h2 := (hz i k hik).2; rw [muAltTorus_coordToTorus] at h2
      rw [twistedGreen_def, twistedGreen_def,
        ← vertGreenKernel_eq_of_coordToTorus_eq (hz i k hik).1 rfl hx.symm,
        ← vertGreenKernel_eq_of_coordToTorus_eq h2 rfl hmu.symm])
    (by
      rw [twistedRobin_def, twistedRobin_def]
      exact congrArg (0 - ·) (vertGreenKernel_eq_of_coordToTorus_eq
        (by rw [← muAltTorus_coordToTorus]; exact (muAltTorus_ne_self _).symm)
        hx.symm hmu.symm).symm)

/-- Vertical $\pi$-periodicity of `altKleinHamiltonian` on non-colliding configurations. -/
theorem altKleinHamiltonian_yShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingAltKleinComplex z) (k : Fin N) (n : ℤ) :
    altKleinHamiltonian Γ (Function.update z k
      (z k + Complex.I * ((π : ℂ) * (n : ℂ)))) = altKleinHamiltonian Γ z := by
  rw [nonCollidingAltKleinComplex_iff] at hz
  rw [altKleinHamiltonian_eq_doubleCoverHamiltonian, altKleinHamiltonian_eq_doubleCoverHamiltonian]
  have hy : coordToTorus (z k + Complex.I * ((π : ℂ) * (n : ℂ))) = coordToTorus (z k) := by
    rw [coordToTorus_eq_iff]; exact ⟨0, n, by ring⟩
  have hmu : coordToTorus (muAltComplex (z k + Complex.I * ((π : ℂ) * (n : ℂ)))) =
      coordToTorus (muAltComplex (z k)) := by
    rw [← muAltTorus_coordToTorus, hy, muAltTorus_coordToTorus]
  refine doubleCoverHamiltonian_update_congr vertGreenKernel muAltComplex Γ z k _
    (fun j hjk ↦ by
      have h2 := (hz k j hjk.symm).2; rw [muAltTorus_coordToTorus] at h2
      rw [twistedGreen_def, twistedGreen_def,
        ← vertGreenKernel_eq_of_coordToTorus_eq (hz k j hjk.symm).1 hy.symm rfl,
        ← vertGreenKernel_eq_of_coordToTorus_eq h2 hy.symm rfl])
    (fun i hik ↦ by
      have h2 := (hz i k hik).2; rw [muAltTorus_coordToTorus] at h2
      rw [twistedGreen_def, twistedGreen_def,
        ← vertGreenKernel_eq_of_coordToTorus_eq (hz i k hik).1 rfl hy.symm,
        ← vertGreenKernel_eq_of_coordToTorus_eq h2 rfl hmu.symm])
    (by
      rw [twistedRobin_def, twistedRobin_def]
      exact congrArg (0 - ·) (vertGreenKernel_eq_of_coordToTorus_eq
        (by rw [← muAltTorus_coordToTorus]; exact (muAltTorus_ne_self _).symm)
        hy.symm hmu.symm).symm)

/-- Invariance of `altKleinHamiltonian` under $(z_a, \Gamma_a) \mapsto (\mu'(z_a), -\Gamma_a)$ on
non-colliding configurations (line 684). -/
theorem altKleinHamiltonian_muAltComplex_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingAltKleinComplex z) (a : Fin N) :
    altKleinHamiltonian (Function.update Γ a (-Γ a)) (Function.update z a (muAltComplex (z a))) =
      altKleinHamiltonian Γ z := by
  rw [nonCollidingAltKleinComplex_iff] at hz
  rw [altKleinHamiltonian_eq_doubleCoverHamiltonian, altKleinHamiltonian_eq_doubleCoverHamiltonian,
    doubleCoverHamiltonian_def, doubleCoverHamiltonian_def]
  have hmu2 : ∀ u : ℂ, coordToTorus (muAltComplex (muAltComplex u)) = coordToTorus u := fun u ↦ by
    rw [← muAltTorus_coordToTorus, ← muAltTorus_coordToTorus, muAltTorus_involutive]
  have hlt : ∀ i j : Fin N, i ≠ j →
      twistedGreen vertGreenKernel muAltComplex (muAltComplex (z i)) (z j) =
        -twistedGreen vertGreenKernel muAltComplex (z i) (z j) := fun i j hij ↦ by
    rw [twistedGreen_def, twistedGreen_def, vertGreenKernel_muAltComplex]
    have heq : vertGreenKernel (muAltComplex (z i)) (z j) =
        vertGreenKernel (z i) (muAltComplex (z j)) := by
      rw [← vertGreenKernel_muAltComplex (z i) (muAltComplex (z j))]
      refine vertGreenKernel_eq_of_coordToTorus_eq ?_ rfl (hmu2 (z j)).symm
      rw [← muAltTorus_coordToTorus]
      exact fun h ↦ (hz j i hij.symm).2 h.symm
    rw [heq]; ring
  have hrt : ∀ i j : Fin N, i ≠ j →
      twistedGreen vertGreenKernel muAltComplex (z i) (muAltComplex (z j)) =
        -twistedGreen vertGreenKernel muAltComplex (z i) (z j) := fun i j hij ↦ by
    rw [twistedGreen_def, twistedGreen_def,
      vertGreenKernel_eq_of_coordToTorus_eq
        (by rw [hmu2]; exact (hz i j hij).1) rfl (hmu2 (z j))]
    ring
  have hR' : ∀ u : ℂ, twistedRobin vertGreenKernel (fun _ ↦ 0) muAltComplex (muAltComplex u) =
      twistedRobin vertGreenKernel (fun _ ↦ 0) muAltComplex u := fun u ↦ by
    rw [twistedRobin_def, twistedRobin_def,
      vertGreenKernel_eq_of_coordToTorus_eq
        (by rw [hmu2, ← muAltTorus_coordToTorus]; exact muAltTorus_ne_self _)
        rfl (hmu2 u),
      vertGreenKernel_symm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · by_cases hik : i = a <;> by_cases hjk : j = a
      · exact absurd (hik.trans hjk.symm) hij.ne
      · subst hik; simp [Function.update_of_ne hjk, hlt i j hij.ne]
      · subst hjk; simp [Function.update_of_ne hik, hrt i j hij.ne]
      · simp [Function.update_of_ne hik, Function.update_of_ne hjk]
    · rfl
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hja : j = a
    · subst hja; simp [hR']
    · simp [Function.update_of_ne hja]

/-! ### 4. Section 2.3: Canonical Square-Model Hamiltonian and Green/Robin Functions -/
private lemma kleinTorusGreen_muComplex (z w : ℂ) :
    kleinTorusGreen (muComplex z) (muComplex w) = kleinTorusGreen z w := by
  rw [kleinTorusGreen_def, kleinTorusGreen_def, muComplex_def, muComplex_def,
    show tauHalf.thetaOne ((star z + π - (star w + π)) / 2) =
      star (tauHalf.thetaOne ((z - w) / 2)) by
      rw [UpperHalfPlane.thetaOne_conj_of_re_eq_zero re_tauHalf]
      congr 1; simp only [Complex.star_def, map_div₀, map_sub, map_ofNat]; ring, norm_star,
    show (star z + (π : ℂ) - (star w + (π : ℂ))).im = -(z - w).im by simp; ring, neg_sq]
private lemma kleinTorusGreen_muComplex_invol_right (z w : ℂ) :
    kleinTorusGreen z (muComplex (muComplex w)) = kleinTorusGreen z w := by
  rw [muComplex_def, muComplex_def,
    show star (star w + (π : ℂ)) + (π : ℂ) = w + 2 * (π : ℂ) * ((1 : ℤ) : ℂ) by
      simp only [Complex.star_def, map_add, Complex.conj_ofReal, starRingEnd_self_apply]
      push_cast; ring, kleinTorusGreen_symm, kleinTorusGreen_add_xShift, kleinTorusGreen_symm]

/-- Twisted Green's function $G_M(z, w)$ on the $\pi$-by-$\pi$ Klein bottle (Remark L769). -/
def kleinGreen (z w : ℂ) : ℝ :=
  (1 / (2 * π)) * Real.log ‖tauHalf.thetaOne ((z - w) / 2)‖ -
    (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((z - star w) / 2)‖ + (1 / π ^ 2) * (z.im * w.im)
/-- Definitional unfolding of `kleinGreen`. -/
theorem kleinGreen_def (z w : ℂ) : kleinGreen z w =
    (1 / (2 * π)) * Real.log ‖tauHalf.thetaOne ((z - w) / 2)‖ -
      (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((z - star w) / 2)‖ +
      (1 / π ^ 2) * (z.im * w.im) := rfl

/-- Core Robin term $\log|\theta_1(iy - \pi/2, i/2)| - 2y^2/\pi$
(`\label{eq: ONE TRUE KLEIN HAM}`). -/
def kleinRobinTerm (y : ℝ) : ℝ :=
  Real.log ‖tauHalf.thetaOne (Complex.I * y - π / 2)‖ - 2 * y ^ 2 / π
/-- Definitional unfolding of `kleinRobinTerm`. -/
theorem kleinRobinTerm_def (y : ℝ) :
    kleinRobinTerm y = Real.log ‖tauHalf.thetaOne (Complex.I * y - π / 2)‖ - 2 * y ^ 2 / π := rfl

/-- Regular Robin function $R_M(y) = -\frac{1}{2\pi}\text{kleinRobinTerm}(y)$ matching Eq. (1.1),
Eq. (1.3), and `\label{eq: ONE TRUE KLEIN HAM}`. -/
def kleinRobin (y : ℝ) : ℝ := -(1 / (2 * π)) * kleinRobinTerm y
/-- Definitional unfolding of `kleinRobin`. -/
theorem kleinRobin_def (y : ℝ) : kleinRobin y = -(1 / (2 * π)) * kleinRobinTerm y := rfl

/-- Remark L773 expression $+\frac{1}{2\pi}\text{kleinRobinTerm}(y)$ with opposite sign. -/
def kleinRobinRemark (y : ℝ) : ℝ := (1 / (2 * π)) * kleinRobinTerm y
/-- Definitional unfolding of `kleinRobinRemark`. -/
theorem kleinRobinRemark_def (y : ℝ) :
    kleinRobinRemark y = (1 / (2 * π)) * kleinRobinTerm y := rfl

/-- Bridge from `Defs.lean`'s `twistedGreen` to `kleinGreen` (Eq. (1.2) and Remark L769). -/
theorem twistedGreen_kleinTorusGreen (z w : ℂ) :
    twistedGreen kleinTorusGreen muComplex z w = kleinGreen z w := by
  rw [twistedGreen_def, kleinTorusGreen_def, kleinTorusGreen_def, kleinGreen_def, muComplex_def,
    show ‖tauHalf.thetaOne ((z - (star w + π)) / 2)‖ = ‖tauHalf.thetaTwo ((z - star w) / 2)‖ by
      rw [UpperHalfPlane.thetaTwo_def,
        show (z - (star w + (π : ℂ))) / 2 = -(-((z - star w) / 2 + π / 2) + π) by ring,
        UpperHalfPlane.thetaOne_neg, norm_neg, UpperHalfPlane.thetaOne_add_pi, norm_neg,
        UpperHalfPlane.thetaOne_neg, norm_neg],
    show (z - (star w + (π : ℂ))).im = z.im + w.im by simp, show (z - w).im = z.im - w.im by simp]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Bridge from `Defs.lean`'s `twistedRobin` to `kleinRobin` (Eq. (1.3) and Eq. (2.9)). -/
theorem twistedRobin_kleinTorusGreen (z : ℂ) :
    twistedRobin kleinTorusGreen (fun _ ↦ 0) muComplex z = kleinRobin z.im := by
  rw [twistedRobin_def, kleinTorusGreen_def, kleinRobin_def, kleinRobinTerm_def, muComplex_def,
    show (z - (star z + (π : ℂ))) / 2 = Complex.I * (z.im : ℂ) - (π : ℂ) / 2 by
      have hdiff : z - star z = 2 * Complex.I * (z.im : ℂ) := by
        rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
      linear_combination (1 / 2 : ℂ) * hdiff,
    show (z - (star z + (π : ℂ))).im = 2 * z.im by simp; ring]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Canonical square-model Klein-bottle Hamiltonian (`\label{eq: ONE TRUE KLEIN HAM}`, L715). -/
def kleinHamiltonian {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : ℝ :=
  -(1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
      Real.log ‖tauHalf.thetaOne ((z α - z β) / 2)‖ else 0) +
    (1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
      Real.log ‖tauHalf.thetaTwo ((z α - star (z β)) / 2)‖ else 0) -
    (1 / π ^ 2) * ∑ α : Fin N, ∑ β : Fin N,
      (if α < β then Γ α * Γ β * ((z α).im * (z β).im) else 0) +
    (1 / (4 * π)) * ∑ α : Fin N, (Γ α) ^ 2 * kleinRobinTerm (z α).im
/-- Definitional unfolding of `kleinHamiltonian`. -/
theorem kleinHamiltonian_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) : kleinHamiltonian Γ z =
    -(1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
        Real.log ‖tauHalf.thetaOne ((z α - z β) / 2)‖ else 0) +
      (1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
        Real.log ‖tauHalf.thetaTwo ((z α - star (z β)) / 2)‖ else 0) -
      (1 / π ^ 2) * ∑ α : Fin N, ∑ β : Fin N,
        (if α < β then Γ α * Γ β * ((z α).im * (z β).im) else 0) +
      (1 / (4 * π)) * ∑ α : Fin N, (Γ α) ^ 2 * kleinRobinTerm (z α).im := rfl

/-- Exact identification of `kleinHamiltonian` with `Defs.lean`'s `doubleCoverHamiltonian`
(Eq. (1.1) and `\label{eq: ONE TRUE KLEIN HAM}`). -/
theorem kleinHamiltonian_eq_doubleCoverHamiltonian {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    kleinHamiltonian Γ z = doubleCoverHamiltonian kleinTorusGreen (fun _ ↦ 0) muComplex Γ z := by
  have hG : ∀ a b : ℂ, twistedGreen kleinTorusGreen muComplex a b =
      (1 / (2 * π)) * Real.log ‖tauHalf.thetaOne ((a - b) / 2)‖ -
        (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((a - star b) / 2)‖ +
        (1 / π ^ 2) * (a.im * b.im) :=
    fun a b ↦ by rw [twistedGreen_kleinTorusGreen, kleinGreen_def]
  have hR : ∀ a : ℂ, twistedRobin kleinTorusGreen (fun _ ↦ 0) muComplex a =
      -(1 / (2 * π)) * kleinRobinTerm a.im :=
    fun a ↦ by rw [twistedRobin_kleinTorusGreen, kleinRobin_def]
  rw [doubleCoverHamiltonian_expand hG hR, kleinHamiltonian_def]

/-- Descent of `kleinHamiltonian` to `Torus^N \ Δ` on non-colliding configurations. -/
theorem kleinHamiltonian_eq_of_coordToTorus_eq {N : ℕ} (Γ : Fin N → ℝ) {z w : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (hzw : ∀ j, coordToTorus (z j) = coordToTorus (w j)) :
    kleinHamiltonian Γ z = kleinHamiltonian Γ w := by
  rw [nonCollidingKleinComplex_iff] at hz
  rw [kleinHamiltonian_eq_doubleCoverHamiltonian, kleinHamiltonian_eq_doubleCoverHamiltonian]
  have hmu_eq : ∀ j, coordToTorus (muComplex (z j)) = coordToTorus (muComplex (w j)) := fun j ↦ by
    rw [← muTorus_coordToTorus, ← muTorus_coordToTorus, hzw j]
  refine doubleCoverHamiltonian_congr kleinTorusGreen muComplex Γ z w
    (fun i j hij ↦ by rw [twistedGreen_def, twistedGreen_def,
      kleinTorusGreen_eq_of_coordToTorus_eq (hz i j hij.ne).1 (hzw i) (hzw j),
      kleinTorusGreen_eq_of_coordToTorus_eq
        (by simpa only [muTorus_coordToTorus] using (hz i j hij.ne).2) (hzw i) (hmu_eq j)])
    fun j ↦ by rw [twistedRobin_def, twistedRobin_def, kleinTorusGreen_eq_of_coordToTorus_eq
      (by rw [← muTorus_coordToTorus]; exact (muTorus_ne_self _).symm) (hzw j) (hmu_eq j)]

/-- Horizontal $2\pi$-periodicity of `kleinHamiltonian` on non-colliding configurations
(Lemma L720). -/
theorem kleinHamiltonian_xShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (k : Fin N) (m : ℤ) : kleinHamiltonian Γ
      (Function.update z k (z k + 2 * (π : ℂ) * (m : ℂ))) = kleinHamiltonian Γ z := by
  symm
  refine kleinHamiltonian_eq_of_coordToTorus_eq Γ hz fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    symm
    rw [Function.update_self, coordToTorus_eq_iff]
    exact ⟨m, 0, by ring⟩
  · rw [Function.update_of_ne hjk]

/-- Vertical $\pi$-periodicity of `kleinHamiltonian` on non-colliding configurations
(Lemma L720). -/
theorem kleinHamiltonian_yShift_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (k : Fin N) (n : ℤ) :
    kleinHamiltonian Γ (Function.update z k (z k + Complex.I * ((π : ℂ) * (n : ℂ)))) =
      kleinHamiltonian Γ z := by
  symm; refine kleinHamiltonian_eq_of_coordToTorus_eq Γ hz fun j ↦ ?_; by_cases hjk : j = k
  · subst hjk; symm; rw [Function.update_self, coordToTorus_eq_iff]; exact ⟨0, n, by ring⟩
  · rw [Function.update_of_ne hjk]

/-- Invariance of `kleinHamiltonian` under $(z_a, \Gamma_a) \mapsto (\mu(z_a), -\Gamma_a)$ on
non-colliding configurations (Lemma L720). -/
theorem kleinHamiltonian_muComplex_single {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (a : Fin N) :
    kleinHamiltonian (Function.update Γ a (-Γ a)) (Function.update z a (muComplex (z a))) =
      kleinHamiltonian Γ z := by
  rw [nonCollidingKleinComplex_iff] at hz
  rw [kleinHamiltonian_eq_doubleCoverHamiltonian, kleinHamiltonian_eq_doubleCoverHamiltonian,
    doubleCoverHamiltonian_def, doubleCoverHamiltonian_def]
  have hmu2 : ∀ u : ℂ, coordToTorus (muComplex (muComplex u)) = coordToTorus u := fun u ↦ by
    rw [← muTorus_coordToTorus, ← muTorus_coordToTorus, muTorus_involutive]
  have hlt : ∀ i j : Fin N, i ≠ j →
      twistedGreen kleinTorusGreen muComplex (muComplex (z i)) (z j) =
        -twistedGreen kleinTorusGreen muComplex (z i) (z j) := fun i j hij ↦ by
    rw [twistedGreen_def, twistedGreen_def, kleinTorusGreen_muComplex]
    have heq : kleinTorusGreen (muComplex (z i)) (z j) =
        kleinTorusGreen (z i) (muComplex (z j)) := by
      rw [← kleinTorusGreen_muComplex (z i) (muComplex (z j))]
      refine kleinTorusGreen_eq_of_coordToTorus_eq ?_ rfl (hmu2 (z j)).symm
      rw [← muTorus_coordToTorus]
      exact fun h ↦ (hz j i hij.symm).2 h.symm
    rw [heq]; ring
  have hrt : ∀ i j : Fin N, i ≠ j →
      twistedGreen kleinTorusGreen muComplex (z i) (muComplex (z j)) =
        -twistedGreen kleinTorusGreen muComplex (z i) (z j) := fun i j hij ↦ by
    rw [twistedGreen_def, twistedGreen_def,
      kleinTorusGreen_eq_of_coordToTorus_eq
        (by rw [hmu2]; exact (hz i j hij).1) rfl (hmu2 (z j))]
    ring
  have hR' : ∀ u : ℂ, twistedRobin kleinTorusGreen (fun _ ↦ 0) muComplex (muComplex u) =
      twistedRobin kleinTorusGreen (fun _ ↦ 0) muComplex u := fun u ↦ by
    rw [twistedRobin_def, twistedRobin_def,
      kleinTorusGreen_eq_of_coordToTorus_eq
        (by rw [hmu2, ← muTorus_coordToTorus]; exact muTorus_ne_self _)
        rfl (hmu2 u),
      kleinTorusGreen_symm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · by_cases hik : i = a <;> by_cases hjk : j = a
      · exact absurd (hik.trans hjk.symm) hij.ne
      · subst hik; simp [Function.update_of_ne hjk, hlt i j hij.ne]
      · subst hjk; simp [Function.update_of_ne hik, hrt i j hij.ne]
      · simp [Function.update_of_ne hik, Function.update_of_ne hjk]
    · rfl
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hja : j = a
    · subst hja; simp [hR']
    · simp [Function.update_of_ne hja]

/-- $\theta_4$ identity for the Robin function (Remark L727):
$\log|\theta_1(iy - \pi/2, i/2)| - 2y^2/\pi = \log|\theta_4(2y, 2i)| + \frac{\log 2}{2}$. -/
theorem kleinRobinTerm_eq_thetaFour (y : ℝ) :
    kleinRobinTerm y = Real.log ‖tauTwo.thetaFour (2 * y)‖ + Real.log 2 / 2 := by
  rw [kleinRobinTerm_def]; let w : ℂ := 2 * Complex.I * (y : ℂ) - (π : ℂ)
  have hlog1 := log_norm_thetaOne_imag_transform_two (w := w) (by
    rw [show w / 2 = Complex.I * (y : ℂ) - (π : ℂ) / 2 by ring]
    exact UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf y)
  have hre_w : (w ^ 2 / (2 * (π : ℂ))).re = π / 2 - 2 * y ^ 2 / π := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re, sq,
      Complex.mul_re]
    dsimp only [w]; simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]; have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
  rw [show w / 2 = Complex.I * (y : ℂ) - (π : ℂ) / 2 by ring,
    show Complex.I * w = -(2 * (y : ℂ)) - Complex.I * (π : ℂ) by
      dsimp only [w]; ring_nf; rw [Complex.I_sq]; ring, hre_w] at hlog1
  have hshift := congrArg Real.log (congrArg norm
    (UpperHalfPlane.thetaOne_eq_thetaFour_shift tauTwo (-(2 * (y : ℂ)) - Complex.I * (π : ℂ))))
  have hne4 : tauTwo.thetaFour (2 * (y : ℂ)) ≠ 0 := fun h0 ↦
    (UpperHalfPlane.thetaFour_real_pos (t := 2) (by norm_num) (2 * y)).1.ne' (by
      rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl]; push_cast; rw [h0]; simp)
  rw [show -(2 * (y : ℂ)) - Complex.I * (π : ℂ) + (π : ℂ) * (tauTwo : ℂ) / 2 = -(2 * (y : ℂ)) by
      rw [coe_tauTwo]; push_cast; ring, UpperHalfPlane.thetaFour_neg, norm_mul, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_exp,
    show (Complex.I * (-(2 * (y : ℂ)) - Complex.I * (π : ℂ)) +
        (π : ℂ) * Complex.I * (tauTwo : ℂ) / 4).re = π / 2 by
      rw [coe_tauTwo, show Complex.I * (-(2 * (y : ℂ)) - Complex.I * (π : ℂ)) +
          (π : ℂ) * Complex.I * (Complex.I * (2 : ℝ)) / 4 = ((π / 2 : ℝ) : ℂ) +
          ((-2 * y : ℝ) : ℂ) * Complex.I by push_cast; ring_nf; rw [Complex.I_sq]; ring]; simp,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hne4), Real.log_exp] at hshift
  linarith

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `![0, π/2 + iπ/4]` satisfies `NonCollidingKleinComplex` and strict
$\mu$-invariance of `kleinHamiltonian`. -/
theorem kleinHamiltonian_two_witness_muComplex (Γ : Fin 2 → ℝ) (a : Fin 2) :
    NonCollidingKleinComplex ![0, (π / 2 : ℝ) + Complex.I * (π / 4 : ℝ)] ∧
      kleinHamiltonian (Function.update Γ a (-Γ a)) (Function.update ![0, (π / 2 : ℝ) +
        Complex.I * (π / 4 : ℝ)] a (muComplex (![0, (π / 2 : ℝ) + Complex.I * (π / 4 : ℝ)] a))) =
        kleinHamiltonian Γ ![0, (π / 2 : ℝ) + Complex.I * (π / 4 : ℝ)] :=
  ⟨nonCollidingKleinComplex_two_witness,
    kleinHamiltonian_muComplex_single Γ nonCollidingKleinComplex_two_witness a⟩

/-- Non-vacuity witness: `![0, π/2 + iπ/4]` also avoids collision on the alternative
$2\pi$-by-$\pi/2$ Klein-bottle cover. -/
theorem nonCollidingAltKleinComplex_two_witness :
    NonCollidingAltKleinComplex ![0, (π / 2 : ℝ) + Complex.I * (π / 4 : ℝ)] := by
  rw [nonCollidingAltKleinComplex_iff]
  have hnc := nonCollidingKleinComplex_two_witness; rw [nonCollidingKleinComplex_iff] at hnc
  intro i j hij; refine ⟨(hnc i j hij).1, ?_⟩
  rw [muAltTorus_coordToTorus]; intro heq; rw [coordToTorus_eq_iff] at heq
  obtain ⟨m, n, hmn⟩ := heq; have him := congrArg Complex.im hmn
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · have him' : -(π / 2) + -(π / 4) = π * (n : ℝ) := by simpa [muAltComplex_im] using him
    have h4 : (4 * n : ℤ) = -3 := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by
      push_cast; linarith : ((4 * n : ℤ) : ℝ) * π = (-3 : ℝ) * π)
    omega
  · have him' : π / 4 - π / 2 = π * (n : ℝ) := by simpa [muAltComplex_im] using him
    have h4 : (4 * n : ℤ) = -1 := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by
      push_cast; linarith : ((4 * n : ℤ) : ℝ) * π = (-1 : ℝ) * π)
    omega

private lemma ne_coordToTorus_of_im_div_eight {a b : ℂ} {k : ℤ} (hk : ¬ (8 ∣ k))
    (him : a.im - b.im = (k : ℝ) / 8 * π) :
    coordToTorus a ≠ coordToTorus b := by
  intro heq
  rw [coordToTorus_eq_iff] at heq
  obtain ⟨m, n, hmn⟩ := heq
  have him2 := congrArg Complex.im hmn
  rw [Complex.sub_im, Complex.add_im,
    show (2 * (π : ℂ) * (m : ℂ)).im = 0 by simp,
    show (Complex.I * ((π : ℂ) * (n : ℂ))).im = (n : ℝ) * π by simp; ring] at him2
  have hk_eq : (k : ℤ) = 8 * n := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by
      push_cast; linarith : ((k : ℤ) : ℝ) * π = ((8 * n : ℤ) : ℝ) * π)
  exact hk ⟨n, hk_eq⟩

/-- Non-vacuity witness: `z = ![iπ/8, π/2 + iπ/4]` and `Γ = ![1, 1]` satisfy
`NonCollidingKleinComplex z` and avoid self-term poles $2 y_i \in \pi\mathbb{Z}$, yet fail
$\mu$-invariance of `naiveVertKleinHamiltonian` (`naiveVertKleinHamiltonian_muComplex_shift`). -/
theorem naiveVertKleinHamiltonian_two_witness :
    let z : Fin 2 → ℂ := ![Complex.I * (π / 8 : ℝ), (π / 2 : ℝ) + Complex.I * (π / 4 : ℝ)]
    let Γ : Fin 2 → ℝ := ![1, 1]
    NonCollidingKleinComplex z ∧
      (∀ i : Fin 2, ∀ m : ℤ, 2 * (z i).im ≠ (m : ℝ) * π) ∧
      naiveVertKleinHamiltonian (Function.update Γ 0 (-Γ 0))
        (Function.update z 0 (muComplex (z 0))) ≠ naiveVertKleinHamiltonian Γ z := by
  intro z Γ
  have hnc : NonCollidingKleinComplex z := by
    rw [nonCollidingKleinComplex_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · constructor
      · exact ne_coordToTorus_of_im_div_eight (k := -1) (by decide) (by simp [z]; ring)
      · rw [muTorus_coordToTorus]
        exact ne_coordToTorus_of_im_div_eight (k := 3) (by decide)
          (by simp [z, muComplex_im]; ring)
    · constructor
      · exact ne_coordToTorus_of_im_div_eight (k := 1) (by decide) (by simp [z]; ring)
      · rw [muTorus_coordToTorus]
        exact ne_coordToTorus_of_im_div_eight (k := 3) (by decide)
          (by simp [z, muComplex_im]; ring)
  have hself : ∀ i : Fin 2, ∀ m : ℤ, 2 * (z i).im ≠ (m : ℝ) * π := by
    intro i m hm
    fin_cases i
    · have him : 2 * (π / 8) = (m : ℝ) * π := by simpa [z] using hm
      have h4 : (4 * m : ℤ) = 1 := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by
          push_cast; linarith : ((4 * m : ℤ) : ℝ) * π = (1 : ℝ) * π)
      omega
    · have him : 2 * (π / 4) = (m : ℝ) * π := by simpa [z] using hm
      have h2 : (2 * m : ℤ) = 1 := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by
          push_cast; linarith : ((2 * m : ℤ) : ℝ) * π = (1 : ℝ) * π)
      omega
  refine ⟨hnc, hself, ?_⟩
  rw [naiveVertKleinHamiltonian_muComplex_shift Γ hnc hself 0]
  have hsum : (∑ k ∈ Finset.univ.erase (0 : Fin 2), Γ 0 * Γ k) = 1 := by
    have herase : Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
    rw [herase, Finset.sum_singleton]
    simp [Γ]
  rw [hsum]
  linarith

end Papers.arxiv_2202_06175

end
