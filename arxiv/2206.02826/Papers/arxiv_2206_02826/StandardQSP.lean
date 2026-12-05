module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02826.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Standard QSP Single-Qubit Rotations and Polynomial Achievability (Appendix A.1)

This module formalizes Section A.1 (`sec:pulses`, `main.tex:603-638`) of de Lima Silva,
Borges, and Aolita, *"Fourier-based quantum signal processing"* (`arXiv:2206.02826`):

- The standard QSP single-qubit rotation $R(x, \phi) = e^{ixX} e^{i\phi Z}$ and alternating
  sequence $\mathcal{R}(x, \boldsymbol{\phi}) = e^{i\phi_{q+1} Z} \prod_{k=1}^{q/2}
  R(-x, \phi_{2k}) R(x, \phi_{2k-1})$ (Eq. `eq:poly`, `main.tex:613-620`).
- Gauge equivalence with canonical $W_X$-QSP via
  $e^{-ixX} = e^{i\frac{\pi}{2}Z} e^{ixX} e^{-i\frac{\pi}{2}Z}$.
- Unconditional proof (under standard Lean axioms) of the Low–Yoder–Chuang polynomial QSP
  achievability theorem (`wxQSP_poly_achievable`) via degree-reducing polynomial peeling.
-/

public section

namespace Papers.arxiv_2206_02826

open scoped BigOperators Matrix ComplexConjugate Polynomial

/-! ### Part 1: Standard QSP rotations and gauge equivalence to canonical $W_X$-QSP -/

/-- Basic single-qubit standard QSP rotation $R(x, \phi) = e^{ixX} e^{i\phi Z}$
(`main.tex:609`). -/
noncomputable def stdQSPGate (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  expPauliX x * expPauliZ φ

/-- The product $\prod_{k=1}^{d} R(-x, \phi_{2k}) R(x, \phi_{2k-1})$ inside Eq. `eq:poly`
(`main.tex:613`). -/
noncomputable def stdQSPBody (x : ℝ) : (d : ℕ) → (Fin (2 * d) → ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | d + 1, φ =>
      stdQSPGate (-x) (φ (Fin.last (2 * d + 1))) *
        stdQSPGate x (φ ⟨2 * d, by omega⟩) *
        stdQSPBody x d (fun i ↦ φ ⟨(i : ℕ), by omega⟩)

/-- Full alternating standard QSP sequence of even degree $q = 2d$ (`main.tex:613`):
$$\mathcal{R}(x, \boldsymbol{\phi}) = e^{i\phi_{2d+1} Z}
  \prod_{k=1}^{d} R(-x, \phi_{2k}) R(x, \phi_{2k-1}).$$ -/
noncomputable def stdQSPSeq (x : ℝ) (d : ℕ) (φ : Fin (2 * d + 1) → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  expPauliZ (φ (Fin.last (2 * d))) * stdQSPBody x d (fun i ↦ φ i.castSucc)

/-- Canonical $W_X$-QSP sequence of degree $n$:
$W_n(x, \boldsymbol{\psi}) = e^{i\psi_n Z} \prod_{j=0}^{n-1} (e^{ixX} e^{i\psi_j Z})$. -/
noncomputable def wxQSPSeq (x : ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, ψ => expPauliZ (ψ 0)
  | n + 1, ψ =>
      expPauliZ (ψ (Fin.last (n + 1))) * expPauliX x * wxQSPSeq x n (fun i ↦ ψ i.castSucc)

/-- Unfolding lemma for `stdQSPGate`. -/
theorem stdQSPGate_eq (x φ : ℝ) : stdQSPGate x φ = expPauliX x * expPauliZ φ := by
  unfold stdQSPGate; rfl

/-- Base case $d = 0$ of `stdQSPBody`. -/
theorem stdQSPBody_zero (x : ℝ) (φ : Fin 0 → ℝ) : stdQSPBody x 0 φ = 1 := by
  unfold stdQSPBody; rfl

/-- Recursive step of `stdQSPBody`. -/
theorem stdQSPBody_succ (x : ℝ) (d : ℕ) (φ : Fin (2 * (d + 1)) → ℝ) :
    stdQSPBody x (d + 1) φ =
      stdQSPGate (-x) (φ (Fin.last (2 * d + 1))) * stdQSPGate x (φ ⟨2 * d, by omega⟩) *
        stdQSPBody x d (fun i ↦ φ ⟨(i : ℕ), by omega⟩) := by
  conv_lhs => unfold stdQSPBody

/-- Unfolding lemma for `stdQSPSeq`. -/
theorem stdQSPSeq_eq (x : ℝ) (d : ℕ) (φ : Fin (2 * d + 1) → ℝ) :
    stdQSPSeq x d φ = expPauliZ (φ (Fin.last (2 * d))) * stdQSPBody x d (fun i ↦ φ i.castSucc) := by
  unfold stdQSPSeq; rfl

/-- Base case $d = 0$ of `stdQSPSeq`. -/
theorem stdQSPSeq_zero (x : ℝ) (φ : Fin 1 → ℝ) :
    stdQSPSeq x 0 φ = expPauliZ (φ 0) := by
  unfold stdQSPSeq stdQSPBody
  exact Matrix.mul_one _

/-- Recursive step of `stdQSPSeq` peeling one alternating pair $R(-x, \phi_{2d+1}) R(x, \phi_{2d})$.
-/
theorem stdQSPSeq_succ (x : ℝ) (d : ℕ) (φ : Fin (2 * (d + 1) + 1) → ℝ) :
    stdQSPSeq x (d + 1) φ =
      expPauliZ (φ (Fin.last (2 * d + 2))) * expPauliX (-x) *
        expPauliZ (φ ⟨2 * d + 1, by omega⟩) * expPauliX x *
        stdQSPSeq x d (fun i ↦ φ ⟨(i : ℕ), by omega⟩) := by
  conv_lhs => unfold stdQSPSeq stdQSPBody stdQSPGate
  conv_rhs => unfold stdQSPSeq
  simp only [Matrix.mul_assoc]
  have h1 : φ (Fin.last (2 * (d + 1))) = φ (Fin.last (2 * d + 2)) :=
    congrArg φ (Fin.ext rfl)
  have h2 : φ (Fin.last (2 * d + 1)).castSucc = φ ⟨2 * d + 1, by omega⟩ :=
    congrArg φ (Fin.ext rfl)
  have h3 : φ (⟨2 * d, by omega⟩ : Fin (2 * d + 2)).castSucc =
      φ ⟨((Fin.last (2 * d) : Fin (2 * d + 1)) : ℕ), by omega⟩ :=
    congrArg φ (Fin.ext (by simp))
  have h4 : (fun i : Fin (2 * d) ↦ φ (⟨(i : ℕ), by omega⟩ : Fin (2 * d + 2)).castSucc) =
      (fun i : Fin (2 * d) ↦ φ ⟨((i.castSucc : Fin (2 * d + 1)) : ℕ), by omega⟩) := by
    funext i; exact congrArg φ (Fin.ext rfl)
  rw [h1, h2, h3, h4]

/-- Base case $n = 0$ of `wxQSPSeq`. -/
theorem wxQSPSeq_zero (x : ℝ) (ψ : Fin 1 → ℝ) :
    wxQSPSeq x 0 ψ = expPauliZ (ψ 0) := by
  unfold wxQSPSeq; rfl

/-- Recursive step of `wxQSPSeq`. -/
theorem wxQSPSeq_succ (x : ℝ) (n : ℕ) (ψ : Fin (n + 2) → ℝ) :
    wxQSPSeq x (n + 1) ψ =
      expPauliZ (ψ (Fin.last (n + 1))) * expPauliX x * wxQSPSeq x n (fun i ↦ ψ i.castSucc) := by
  conv_lhs => unfold wxQSPSeq

/-- Gauge shift mapping canonical $W_X$-QSP angles $\boldsymbol{\psi}$ to alternating standard
QSP angles $\boldsymbol{\phi}$: $\phi_0 = \psi_0$, $\phi_{2k+1} = \psi_{2k+1} + \pi/2$,
$\phi_{2k+2} = \psi_{2k+2} - \pi/2$. -/
noncomputable def wxToStdAngles (d : ℕ) (ψ : Fin (2 * d + 1) → ℝ) : Fin (2 * d + 1) → ℝ :=
  fun j ↦
    if (j : ℕ) = 0 then ψ j
    else if (j : ℕ) % 2 = 1 then ψ j + Real.pi / 2
    else ψ j - Real.pi / 2

private lemma expPauliZ_pi_div_two_conj_expPauliX (x : ℝ) :
    expPauliZ (Real.pi / 2) * expPauliX x * expPauliZ (-(Real.pi / 2)) = expPauliX (-x) := by
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [show -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_neg,
      hexp_pos, hexp_neg] <;>
    norm_num
  · ring_nf; simp [Complex.I_sq]
  · ring_nf; simp
  · ring_nf; simp
  · ring_nf; simp [Complex.I_sq]

/-- Gauge equivalence: `stdQSPSeq x d (wxToStdAngles d ψ) = wxQSPSeq x (2 * d) ψ`. -/
theorem stdQSPSeq_wxToStdAngles (x : ℝ) (d : ℕ) (ψ : Fin (2 * d + 1) → ℝ) :
    stdQSPSeq x d (wxToStdAngles d ψ) = wxQSPSeq x (2 * d) ψ := by
  induction d with
  | zero =>
    rw [stdQSPSeq_zero]
    change expPauliZ (wxToStdAngles 0 ψ 0) = wxQSPSeq x 0 ψ
    rw [wxQSPSeq_zero]
    simp [wxToStdAngles]
  | succ d ih =>
    rw [stdQSPSeq_succ]
    have hprev_eq : (fun i : Fin (2 * d + 1) ↦ wxToStdAngles (d + 1) ψ ⟨(i : ℕ), by omega⟩) =
        wxToStdAngles d (fun i ↦ ψ ⟨(i : ℕ), by omega⟩) := by
      funext i
      unfold wxToStdAngles
      rfl
    have hlast_ev : wxToStdAngles (d + 1) ψ (Fin.last (2 * d + 2)) =
        ψ (Fin.last (2 * d + 2)) - Real.pi / 2 := by
      unfold wxToStdAngles
      simp only [Fin.val_last, show 2 * d + 2 ≠ 0 by omega, show (2 * d + 2) % 2 ≠ 1 by omega,
        ↓reduceIte]
    have hlast_od : wxToStdAngles (d + 1) ψ ⟨2 * d + 1, by omega⟩ =
        ψ ⟨2 * d + 1, by omega⟩ + Real.pi / 2 := by
      unfold wxToStdAngles
      simp only [show 2 * d + 1 ≠ 0 by omega, show (2 * d + 1) % 2 = 1 by omega, ↓reduceIte]
    rw [hprev_eq, ih, hlast_ev, hlast_od, ← expPauliZ_pi_div_two_conj_expPauliX]
    have hmerge1 : expPauliZ (ψ (Fin.last (2 * d + 2)) - Real.pi / 2) * expPauliZ (Real.pi / 2) =
        expPauliZ (ψ (Fin.last (2 * d + 2))) := by
      rw [← expPauliZ_add]; congr 1; ring
    have hmerge2 : expPauliZ (-(Real.pi / 2)) * expPauliZ (ψ ⟨2 * d + 1, by omega⟩ + Real.pi / 2) =
        expPauliZ (ψ ⟨2 * d + 1, by omega⟩) := by
      rw [← expPauliZ_add]; congr 1; ring
    have hstep_wx : wxQSPSeq x (2 * (d + 1)) ψ =
        expPauliZ (ψ (Fin.last (2 * d + 2))) * expPauliX x *
          (expPauliZ (ψ ⟨2 * d + 1, by omega⟩) * expPauliX x *
            wxQSPSeq x (2 * d) (fun i ↦ ψ ⟨(i : ℕ), by omega⟩)) := by
      change wxQSPSeq x (2 * d + 1 + 1) ψ = _
      rw [wxQSPSeq_succ, wxQSPSeq_succ]
      rfl
    rw [hstep_wx]
    calc expPauliZ (ψ (Fin.last (2 * d + 2)) - Real.pi / 2) *
            (expPauliZ (Real.pi / 2) * expPauliX x * expPauliZ (-(Real.pi / 2))) *
            expPauliZ (ψ ⟨2 * d + 1, by omega⟩ + Real.pi / 2) * expPauliX x *
            wxQSPSeq x (2 * d) (fun i ↦ ψ ⟨(i : ℕ), by omega⟩)
        = (expPauliZ (ψ (Fin.last (2 * d + 2)) - Real.pi / 2) * expPauliZ (Real.pi / 2)) *
            expPauliX x *
            ((expPauliZ (-(Real.pi / 2)) * expPauliZ (ψ ⟨2 * d + 1, by omega⟩ + Real.pi / 2)) *
              expPauliX x * wxQSPSeq x (2 * d) (fun i ↦ ψ ⟨(i : ℕ), by omega⟩)) := by
            simp only [Matrix.mul_assoc]
      _ = expPauliZ (ψ (Fin.last (2 * d + 2))) * expPauliX x *
            (expPauliZ (ψ ⟨2 * d + 1, by omega⟩) * expPauliX x *
              wxQSPSeq x (2 * d) (fun i ↦ ψ ⟨(i : ℕ), by omega⟩)) := by
            rw [hmerge1, hmerge2]

/-! ### Part 2: Polynomial matrix form and Low–Yoder–Chuang QSP achievability -/

/-- The polynomial $SU(2)$ matrix form from Eq. `eq:poly` (`main.tex:616-619`):
$$\begin{pmatrix} B(\cos x) & i \sin x \, D(\cos x) \\
i \sin x \, D^*(\cos x) & B^*(\cos x) \end{pmatrix}.$$ -/
noncomputable def qspPolyMatrix (B D : ℂ[X]) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Matrix (B.eval (Real.cos x : ℂ)) (Complex.I * (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ))

/-- Complex conjugation of a polynomial evaluated at a real point equals evaluating the
coefficient-wise conjugated polynomial. -/
theorem star_eval_ofReal (P : ℂ[X]) (t : ℝ) :
    star (P.eval (t : ℂ)) = (P.map (starRingEnd ℂ)).eval (t : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, star_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.map_monomial, star_mul, star_pow,
      Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Entrywise characterization of `qspPolyMatrix` matching Eq. `eq:poly` (`main.tex:616-619`). -/
theorem qspPolyMatrix_entries (B D : ℂ[X]) (x : ℝ) :
    qspPolyMatrix B D x 0 0 = B.eval (Real.cos x : ℂ) ∧
    qspPolyMatrix B D x 0 1 = Complex.I * (Real.sin x : ℂ) * D.eval (Real.cos x : ℂ) ∧
    qspPolyMatrix B D x 1 0 =
      Complex.I * (Real.sin x : ℂ) * (D.map (starRingEnd ℂ)).eval (Real.cos x : ℂ) ∧
    qspPolyMatrix B D x 1 1 = (B.map (starRingEnd ℂ)).eval (Real.cos x : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qspPolyMatrix; exact su2Matrix_apply_00 _ _
  · unfold qspPolyMatrix; exact su2Matrix_apply_01 _ _
  · unfold qspPolyMatrix
    rw [su2Matrix_apply_10, star_mul, star_mul, star_eval_ofReal, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  · unfold qspPolyMatrix
    rw [su2Matrix_apply_11, star_eval_ofReal]

/-- Parity condition on polynomial coefficients: every nonzero term has degree $\equiv n \pmod 2$.
-/
def HasPolyParity (n : ℕ) (P : ℂ[X]) : Prop :=
  ∀ k : ℕ, k % 2 ≠ n % 2 → P.coeff k = 0

/-- Characterization of `HasPolyParity`. -/
theorem hasPolyParity_iff (n : ℕ) (P : ℂ[X]) :
    HasPolyParity n P ↔ ∀ k : ℕ, k % 2 ≠ n % 2 → P.coeff k = 0 := by
  unfold HasPolyParity; exact Iff.rfl

private lemma poly_eq_zero_of_eval_cos_eq_zero {R : ℂ[X]}
    (h : ∀ x : ℝ, R.eval (Real.cos x : ℂ) = 0) : R = 0 := by
  by_contra hR
  let f : ℕ → ℂ := fun n ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
  have hfin : (Set.range f).Finite := by
    refine (R.roots.toFinset.finite_toSet).subset ?_
    rintro z ⟨n, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR]
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
    have hcos : Real.cos (Real.arccos ((n + 1 : ℕ) : ℝ)⁻¹) = ((n + 1 : ℕ) : ℝ)⁻¹ :=
      Real.cos_arccos (by linarith) hle
    have hev := h (Real.arccos ((n + 1 : ℕ) : ℝ)⁻¹)
    rw [hcos] at hev
    exact hev
  have hinj : Function.Injective f := by
    intro a b hab
    have hR' : ((a + 1 : ℕ) : ℝ)⁻¹ = ((b + 1 : ℕ) : ℝ)⁻¹ := Complex.ofReal_injective hab
    have hinv : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := inv_injective hR'
    have hnat : a + 1 = b + 1 := by exact_mod_cast hinv
    omega
  exact (Set.infinite_range_of_injective hinj) hfin

private lemma star_exp_I_mul_ofReal (ψ : ℝ) :
    star (Complex.exp (Complex.I * (ψ : ℂ))) = Complex.exp (-(Complex.I * (ψ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

private lemma map_conj_involutive (P : ℂ[X]) :
    (P.map (starRingEnd ℂ)).map (starRingEnd ℂ) = P := by
  ext k
  simp [Polynomial.coeff_map]

private lemma mul_wx_step_qspPolyMatrix (P Q : ℂ[X]) (ψ x : ℝ) :
    expPauliZ ψ * expPauliX x * qspPolyMatrix P Q x =
      qspPolyMatrix
        (Polynomial.C (Complex.exp (Complex.I * ↑ψ)) *
          (Polynomial.X * P - (1 - Polynomial.X ^ 2) * Q.map (starRingEnd ℂ)))
        (Polynomial.C (Complex.exp (Complex.I * ↑ψ)) *
          (Polynomial.X * Q + P.map (starRingEnd ℂ))) x := by
  have hsin2 : ((Real.sin x : ℂ) ^ 2) = 1 - (Real.cos x : ℂ) ^ 2 := by
    exact_mod_cast Real.sin_sq x
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h00 := (qspPolyMatrix_entries P Q x).1
  have h01 := (qspPolyMatrix_entries P Q x).2.1
  have h10 := (qspPolyMatrix_entries P Q x).2.2.1
  have h11 := (qspPolyMatrix_entries P Q x).2.2.2
  have hr := qspPolyMatrix_entries
    (Polynomial.C (Complex.exp (Complex.I * ↑ψ)) *
      (Polynomial.X * P - (1 - Polynomial.X ^ 2) * Q.map (starRingEnd ℂ)))
    (Polynomial.C (Complex.exp (Complex.I * ↑ψ)) *
      (Polynomial.X * Q + P.map (starRingEnd ℂ))) x
  ext i j
  fin_cases i <;> fin_cases j
  · change (expPauliZ ψ * expPauliX x * qspPolyMatrix P Q x) 0 0 = qspPolyMatrix _ _ x 0 0
    rw [hr.1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h00, h10, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination Complex.exp (Complex.I * ↑ψ) *
      (Q.map (starRingEnd ℂ)).eval ↑(Real.cos x) * (Real.sin x : ℂ) ^ 2 * hI2 -
      Complex.exp (Complex.I * ↑ψ) * (Q.map (starRingEnd ℂ)).eval ↑(Real.cos x) * hsin2
  · change (expPauliZ ψ * expPauliX x * qspPolyMatrix P Q x) 0 1 = qspPolyMatrix _ _ x 0 1
    rw [hr.2.1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h01, h11, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · change (expPauliZ ψ * expPauliX x * qspPolyMatrix P Q x) 1 0 = qspPolyMatrix _ _ x 1 0
    rw [hr.2.2.1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h00, h10, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_X,
      map_conj_involutive, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, ← Complex.star_def, star_exp_I_mul_ofReal]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · change (expPauliZ ψ * expPauliX x * qspPolyMatrix P Q x) 1 1 = qspPolyMatrix _ _ x 1 1
    rw [hr.2.2.2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h01, h11, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_pow, map_conj_involutive, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, ← Complex.star_def, star_exp_I_mul_ofReal]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination Complex.exp (-(Complex.I * ↑ψ)) *
      Q.eval ↑(Real.cos x) * (Real.sin x : ℂ) ^ 2 * hI2 -
      Complex.exp (-(Complex.I * ↑ψ)) * Q.eval ↑(Real.cos x) * hsin2

private lemma mul_wx_inv_step_qspPolyMatrix (P Q : ℂ[X]) (ψ x : ℝ) :
    expPauliX (-x) * expPauliZ (-ψ) * qspPolyMatrix P Q x =
      qspPolyMatrix
        (Polynomial.C (Complex.exp (-(Complex.I * ↑ψ))) * (Polynomial.X * P) +
          Polynomial.C (Complex.exp (Complex.I * ↑ψ)) *
            ((1 - Polynomial.X ^ 2) * Q.map (starRingEnd ℂ)))
        (Polynomial.C (Complex.exp (-(Complex.I * ↑ψ))) * (Polynomial.X * Q) -
          Polynomial.C (Complex.exp (Complex.I * ↑ψ)) * P.map (starRingEnd ℂ)) x := by
  have hsin2 : ((Real.sin x : ℂ) ^ 2) = 1 - (Real.cos x : ℂ) ^ 2 := by
    exact_mod_cast Real.sin_sq x
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h00 := (qspPolyMatrix_entries P Q x).1
  have h01 := (qspPolyMatrix_entries P Q x).2.1
  have h10 := (qspPolyMatrix_entries P Q x).2.2.1
  have h11 := (qspPolyMatrix_entries P Q x).2.2.2
  have hstar_neg : star (Complex.exp (-(Complex.I * (ψ : ℂ)))) =
      Complex.exp (Complex.I * (ψ : ℂ)) := by
    rw [← star_exp_I_mul_ofReal, star_star]
  have hr := qspPolyMatrix_entries
    (Polynomial.C (Complex.exp (-(Complex.I * ↑ψ))) * (Polynomial.X * P) +
      Polynomial.C (Complex.exp (Complex.I * ↑ψ)) *
        ((1 - Polynomial.X ^ 2) * Q.map (starRingEnd ℂ)))
    (Polynomial.C (Complex.exp (-(Complex.I * ↑ψ))) * (Polynomial.X * Q) -
      Polynomial.C (Complex.exp (Complex.I * ↑ψ)) * P.map (starRingEnd ℂ)) x
  ext i j
  fin_cases i <;> fin_cases j
  · change (expPauliX (-x) * expPauliZ (-ψ) * qspPolyMatrix P Q x) 0 0 = qspPolyMatrix _ _ x 0 0
    rw [hr.1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h00, h10, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_neg,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination -(Complex.exp (Complex.I * ↑ψ) *
      (Q.map (starRingEnd ℂ)).eval ↑(Real.cos x) * (Real.sin x : ℂ) ^ 2 * hI2) +
      Complex.exp (Complex.I * ↑ψ) * (Q.map (starRingEnd ℂ)).eval ↑(Real.cos x) * hsin2
  · change (expPauliX (-x) * expPauliZ (-ψ) * qspPolyMatrix P Q x) 0 1 = qspPolyMatrix _ _ x 0 1
    rw [hr.2.1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h01, h11, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_neg,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · change (expPauliX (-x) * expPauliZ (-ψ) * qspPolyMatrix P Q x) 1 0 = qspPolyMatrix _ _ x 1 0
    rw [hr.2.2.1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h00, h10, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_neg,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      map_conj_involutive, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← Complex.star_def, star_exp_I_mul_ofReal, hstar_neg]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · change (expPauliX (-x) * expPauliZ (-ψ) * qspPolyMatrix P Q x) 1 1 = qspPolyMatrix _ _ x 1 1
    rw [hr.2.2.2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, expPauliZ_eq, expPauliX_eq, Matrix.of_apply,
      h01, h11, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_neg,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_pow, map_conj_involutive,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, ← Complex.star_def,
      star_exp_I_mul_ofReal, hstar_neg]
    norm_num
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination -(Complex.exp (-(Complex.I * ↑ψ)) *
      Q.eval ↑(Real.cos x) * (Real.sin x : ℂ) ^ 2 * hI2) +
      Complex.exp (-(Complex.I * ↑ψ)) * Q.eval ↑(Real.cos x) * hsin2

/-- Forward polynomial representation (Eq. `eq:poly`, `main.tex:616-620`): every alternating
standard QSP sequence $\mathcal{R}(x, \boldsymbol{\phi})$ has the polynomial matrix form
`qspPolyMatrix B D x`. -/
theorem stdQSPSeq_poly_form (d : ℕ) (φ : Fin (2 * d + 1) → ℝ) :
    ∃ B D : ℂ[X], ∀ x : ℝ, stdQSPSeq x d φ = qspPolyMatrix B D x := by
  let ψ : Fin (2 * d + 1) → ℝ := fun j ↦
    if (j : ℕ) = 0 then φ j
    else if (j : ℕ) % 2 = 1 then φ j - Real.pi / 2
    else φ j + Real.pi / 2
  have hinv : wxToStdAngles d ψ = φ := by
    funext j
    unfold wxToStdAngles
    dsimp only [ψ]
    split_ifs <;> ring
  have hwx : ∀ (n : ℕ) (α : Fin (n + 1) → ℝ),
      ∃ B D : ℂ[X], ∀ x : ℝ, wxQSPSeq x n α = qspPolyMatrix B D x := by
    intro n
    induction n with
    | zero =>
      intro α
      refine ⟨Polynomial.C (Complex.exp (Complex.I * ↑(α 0))), 0, fun x ↦ ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [wxQSPSeq_zero, expPauliZ_eq, qspPolyMatrix, su2Matrix_apply_00, su2Matrix_apply_01,
          su2Matrix_apply_10, su2Matrix_apply_11, star_exp_I_mul_ofReal]
    | succ n ih =>
      intro α
      obtain ⟨B, D, hBD⟩ := ih (fun i ↦ α i.castSucc)
      refine ⟨Polynomial.C (Complex.exp (Complex.I * ↑(α (Fin.last (n + 1))))) *
          (Polynomial.X * B - (1 - Polynomial.X ^ 2) * D.map (starRingEnd ℂ)),
        Polynomial.C (Complex.exp (Complex.I * ↑(α (Fin.last (n + 1))))) *
          (Polynomial.X * D + B.map (starRingEnd ℂ)), fun x ↦ ?_⟩
      rw [wxQSPSeq_succ, hBD x, mul_wx_step_qspPolyMatrix]
  obtain ⟨B, D, hBD⟩ := hwx (2 * d) ψ
  refine ⟨B, D, fun x ↦ ?_⟩
  rw [← hinv, stdQSPSeq_wxToStdAngles, hBD x]

private lemma poly_coeff_eq_zero_of_gt {P : ℂ[X]} {m k : ℕ} (hdeg : P.natDegree ≤ m) (hk : m < k) :
    P.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)

/-- A polynomial whose coefficients vanish strictly above `m` has `natDegree ≤ m`. -/
theorem poly_natDegree_le_of_coeff_eq_zero {P : ℂ[X]} {m : ℕ}
    (h : ∀ k : ℕ, m < k → P.coeff k = 0) : P.natDegree ≤ m := by
  by_contra hlt
  push Not at hlt
  have hne : P ≠ 0 := by
    intro h0; simp [h0] at hlt
  exact Polynomial.leadingCoeff_ne_zero.mpr hne (h P.natDegree hlt)

/-- **Low–Yoder–Chuang polynomial QSP achievability** (canonical $W_X$-QSP, peeling induction):
For any degree $n$ and polynomials $P, Q \in \mathbb{C}[X]$ satisfying the degree, parity, and
unitarity conditions $|P(\cos x)|^2 + \sin^2 x |Q(\cos x)|^2 = 1$, there exists a phase sequence
$\boldsymbol{\psi} \in \mathbb{R}^{n+1}$ such that $W_n(x, \boldsymbol{\psi}) =
\mathrm{qspPolyMatrix}\,P\,Q\,x$ for all $x \in \mathbb{R}$. -/
theorem wxQSP_poly_achievable :
    ∀ (n : ℕ) (P Q : ℂ[X]),
      P.natDegree ≤ n →
      HasPolyParity n P →
      (n = 0 → Q = 0) →
      (1 ≤ n → Q.natDegree ≤ n - 1 ∧ HasPolyParity (n - 1) Q) →
      (∀ x : ℝ, ‖P.eval (Real.cos x : ℂ)‖ ^ 2 +
        Real.sin x ^ 2 * ‖Q.eval (Real.cos x : ℂ)‖ ^ 2 = 1) →
      ∃ ψ : Fin (n + 1) → ℝ, ∀ x : ℝ, wxQSPSeq x n ψ = qspPolyMatrix P Q x := by
  intro n
  induction n with
  | zero =>
    intro P Q hPdeg _ hQ0 _ hunit
    have hQ : Q = 0 := hQ0 rfl
    subst hQ
    have hPconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero hPdeg)
    have hnorm : ‖P.coeff 0‖ = 1 := by
      have hu := hunit 0
      rw [hPconst, Polynomial.eval_C, Polynomial.eval_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero] at hu
      nlinarith [norm_nonneg (P.coeff 0)]
    refine ⟨fun _ ↦ Complex.arg (P.coeff 0), fun x ↦ ?_⟩
    have hexp : Complex.exp (Complex.I * ↑(Complex.arg (P.coeff 0))) = P.coeff 0 := by
      have harg := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
      rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at harg
      exact harg
    have hexp_neg : Complex.exp (-(Complex.I * ↑(Complex.arg (P.coeff 0)))) = star (P.coeff 0) := by
      rw [← star_exp_I_mul_ofReal, hexp]
    ext i j
    fin_cases i <;> fin_cases j
    · change wxQSPSeq x 0 _ 0 0 = qspPolyMatrix P 0 x 0 0
      rw [wxQSPSeq_zero, expPauliZ_eq, (qspPolyMatrix_entries P 0 x).1]
      simp only [Matrix.of_apply, and_self, ↓reduceIte, hexp]
      conv_rhs => rw [hPconst, Polynomial.eval_C]
    · change wxQSPSeq x 0 _ 0 1 = qspPolyMatrix P 0 x 0 1
      rw [wxQSPSeq_zero, expPauliZ_eq, (qspPolyMatrix_entries P 0 x).2.1]
      simp [Matrix.of_apply]
    · change wxQSPSeq x 0 _ 1 0 = qspPolyMatrix P 0 x 1 0
      rw [wxQSPSeq_zero, expPauliZ_eq, (qspPolyMatrix_entries P 0 x).2.2.1]
      simp [Matrix.of_apply]
    · change wxQSPSeq x 0 _ 1 1 = qspPolyMatrix P 0 x 1 1
      rw [wxQSPSeq_zero, expPauliZ_eq, (qspPolyMatrix_entries P 0 x).2.2.2]
      simp only [Matrix.of_apply, one_ne_zero, and_self, ↓reduceIte, hexp_neg]
      conv_rhs => rw [hPconst, Polynomial.map_C, Polynomial.eval_C]
      rfl
  | succ n ih =>
    intro P Q hPdeg hPpar _ hQcond hunit
    obtain ⟨hQdeg, hQpar⟩ := hQcond (Nat.succ_pos n)
    simp only [Nat.add_sub_cancel] at hQdeg hQpar
    let Pstar : ℂ[X] := P.map (starRingEnd ℂ)
    let Qstar : ℂ[X] := Q.map (starRingEnd ℂ)
    let R : ℂ[X] := P * Pstar + (1 - Polynomial.X ^ 2) * (Q * Qstar) - 1
    have hR0 : R = 0 := by
      refine poly_eq_zero_of_eval_cos_eq_zero fun x ↦ ?_
      have hnormP : P.eval (Real.cos x : ℂ) * Pstar.eval (Real.cos x : ℂ) =
          ((‖P.eval (Real.cos x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← star_eval_ofReal, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnormQ : Q.eval (Real.cos x : ℂ) * Qstar.eval (Real.cos x : ℂ) =
          ((‖Q.eval (Real.cos x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← star_eval_ofReal, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsin2 : (1 : ℂ) - (Real.cos x : ℂ) ^ 2 = ((Real.sin x ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast (Real.sin_sq x).symm
      have huC : ((‖P.eval (Real.cos x : ℂ)‖ ^ 2 : ℝ) : ℂ) +
          ((Real.sin x ^ 2 : ℝ) : ℂ) * ((‖Q.eval (Real.cos x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast hunit x
      simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, hnormP, hnormQ, hsin2]
      linear_combination huC
    have hPstar_deg : Pstar.natDegree ≤ n + 1 := Polynomial.natDegree_map_le.trans hPdeg
    have hQstar_deg : Qstar.natDegree ≤ n := Polynomial.natDegree_map_le.trans hQdeg
    have hcoeff_PP : (P * Pstar).coeff (2 * (n + 1)) =
        P.coeff (n + 1) * star (P.coeff (n + 1)) := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single (n + 1)]
      · simp [Pstar, Polynomial.coeff_map, show 2 * (n + 1) - (n + 1) = n + 1 by omega]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        by_cases hlt : k < n + 1
        · rw [poly_coeff_eq_zero_of_gt hPstar_deg (by omega), mul_zero]
        · rw [poly_coeff_eq_zero_of_gt hPdeg (by omega), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hcoeff_QQ_top : (Q * Qstar).coeff (2 * (n + 1)) = 0 := by
      have hdegQQ : (Q * Qstar).natDegree ≤ 2 * n :=
        Polynomial.natDegree_mul_le.trans (by omega)
      exact poly_coeff_eq_zero_of_gt hdegQQ (by omega)
    have hcoeff_QQ_mid : (Q * Qstar).coeff (2 * n) = Q.coeff n * star (Q.coeff n) := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_eq_single n]
      · simp [Qstar, Polynomial.coeff_map, show 2 * n - n = n by omega]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        by_cases hlt : k < n
        · rw [poly_coeff_eq_zero_of_gt hQstar_deg (by omega), mul_zero]
        · rw [poly_coeff_eq_zero_of_gt hQdeg (by omega), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hlead_eq : ‖P.coeff (n + 1)‖ = ‖Q.coeff n‖ := by
      have hc := congr_arg (fun f : ℂ[X] ↦ f.coeff (2 * (n + 1))) hR0
      simp only [R, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add,
        sub_mul, one_mul, Polynomial.coeff_one, show 2 * (n + 1) ≠ 0 by omega, ↓reduceIte,
        hcoeff_PP, hcoeff_QQ_top, Polynomial.coeff_X_pow_mul', show 2 ≤ 2 * (n + 1) by omega,
        show 2 * (n + 1) - 2 = 2 * n by omega, hcoeff_QQ_mid, zero_sub, sub_zero] at hc
      have h1 : P.coeff (n + 1) * star (P.coeff (n + 1)) = ((‖P.coeff (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : Q.coeff n * star (Q.coeff n) = ((‖Q.coeff n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, h2] at hc
      have hsq : ‖P.coeff (n + 1)‖ ^ 2 = ‖Q.coeff n‖ ^ 2 := by
        have hsub : ((‖P.coeff (n + 1)‖ ^ 2 - ‖Q.coeff n‖ ^ 2 : ℝ) : ℂ) = 0 := by
          push_cast at hc ⊢
          linear_combination hc
        exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsub)
      nlinarith [norm_nonneg (P.coeff (n + 1)), norm_nonneg (Q.coeff n)]
    let ψ : ℝ :=
      if Q.coeff n = 0 then 0
      else Complex.arg (P.coeff (n + 1) / star (Q.coeff n)) / 2
    have hcancel_pq : Complex.exp (-(Complex.I * ↑ψ)) * P.coeff (n + 1) =
        Complex.exp (Complex.I * ↑ψ) * star (Q.coeff n) := by
      by_cases hq0 : Q.coeff n = 0
      · have hp0 : P.coeff (n + 1) = 0 := norm_eq_zero.mp (by rw [hlead_eq, hq0, norm_zero])
        simp [hp0, hq0]
      · have hqstar : star (Q.coeff n) ≠ 0 := star_ne_zero.mpr hq0
        have hratio_norm : ‖P.coeff (n + 1) / star (Q.coeff n)‖ = 1 := by
          rw [norm_div, norm_star, hlead_eq, div_self (norm_ne_zero_iff.mpr hq0)]
        have hψ : ψ = Complex.arg (P.coeff (n + 1) / star (Q.coeff n)) / 2 := by
          simp [ψ, hq0]
        have h2ψ :
            Complex.exp (Complex.I * (2 * (ψ : ℂ))) = P.coeff (n + 1) / star (Q.coeff n) := by
          rw [hψ]
          have harg := Complex.norm_mul_exp_arg_mul_I (P.coeff (n + 1) / star (Q.coeff n))
          rw [hratio_norm, Complex.ofReal_one, one_mul] at harg
          convert harg using 1
          congr 1; push_cast; ring
        have hsplit : Complex.exp (Complex.I * (2 * (ψ : ℂ))) =
            Complex.exp (Complex.I * ↑ψ) / Complex.exp (-(Complex.I * ↑ψ)) := by
          rw [div_eq_mul_inv, ← Complex.exp_neg, neg_neg, ← Complex.exp_add]
          congr 1; ring
        rw [hsplit] at h2ψ
        have hne_exp : Complex.exp (-(Complex.I * ↑ψ)) ≠ 0 := Complex.exp_ne_zero _
        have hcross := (div_eq_div_iff hne_exp hqstar).mp h2ψ
        linear_combination -hcross
    have hcancel_qp : Complex.exp (-(Complex.I * ↑ψ)) * Q.coeff n =
        Complex.exp (Complex.I * ↑ψ) * star (P.coeff (n + 1)) := by
      have hc := congr_arg star hcancel_pq
      simp only [star_mul, star_star, star_exp_I_mul_ofReal] at hc
      have hstar_neg : star (Complex.exp (-(Complex.I * (ψ : ℂ)))) =
          Complex.exp (Complex.I * (ψ : ℂ)) := by
        rw [← star_exp_I_mul_ofReal, star_star]
      rw [hstar_neg] at hc
      linear_combination -hc
    let Pnext : ℂ[X] :=
      Polynomial.C (Complex.exp (-(Complex.I * ↑ψ))) * (Polynomial.X * P) +
        Polynomial.C (Complex.exp (Complex.I * ↑ψ)) * ((1 - Polynomial.X ^ 2) * Qstar)
    let Qnext : ℂ[X] :=
      Polynomial.C (Complex.exp (-(Complex.I * ↑ψ))) * (Polynomial.X * Q) -
        Polynomial.C (Complex.exp (Complex.I * ↑ψ)) * Pstar
    have hPnext_coeff : ∀ k : ℕ,
        Pnext.coeff k =
          Complex.exp (-(Complex.I * ↑ψ)) * (if k = 0 then 0 else P.coeff (k - 1)) +
          Complex.exp (Complex.I * ↑ψ) *
            (star (Q.coeff k) - if 2 ≤ k then star (Q.coeff (k - 2)) else 0) := by
      intro k
      simp only [Pnext, Qstar, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
        Polynomial.coeff_map, ← Complex.star_def]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    have hQnext_coeff : ∀ k : ℕ,
        Qnext.coeff k =
          Complex.exp (-(Complex.I * ↑ψ)) * (if k = 0 then 0 else Q.coeff (k - 1)) -
          Complex.exp (Complex.I * ↑ψ) * star (P.coeff k) := by
      intro k
      simp only [Qnext, Pstar, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        ← Complex.star_def]
      cases k with
      | zero => simp
      | succ k' => simp [Polynomial.coeff_X_mul]
    have hPnext_par : HasPolyParity n Pnext := by
      intro k hk
      rw [hPnext_coeff k]
      have hQ0 : Q.coeff k = 0 := hQpar k hk
      have hP0 : (if k = 0 then 0 else P.coeff (k - 1)) = 0 := by
        split_ifs with hk0
        · rfl
        · exact hPpar (k - 1) (by omega)
      have hQ2 : (if 2 ≤ k then star (Q.coeff (k - 2)) else 0) = 0 := by
        split_ifs with hk2
        · rw [hQpar (k - 2) (by omega), star_zero]
        · rfl
      rw [hQ0, hP0, hQ2]; simp
    have hPnext_deg : Pnext.natDegree ≤ n := by
      refine poly_natDegree_le_of_coeff_eq_zero fun k hk ↦ ?_
      rw [hPnext_coeff k]
      have hQk : Q.coeff k = 0 := poly_coeff_eq_zero_of_gt hQdeg hk
      by_cases hk1 : k = n + 1
      · subst hk1
        have hP0 : P.coeff n = 0 := hPpar n (by omega)
        have hQ2 : (if 2 ≤ n + 1 then star (Q.coeff (n + 1 - 2)) else 0) = 0 := by
          split_ifs with h2
          · rw [hQpar (n + 1 - 2) (by omega), star_zero]
          · rfl
        rw [hQk, hQ2]
        simp [hP0]
      · by_cases hk2 : k = n + 2
        · subst hk2
          simp only [show n + 2 ≠ 0 by omega, show 2 ≤ n + 2 by omega, ↓reduceIte,
            show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, hQk, star_zero,
            zero_sub, mul_neg]
          linear_combination hcancel_pq
        · have hPk : P.coeff (k - 1) = 0 := poly_coeff_eq_zero_of_gt hPdeg (by omega)
          have hQk2 : Q.coeff (k - 2) = 0 := poly_coeff_eq_zero_of_gt hQdeg (by omega)
          simp [hQk, hPk, hQk2]
    have hQnext_zero : n = 0 → Qnext = 0 := by
      intro hn0
      subst hn0
      ext k
      rw [Polynomial.coeff_zero, hQnext_coeff k]
      by_cases hk0 : k = 0
      · subst hk0
        have hp0 : P.coeff 0 = 0 := hPpar 0 (by omega)
        simp [hp0]
      · by_cases hk1 : k = 1
        · subst hk1
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show 1 - 1 = 0 by omega]
          linear_combination hcancel_qp
        · have hQk : Q.coeff (k - 1) = 0 := poly_coeff_eq_zero_of_gt hQdeg (by omega)
          have hPk : P.coeff k = 0 := poly_coeff_eq_zero_of_gt hPdeg (by omega)
          simp [hQk, hPk]
    have hQnext_cond : 1 ≤ n → Qnext.natDegree ≤ n - 1 ∧ HasPolyParity (n - 1) Qnext := by
      intro hn1
      refine ⟨poly_natDegree_le_of_coeff_eq_zero fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [hQnext_coeff k]
        by_cases hkn : k = n
        · subst k
          have hPk : P.coeff n = 0 := hPpar n (by omega)
          have hQk : Q.coeff (n - 1) = 0 := hQpar (n - 1) (by omega)
          simp [hPk, hQk]
        · by_cases hkn1 : k = n + 1
          · subst hkn1
            simp only [show n + 1 ≠ 0 by omega, ↓reduceIte, show n + 1 - 1 = n by omega]
            linear_combination hcancel_qp
          · have hQk : Q.coeff (k - 1) = 0 := poly_coeff_eq_zero_of_gt hQdeg (by omega)
            have hPk : P.coeff k = 0 := poly_coeff_eq_zero_of_gt hPdeg (by omega)
            simp [hQk, hPk]
      · rw [hQnext_coeff k]
        have hPk : P.coeff k = 0 := hPpar k (by omega)
        have hQ0 : (if k = 0 then 0 else Q.coeff (k - 1)) = 0 := by
          split_ifs with hk0
          · rfl
          · exact hQpar (k - 1) (by omega)
        rw [hPk, hQ0]; simp
    have hunit_next : ∀ x : ℝ,
        ‖Pnext.eval (Real.cos x : ℂ)‖ ^ 2 +
          Real.sin x ^ 2 * ‖Qnext.eval (Real.cos x : ℂ)‖ ^ 2 = 1 := by
      intro x
      have hPQ_su2 : qspPolyMatrix P Q x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
        unfold qspPolyMatrix
        rw [su2Matrix_mem_specialUnitaryGroup_iff]
        have hnorm : ‖Complex.I * (Real.sin x : ℂ) * Q.eval (Real.cos x : ℂ)‖ ^ 2 =
            Real.sin x ^ 2 * ‖Q.eval (Real.cos x : ℂ)‖ ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs]
        rw [hnorm]
        exact hunit x
      have hnext_su2 : qspPolyMatrix Pnext Qnext x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
        rw [← mul_wx_inv_step_qspPolyMatrix P Q ψ x]
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (expPauliX_mem_specialUnitaryGroup (-x))
          (expPauliZ_mem_specialUnitaryGroup (-ψ))) hPQ_su2
      unfold qspPolyMatrix at hnext_su2
      rw [su2Matrix_mem_specialUnitaryGroup_iff] at hnext_su2
      have hnorm : ‖Complex.I * (Real.sin x : ℂ) * Qnext.eval (Real.cos x : ℂ)‖ ^ 2 =
          Real.sin x ^ 2 * ‖Qnext.eval (Real.cos x : ℂ)‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      rwa [hnorm] at hnext_su2
    obtain ⟨ψprev, hψprev⟩ :=
      ih Pnext Qnext hPnext_deg hPnext_par hQnext_zero hQnext_cond hunit_next
    let ψfull : Fin (n + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) ψprev ψ
    refine ⟨ψfull, fun x ↦ ?_⟩
    have hcast : (fun i : Fin (n + 1) ↦ ψfull i.castSucc) = ψprev := by
      funext i; simp [ψfull, Fin.snoc_castSucc]
    have hlast : ψfull (Fin.last (n + 1)) = ψ := by
      simp [ψfull, Fin.snoc_last]
    rw [wxQSPSeq_succ, hlast, hcast, hψprev x, ← mul_wx_inv_step_qspPolyMatrix P Q ψ x]
    have hXcancel : expPauliX x * expPauliX (-x) = 1 := by
      rw [expPauliX_neg]
      exact Matrix.mem_unitaryGroup_iff.mp
        (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliX_mem_specialUnitaryGroup x))
    have hZcancel : expPauliZ ψ * expPauliZ (-ψ) = 1 := by
      rw [← expPauliZ_add, add_neg_cancel, expPauliZ_zero]
    calc expPauliZ ψ * expPauliX x * (expPauliX (-x) * expPauliZ (-ψ) * qspPolyMatrix P Q x)
        = expPauliZ ψ * ((expPauliX x * expPauliX (-x)) * expPauliZ (-ψ)) *
            qspPolyMatrix P Q x := by simp only [Matrix.mul_assoc]
      _ = (expPauliZ ψ * expPauliZ (-ψ)) * qspPolyMatrix P Q x := by
            rw [hXcancel, Matrix.one_mul, Matrix.mul_assoc]
      _ = qspPolyMatrix P Q x := by rw [hZcancel, Matrix.one_mul]

end Papers.arxiv_2206_02826
