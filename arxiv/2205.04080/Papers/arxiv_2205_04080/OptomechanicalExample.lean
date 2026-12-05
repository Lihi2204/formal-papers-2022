module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.ControlConcepts

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Opto-Mechanical QMFS and Back-Action Evasion Example

Formalizes Subsection 6.2 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a
tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms: the quadrature rewriting of the
three-mode opto-mechanical interaction Hamiltonian, the bosonic and real quadrature SLH models, the
explicit orthogonal blockwise-symplectic Kalman canonical transformation, the isolated quantum
mechanics-free subsystem (QMFS) $\{q_+, p_-\}$, and both back-action evasion (BAE) measurement
identities for all $\kappa \ge 0$.

## Main declarations
- `optoInteractionH`, `optoInteractionHQuad`, `optoInteractionH_eq_quad`,
  `optoInteractionH_eq_phi`, `optoInteractionH_eq_zero_phi`,
  `optoInteractionH_neg_phase_ne_quad`.
- `optoMechSLH`, `sysB_optoMechSLH`, `sysA_optoMechSLH`.
- `optoBogoliubovT`, `optoBogoliubovTPerm`, `optoBogoliubovTPerm_isBogoliubov`,
  `optoPi`, `optoTildeV`, `optoRealT`, `optoRealT_transpose_mul_self`,
  `optoRealT_mul_transpose_self`, `optoRealT_isBlockwiseSymplectic`.
- `optoQuadAbar`, `optoQuadBbar`, `optoQuadCbar`, `optoRealT_kalman_A_B_C`,
  `optoRealT_kalman_zero_damping`.
- `isQuadratureQMFS_opto_qp_pm`, `isBAEMeasurement_opto_pIn_qOut`,
  `isBAEMeasurement_opto_qIn_pOut`.

## Source correspondence
- Subsection 6.2, Eqs. `dec27-1`–`dec27-5` (lines 2291–2346): `optoInteractionH`,
  `optoInteractionHQuad`, `optoInteractionH_eq_quad`, `optoInteractionH_eq_phi`,
  `optoInteractionH_eq_zero_phi`, `optoInteractionH_neg_phase_ne_quad`.
- Subsection 6.2, Eqs. `dec28-1`–`dec29-2` (lines 2356–2400): `optoMechSLH`, `sysB_optoMechSLH`,
  `sysA_optoMechSLH`.
- Subsection 6.2, Eqs. `dec29-6`–`dec29-12` (lines 2486–2603): `optoBogoliubovT`,
  `optoBogoliubovTPerm`, `optoBogoliubovTPerm_isBogoliubov`, `optoPi`, `optoTildeV`, `optoRealT`,
  `optoRealT_transpose_mul_self`, `optoRealT_mul_transpose_self`,
  `optoRealT_isBlockwiseSymplectic`, `optoQuadAbar`, `optoQuadBbar`, `optoQuadCbar`,
  `optoRealT_kalman_A_B_C`, `optoRealT_kalman_zero_damping`, `isQuadratureQMFS_opto_qp_pm`,
  `isBAEMeasurement_opto_pIn_qOut`, `isBAEMeasurement_opto_qIn_pOut`.

## Formalization notes
- Subsection 6.2 (`arXiv:2205.04080v1`, line 2304): defines $G_{j\pm} = G e^{-\imath\theta_{j\pm}}$
  with $\theta_{j\pm} \in \mathbb{C}$, which flips the phase sign $\theta \mapsto -\theta$ (and
  fails Hermiticity when $\theta_{j\pm} \notin \mathbb{R}$) relative to Eqs. `dec27-2`, `dec27-3_b`,
  and `dec27-4` (`optoInteractionH_neg_phase_ne_quad`). With $G_{j\pm} = G e^{+\imath\theta_{j\pm}}$
  and $\theta_{j\pm} \in \mathbb{R}$, Eqs. `dec27-2`–`dec27-5` hold verbatim
  (`optoInteractionH_eq_quad`, `optoInteractionH_eq_phi`, `optoInteractionH_eq_zero_phi`).
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix
open scoped Matrix

private lemma map_ofReal_inj_opto {m n : Type*} :
    Function.Injective (fun M : Matrix m n ℝ ↦ M.map Complex.ofReal) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)
private lemma map_ofReal_pow_opto {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (k : ℕ) : (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, map_ofReal_mul, ih, pow_succ]
private lemma inv_sqrt2_mul_self_real : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
private lemma inv_sqrt2_sq_complex :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  have h := congrArg Complex.ofReal inv_sqrt2_mul_self_real; push_cast at h ⊢; exact h
private lemma inv_sqrt2_mul_two_real : (Real.sqrt 2 : ℝ)⁻¹ * 2 = Real.sqrt 2 := by
  rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)),
    Real.mul_self_sqrt (by norm_num)]

/-! ### Phase-Dependent Opto-Mechanical Interaction Hamiltonian Identities -/
section InteractionHamiltonian
variable {R : Type*} [Ring R] [Algebra ℂ R]
/-- Opto-mechanical interaction Hamiltonian with couplings $G_{j\pm} = G e^{\imath \theta_{j\pm}}$
($\theta_{j\pm} \in \mathbb{R}$). -/
noncomputable def optoInteractionH (G θ₁m θ₁p θ₂m θ₂p : ℝ) (a₁ a₁s a₂ a₂s a₃ a₃s : R) : R :=
  ((G : ℂ) • ((Complex.exp (Complex.I * θ₁m) • a₁ + Complex.exp (Complex.I * θ₁p) • a₁s) * a₃s +
    (Complex.exp (-Complex.I * θ₁m) • a₁s + Complex.exp (-Complex.I * θ₁p) • a₁) * a₃)) +
  ((G : ℂ) • ((Complex.exp (Complex.I * θ₂m) • a₂ + Complex.exp (Complex.I * θ₂p) • a₂s) * a₃s +
    (Complex.exp (-Complex.I * θ₂m) • a₂s + Complex.exp (-Complex.I * θ₂p) • a₂) * a₃))
/-- Quadrature-form opto-mechanical interaction Hamiltonian with coefficients $A_\pm, B_\pm$. -/
noncomputable def optoInteractionHQuad (G θ₁m θ₁p θ₂m θ₂p : ℝ) (a₁ a₁s a₂ a₂s a₃ a₃s : R) : R :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let q₁ := s2⁻¹ • (a₁s + a₁); let q₂ := s2⁻¹ • (a₂s + a₂)
  let p₁ := (Complex.I * s2⁻¹) • (a₁s - a₁); let p₂ := (Complex.I * s2⁻¹) • (a₂s - a₂)
  let qm := s2⁻¹ • (q₁ - q₂); let qp := s2⁻¹ • (q₁ + q₂)
  let pm := s2⁻¹ • (p₁ - p₂); let pp := s2⁻¹ • (p₁ + p₂)
  let e1m := Complex.exp (-Complex.I * θ₁m); let e1p := Complex.exp (-Complex.I * θ₁p)
  let e2m := Complex.exp (-Complex.I * θ₂m); let e2p := Complex.exp (-Complex.I * θ₂p)
  let e1ms := Complex.exp (Complex.I * θ₁m); let e1ps := Complex.exp (Complex.I * θ₁p)
  let e2ms := Complex.exp (Complex.I * θ₂m); let e2ps := Complex.exp (Complex.I * θ₂p)
  let Am := e1m + e1p - e2m - e2p; let Ap := e1m + e1p + e2m + e2p
  let Bm := Complex.I * (-e1m + e1p + e2m - e2p); let Bp := Complex.I * (-e1m + e1p - e2m + e2p)
  let Ams := e1ms + e1ps - e2ms - e2ps; let Aps := e1ms + e1ps + e2ms + e2ps
  let Bms := -Complex.I * (-e1ms + e1ps + e2ms - e2ps)
  let Bps := -Complex.I * (-e1ms + e1ps - e2ms + e2ps)
  ((G / 2 : ℝ) : ℂ) • (a₃ * (Am • qm + Ap • qp + Bm • pm + Bp • pp)) +
    ((G / 2 : ℝ) : ℂ) • (a₃s * (Ams • qm + Aps • qp + Bms • pm + Bps • pp))
private lemma quad_combo_expand (e1m e1p e2m e2p : ℂ) (a₁ a₁s a₂ a₂s : R) :
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let q₁ := s2⁻¹ • (a₁s + a₁); let q₂ := s2⁻¹ • (a₂s + a₂)
    let p₁ := (Complex.I * s2⁻¹) • (a₁s - a₁); let p₂ := (Complex.I * s2⁻¹) • (a₂s - a₂)
    let qm := s2⁻¹ • (q₁ - q₂); let qp := s2⁻¹ • (q₁ + q₂)
    let pm := s2⁻¹ • (p₁ - p₂); let pp := s2⁻¹ • (p₁ + p₂)
    ((1 / 2 : ℂ) • ((e1m + e1p - e2m - e2p) • qm + (e1m + e1p + e2m + e2p) • qp +
      (Complex.I * (-e1m + e1p + e2m - e2p)) • pm +
      (Complex.I * (-e1m + e1p - e2m + e2p)) • pp)) =
      e1m • a₁s + e1p • a₁ + e2m • a₂s + e2p • a₂ := by
  intro s2 q₁ q₂ p₁ p₂ qm qp pm pp
  have hs2 : s2⁻¹ * s2⁻¹ = 1 / 2 := inv_sqrt2_sq_complex
  have hsI : s2⁻¹ * (Complex.I * s2⁻¹) = Complex.I / 2 := by
    rw [← mul_assoc, mul_comm s2⁻¹, mul_assoc, hs2, mul_one_div]
  have hq : ∀ c₁ c₂ : ℂ, c₁ • qm + c₂ • qp =
      ((c₁ + c₂) / 2) • (a₁s + a₁) + ((c₂ - c₁) / 2) • (a₂s + a₂) := fun c₁ c₂ ↦ by
    simp only [qm, qp, q₁, q₂, smul_add, smul_sub, smul_smul, hs2]
    rw [show c₁ * (1 / 2 : ℂ) = c₁ / 2 by ring, show c₂ * (1 / 2 : ℂ) = c₂ / 2 by ring]; module
  have hp : ∀ c₁ c₂ : ℂ, c₁ • pm + c₂ • pp =
      ((c₁ + c₂) * (Complex.I / 2)) • (a₁s - a₁) +
        ((c₂ - c₁) * (Complex.I / 2)) • (a₂s - a₂) := fun c₁ c₂ ↦ by
    simp only [pm, pp, p₁, p₂, smul_add, smul_sub, smul_smul, hsI]; module
  rw [add_assoc ((e1m + e1p - e2m - e2p) • qm + _), hq, hp]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [show (e1m + e1p - e2m - e2p + (e1m + e1p + e2m + e2p)) / 2 = e1m + e1p by ring,
    show (e1m + e1p + e2m + e2p - (e1m + e1p - e2m - e2p)) / 2 = e2m + e2p by ring,
    show (Complex.I * (-e1m + e1p + e2m - e2p) + Complex.I * (-e1m + e1p - e2m + e2p)) *
      (Complex.I / 2) = e1m - e1p by linear_combination (-e1m + e1p) * hI2,
    show (Complex.I * (-e1m + e1p - e2m + e2p) - Complex.I * (-e1m + e1p + e2m - e2p)) *
      (Complex.I / 2) = e2m - e2p by linear_combination (-e2m + e2p) * hI2]; module

/-- Equivalence of the bosonic and quadrature forms of the opto-mechanical interaction Hamiltonian
when $a_3, a_3^*$ commute with $a_1, a_1^*, a_2, a_2^*$. -/
theorem optoInteractionH_eq_quad (G θ₁m θ₁p θ₂m θ₂p : ℝ) (a₁ a₁s a₂ a₂s a₃ a₃s : R)
    (hc31 : Commute a₃ a₁) (hc31s : Commute a₃ a₁s) (hc32 : Commute a₃ a₂)
    (hc32s : Commute a₃ a₂s) (hc3s1 : Commute a₃s a₁) (hc3s1s : Commute a₃s a₁s)
    (hc3s2 : Commute a₃s a₂) (hc3s2s : Commute a₃s a₂s) :
    optoInteractionH G θ₁m θ₁p θ₂m θ₂p a₁ a₁s a₂ a₂s a₃ a₃s =
      optoInteractionHQuad G θ₁m θ₁p θ₂m θ₂p a₁ a₁s a₂ a₂s a₃ a₃s := by
  unfold optoInteractionHQuad optoInteractionH; dsimp only
  have h1 := quad_combo_expand (Complex.exp (-Complex.I * θ₁m)) (Complex.exp (-Complex.I * θ₁p))
    (Complex.exp (-Complex.I * θ₂m)) (Complex.exp (-Complex.I * θ₂p)) a₁ a₁s a₂ a₂s
  have h2 := quad_combo_expand (Complex.exp (Complex.I * θ₁p)) (Complex.exp (Complex.I * θ₁m))
    (Complex.exp (Complex.I * θ₂p)) (Complex.exp (Complex.I * θ₂m)) a₁ a₁s a₂ a₂s
  dsimp only at h1 h2
  rw [show ((G / 2 : ℝ) : ℂ) = (G : ℂ) * (1 / 2 : ℂ) by push_cast; ring,
    ← smul_smul (G : ℂ) (1 / 2 : ℂ), ← smul_smul (G : ℂ) (1 / 2 : ℂ),
    ← Algebra.mul_smul_comm (1 / 2 : ℂ) a₃, ← Algebra.mul_smul_comm (1 / 2 : ℂ) a₃s, h1,
    show Complex.exp (Complex.I * ↑θ₁m) + Complex.exp (Complex.I * ↑θ₁p) -
        Complex.exp (Complex.I * ↑θ₂m) - Complex.exp (Complex.I * ↑θ₂p) =
      Complex.exp (Complex.I * ↑θ₁p) + Complex.exp (Complex.I * ↑θ₁m) -
        Complex.exp (Complex.I * ↑θ₂p) - Complex.exp (Complex.I * ↑θ₂m) by ring,
    show Complex.exp (Complex.I * ↑θ₁m) + Complex.exp (Complex.I * ↑θ₁p) +
        Complex.exp (Complex.I * ↑θ₂m) + Complex.exp (Complex.I * ↑θ₂p) =
      Complex.exp (Complex.I * ↑θ₁p) + Complex.exp (Complex.I * ↑θ₁m) +
        Complex.exp (Complex.I * ↑θ₂p) + Complex.exp (Complex.I * ↑θ₂m) by ring,
    show -Complex.I * (-Complex.exp (Complex.I * ↑θ₁m) + Complex.exp (Complex.I * ↑θ₁p) +
        Complex.exp (Complex.I * ↑θ₂m) - Complex.exp (Complex.I * ↑θ₂p)) =
      Complex.I * (-Complex.exp (Complex.I * ↑θ₁p) + Complex.exp (Complex.I * ↑θ₁m) +
        Complex.exp (Complex.I * ↑θ₂p) - Complex.exp (Complex.I * ↑θ₂m)) by ring,
    show -Complex.I * (-Complex.exp (Complex.I * ↑θ₁m) + Complex.exp (Complex.I * ↑θ₁p) -
        Complex.exp (Complex.I * ↑θ₂m) + Complex.exp (Complex.I * ↑θ₂p)) =
      Complex.I * (-Complex.exp (Complex.I * ↑θ₁p) + Complex.exp (Complex.I * ↑θ₁m) -
        Complex.exp (Complex.I * ↑θ₂p) + Complex.exp (Complex.I * ↑θ₂m)) by ring, h2]
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add,
    hc31.eq, hc31s.eq, hc32.eq, hc32s.eq, hc3s1.eq, hc3s1s.eq, hc3s2.eq, hc3s2s.eq]; abel

/-- Phase-specialized opto-mechanical interaction Hamiltonian at $\theta_{1-} = \theta_{2+} = 0$ and
$\theta_{1+} = \theta_{2-} = \phi$ (`dec27-4`). -/
theorem optoInteractionH_eq_phi (G φ : ℝ) (a₁ a₁s a₂ a₂s a₃ a₃s : R) :
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let qp := s2⁻¹ • (s2⁻¹ • (a₁s + a₁) + s2⁻¹ • (a₂s + a₂))
    let pm := s2⁻¹ • ((Complex.I * s2⁻¹) • (a₁s - a₁) - (Complex.I * s2⁻¹) • (a₂s - a₂))
    optoInteractionHQuad G 0 φ φ 0 a₁ a₁s a₂ a₂s a₃ a₃s =
      ((2 * G : ℝ) : ℂ) • ((Complex.exp (-Complex.I * (φ / 2)) • a₃ +
        Complex.exp (Complex.I * (φ / 2)) • a₃s) *
        ((Real.cos (φ / 2) : ℂ) • qp + (Real.sin (φ / 2) : ℂ) • pm)) := by
  intro s2 qp pm
  have htrig (s : ℂ) (hs : s * s = 1) (z : ℂ) :
      (1 + Complex.exp (s * Complex.I * z) =
        2 * Complex.exp (s * Complex.I * (z / 2)) * Complex.cos (z / 2)) ∧
      (-s * Complex.I * (-1 + Complex.exp (s * Complex.I * z)) =
        2 * Complex.exp (s * Complex.I * (z / 2)) * Complex.sin (z / 2)) := by
    have h1 : Complex.exp (s * Complex.I * (z / 2)) * Complex.exp (s * (z / 2 * Complex.I)) =
        Complex.exp (s * Complex.I * z) := by rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (s * Complex.I * (z / 2)) * Complex.exp (-(s * (z / 2 * Complex.I))) =
        1 := by rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    have hcs : Complex.cos (z / 2) =
        (Complex.exp (s * (z / 2 * Complex.I)) + Complex.exp (-(s * (z / 2 * Complex.I)))) / 2 ∧
      Complex.sin (z / 2) = -s * (Complex.exp (s * (z / 2 * Complex.I)) -
        Complex.exp (-(s * (z / 2 * Complex.I)))) * Complex.I / 2 := by
      rcases mul_self_eq_one_iff.mp hs with rfl | rfl <;>
        simp [Complex.cos, Complex.sin, add_comm]
    refine ⟨by rw [hcs.1]; linear_combination -h1 - h2, by
      rw [hcs.2]; linear_combination -s * Complex.I * (-h1 + h2)⟩
  rcases htrig (-1) (by ring) (φ : ℂ) with ⟨hcos, hsin⟩
  rcases htrig 1 (by ring) (φ : ℂ) with ⟨hcos', hsin'⟩
  simp only [neg_one_mul, one_mul, neg_neg] at hcos hsin hcos' hsin'
  unfold optoInteractionHQuad; dsimp only
  change ((G / 2 : ℝ) : ℂ) • (a₃ * (_ • _ + _ • qp + _ • pm + _ • _)) +
    ((G / 2 : ℝ) : ℂ) • (a₃s * (_ • _ + _ • qp + _ • pm + _ • _)) = _
  rw [show Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) = 1 by simp,
    show Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 by simp,
    show (1 + Complex.exp (-Complex.I * ↑φ) - Complex.exp (-Complex.I * ↑φ) - 1 : ℂ) = 0 by ring,
    show (1 + Complex.exp (-Complex.I * ↑φ) + Complex.exp (-Complex.I * ↑φ) + 1 : ℂ) =
      2 * (1 + Complex.exp (-Complex.I * ↑φ)) by ring,
    show Complex.I * (-1 + Complex.exp (-Complex.I * ↑φ) + Complex.exp (-Complex.I * ↑φ) - 1) =
      2 * (Complex.I * (-1 + Complex.exp (-Complex.I * ↑φ))) by ring,
    show Complex.I * (-1 + Complex.exp (-Complex.I * ↑φ) - Complex.exp (-Complex.I * ↑φ) + 1) = 0
      by ring,
    show (1 + Complex.exp (Complex.I * ↑φ) - Complex.exp (Complex.I * ↑φ) - 1 : ℂ) = 0 by ring,
    show (1 + Complex.exp (Complex.I * ↑φ) + Complex.exp (Complex.I * ↑φ) + 1 : ℂ) =
      2 * (1 + Complex.exp (Complex.I * ↑φ)) by ring,
    show -Complex.I * (-1 + Complex.exp (Complex.I * ↑φ) + Complex.exp (Complex.I * ↑φ) - 1) =
      2 * (-Complex.I * (-1 + Complex.exp (Complex.I * ↑φ))) by ring,
    show -Complex.I * (-1 + Complex.exp (Complex.I * ↑φ) - Complex.exp (Complex.I * ↑φ) + 1) = 0
      by ring, hcos, hsin, hcos', hsin',
    show (Real.cos (φ / 2) : ℂ) = Complex.cos ((φ : ℂ) / 2) by simp,
    show (Real.sin (φ / 2) : ℂ) = Complex.sin ((φ : ℂ) / 2) by simp]
  have h1 : ∀ a b : ℂ, ((G / 2 : ℝ) : ℂ) * (2 * (2 * a * b)) = ((2 * G : ℝ) : ℂ) * (b * a) :=
    fun _ _ ↦ by push_cast; ring
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, smul_smul,
    zero_mul, zero_smul, zero_add, add_zero, h1]; abel

/-- Equal-phase specialization $\phi = 0$ giving $2\sqrt{2} G \mathbf{q}_c \mathbf{q}_+$
(`dec27-5`). -/
theorem optoInteractionH_eq_zero_phi (G : ℝ) (a₁ a₁s a₂ a₂s a₃ a₃s : R) :
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let qp := s2⁻¹ • (s2⁻¹ • (a₁s + a₁) + s2⁻¹ • (a₂s + a₂))
    let qc := s2⁻¹ • (a₃s + a₃)
    optoInteractionHQuad G 0 0 0 0 a₁ a₁s a₂ a₂s a₃ a₃s =
      ((2 * Real.sqrt 2 * G : ℝ) : ℂ) • (qc * qp) := by
  intro s2 qp qc; rw [optoInteractionH_eq_phi]
  simp only [zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Real.cos_zero,
    Complex.ofReal_one, Real.sin_zero, zero_smul, add_zero]
  change ((2 * G : ℝ) : ℂ) • ((a₃ + a₃s) * qp) = ((2 * Real.sqrt 2 * G : ℝ) : ℂ) • (qc * qp)
  simp only [qc, Algebra.smul_mul_assoc, smul_smul]
  have hc : ((2 * G : ℝ) : ℂ) = ((2 * Real.sqrt 2 * G : ℝ) : ℂ) * s2⁻¹ := by
    have h : (2 * Real.sqrt 2 * G : ℝ) * (Real.sqrt 2)⁻¹ = 2 * G := by
      have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); field_simp [hs]
    simpa [s2] using (congrArg Complex.ofReal h).symm
  rw [hc, add_comm a₃ a₃s]

/-- Counterexample showing that taking $G_{j\pm} = G e^{-\imath \theta_{j\pm}}$ (opposite sign)
disagrees with the quadrature interaction Hamiltonian formula `dec27-2`. -/
theorem optoInteractionH_neg_phase_ne_quad :
    optoInteractionH (R := ℂ) 1 0 (-(Real.pi / 2)) (-(Real.pi / 2)) 0
        1 1 1 1 Complex.I (-Complex.I) ≠
      optoInteractionHQuad (R := ℂ) 1 0 (Real.pi / 2) (Real.pi / 2) 0
        1 1 1 1 Complex.I (-Complex.I) := by
  have hL := optoInteractionH_eq_quad (R := ℂ) 1 0 (-(Real.pi / 2)) (-(Real.pi / 2)) 0
    1 1 1 1 Complex.I (-Complex.I) (Commute.all _ _) (Commute.all _ _) (Commute.all _ _)
    (Commute.all _ _) (Commute.all _ _) (Commute.all _ _) (Commute.all _ _) (Commute.all _ _)
  rw [hL, optoInteractionH_eq_phi, optoInteractionH_eq_phi]
  have hsin_id (x : ℝ) : Complex.exp (-Complex.I * (x : ℂ)) * Complex.I +
      Complex.exp (Complex.I * (x : ℂ)) * (-Complex.I) = ((2 * Real.sin x : ℝ) : ℂ) := by
    rw [show -Complex.I * (x : ℂ) = -((x : ℂ) * Complex.I) by ring,
      show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]; field_simp; ring
  have h1 := hsin_id (Real.pi / 4); have h2 := hsin_id (-(Real.pi / 4)); rw [Real.sin_neg] at h2
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + 1) +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + 1)) = ((2 : ℝ) : ℂ) := by
    push_cast; linear_combination 4 * inv_sqrt2_sq_complex
  intro heq; simp only [smul_eq_mul, sub_self, mul_zero, add_zero] at heq
  rw [show ((-(Real.pi / 2) : ℝ) / 2 : ℂ) = (-(Real.pi / 4) : ℝ) by push_cast; ring,
    show ((Real.pi / 2 : ℝ) / 2 : ℂ) = (Real.pi / 4 : ℝ) by push_cast; ring,
    show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_neg, h1, h2, hs2] at heq
  have hreal : (2 * 1 : ℝ) * (2 * -Real.sin (Real.pi / 4) * (Real.cos (Real.pi / 4) * 2)) =
      (2 * 1 : ℝ) * (2 * Real.sin (Real.pi / 4) * (Real.cos (Real.pi / 4) * 2)) :=
    Complex.ofReal_injective (by
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
        Complex.ofReal_one] using heq)
  have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  linarith [show (2 * 1 : ℝ) * (2 * -Real.sin (Real.pi / 4) * (Real.cos (Real.pi / 4) * 2)) =
    -8 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) by ring,
    show (2 * 1 : ℝ) * (2 * Real.sin (Real.pi / 4) * (Real.cos (Real.pi / 4) * 2)) =
    8 * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) by ring]
end InteractionHamiltonian

/-! ### Three-Mode Opto-Mechanical SLH Model and System Matrices -/
/-- Three-mode (`Fin 3`), one-channel (`Fin 1`) bosonic SLH opto-mechanical system with detuning
$\omega$, coupling $G$, and cavity damping $\kappa \ge 0$ (`dec28-2`–`dec28-3`). -/
noncomputable def optoMechSLH (ω G κ : ℝ) : BosonicSLH (Fin 3) (Fin 1) (Fin 0) where
  Ωminus := Matrix.of ![![(ω : ℂ), 0, G], ![0, -ω, G], ![G, G, 0]]
  Ωplus := Matrix.of ![![0, 0, (G : ℂ)], ![0, 0, G], ![G, G, 0]]
  Cminus := Matrix.of ![![0, 0, (Real.sqrt κ : ℂ)]]
  Cplus := 0; S := 1; K := 0
  hΩminus := by ext i j; rw [conjTranspose_apply]; fin_cases i <;> fin_cases j <;> simp
  hΩplus := by ext i j; rw [transpose_apply]; fin_cases i <;> fin_cases j <;> simp
  hS_mul := by simp
  hS_conj_mul := by simp

/-- Explicit input matrix $\mathcal{B} = -\mathcal{C}^\flat$ of `optoMechSLH` (`dec29-2`). -/
theorem sysB_optoMechSLH (ω G κ : ℝ) :
    sysB (optoMechSLH ω G κ) =
      -fromBlocks (Matrix.of ![![0], ![0], ![(Real.sqrt κ : ℂ)]]) 0 0
        (Matrix.of ![![0], ![0], ![(Real.sqrt κ : ℂ)]]) := by
  rw [sysB_def, sysC_def, sysD_def]; simp only [optoMechSLH, flatAdjoint_doubledUp, Matrix.neg_mul]
  rw [doubledUp_def, doubledUp_def, fromBlocks_multiply]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

/-- Explicit drift matrix $\mathcal{A}$ of `optoMechSLH` (`dec29-2`). -/
theorem sysA_optoMechSLH (ω G κ : ℝ) (hκ : 0 ≤ κ) :
    sysA (optoMechSLH ω G κ) =
      fromBlocks
        (Matrix.of ![![-Complex.I * ω, 0, -Complex.I * G], ![0, Complex.I * ω, -Complex.I * G],
          ![-Complex.I * G, -Complex.I * G, -(κ / 2 : ℂ)]])
        (Matrix.of ![![0, 0, -Complex.I * G], ![0, 0, -Complex.I * G],
          ![-Complex.I * G, -Complex.I * G, 0]])
        (Matrix.of ![![0, 0, Complex.I * G], ![0, 0, Complex.I * G],
          ![Complex.I * G, Complex.I * G, 0]])
        (Matrix.of ![![Complex.I * ω, 0, Complex.I * G], ![0, -Complex.I * ω, Complex.I * G],
          ![Complex.I * G, Complex.I * G, -(κ / 2 : ℂ)]]) := by
  have hsq : ((Real.sqrt κ : ℝ) : ℂ) * ((Real.sqrt κ : ℝ) : ℂ) = (κ : ℂ) := by
    have h := congrArg Complex.ofReal (Real.mul_self_sqrt hκ); push_cast at h ⊢; exact h
  rw [sysA_def, omegaMat_def, sysC_def, flatAdjoint_doubledUp]
  simp only [optoMechSLH, doubledUp_def, jDiag_def, fromBlocks_multiply, Matrix.one_mul,
    Matrix.neg_mul, Matrix.zero_mul, add_zero, zero_add]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hsq] <;> ring

/-! ### Bogoliubov Matrix $T$, Real Orthogonal Symplectic $\mathbb{T}$, and Kalman Form -/
/-- Block index `(Fin 2 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 1)` corresponding to $((\mathbf{q}_h, \mathbf{p}_h),
\mathbf{x}_{co})$ with $n_3 = 2, n_1 = 1, n_2 = 0$. -/
abbrev OptoKalmanIdx : Type := (Fin 2 ⊕ Fin 2) ⊕ (Fin 1 ⊕ Fin 1)
/-- Permutation equivalence from `OptoKalmanIdx` to `Fin 3 ⊕ Fin 3` putting mode indices in
standard doubled-up order $(a_-, a_+, a_3; a_-^\ast, a_+^\ast, a_3^\ast)$. -/
def optoPermEquiv : OptoKalmanIdx ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | .inl (.inl 0) => .inl 0 | .inl (.inl 1) => .inl 1 | .inr (.inl 0) => .inl 2
    | .inl (.inr 0) => .inr 0 | .inl (.inr 1) => .inr 1 | .inr (.inr 0) => .inr 2
  invFun
    | .inl 0 => .inl (.inl 0) | .inl 1 => .inl (.inl 1) | .inl 2 => .inr (.inl 0)
    | .inr 0 => .inl (.inr 0) | .inr 1 => .inl (.inr 1) | .inr 2 => .inr (.inr 0)
  left_inv x := by
    rcases x with (i | i) | (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
/-- Explicit blockwise Bogoliubov transformation matrix $T$ (`dec29-6`) mapping `OptoKalmanIdx`
to `Fin 3 ⊕ Fin 3`. -/
noncomputable def optoBogoliubovT : Matrix (Fin 3 ⊕ Fin 3) OptoKalmanIdx ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  fromBlocks
    (fromCols (Matrix.of ![![s, s], ![-s, s], ![0, 0]]) (0 : Matrix (Fin 3) (Fin 2) ℂ))
    (fromCols (Matrix.of ![![0], ![0], ![1]]) (0 : Matrix (Fin 3) (Fin 1) ℂ))
    (fromCols (0 : Matrix (Fin 3) (Fin 2) ℂ) (Matrix.of ![![s, s], ![-s, s], ![0, 0]]))
    (fromCols (0 : Matrix (Fin 3) (Fin 1) ℂ) (Matrix.of ![![0], ![0], ![1]]))
/-- Column-reindexed $6 \times 6$ version of `optoBogoliubovT` on `Fin 3 ⊕ Fin 3`. -/
noncomputable def optoBogoliubovTPerm : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  optoBogoliubovT.submatrix id optoPermEquiv.symm
/-- `optoBogoliubovTPerm` is a Bogoliubov (and unitary) matrix (`dec29-6`). -/
theorem optoBogoliubovTPerm_isBogoliubov : IsBogoliubov optoBogoliubovTPerm := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![s, s, 0], ![-s, s, 0], ![0, 0, 1]]
  have hT : optoBogoliubovTPerm = doubledUp U 0 := by
    rw [doubledUp_def]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [optoBogoliubovTPerm, optoBogoliubovT, optoPermEquiv, U, s]
  have hs2 : s * s = 1 / 2 := inv_sqrt2_sq_complex
  have hU1 : U * Uᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, s, Matrix.mul_apply, Fin.sum_univ_three] <;> linear_combination 2 * hs2
  have hU2 : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, s, Matrix.mul_apply, Fin.sum_univ_three] <;> linear_combination 2 * hs2
  rw [hT, isBogoliubov_def]; refine ⟨isDoubledUp_doubledUp U 0, ?_, ?_⟩ <;> simp [hU1, hU2]
/-- Permutation/sign matrix $\Pi$ (`dec29-8`) mapping $(q_-, q_+, p_-, p_+)$ to
$(q_-, -p_+, p_-, q_+)$. -/
def optoPi : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (Matrix.of ![![1, 0], ![0, 0]]) (Matrix.of ![![0, 0], ![0, -1]])
    (Matrix.of ![![0, 0], ![0, 1]]) (Matrix.of ![![1, 0], ![0, 0]])
/-- Block quadrature unitary $\tilde{V}_3 = \mathrm{diag}(\Pi V_2, V_1)$ (`dec29-8`). -/
noncomputable def optoTildeV : Matrix OptoKalmanIdx OptoKalmanIdx ℂ :=
  fromBlocks (optoPi * quadratureUnitary (Fin 2)) 0 0 (quadratureUnitary (Fin 1))
/-- Real orthogonal, blockwise-symplectic Kalman matrix $\mathbb{T} = V_3 T \tilde{V}_3^\dagger$
(`dec29-10`). -/
noncomputable def optoRealT : Matrix (Fin 3 ⊕ Fin 3) OptoKalmanIdx ℝ :=
  (quadratureUnitary (Fin 3) * optoBogoliubovT * optoTildeVᴴ).map Complex.re

private lemma optoRealT_explicit :
    let s : ℝ := (Real.sqrt 2)⁻¹
    optoRealT =
      fromCols
        (fromBlocks (Matrix.of ![![s, 0], ![-s, 0], ![0, 0]])
          (Matrix.of ![![0, s], ![0, s], ![0, 0]])
          (Matrix.of ![![0, -s], ![0, -s], ![0, 0]])
          (Matrix.of ![![s, 0], ![-s, 0], ![0, 0]]))
        (fromBlocks (Matrix.of ![![0], ![0], ![1]]) 0 0 (Matrix.of ![![0], ![0], ![1]])) := by
  let s : ℝ := (Real.sqrt 2)⁻¹; let sc : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs_eq : ((1 / Real.sqrt 2 : ℝ) : ℂ) = sc := by simp [sc]
  have hV3T : quadratureUnitary (Fin 3) * optoBogoliubovT =
      sc • fromBlocks
        (fromCols (Matrix.of ![![sc, sc], ![-sc, sc], ![0, 0]])
          (Matrix.of ![![sc, sc], ![-sc, sc], ![0, 0]]))
        (fromCols (Matrix.of ![![0], ![0], ![1]]) (Matrix.of ![![0], ![0], ![1]]))
        (fromCols (Matrix.of ![![-Complex.I * sc, -Complex.I * sc],
            ![Complex.I * sc, -Complex.I * sc], ![0, 0]])
          (Matrix.of ![![Complex.I * sc, Complex.I * sc],
            ![-Complex.I * sc, Complex.I * sc], ![0, 0]]))
        (fromCols (Matrix.of ![![0], ![0], ![-Complex.I]])
          (Matrix.of ![![0], ![0], ![Complex.I]])) := by
    rw [quadratureUnitary_def, Matrix.smul_mul, hs_eq]; congr 1
    simp only [optoBogoliubovT, fromBlocks_multiply, Matrix.one_mul, Matrix.smul_mul]
    ext (i | i) ((j | j) | (k | k)) <;> fin_cases i <;>
      (try fin_cases j) <;> (try fin_cases k) <;> simp [sc]
  have hVt : optoTildeVᴴ = sc • fromBlocks
      (fromBlocks (Matrix.of ![![1, 0], ![0, -Complex.I]])
        (Matrix.of ![![Complex.I, 0], ![0, 1]])
        (Matrix.of ![![1, 0], ![0, Complex.I]])
        (Matrix.of ![![-Complex.I, 0], ![0, 1]])) 0 0
      (fromBlocks 1 (Matrix.of ![![Complex.I]]) 1 (Matrix.of ![![-Complex.I]])) := by
    rw [optoTildeV, fromBlocks_conjTranspose, conjTranspose_mul, quadratureUnitary_conjTranspose,
      quadratureUnitary_conjTranspose, hs_eq, Matrix.smul_mul]
    ext ((i | i) | (k | k)) ((j | j) | (l | l)) <;>
      (try fin_cases i) <;> (try fin_cases j) <;> (try fin_cases k) <;> (try fin_cases l) <;>
      simp [optoPi, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, conjTranspose_apply]
  have hprod : quadratureUnitary (Fin 3) * optoBogoliubovT * optoTildeVᴴ =
      (fromCols
        (fromBlocks (Matrix.of ![![s, 0], ![-s, 0], ![0, 0]])
          (Matrix.of ![![0, s], ![0, s], ![0, 0]])
          (Matrix.of ![![0, -s], ![0, -s], ![0, 0]])
          (Matrix.of ![![s, 0], ![-s, 0], ![0, 0]]))
        (fromBlocks (Matrix.of ![![0], ![0], ![1]]) 0 0
          (Matrix.of ![![0], ![0], ![1]]))).map Complex.ofReal := by
    rw [hV3T, hVt, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show sc * sc = (1 / 2 : ℂ) from inv_sqrt2_sq_complex]
    simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add]
    ext (i | i) ((j | j) | (k | k)) <;> fin_cases i <;>
      (try fin_cases j) <;> (try fin_cases k) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, sc, s] <;>
      grind [Complex.I_sq]
  rw [optoRealT, hprod]; ext i j; simp [s]

/-- Orthogonality $\mathbb{T}^\top \mathbb{T} = I_6$ of `optoRealT` (`dec29-10`). -/
theorem optoRealT_transpose_mul_self : optoRealTᵀ * optoRealT = 1 := by
  rw [optoRealT_explicit]
  ext ((i | i) | (k | k)) ((j | j) | (l | l)) <;>
    (try fin_cases i) <;> (try fin_cases j) <;> (try fin_cases k) <;> (try fin_cases l) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, inv_sqrt2_mul_self_real] <;>
    ring
/-- Orthogonality $\mathbb{T} \mathbb{T}^\top = I_6$ of `optoRealT` (`dec29-10`). -/
theorem optoRealT_mul_transpose_self : optoRealT * optoRealTᵀ = 1 := by
  rw [optoRealT_explicit]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, inv_sqrt2_mul_self_real] <;>
    ring
/-- Blockwise symplecticity $\mathbb{T}^\top \mathbb{J}_3 \mathbb{T} = \mathrm{diag}(\mathbb{J}_2,
\mathbb{J}_1)$ of `optoRealT`. -/
theorem optoRealT_isBlockwiseSymplectic :
    optoRealTᵀ * realJSymp (Fin 3) * optoRealT =
      fromBlocks (realJSymp (Fin 2)) 0 0 (realJSymp (Fin 1)) := by
  rw [optoRealT_explicit]
  ext ((i | i) | (k | k)) ((j | j) | (l | l)) <;>
    (try fin_cases i) <;> (try fin_cases j) <;> (try fin_cases k) <;> (try fin_cases l) <;>
    simp [realJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
      inv_sqrt2_mul_self_real] <;> ring

/-- Target Kalman drift matrix $\bar{A}$ (`dec29-9`, `dec29-11`) in coordinates
$(q_-, -p_+, p_-, q_+; q_c, p_c)$. -/
noncomputable def optoQuadAbar (ω G κ : ℝ) : Matrix OptoKalmanIdx OptoKalmanIdx ℝ :=
  fromBlocks
    (fromBlocks (Matrix.of ![![0, -ω], ![ω, 0]]) 0 0 (Matrix.of ![![0, -ω], ![ω, 0]]))
    (fromBlocks (Matrix.of ![![0], ![2 * Real.sqrt 2 * G]]) 0 0 0)
    (fromBlocks 0 0 0 (Matrix.of ![![0, -2 * Real.sqrt 2 * G]]))
    (fromBlocks (Matrix.of ![![-(κ / 2)]]) 0 0 (Matrix.of ![![-(κ / 2)]]))
/-- Target Kalman input matrix $\bar{B}$ (`dec29-9`, `dec29-11`). -/
noncomputable def optoQuadBbar (κ : ℝ) : Matrix OptoKalmanIdx (Fin 1 ⊕ Fin 1) ℝ :=
  fromRows 0 (fromBlocks (Matrix.of ![![-Real.sqrt κ]]) 0 0 (Matrix.of ![![-Real.sqrt κ]]))
/-- Target Kalman output matrix $\bar{C} = -\bar{B}^\top$ (`dec29-9`, `dec29-11`). -/
noncomputable def optoQuadCbar (κ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) OptoKalmanIdx ℝ :=
  -(optoQuadBbar κ)ᵀ

private lemma optoMechSLH_quad_H_C_D (ω G κ : ℝ) :
    let P := (optoMechSLH ω G κ).toQuadratureSLH
    P.D = 1 ∧
    P.C = fromBlocks (Matrix.of ![![0, 0, Real.sqrt κ]]) 0 0
      (Matrix.of ![![0, 0, Real.sqrt κ]]) ∧
    P.H = fromBlocks
      (Matrix.of ![![ω, 0, 2 * G], ![0, -ω, 2 * G], ![2 * G, 2 * G, 0]]) 0 0
      (Matrix.of ![![ω, 0, 0], ![0, -ω, 0], ![0, 0, 0]]) := by
  intro P; refine ⟨map_ofReal_inj_opto ?_, map_ofReal_inj_opto ?_, map_ofReal_inj_opto ?_⟩ <;>
    dsimp only
  · rw [map_ofReal_toQuadratureSLH_D, quadD_eq_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [optoMechSLH]
  · rw [map_ofReal_toQuadratureSLH_C, quadC_eq_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [optoMechSLH]
  · rw [map_ofReal_toQuadratureSLH_H,
      show quadH (optoMechSLH ω G κ) = quadratureUnitary (Fin 3) * omegaMat (optoMechSLH ω G κ) *
        (quadratureUnitary (Fin 3))ᴴ from rfl, omegaMat_def,
      quadratureUnitary_doubledUp_conjTranspose]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [optoMechSLH] <;> ring

/-- Exact Kalman canonical form identities $\mathbb{T}^\top \mathbb{A} \mathbb{T} = \bar{A}$,
$\mathbb{T}^\top \mathbb{B} = \bar{B}$, $\mathbb{C} \mathbb{T} = \bar{C}$ (`dec29-9`,
`dec29-11`). -/
theorem optoRealT_kalman_A_B_C (ω G κ : ℝ) (hκ : 0 ≤ κ) :
    let P := (optoMechSLH ω G κ).toQuadratureSLH
    optoRealTᵀ * realSysA P * optoRealT = optoQuadAbar ω G κ ∧
      optoRealTᵀ * realSysB P = optoQuadBbar κ ∧
      P.C * optoRealT = optoQuadCbar κ := by
  intro P; rcases optoMechSLH_quad_H_C_D ω G κ with ⟨hD, hC, hH⟩
  have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ
  have hB : realSysB P =
      fromBlocks (Matrix.of ![![0], ![0], ![-Real.sqrt κ]]) 0 0
        (Matrix.of ![![0], ![0], ![-Real.sqrt κ]]) := by
    rw [realSysB_def, hD, Matrix.mul_one, realSharpAdjoint_def, hC]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [realJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
  have hA : realSysA P =
      fromBlocks (Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, -(κ / 2)]])
        (Matrix.of ![![ω, 0, 0], ![0, -ω, 0], ![0, 0, 0]])
        (Matrix.of ![![-ω, 0, -2 * G], ![0, ω, -2 * G], ![-2 * G, -2 * G, 0]])
        (Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, -(κ / 2)]]) := by
    rw [realSysA_def, hH, realSharpAdjoint_def, hC]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [realJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, hsq] <;> ring
  have hAT_mul : realSysA P * optoRealT =
      fromCols
        (fromBlocks (Matrix.of ![![0, -ω * (Real.sqrt 2)⁻¹], ![0, ω * (Real.sqrt 2)⁻¹], ![0, 0]])
          (Matrix.of ![![ω * (Real.sqrt 2)⁻¹, 0], ![ω * (Real.sqrt 2)⁻¹, 0], ![0, 0]])
          (Matrix.of ![![-ω * (Real.sqrt 2)⁻¹, 0], ![-ω * (Real.sqrt 2)⁻¹, 0], ![0, 0]])
          (Matrix.of ![![0, -ω * (Real.sqrt 2)⁻¹], ![0, ω * (Real.sqrt 2)⁻¹],
            ![0, -2 * Real.sqrt 2 * G]]))
        (fromBlocks (Matrix.of ![![0], ![0], ![-(κ / 2)]]) 0
          (Matrix.of ![![-2 * G], ![-2 * G], ![0]]) (Matrix.of ![![0], ![0], ![-(κ / 2)]])) := by
    rw [hA, optoRealT_explicit]
    ext (i | i) ((j | j) | (k | k)) <;> fin_cases i <;>
      (try fin_cases j) <;> (try fin_cases k) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
    linear_combination -2 * G * inv_sqrt2_mul_two_real
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hAT_mul, optoRealT_explicit]
    ext ((i | i) | (k | k)) ((j | j) | (l | l)) <;>
      (try fin_cases i) <;> (try fin_cases j) <;> (try fin_cases k) <;> (try fin_cases l) <;>
      simp [optoQuadAbar, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three] <;>
      grind [inv_sqrt2_mul_self_real, inv_sqrt2_mul_two_real]
  · rw [hB, optoRealT_explicit]
    ext ((i | i) | (k | k)) (j | j) <;>
      (try fin_cases i) <;> (try fin_cases k) <;> fin_cases j <;>
      simp [optoQuadBbar, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
  · rw [hC, optoRealT_explicit]
    ext (j | j) ((i | i) | (k | k)) <;>
      fin_cases j <;> (try fin_cases i) <;> (try fin_cases k) <;>
      simp [optoQuadCbar, optoQuadBbar, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]

/-- Zero-damping ($\kappa = 0$) equations of motion (`dec29-12`): $\dot{q}_- = \omega p_+$,
$\dot{p}_+ = -\omega q_- - 2\sqrt{2} G q_c$, $\dot{p}_- = -\omega q_+$, $\dot{q}_+ = \omega p_-$,
$\dot{q}_c = 0$, $\dot{p}_c = -2\sqrt{2} G q_+$. -/
theorem optoRealT_kalman_zero_damping (ω G : ℝ) (z : OptoKalmanIdx → ℝ) :
    let v := (optoRealTᵀ * realSysA (optoMechSLH ω G 0).toQuadratureSLH * optoRealT) *ᵥ z
    v (.inl (.inl 0)) = -ω * z (.inl (.inl 1)) ∧
      v (.inl (.inl 1)) = ω * z (.inl (.inl 0)) + 2 * Real.sqrt 2 * G * z (.inr (.inl 0)) ∧
      v (.inl (.inr 0)) = -ω * z (.inl (.inr 1)) ∧
      v (.inl (.inr 1)) = ω * z (.inl (.inr 0)) ∧
      v (.inr (.inl 0)) = 0 ∧
      v (.inr (.inr 0)) = -2 * Real.sqrt 2 * G * z (.inl (.inr 1)) := by
  intro v; have hA := (optoRealT_kalman_A_B_C ω G 0 le_rfl).1; dsimp only [v]; rw [hA]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [optoQuadAbar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-! ### Isolated QMFS $\{q_+, p_-\}$ and Back-Action Evasion (BAE) Verification -/
section OptoQMFSAndBAE
open scoped Matrix.Norms.Operator

private lemma exp_mulVec_intertwine_opto {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (M : Matrix α α ℝ) (N : Matrix β β ℝ) (emb : (α → ℝ) →ₗ[ℝ] (β → ℝ))
    (hinter : ∀ w, N *ᵥ emb w = emb (M *ᵥ w)) (s : ℝ) (w : α → ℝ) :
    NormedSpace.exp (s • N) *ᵥ emb w = emb (NormedSpace.exp (s • M) *ᵥ w) := by
  let _ : NormedAlgebra ℚ (Matrix α α ℝ) := .restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℚ (Matrix β β ℝ) := .restrictScalars ℚ ℝ _
  have hpow : ∀ k : ℕ, ((s • N) ^ k) *ᵥ emb w = emb (((s • M) ^ k) *ᵥ w) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, smul_mulVec, hinter, ← map_smul, pow_succ',
        ← mulVec_mulVec, smul_mulVec]
  let g₁ : Matrix β β ℝ →ₗ[ℝ] (β → ℝ) :=
    ⟨⟨fun X ↦ X *ᵥ emb w, fun X Y ↦ add_mulVec X Y _⟩, fun r X ↦ smul_mulVec r X _⟩
  let g₂ : Matrix α α ℝ →ₗ[ℝ] (α → ℝ) :=
    ⟨⟨fun X ↦ X *ᵥ w, fun X Y ↦ add_mulVec X Y _⟩, fun r X ↦ smul_mulVec r X _⟩
  let f₁ := g₁.toContinuousLinearMap; let f₂ := (emb.comp g₂).toContinuousLinearMap
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (s • N)).map f₁.toAddMonoidHom
    f₁.continuous
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (s • M)).map f₂.toAddMonoidHom
    f₂.continuous
  change HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • (s • N) ^ k) *ᵥ emb w)
    (NormedSpace.exp (s • N) *ᵥ emb w) at h1
  change HasSum (fun k : ℕ ↦ emb (((k.factorial⁻¹ : ℚ) • (s • M) ^ k) *ᵥ w))
    (emb (NormedSpace.exp (s • M) *ᵥ w)) at h2
  have hterm : (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • (s • N) ^ k) *ᵥ emb w) =
      fun k : ℕ ↦ emb (((k.factorial⁻¹ : ℚ) • (s • M) ^ k) *ᵥ w) := funext fun k ↦ by
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ, smul_mulVec, smul_mulVec,
      map_smul, hpow]
  rw [hterm] at h1; exact h1.unique h2

/-- The mechanical quadrature pair $\{p_-, q_+\}$ (the $\mathbf{p}_h$ block of `optoRealT`)
forms an isolated quantum mechanics-free subsystem (QMFS) for all $\kappa \ge 0$ (`dec29-12`). -/
theorem isQuadratureQMFS_opto_qp_pm (ω G κ : ℝ) (hκ : 0 ≤ κ) :
    IsQuadratureQMFS (optoMechSLH ω G κ).toQuadratureSLH
      (fun i : Fin 2 ↦ optoRealT *ᵥ Pi.single (.inl (.inr i)) 1) := by
  let P := (optoMechSLH ω G κ).toQuadratureSLH
  rw [isQuadratureQMFS_iff]; intro i j t₁ _ t₂ _
  have hA := (optoRealT_kalman_A_B_C ω G κ hκ).1
  let Ah22 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -ω], ![ω, 0]]
  have hAT : (realSysA P)ᵀ * optoRealT = optoRealT * (optoQuadAbar ω G κ)ᵀ := by
    have hTA : optoRealTᵀ * realSysA P = optoQuadAbar ω G κ * optoRealTᵀ := by
      rw [← hA, Matrix.mul_assoc, optoRealT_mul_transpose_self, Matrix.mul_one]
    simpa [transpose_mul] using congrArg transpose hTA
  let emb : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 ⊕ Fin 3 → ℝ) :=
    { toFun := fun w ↦ optoRealT *ᵥ fun | .inl (.inr k) => w k | _ => 0
      map_add' := fun v w ↦ by rw [← mulVec_add]; congr 1; ext ((_ | _) | (_ | _)) <;> simp
      map_smul' := fun c w ↦ by rw [← mulVec_smul]; congr 1; ext ((_ | _) | (_ | _)) <;> simp }
  have hemb : ∀ k : Fin 2, optoRealT *ᵥ Pi.single (.inl (.inr k)) 1 = emb (Pi.single k 1) :=
    fun k ↦ by
      change optoRealT *ᵥ Pi.single (.inl (.inr k)) 1 =
        optoRealT *ᵥ fun | .inl (.inr m) => (Pi.single k (1 : ℝ) : Fin 2 → ℝ) m | _ => 0
      congr 1; ext ((_ | m) | (_ | _)) <;> simp [Pi.single_apply]
  have hinter : ∀ w : Fin 2 → ℝ, (realSysA P)ᵀ *ᵥ emb w = emb (Ah22ᵀ *ᵥ w) := fun w ↦ by
    change (realSysA P)ᵀ *ᵥ (optoRealT *ᵥ fun | .inl (.inr k) => w k | _ => 0) =
      optoRealT *ᵥ fun | .inl (.inr k) => (Ah22ᵀ *ᵥ w) k | _ => 0
    rw [mulVec_mulVec, hAT, ← mulVec_mulVec]; congr 1
    ext ((a | a) | (b | b)) <;> (try fin_cases a) <;> (try fin_cases b) <;>
      simp [optoQuadAbar, Ah22, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hexp : ∀ (s : ℝ) (w : Fin 2 → ℝ), (NormedSpace.exp (s • realSysA P))ᵀ *ᵥ emb w =
      emb ((NormedSpace.exp (s • Ah22))ᵀ *ᵥ w) := fun s w ↦ by
    rw [← Matrix.exp_transpose, ← Matrix.exp_transpose, transpose_smul, transpose_smul]
    exact exp_mulVec_intertwine_opto Ah22ᵀ (realSysA P)ᵀ emb hinter s w
  rw [hemb i, hemb j, hexp, hexp]
  let z₁ : OptoKalmanIdx → ℝ := fun
    | .inl (.inr k) => ((NormedSpace.exp (t₁ • Ah22))ᵀ *ᵥ Pi.single i 1) k | _ => 0
  let z₂ : OptoKalmanIdx → ℝ := fun
    | .inl (.inr k) => ((NormedSpace.exp (t₂ • Ah22))ᵀ *ᵥ Pi.single j 1) k | _ => 0
  change (optoRealT *ᵥ z₁) ⬝ᵥ (realJSymp (Fin 3) *ᵥ (optoRealT *ᵥ z₂)) = 0
  have hdot : (optoRealT *ᵥ z₁) ⬝ᵥ (realJSymp (Fin 3) *ᵥ (optoRealT *ᵥ z₂)) =
      z₁ ⬝ᵥ ((optoRealTᵀ * realJSymp (Fin 3) * optoRealT) *ᵥ z₂) := by
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
      mulVec_mulVec, mulVec_mulVec]
  rw [hdot, optoRealT_isBlockwiseSymplectic]
  simp [z₁, z₂, realJSymp_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma opto_markov_pow (ω G κ : ℝ) (hκ : 0 ≤ κ) (k : ℕ) :
    let P := (optoMechSLH ω G κ).toQuadratureSLH
    P.C * realSysA P ^ k * realSysB P =
      (-(κ / 2)) ^ k • ((-κ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
  intro P; rcases optoRealT_kalman_A_B_C ω G κ hκ with ⟨hA, hB, hC⟩
  have hpow : ∀ n : ℕ, realSysA P ^ n =
      optoRealT * optoQuadAbar ω G κ ^ n * optoRealTᵀ := fun n ↦ by
    induction n with
    | zero => simp [optoRealT_mul_transpose_self]
    | succ n ih =>
      have hA' : realSysA P = optoRealT * optoQuadAbar ω G κ * optoRealTᵀ := by
        rw [← hA, ← Matrix.mul_assoc optoRealT, ← Matrix.mul_assoc optoRealT,
          optoRealT_mul_transpose_self, Matrix.one_mul, Matrix.mul_assoc,
          optoRealT_mul_transpose_self, Matrix.mul_one]
      calc realSysA P ^ (n + 1) = (optoRealT * optoQuadAbar ω G κ ^ n * optoRealTᵀ) *
              (optoRealT * optoQuadAbar ω G κ * optoRealTᵀ) := by rw [pow_succ, ih, hA']
        _ = optoRealT * (optoQuadAbar ω G κ ^ n * (optoRealTᵀ * optoRealT) * optoQuadAbar ω G κ) *
              optoRealTᵀ := by simp [Matrix.mul_assoc]
        _ = optoRealT * optoQuadAbar ω G κ ^ (n + 1) * optoRealTᵀ := by
            rw [optoRealT_transpose_mul_self, Matrix.mul_one, ← pow_succ]
  have hAB : ∀ n : ℕ, ∃ (qh : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ),
      optoQuadAbar ω G κ ^ n * optoQuadBbar κ =
        fromRows (fromRows qh 0)
          (fromBlocks (Matrix.of ![![(-(κ / 2)) ^ n * (-Real.sqrt κ)]]) 0 0
            (Matrix.of ![![(-(κ / 2)) ^ n * (-Real.sqrt κ)]])) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩; ext ((i | i) | (a | a)) (j | j) <;>
        (try fin_cases i) <;> (try fin_cases a) <;> fin_cases j <;> simp [optoQuadBbar]
    | succ n ih =>
      rcases ih with ⟨qh, hqh⟩
      let M : Matrix OptoKalmanIdx (Fin 1 ⊕ Fin 1) ℝ :=
        optoQuadAbar ω G κ * fromRows (fromRows qh 0)
          (fromBlocks (Matrix.of ![![(-(κ / 2)) ^ n * (-Real.sqrt κ)]]) 0 0
            (Matrix.of ![![(-(κ / 2)) ^ n * (-Real.sqrt κ)]]))
      refine ⟨Matrix.of fun i j ↦ M (.inl (.inl i)) j, ?_⟩
      rw [pow_succ', Matrix.mul_assoc, hqh]
      ext ((i | i) | (a | a)) (j | j)
      · rfl
      · rfl
      · fin_cases i <;> fin_cases j <;> simp [optoQuadAbar, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases i <;> fin_cases j <;> simp [optoQuadAbar, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases a; fin_cases j; simp [optoQuadAbar, Matrix.mul_apply, Fintype.sum_sum_type,
          pow_succ']; ring
      · fin_cases a; fin_cases j; simp [optoQuadAbar, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases a; fin_cases j; simp [optoQuadAbar, Matrix.mul_apply, Fintype.sum_sum_type]
      · fin_cases a; fin_cases j; simp [optoQuadAbar, Matrix.mul_apply, Fintype.sum_sum_type,
          pow_succ']; ring
  rcases hAB k with ⟨qh, hqh⟩
  have hAB_simp : optoQuadCbar κ * (optoQuadAbar ω G κ ^ k * optoQuadBbar κ) =
      (-(κ / 2)) ^ k • ((-κ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
    have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ
    rw [hqh]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [optoQuadCbar, optoQuadBbar, Matrix.mul_apply, Fintype.sum_sum_type] <;>
      linear_combination (-(κ / 2)) ^ k * hsq
  calc P.C * realSysA P ^ k * realSysB P
    _ = (P.C * optoRealT) * (optoQuadAbar ω G κ ^ k * (optoRealTᵀ * realSysB P)) := by
        rw [hpow k]; simp [Matrix.mul_assoc]
    _ = optoQuadCbar κ * (optoQuadAbar ω G κ ^ k * optoQuadBbar κ) := by rw [hC, hB]
    _ = _ := hAB_simp

private lemma opto_resolvent_offdiag_zero (ω G κ : ℝ) (hκ : 0 ≤ κ)
    (yProj : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (uProj : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)
    (h0 : yProj * uProj = 0) :
    IsBAEMeasurement (optoMechSLH ω G κ).toQuadratureSLH uProj yProj := by
  let P := (optoMechSLH ω G κ).toQuadratureSLH
  have hD : P.D = 1 := (optoMechSLH_quad_H_C_D ω G κ).1
  rw [isBAEMeasurement_iff_of_feedthrough_eq_zero P (by rw [hD, Matrix.mul_one, h0])]; intro s
  let A := (realSysA P).map Complex.ofReal; let X := s • 1 - A
  let M₁ := yProj.map Complex.ofReal * P.C.map Complex.ofReal
  let M₂ := (realSysB P).map Complex.ofReal * uProj.map Complex.ofReal
  have hk_zero : ∀ k : ℕ, M₁ * A ^ k * M₂ = 0 := fun k ↦ by
    dsimp only [M₁, M₂, A]
    rw [← map_ofReal_pow_opto, ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul,
      ← map_ofReal_mul]
    have hm : (yProj * P.C) * realSysA P ^ k * (realSysB P * uProj) = 0 := by
      calc (yProj * P.C) * realSysA P ^ k * (realSysB P * uProj)
        _ = yProj * (P.C * realSysA P ^ k * realSysB P) * uProj := by simp [Matrix.mul_assoc]
        _ = (-(κ / 2)) ^ k • ((-κ) • (yProj * uProj)) := by
            rw [opto_markov_pow ω G κ hκ k]; simp [Matrix.mul_smul, Matrix.smul_mul]
        _ = 0 := by rw [h0, smul_zero, smul_zero]
    rw [hm]; ext; simp
  change yProj.map Complex.ofReal * P.C.map Complex.ofReal * X⁻¹ *
    (realSysB P).map Complex.ofReal * uProj.map Complex.ofReal = 0
  rw [Matrix.mul_assoc _ ((realSysB P).map Complex.ofReal)]; change M₁ * X⁻¹ * M₂ = 0
  by_cases hX : IsUnit X.det
  · have hpol : ∀ (k r : ℕ), M₁ * A ^ r * X ^ k * M₂ = 0 := fun k ↦ by
      induction k with
      | zero => intro r; simpa using hk_zero r
      | succ k ih =>
        intro r
        have hmul : A ^ r * X ^ (k + 1) = s • (A ^ r * X ^ k) - A ^ (r + 1) * X ^ k := by
          rw [pow_succ', ← Matrix.mul_assoc (A ^ r), show X = s • 1 - A from rfl, Matrix.mul_sub,
            Matrix.mul_smul, Matrix.mul_one, ← pow_succ]; simp [Matrix.sub_mul]
        rw [Matrix.mul_assoc M₁ (A ^ r), hmul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, ← Matrix.mul_assoc M₁ (A ^ r), ih r, smul_zero, zero_sub,
          ← Matrix.mul_assoc M₁ (A ^ (r + 1)), ih (r + 1), neg_zero]
    have hq : ∀ q : Polynomial ℂ, M₁ * Polynomial.aeval X q * M₂ = 0 := fun q ↦
      q.induction_on (fun a ↦ by
          rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
          have h0' := hk_zero 0; simp only [pow_zero, Matrix.mul_one] at h0'; rw [h0', smul_zero])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, Matrix.mul_add, Matrix.add_mul, h₁, h₂, add_zero])
        fun k a _ ↦ by
          rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow,
            Polynomial.aeval_X, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
          have hk1 := hpol (k + 1) 0; simp only [pow_zero, Matrix.mul_one] at hk1
          rw [hk1, smul_zero]
    have hc0 : X.charpoly.coeff 0 ≠ 0 := fun h0 ↦
      hX.ne_zero (by rw [X.det_eq_sign_charpoly_coeff, h0, mul_zero])
    have hdiv : Polynomial.aeval X X.charpoly.divX * X =
        (-X.charpoly.coeff 0) • (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) := by
      have hae := congrArg (Polynomial.aeval X) (Polynomial.divX_mul_X_add X.charpoly)
      rw [map_add, map_mul, Polynomial.aeval_X, Matrix.aeval_self_charpoly, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, add_eq_zero_iff_eq_neg] at hae; simpa [neg_smul] using hae
    have hXinv : X⁻¹ = (-(X.charpoly.coeff 0))⁻¹ • Polynomial.aeval X X.charpoly.divX :=
      inv_eq_left_inv (by rw [Matrix.smul_mul, hdiv, smul_smul,
        inv_mul_cancel₀ (neg_ne_zero.mpr hc0), one_smul])
    rw [hXinv, Matrix.mul_smul, Matrix.smul_mul, hq X.charpoly.divX, smul_zero]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hX, Matrix.mul_zero, Matrix.zero_mul]

/-- The opto-mechanical system realizes a BAE measurement of $q_{\mathrm{out}}$ with respect to
$p_{\mathrm{in}}$ ($\Xi_{p_{\mathrm{in}} \to q_{\mathrm{out}}}(s) \equiv 0$) for all
$\kappa \ge 0$ (`dec29-11`). -/
theorem isBAEMeasurement_opto_pIn_qOut (ω G κ : ℝ) (hκ : 0 ≤ κ) :
    IsBAEMeasurement (optoMechSLH ω G κ).toQuadratureSLH
      (fromRows (0 : Matrix (Fin 1) (Fin 1) ℝ) 1)
      (fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) :=
  opto_resolvent_offdiag_zero ω G κ hκ _ _ (by ext i j; simp [Matrix.mul_apply])

/-- The opto-mechanical system realizes a BAE measurement of $p_{\mathrm{out}}$ with respect to
$q_{\mathrm{in}}$ ($\Xi_{q_{\mathrm{in}} \to p_{\mathrm{out}}}(s) \equiv 0$) for all
$\kappa \ge 0$ (`dec29-11`). -/
theorem isBAEMeasurement_opto_qIn_pOut (ω G κ : ℝ) (hκ : 0 ≤ κ) :
    IsBAEMeasurement (optoMechSLH ω G κ).toQuadratureSLH
      (fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
      (fromCols (0 : Matrix (Fin 1) (Fin 1) ℝ) 1) :=
  opto_resolvent_offdiag_zero ω G κ hκ _ _ (by ext i j; simp [Matrix.mul_apply])

end OptoQMFSAndBAE
end Papers.arxiv_2205_04080
