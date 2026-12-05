module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05644.Lattice

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Normal-Mode Diagonalization of Homogeneous FPUT-α Lattices

Formalization of the orthonormal Discrete Sine Transform Type I (DST-I) normal-mode
transformation, dispersion frequencies, modal energy decomposition, normal-mode equations of
motion, and exact linear harmonic normal-mode oscillatory solutions from Section 2 (`\label{sec2}`,
lines 107–162) of Zulkarnain, H. Susanto, and C. G. Antonopoulos (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.toNormalMode`, `Papers.arxiv_2212_05644.fromNormalMode`,
  `Papers.arxiv_2212_05644.toNormalMode_fromNormalMode`,
  `Papers.arxiv_2212_05644.fromNormalMode_toNormalMode`,
  `Papers.arxiv_2212_05644.dotProduct_fromNormalMode`,
  `Papers.arxiv_2212_05644.sum_sq_fromNormalMode`: DST-I transformation and orthogonality.
* `Papers.arxiv_2212_05644.fputFreq`, `Papers.arxiv_2212_05644.fputFreq_pos`,
  `Papers.arxiv_2212_05644.fputFreq_sq`,
  `Papers.arxiv_2212_05644.fputFreq_one_lt_two_mul_fputFreq_zero`,
  `Papers.arxiv_2212_05644.fputModeEnergy`,
  `Papers.arxiv_2212_05644.fputHamiltonian_fromNormalMode`: dispersion relation, 1:2 detuning,
  and modal energy decomposition.
* `Papers.arxiv_2212_05644.IsFputNormalSol`,
  `Papers.arxiv_2212_05644.isFputSol_iff_isFputNormalSol`,
  `Papers.arxiv_2212_05644.isFputNormalSol_iff_isFputSol`,
  `Papers.arxiv_2212_05644.isFputNormalSol_iff_second_order`: equivalence between real-space and
  normal-mode equations of motion.
* `Papers.arxiv_2212_05644.harmonicModeDisp`, `Papers.arxiv_2212_05644.harmonicModeMom`,
  `Papers.arxiv_2212_05644.isFputSol_harmonicMode`,
  `Papers.arxiv_2212_05644.fputHamiltonian_harmonicMode`,
  `Papers.arxiv_2212_05644.harmonicModeDisp_zero_ne_zero`: exact harmonic oscillatory witnesses.

## Source correspondence

* `fput_csf_arXiv.tex`, lines 107–162:
  * `\eqref{Pk}`, `\eqref{A_matrix}`: `toNormalMode`, `fromNormalMode`,
    `toNormalMode_fromNormalMode`, `fromNormalMode_toNormalMode`, `dotProduct_fromNormalMode`,
    `sum_sq_fromNormalMode`.
  * `\eqref{wk}`, `\eqref{nmE}`: `fputFreq`, `fputFreq_pos`, `fputFreq_sq`, `fputModeEnergy`,
    `fputHamiltonian_fromNormalMode`.
  * `\eqref{eqnmotionsnmcoord}`: `IsFputNormalSol`, `isFputSol_iff_isFputNormalSol`.

## Formalization Notes

None for the DST-I normal-mode transformation and modal energy equations (`\eqref{Pk}`–
`\eqref{eqnmotionsnmcoord}`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_05644

/-! ### 1. Orthonormal DST-I Normal-Mode Transformation and Dispersion -/

section NormalModes

/-- Forward normal-mode transform `v ↦ A *ᵥ v` using the orthonormal DST-I matrix
`Matrix.dstOneMatrix N`. -/
noncomputable def toNormalMode {N : ℕ} (v : Fin N → ℝ) : Fin N → ℝ :=
  Matrix.dstOneMatrix N *ᵥ v

/-- Definitional unfolding of `toNormalMode`. -/
theorem toNormalMode_def {N : ℕ} (v : Fin N → ℝ) :
    toNormalMode v = Matrix.dstOneMatrix N *ᵥ v :=
  rfl

/-- Component formula for `toNormalMode`. -/
@[simp, grind =]
theorem toNormalMode_apply {N : ℕ} (v : Fin N → ℝ) (k : Fin N) :
    toNormalMode v k = (Matrix.dstOneMatrix N *ᵥ v) k :=
  rfl

/-- Inverse normal-mode transform `Q ↦ A *ᵥ Q` using `Matrix.dstOneMatrix N`. -/
noncomputable def fromNormalMode {N : ℕ} (Q : Fin N → ℝ) : Fin N → ℝ :=
  Matrix.dstOneMatrix N *ᵥ Q

/-- Definitional unfolding of `fromNormalMode`. -/
theorem fromNormalMode_def {N : ℕ} (Q : Fin N → ℝ) :
    fromNormalMode Q = Matrix.dstOneMatrix N *ᵥ Q :=
  rfl

/-- Component formula for `fromNormalMode`. -/
@[simp, grind =]
theorem fromNormalMode_apply {N : ℕ} (Q : Fin N → ℝ) (j : Fin N) :
    fromNormalMode Q j = (Matrix.dstOneMatrix N *ᵥ Q) j :=
  rfl

/-- Left-inverse law `toNormalMode (fromNormalMode Q) = Q`. -/
@[simp]
theorem toNormalMode_fromNormalMode {N : ℕ} (Q : Fin N → ℝ) :
    toNormalMode (fromNormalMode Q) = Q := by
  rw [toNormalMode_def, fromNormalMode_def, Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self,
    Matrix.one_mulVec]

/-- Right-inverse law `fromNormalMode (toNormalMode v) = v`. -/
@[simp]
theorem fromNormalMode_toNormalMode {N : ℕ} (v : Fin N → ℝ) :
    fromNormalMode (toNormalMode v) = v := by
  rw [fromNormalMode_def, toNormalMode_def, Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self,
    Matrix.one_mulVec]

/-- Orthogonality preservation for `fromNormalMode`:
`dotProduct (fromNormalMode Q) (fromNormalMode R) = dotProduct Q R`. -/
theorem dotProduct_fromNormalMode {N : ℕ} (Q R : Fin N → ℝ) :
    dotProduct (fromNormalMode Q) (fromNormalMode R) = dotProduct Q R := by
  rw [fromNormalMode_def, fromNormalMode_def, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (Matrix.isSymm_dstOneMatrix N).eq, Matrix.mulVec_mulVec,
    Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec]

/-- Parseval identity for `fromNormalMode`: `∑ j, (fromNormalMode Q j)^2 = ∑ k, (Q k)^2`. -/
theorem sum_sq_fromNormalMode {N : ℕ} (Q : Fin N → ℝ) :
    ∑ j : Fin N, (fromNormalMode Q j) ^ 2 = ∑ k : Fin N, (Q k) ^ 2 := by
  have h := dotProduct_fromNormalMode Q Q
  simpa only [dotProduct, sq] using h

/-- Linear normal-mode dispersion frequency `ω_k = 2 sin(((k + 1) π) / (2(N + 1)))`. -/
noncomputable def fputFreq (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)))

/-- Definitional unfolding of `fputFreq`. -/
theorem fputFreq_def (N : ℕ) :
    fputFreq N = fun k : Fin N ↦ 2 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) :=
  rfl

/-- Component formula for `fputFreq`. -/
@[simp, grind =]
theorem fputFreq_apply (N : ℕ) (k : Fin N) :
    fputFreq N k = 2 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) :=
  rfl

/-- Strict positivity of every normal-mode frequency `fputFreq N k`. -/
theorem fputFreq_pos (N : ℕ) (k : Fin N) : 0 < fputFreq N k := by
  rw [fputFreq_apply]
  have hpos : 0 < ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) := by positivity
  have hlt : ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

/-- Squared normal-mode frequency `(ω_k)^2` equals the `k`-th Dirichlet Laplacian eigenvalue
`Matrix.poissonTridiagEig N k`. -/
theorem fputFreq_sq (N : ℕ) (k : Fin N) :
    (fputFreq N k) ^ 2 = Matrix.poissonTridiagEig N k := by
  rw [fputFreq_apply, Matrix.poissonTridiagEig_def]
  ring

/-- Non-resonance inequality `ω_2 < 2 ω_1` between the first two normal modes for `N ≥ 2`. -/
theorem fputFreq_one_lt_two_mul_fputFreq_zero {N : ℕ} (hN : 2 ≤ N) :
    fputFreq N ⟨1, by omega⟩ < 2 * fputFreq N ⟨0, by omega⟩ := by
  let θ : ℝ := Real.pi / (2 * ((N : ℝ) + 1))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hcos_lt : Real.cos θ < 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_iff.mpr hsin_pos.ne']
  have hfreq0 : fputFreq N ⟨0, by omega⟩ = 2 * Real.sin θ := by
    simp [fputFreq_apply, θ]
  have hfreq1 : fputFreq N ⟨1, by omega⟩ = 2 * Real.sin (2 * θ) := by
    rw [fputFreq_apply]
    congr 2
    dsimp [θ]
    push_cast
    ring
  rw [hfreq0, hfreq1, Real.sin_two_mul]
  nlinarith

/-- Harmonic normal-mode energy `(1 / 2) * (P_k^2 + ω_k^2 Q_k^2)` of mode `k`. -/
noncomputable def fputModeEnergy (N : ℕ) (Q P : Fin N → ℝ) (k : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ((P k) ^ 2 + (fputFreq N k) ^ 2 * (Q k) ^ 2)

/-- Definitional unfolding of `fputModeEnergy`. -/
theorem fputModeEnergy_def (N : ℕ) (Q P : Fin N → ℝ) :
    fputModeEnergy N Q P = fun k ↦ (1 / 2 : ℝ) * ((P k) ^ 2 + (fputFreq N k) ^ 2 * (Q k) ^ 2) :=
  rfl

/-- Component formula for `fputModeEnergy`. -/
@[simp, grind =]
theorem fputModeEnergy_apply (N : ℕ) (Q P : Fin N → ℝ) (k : Fin N) :
    fputModeEnergy N Q P k = (1 / 2 : ℝ) * ((P k) ^ 2 + (fputFreq N k) ^ 2 * (Q k) ^ 2) :=
  rfl

/-- **Normal-mode Hamiltonian decomposition**: under `x = A *ᵥ Q` and `p = A *ᵥ P`, the FPUT-`α`
Hamiltonian decomposes into the sum of decoupled harmonic mode energies plus the cubic potential. -/
theorem fputHamiltonian_fromNormalMode {N : ℕ} (α : ℝ) (Q P : Fin N → ℝ) :
    fputHamiltonian α (fromNormalMode Q) (fromNormalMode P) =
      (∑ k : Fin N, fputModeEnergy N Q P k) + fputNonlinearPotential α (fromNormalMode Q) := by
  rw [fputHamiltonian_apply, sum_sq_fromNormalMode, fputPotential_eq_quadratic_add_nonlinear]
  have hquad : dotProduct (fromNormalMode Q) (Matrix.poissonTridiag N *ᵥ fromNormalMode Q) =
      ∑ k : Fin N, (fputFreq N k) ^ 2 * (Q k) ^ 2 := by
    have hmul : Matrix.poissonTridiag N *ᵥ fromNormalMode Q =
        fromNormalMode (fun k ↦ Matrix.poissonTridiagEig N k * Q k) := by
      rw [fromNormalMode_def, fromNormalMode_def,
        Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.dstOneMatrix_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      ext k
      exact Matrix.mulVec_diagonal _ _ _
    rw [hmul, dotProduct_fromNormalMode]
    simp only [dotProduct, fputFreq_sq]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad]
  simp only [fputModeEnergy_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-! ### 2. Normal-Mode Equations of Motion and Real-Space Equivalence -/

/-- Normal-mode equations of motion matching `\ddot{Q} = D Q + A⁻¹ F(A Q)` in first-order form
with mode velocity `P`. -/
def IsFputNormalSol (N : ℕ) (α : ℝ) (Q P : ℝ → Fin N → ℝ) : Prop :=
  ∀ t k,
    HasDerivAt (fun s ↦ Q s k) (P t k) t ∧
      HasDerivAt (fun s ↦ P s k)
        (-(fputFreq N k) ^ 2 * Q t k +
          ((Matrix.dstOneMatrix N)⁻¹ *ᵥ fputNonlinearForce α (fromNormalMode (Q t))) k) t

/-- Definitional equality for `IsFputNormalSol`. -/
theorem isFputNormalSol_def (N : ℕ) (α : ℝ) (Q P : ℝ → Fin N → ℝ) :
    IsFputNormalSol N α Q P =
      ∀ t k,
        HasDerivAt (fun s ↦ Q s k) (P t k) t ∧
          HasDerivAt (fun s ↦ P s k)
            (-(fputFreq N k) ^ 2 * Q t k +
              ((Matrix.dstOneMatrix N)⁻¹ *ᵥ fputNonlinearForce α (fromNormalMode (Q t))) k) t :=
  rfl

/-- Equivalence characterization of `IsFputNormalSol`. -/
@[simp, grind =]
theorem isFputNormalSol_iff {N : ℕ} {α : ℝ} {Q P : ℝ → Fin N → ℝ} :
    IsFputNormalSol N α Q P ↔
      ∀ t k,
        HasDerivAt (fun s ↦ Q s k) (P t k) t ∧
          HasDerivAt (fun s ↦ P s k)
            (-(fputFreq N k) ^ 2 * Q t k +
              ((Matrix.dstOneMatrix N)⁻¹ *ᵥ fputNonlinearForce α (fromNormalMode (Q t))) k) t :=
  Iff.rfl

private lemma hasDerivAt_second_order_iff {x p F : ℝ → ℝ} :
    (∀ t, HasDerivAt x (p t) t ∧ HasDerivAt p (F t) t) ↔
      (∀ t, HasDerivAt x (p t) t) ∧ (∀ t, HasDerivAt (deriv x) (F t) t) := by
  constructor
  · intro h
    refine ⟨fun t ↦ (h t).1, fun t ↦ ?_⟩
    have hderiv : deriv x = p := funext fun s ↦ (h s).1.deriv
    rw [hderiv]
    exact (h t).2
  · rintro ⟨hx, hxx⟩ t
    refine ⟨hx t, ?_⟩
    have hderiv : p = deriv x := funext fun s ↦ (hx s).deriv.symm
    rw [hderiv]
    exact hxx t

private lemma toNormalMode_fputForce {N : ℕ} (α : ℝ) (v : Fin N → ℝ) (k : Fin N) :
    toNormalMode (fputForce α v) k =
      -(fputFreq N k) ^ 2 * toNormalMode v k +
        ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
          fputNonlinearForce α (fromNormalMode (toNormalMode v))) k := by
  have hF : fputForce α v = -(Matrix.poissonTridiag N *ᵥ v) + fputNonlinearForce α v :=
    funext (fputForce_eq_neg_poissonTridiag_add_nonlinear α v)
  have hlin : (Matrix.dstOneMatrix N *ᵥ (Matrix.poissonTridiag N *ᵥ v)) k =
      (fputFreq N k) ^ 2 * toNormalMode v k := by
    rw [Matrix.mulVec_mulVec, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.dstOneMatrix_mul_self, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← toNormalMode_def, fputFreq_sq]
  rw [toNormalMode_apply, hF, Matrix.mulVec_add, Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply,
    hlin, Matrix.dstOneMatrix_inv, fromNormalMode_toNormalMode, neg_mul]

private lemma hasDerivAt_dstOne_mulVec {N : ℕ} {x v : ℝ → Fin N → ℝ} {t : ℝ}
    (hx : ∀ j, HasDerivAt (fun s ↦ x s j) (v t j) t) (k : Fin N) :
    HasDerivAt (fun s ↦ (Matrix.dstOneMatrix N *ᵥ x s) k)
      ((Matrix.dstOneMatrix N *ᵥ v t) k) t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hx j).const_mul _

/-- **Equivalence of real-space and normal-mode dynamics**: `(x, p)` solves the FPUT-`α`
equations of motion if and only if `(toNormalMode ∘ x, toNormalMode ∘ p)` solves the normal-mode
equations of motion. -/
theorem isFputSol_iff_isFputNormalSol {N : ℕ} {α : ℝ} {x p : ℝ → Fin N → ℝ} :
    IsFputSol N α x p ↔
      IsFputNormalSol N α (fun t ↦ toNormalMode (x t)) (fun t ↦ toNormalMode (p t)) := by
  constructor
  · intro hsol t k
    refine ⟨?_, ?_⟩
    · simpa only [toNormalMode_apply] using
        hasDerivAt_dstOne_mulVec (x := x) (v := p) (fun j ↦ (hsol t j).1) k
    · have hforce := hasDerivAt_dstOne_mulVec (x := p)
        (v := fun s j ↦ fputForce α (x s) j) (fun j ↦ (hsol t j).2) k
      refine hforce.congr_deriv ?_
      rw [← toNormalMode_apply]
      exact toNormalMode_fputForce α (x t) k
  · intro hnsol t j
    refine ⟨?_, ?_⟩
    · have hx := hasDerivAt_dstOne_mulVec (x := fun s ↦ toNormalMode (x s))
        (v := fun s ↦ toNormalMode (p s)) (fun k ↦ (hnsol t k).1) j
      simpa only [← fromNormalMode_apply, fromNormalMode_toNormalMode] using hx
    · have hp := hasDerivAt_dstOne_mulVec (x := fun s ↦ toNormalMode (p s))
        (v := fun s k ↦ -(fputFreq N k) ^ 2 * toNormalMode (x s) k +
          ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
            fputNonlinearForce α (fromNormalMode (toNormalMode (x s)))) k)
        (fun k ↦ (hnsol t k).2) j
      have hp_fn : (fun s ↦ (Matrix.dstOneMatrix N *ᵥ fun k ↦ toNormalMode (p s) k) j) =
          fun s ↦ p s j :=
        funext fun s ↦ by
          change (Matrix.dstOneMatrix N *ᵥ toNormalMode (p s)) j = p s j
          rw [← fromNormalMode_apply, fromNormalMode_toNormalMode]
      rw [← hp_fn]
      refine hp.congr_deriv ?_
      have hvec : (fun k ↦ -(fputFreq N k) ^ 2 * toNormalMode (x t) k +
          ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
            fputNonlinearForce α (fromNormalMode (toNormalMode (x t)))) k) =
          toNormalMode (fputForce α (x t)) :=
        funext fun k ↦ (toNormalMode_fputForce α (x t) k).symm
      rw [hvec, ← fromNormalMode_apply, fromNormalMode_toNormalMode]

/-- Inverse-transform equivalence between normal-mode solutions `(Q, P)` and real-space
solutions `(fromNormalMode ∘ Q, fromNormalMode ∘ P)`. -/
theorem isFputNormalSol_iff_isFputSol {N : ℕ} {α : ℝ} {Q P : ℝ → Fin N → ℝ} :
    IsFputNormalSol N α Q P ↔
      IsFputSol N α (fun t ↦ fromNormalMode (Q t)) (fun t ↦ fromNormalMode (P t)) := by
  rw [isFputSol_iff_isFputNormalSol]
  simp only [toNormalMode_fromNormalMode]

/-- Second-order ODE equivalence for normal-mode solutions `IsFputNormalSol`. -/
theorem isFputNormalSol_iff_second_order {N : ℕ} {α : ℝ} {Q P : ℝ → Fin N → ℝ} :
    IsFputNormalSol N α Q P ↔
      (∀ t k, HasDerivAt (fun s ↦ Q s k) (P t k) t) ∧
        (∀ t k, HasDerivAt (fun s ↦ deriv (fun u ↦ Q u k) s)
          (-(fputFreq N k) ^ 2 * Q t k +
            ((Matrix.dstOneMatrix N)⁻¹ *ᵥ fputNonlinearForce α (fromNormalMode (Q t))) k) t) := by
  rw [isFputNormalSol_iff, forall_comm]
  constructor
  · intro h
    refine ⟨fun t k ↦ (h k t).1, fun t k ↦ ((hasDerivAt_second_order_iff.mp (h k)).2 t)⟩
  · rintro ⟨h1, h2⟩ k
    exact hasDerivAt_second_order_iff.mpr ⟨fun t ↦ h1 t k, fun t ↦ h2 t k⟩

end NormalModes

/-! ### 3. Exact Linear Harmonic Normal-Mode Oscillatory Witnesses -/

section HarmonicWitnesses

/-- Exact linear normal-mode displacement trajectory `x(t) = A *ᵥ (c cos(ω_k t) e_k)` in mode `k`
with amplitude `c`. -/
noncomputable def harmonicModeDisp (N : ℕ) (k : Fin N) (c : ℝ) (t : ℝ) : Fin N → ℝ :=
  fromNormalMode (Pi.single k (c * Real.cos (fputFreq N k * t)))

/-- Definitional unfolding of `harmonicModeDisp`. -/
theorem harmonicModeDisp_def (N : ℕ) (k : Fin N) (c : ℝ) :
    harmonicModeDisp N k c =
      fun t ↦ fromNormalMode (Pi.single k (c * Real.cos (fputFreq N k * t))) :=
  rfl

/-- Evaluation formula for `harmonicModeDisp`. -/
@[simp, grind =]
theorem harmonicModeDisp_apply (N : ℕ) (k : Fin N) (c t : ℝ) :
    harmonicModeDisp N k c t = fromNormalMode (Pi.single k (c * Real.cos (fputFreq N k * t))) :=
  rfl

/-- Exact linear normal-mode momentum trajectory `p(t) = A *ᵥ (-c ω_k sin(ω_k t) e_k)` in mode
`k` with amplitude `c`. -/
noncomputable def harmonicModeMom (N : ℕ) (k : Fin N) (c : ℝ) (t : ℝ) : Fin N → ℝ :=
  fromNormalMode (Pi.single k (-c * fputFreq N k * Real.sin (fputFreq N k * t)))

/-- Definitional unfolding of `harmonicModeMom`. -/
theorem harmonicModeMom_def (N : ℕ) (k : Fin N) (c : ℝ) :
    harmonicModeMom N k c =
      fun t ↦ fromNormalMode (Pi.single k (-c * fputFreq N k * Real.sin (fputFreq N k * t))) :=
  rfl

/-- Evaluation formula for `harmonicModeMom`. -/
@[simp, grind =]
theorem harmonicModeMom_apply (N : ℕ) (k : Fin N) (c t : ℝ) :
    harmonicModeMom N k c t =
      fromNormalMode (Pi.single k (-c * fputFreq N k * Real.sin (fputFreq N k * t))) :=
  rfl

/-- **Exact harmonic normal-mode oscillatory solution**: for `α = 0`, any mode `k : Fin N`, and
any amplitude `c : ℝ`, `(harmonicModeDisp N k c, harmonicModeMom N k c)` satisfies `IsFputSol`. -/
theorem isFputSol_harmonicMode {N : ℕ} (k : Fin N) (c : ℝ) :
    IsFputSol N 0 (harmonicModeDisp N k c) (harmonicModeMom N k c) := by
  rw [isFputSol_iff_isFputNormalSol]
  simp only [harmonicModeDisp_apply, harmonicModeMom_apply, toNormalMode_fromNormalMode]
  intro t l
  by_cases hlk : l = k
  · subst hlk
    simp only [Pi.single_eq_same]
    have harg : HasDerivAt (fun s : ℝ ↦ fputFreq N l * s) (fputFreq N l) t := by
      simpa using (hasDerivAt_id t).const_mul (fputFreq N l)
    have hq : HasDerivAt (fun s ↦ c * Real.cos (fputFreq N l * s))
        (-c * fputFreq N l * Real.sin (fputFreq N l * t)) t := by
      convert (harg.cos.const_mul c) using 1
      ring
    have hp : HasDerivAt (fun s ↦ -c * fputFreq N l * Real.sin (fputFreq N l * s))
        (-(fputFreq N l) ^ 2 * (c * Real.cos (fputFreq N l * t))) t := by
      convert (harg.sin.const_mul (-c * fputFreq N l)) using 1
      ring
    have hnl : fputNonlinearForce 0
        (fromNormalMode (Pi.single l (c * Real.cos (fputFreq N l * t)))) = 0 := by
      ext j
      simp [fputNonlinearForce_apply]
    rw [hnl, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
    exact ⟨hq, hp⟩
  · simp only [Pi.single_eq_of_ne hlk]
    have hnl : fputNonlinearForce 0
        (fromNormalMode (Pi.single k (c * Real.cos (fputFreq N k * t)))) = 0 := by
      ext j
      simp [fputNonlinearForce_apply]
    rw [hnl, Matrix.mulVec_zero, Pi.zero_apply, add_zero, mul_zero]
    exact ⟨hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ)⟩

/-- **Exact constant energy of the harmonic mode witness**: for `α = 0`, any mode `k : Fin N`,
amplitude `c : ℝ`, and time `t : ℝ`, the Hamiltonian equals `(1 / 2) * (c * fputFreq N k)^2`. -/
theorem fputHamiltonian_harmonicMode {N : ℕ} (k : Fin N) (c t : ℝ) :
    fputHamiltonian 0 (harmonicModeDisp N k c t) (harmonicModeMom N k c t) =
      (1 / 2 : ℝ) * (c * fputFreq N k) ^ 2 := by
  rw [harmonicModeDisp_apply, harmonicModeMom_apply, fputHamiltonian_fromNormalMode]
  have hnl : fputNonlinearPotential 0
      (fromNormalMode (Pi.single k (c * Real.cos (fputFreq N k * t)))) = 0 := by
    simp [fputNonlinearPotential_apply]
  rw [hnl, add_zero, Finset.sum_eq_single k]
  · simp only [fputModeEnergy_apply, Pi.single_eq_same]
    have htrig := Real.sin_sq_add_cos_sq (fputFreq N k * t)
    calc (1 / 2 : ℝ) * ((-c * fputFreq N k * Real.sin (fputFreq N k * t)) ^ 2 +
            (fputFreq N k) ^ 2 * (c * Real.cos (fputFreq N k * t)) ^ 2)
        = (1 / 2 : ℝ) * (c * fputFreq N k) ^ 2 *
            (Real.sin (fputFreq N k * t) ^ 2 + Real.cos (fputFreq N k * t) ^ 2) := by ring
      _ = (1 / 2 : ℝ) * (c * fputFreq N k) ^ 2 := by rw [htrig, mul_one]
  · intro l _ hlk
    simp [fputModeEnergy_apply, Pi.single_eq_of_ne hlk]
  · intro abs
    exact (abs (Finset.mem_univ k)).elim

/-- Nontriviality of `harmonicModeDisp` at `t = 0` for any nonzero amplitude `c ≠ 0`. -/
theorem harmonicModeDisp_zero_ne_zero {N : ℕ} (k : Fin N) {c : ℝ} (hc : c ≠ 0) :
    harmonicModeDisp N k c 0 ≠ 0 := by
  intro h0
  have h1 : toNormalMode (harmonicModeDisp N k c 0) k = 0 := by
    rw [h0, toNormalMode_apply, Matrix.mulVec_zero, Pi.zero_apply]
  rw [harmonicModeDisp_apply, toNormalMode_fromNormalMode, Pi.single_eq_same, mul_zero,
    Real.cos_zero, mul_one] at h1
  exact hc h1

end HarmonicWitnesses

end Papers.arxiv_2212_05644
