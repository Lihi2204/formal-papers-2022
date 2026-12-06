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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2212_05644.Disorder
public import Papers.arxiv_2212_05644.NormalModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Nonlinear-Only Disordered FPUT System and Non-Hamiltonian Obstruction

Formalization of the nonlinear-only disordered FPUT-`α` lattice in physical and normal-mode
coordinates, together with an exact Schwarz cross-partial obstruction showing that no `C²`
diagonal-weighted (or unweighted) potential exists whenever `α ≠ 0` and two adjacent tolerances
differ (Section 3, Eqs. (11)–(12), lines 202–255 and line 685) of
Zulkarnain, H. Susanto, and C. G. Antonopoulos (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.nonlinDisorderNonlinearForce`,
  `Papers.arxiv_2212_05644.nonlinDisorderForce`,
  `Papers.arxiv_2212_05644.nonlinDisorderForce_eq_neg_poissonTridiag_add_nonlinear`,
  `Papers.arxiv_2212_05644.IsNonlinDisorderSol`,
  `Papers.arxiv_2212_05644.IsNonlinDisorderNormalSol`,
  `Papers.arxiv_2212_05644.isNonlinDisorderSol_iff_isNonlinDisorderNormalSol`,
  `Papers.arxiv_2212_05644.isNonlinDisorderNormalSol_iff_isNonlinDisorderSol`,
  `Papers.arxiv_2212_05644.isNonlinDisorderSol_iff_second_order`: nonlinear-only disordered
  equations of motion in real space and DST-I normal-mode coordinates.
* `Papers.arxiv_2212_05644.hasDerivAt_nonlinDisorderForce_update_succ`,
  `Papers.arxiv_2212_05644.hasDerivAt_nonlinDisorderForce_update_self`,
  `Papers.arxiv_2212_05644.not_exists_diagWeightedPotential_nonlinDisorderForce`,
  `Papers.arxiv_2212_05644.not_exists_potential_nonlinDisorderForce`: proof that the
  nonlinear-only disordered system admits no `C²` potential whenever `α ≠ 0` and `v_j ≠ v_{j+1}`.
* `Papers.arxiv_2212_05644.isNonlinDisorderSol_zero`,
  `Papers.arxiv_2212_05644.isNonlinDisorderSol_harmonicMode`,
  `Papers.arxiv_2212_05644.disorder_ham_and_nonlin_witness`: equilibrium, harmonic, and joint
  symmetric/non-Hamiltonian witnesses.

## Source correspondence

* `fput_csf_arXiv.tex`, lines 202–255 and line 685:
  * Eqs. (11)–(12): `nonlinDisorderNonlinearForce`,
    `nonlinDisorderForce`, `IsNonlinDisorderSol`, `IsNonlinDisorderNormalSol`,
    `isNonlinDisorderSol_iff_isNonlinDisorderNormalSol`,
    `not_exists_diagWeightedPotential_nonlinDisorderForce`,
    `not_exists_potential_nonlinDisorderForce`.

## Formalization Notes

* Line 243 (`Section 3`): "applying a two normal-mode approximation to Eqs. (2)" is a
  minor cross-reference slip for Eqs. (11)–(12).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_05644

/-! ### 1. Nonlinear-Only Disordered System in Real Space and Normal Modes -/

section NonlinearDisorder

/-- Nonlinear force `α * ((v_{j + 1} x_{j + 1} - v_j x_j)^2 - (v_j x_j - v_{j - 1} x_{j - 1})^2)`
with disorder in the nonlinear coupling terms only. -/
def nonlinDisorderNonlinearForce {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) : ℝ :=
  α * ((symDisorderStretch v x j.succ) ^ 2 - (symDisorderStretch v x j.castSucc) ^ 2)

/-- Definitional unfolding of `nonlinDisorderNonlinearForce`. -/
theorem nonlinDisorderNonlinearForce_def {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) :
    nonlinDisorderNonlinearForce α v x =
      fun j ↦ α * ((symDisorderStretch v x j.succ) ^ 2 -
        (symDisorderStretch v x j.castSucc) ^ 2) :=
  by rfl

/-- Component formula for `nonlinDisorderNonlinearForce`. -/
@[simp, grind =]
theorem nonlinDisorderNonlinearForce_apply {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) :
    nonlinDisorderNonlinearForce α v x j =
      α * ((symDisorderStretch v x j.succ) ^ 2 - (symDisorderStretch v x j.castSucc) ^ 2) :=
  by rfl

/-- Homogeneous specialization (`v = 1`) of `nonlinDisorderNonlinearForce`. -/
theorem nonlinDisorderNonlinearForce_one {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    nonlinDisorderNonlinearForce α 1 x j = fputNonlinearForce α x j := by
  simp [nonlinDisorderNonlinearForce_apply, fputNonlinearForce_apply]

/-- Total force acting on particle `j : Fin N` in the nonlinear-only disordered FPUT system. -/
def nonlinDisorderForce {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) : ℝ :=
  (bondStretch x j.succ - bondStretch x j.castSucc) + nonlinDisorderNonlinearForce α v x j

/-- Definitional unfolding of `nonlinDisorderForce`. -/
theorem nonlinDisorderForce_def {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) :
    nonlinDisorderForce α v x =
      fun j ↦ (bondStretch x j.succ - bondStretch x j.castSucc) +
        nonlinDisorderNonlinearForce α v x j :=
  by rfl

/-- Component formula for `nonlinDisorderForce`. -/
@[simp, grind =]
theorem nonlinDisorderForce_apply {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) :
    nonlinDisorderForce α v x j =
      (bondStretch x j.succ - bondStretch x j.castSucc) +
        nonlinDisorderNonlinearForce α v x j :=
  by rfl

/-- Homogeneous specialization (`v = 1`) of `nonlinDisorderForce`. -/
theorem nonlinDisorderForce_one {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    nonlinDisorderForce α 1 x j = fputForce α x j := by
  rw [nonlinDisorderForce_apply, nonlinDisorderNonlinearForce_one, fputForce_apply,
    fputNonlinearForce_apply]
  ring

/-- Decomposition of `nonlinDisorderForce` into `-(T_N *ᵥ x)` and
`nonlinDisorderNonlinearForce`. -/
theorem nonlinDisorderForce_eq_neg_poissonTridiag_add_nonlinear {N : ℕ} (α : ℝ)
    (v x : Fin N → ℝ) (j : Fin N) :
    nonlinDisorderForce α v x j =
      -(Matrix.poissonTridiag N *ᵥ x) j + nonlinDisorderNonlinearForce α v x j := by
  have hlin := fputForce_eq_neg_poissonTridiag_add_nonlinear 0 x j
  have h0 : fputForce 0 x j = bondStretch x j.succ - bondStretch x j.castSucc := by
    rw [fputForce_apply]; ring
  rw [h0, show fputNonlinearForce 0 x j = 0 by rw [fputNonlinearForce_apply, zero_mul],
    add_zero] at hlin
  rw [nonlinDisorderForce_apply, hlin]

/-- First-order equations of motion for the nonlinear-only disordered FPUT system. -/
def IsNonlinDisorderSol (N : ℕ) (α : ℝ) (v : Fin N → ℝ) (x p : ℝ → Fin N → ℝ) : Prop :=
  ∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t ∧
    HasDerivAt (fun s ↦ p s j) (nonlinDisorderForce α v (x t) j) t

/-- Definitional equality for `IsNonlinDisorderSol`. -/
theorem isNonlinDisorderSol_def (N : ℕ) (α : ℝ) (v : Fin N → ℝ) (x p : ℝ → Fin N → ℝ) :
    IsNonlinDisorderSol N α v x p =
      (∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t ∧
        HasDerivAt (fun s ↦ p s j) (nonlinDisorderForce α v (x t) j) t) :=
  by rfl

/-- Characterization of `IsNonlinDisorderSol`. -/
@[simp, grind =]
theorem isNonlinDisorderSol_iff {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {x p : ℝ → Fin N → ℝ} :
    IsNonlinDisorderSol N α v x p ↔
      ∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t ∧
        HasDerivAt (fun s ↦ p s j) (nonlinDisorderForce α v (x t) j) t :=
  Iff.rfl

private lemma hasDerivAt_second_order_iff {x p F : ℝ → ℝ} :
    (∀ t, HasDerivAt x (p t) t ∧ HasDerivAt p (F t) t) ↔
      (∀ t, HasDerivAt x (p t) t) ∧ (∀ t, HasDerivAt (deriv x) (F t) t) := by
  constructor
  · intro h
    refine ⟨fun t ↦ (h t).1, fun t ↦ ?_⟩
    rw [show deriv x = p from funext fun s ↦ (h s).1.deriv]
    exact (h t).2
  · rintro ⟨hx, hxx⟩ t
    refine ⟨hx t, ?_⟩
    rw [show p = deriv x from funext fun s ↦ (hx s).deriv.symm]
    exact hxx t

/-- Equivalence between `IsNonlinDisorderSol` and the second-order ODE
`x''_j = nonlinDisorderForce α v x j`. -/
theorem isNonlinDisorderSol_iff_second_order {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {x p : ℝ → Fin N → ℝ} :
    IsNonlinDisorderSol N α v x p ↔
      (∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t) ∧
        (∀ t j, HasDerivAt (fun s ↦ deriv (fun u ↦ x u j) s)
          (nonlinDisorderForce α v (x t) j) t) := by
  rw [isNonlinDisorderSol_iff, forall_comm]
  exact ⟨fun h ↦ ⟨fun t j ↦ (h j t).1, fun t j ↦ (hasDerivAt_second_order_iff.mp (h j)).2 t⟩,
    fun ⟨h1, h2⟩ j ↦ hasDerivAt_second_order_iff.mpr ⟨fun t ↦ h1 t j, fun t ↦ h2 t j⟩⟩

/-- Homogeneous specialization (`v = fun _ ↦ 1`) of `IsNonlinDisorderSol`. -/
theorem isNonlinDisorderSol_one_iff {N : ℕ} {α : ℝ} {x p : ℝ → Fin N → ℝ} :
    IsNonlinDisorderSol N α (fun _ ↦ 1) x p ↔ IsFputSol N α x p := by
  simp only [isNonlinDisorderSol_iff, isFputSol_iff]
  rw [show (fun _ : Fin N ↦ (1 : ℝ)) = 1 from rfl]
  simp_rw [fun t j ↦ nonlinDisorderForce_one α (x t) j]

/-- Normal-mode equations of motion for the nonlinear-only disordered system:
`Q'_k = P_k` and `P'_k = -ω_k^2 Q_k + (A⁻¹ F̂(A Q))_k`. -/
def IsNonlinDisorderNormalSol (N : ℕ) (α : ℝ) (v : Fin N → ℝ) (Q P : ℝ → Fin N → ℝ) : Prop :=
  ∀ t k, HasDerivAt (fun s ↦ Q s k) (P t k) t ∧
    HasDerivAt (fun s ↦ P s k)
      (-(fputFreq N k) ^ 2 * Q t k +
        ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
          nonlinDisorderNonlinearForce α v (fromNormalMode (Q t))) k) t

/-- Definitional equality for `IsNonlinDisorderNormalSol`. -/
theorem isNonlinDisorderNormalSol_def (N : ℕ) (α : ℝ) (v : Fin N → ℝ) (Q P : ℝ → Fin N → ℝ) :
    IsNonlinDisorderNormalSol N α v Q P =
      (∀ t k, HasDerivAt (fun s ↦ Q s k) (P t k) t ∧
        HasDerivAt (fun s ↦ P s k)
          (-(fputFreq N k) ^ 2 * Q t k +
            ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
              nonlinDisorderNonlinearForce α v (fromNormalMode (Q t))) k) t) :=
  by rfl

/-- Characterization of `IsNonlinDisorderNormalSol`. -/
@[simp, grind =]
theorem isNonlinDisorderNormalSol_iff {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {Q P : ℝ → Fin N → ℝ} :
    IsNonlinDisorderNormalSol N α v Q P ↔
      ∀ t k, HasDerivAt (fun s ↦ Q s k) (P t k) t ∧
        HasDerivAt (fun s ↦ P s k)
          (-(fputFreq N k) ^ 2 * Q t k +
            ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
              nonlinDisorderNonlinearForce α v (fromNormalMode (Q t))) k) t :=
  Iff.rfl

private lemma toNormalMode_nonlinDisorderForce {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (k : Fin N) :
    toNormalMode (nonlinDisorderForce α v x) k =
      -(fputFreq N k) ^ 2 * toNormalMode x k +
        ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
          nonlinDisorderNonlinearForce α v (fromNormalMode (toNormalMode x))) k := by
  have hF : nonlinDisorderForce α v x =
      -(Matrix.poissonTridiag N *ᵥ x) + nonlinDisorderNonlinearForce α v x :=
    funext (nonlinDisorderForce_eq_neg_poissonTridiag_add_nonlinear α v x)
  have hlin : (Matrix.dstOneMatrix N *ᵥ (Matrix.poissonTridiag N *ᵥ x)) k =
      (fputFreq N k) ^ 2 * toNormalMode x k := by
    rw [Matrix.mulVec_mulVec, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.dstOneMatrix_mul_self, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← toNormalMode_def, fputFreq_sq]
  rw [toNormalMode_apply, hF, Matrix.mulVec_add, Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply,
    hlin, Matrix.dstOneMatrix_inv, fromNormalMode_toNormalMode, neg_mul]

private lemma hasDerivAt_dstOne_mulVec {N : ℕ} {x w : ℝ → Fin N → ℝ} {t : ℝ}
    (hx : ∀ j, HasDerivAt (fun s ↦ x s j) (w t j) t) (k : Fin N) :
    HasDerivAt (fun s ↦ (Matrix.dstOneMatrix N *ᵥ x s) k)
      ((Matrix.dstOneMatrix N *ᵥ w t) k) t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hx j).const_mul _

/-- **Equivalence of real-space and normal-mode dynamics** for the nonlinear-only disordered FPUT
system. -/
theorem isNonlinDisorderSol_iff_isNonlinDisorderNormalSol {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {x p : ℝ → Fin N → ℝ} :
    IsNonlinDisorderSol N α v x p ↔
      IsNonlinDisorderNormalSol N α v
        (fun t ↦ toNormalMode (x t)) (fun t ↦ toNormalMode (p t)) := by
  constructor
  · intro hsol t k
    refine ⟨by simpa only [toNormalMode_apply] using
      hasDerivAt_dstOne_mulVec (x := x) (w := p) (fun j ↦ (hsol t j).1) k, ?_⟩
    simpa only [toNormalMode_apply] using
      (hasDerivAt_dstOne_mulVec (x := p) (w := fun s j ↦ nonlinDisorderForce α v (x s) j)
        (fun j ↦ (hsol t j).2) k).congr_deriv (by
          simpa only [toNormalMode_apply] using toNormalMode_nonlinDisorderForce α v (x t) k)
  · intro hnsol t j
    have hx := hasDerivAt_dstOne_mulVec (x := fun s ↦ toNormalMode (x s))
      (w := fun s ↦ toNormalMode (p s)) (fun k ↦ (hnsol t k).1) j
    simp only [← fromNormalMode_apply, fromNormalMode_toNormalMode] at hx
    refine ⟨hx, ?_⟩
    have hp := hasDerivAt_dstOne_mulVec (x := fun s ↦ toNormalMode (p s))
      (w := fun s k ↦ -(fputFreq N k) ^ 2 * toNormalMode (x s) k +
        ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
          nonlinDisorderNonlinearForce α v (fromNormalMode (toNormalMode (x s)))) k)
      (fun k ↦ (hnsol t k).2) j
    rw [show (fun s ↦ (Matrix.dstOneMatrix N *ᵥ fun k ↦ toNormalMode (p s) k) j) = fun s ↦ p s j
      from funext fun s ↦ by
        change (Matrix.dstOneMatrix N *ᵥ toNormalMode (p s)) j = p s j
        rw [← fromNormalMode_apply, fromNormalMode_toNormalMode]] at hp
    refine hp.congr_deriv ?_
    have hvec : (fun k ↦ -(fputFreq N k) ^ 2 * toNormalMode (x t) k +
          ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
            nonlinDisorderNonlinearForce α v (fromNormalMode (toNormalMode (x t)))) k) =
        toNormalMode (nonlinDisorderForce α v (x t)) :=
      funext fun k ↦ (toNormalMode_nonlinDisorderForce α v (x t) k).symm
    rw [hvec, ← fromNormalMode_apply, fromNormalMode_toNormalMode]

/-- Inverse-transform equivalence between normal-mode solutions `(Q, P)` and real-space
solutions `(fromNormalMode ∘ Q, fromNormalMode ∘ P)`. -/
theorem isNonlinDisorderNormalSol_iff_isNonlinDisorderSol {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {Q P : ℝ → Fin N → ℝ} :
    IsNonlinDisorderNormalSol N α v Q P ↔
      IsNonlinDisorderSol N α v (fun t ↦ fromNormalMode (Q t)) (fun t ↦ fromNormalMode (P t)) := by
  rw [isNonlinDisorderSol_iff_isNonlinDisorderNormalSol]
  simp only [toNormalMode_fromNormalMode]

/-- Second-order ODE equivalence for `IsNonlinDisorderNormalSol`. -/
theorem isNonlinDisorderNormalSol_iff_second_order {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {Q P : ℝ → Fin N → ℝ} :
    IsNonlinDisorderNormalSol N α v Q P ↔
      (∀ t k, HasDerivAt (fun s ↦ Q s k) (P t k) t) ∧
        (∀ t k, HasDerivAt (fun s ↦ deriv (fun u ↦ Q u k) s)
          (-(fputFreq N k) ^ 2 * Q t k +
            ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
              nonlinDisorderNonlinearForce α v (fromNormalMode (Q t))) k) t) := by
  rw [isNonlinDisorderNormalSol_iff, forall_comm]
  exact ⟨fun h ↦ ⟨fun t k ↦ (h k t).1, fun t k ↦ (hasDerivAt_second_order_iff.mp (h k)).2 t⟩,
    fun ⟨h1, h2⟩ k ↦ hasDerivAt_second_order_iff.mpr ⟨fun t ↦ h1 t k, fun t ↦ h2 t k⟩⟩

/-- Homogeneous specialization (`v = fun _ ↦ 1`) of `IsNonlinDisorderNormalSol`. -/
theorem isNonlinDisorderNormalSol_one_iff {N : ℕ} {α : ℝ} {Q P : ℝ → Fin N → ℝ} :
    IsNonlinDisorderNormalSol N α (fun _ ↦ 1) Q P ↔ IsFputNormalSol N α Q P := by
  simp only [isNonlinDisorderNormalSol_iff, isFputNormalSol_iff]
  rw [show (fun _ : Fin N ↦ (1 : ℝ)) = 1 from rfl]
  simp_rw [fun t ↦ funext fun j ↦ nonlinDisorderNonlinearForce_one α (fromNormalMode (Q t)) j]

end NonlinearDisorder

/-! ### 2. Non-Hamiltonian Schwarz Cross-Partial Obstruction -/

section NonHamiltonianObstruction

private lemma padDisp_update_of_ne {N : ℕ} (x : Fin N → ℝ) {b : Fin N} (s : ℝ) {k : ℕ}
    (hk : k ≠ b.1 + 1) : padDisp (Function.update x b s) k = padDisp x k := by
  simp only [padDisp_apply]
  split_ifs with h
  · have hne : (⟨k - 1, by omega⟩ : Fin N) ≠ b := fun heq ↦ hk (by
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega)
    exact Function.update_of_ne hne s x
  · rfl

/-- Adjacent forward cross-partial of `nonlinDisorderForce`: differentiating the `j`-th force
component with respect to coordinate `j + 1` gives
`1 + 2 α v_{j+1} (v_{j+1} x_{j+1} - v_j x_j)`. -/
theorem hasDerivAt_nonlinDisorderForce_update_succ {N : ℕ} (α : ℝ) (v x : Fin N → ℝ)
    {j : Fin N} (hj : j.1 + 1 < N) :
    let j1 : Fin N := ⟨j.1 + 1, hj⟩
    HasDerivAt (fun s ↦ nonlinDisorderForce α v (Function.update x j1 s) j)
      (1 + 2 * α * v j1 * (v j1 * x j1 - v j * x j)) (x j1) := by
  intro j1
  have hjne : j ≠ j1 := Fin.ne_of_val_ne (by dsimp [j1]; omega)
  have hEq : (fun s ↦ nonlinDisorderForce α v (Function.update x j1 s) j) =
      fun s ↦ (s - x j - bondStretch x j.castSucc) +
        α * ((v j1 * s - v j * x j) ^ 2 - (symDisorderStretch v x j.castSucc) ^ 2) := by
    ext s
    have hb1 : bondStretch (Function.update x j1 s) j.succ = s - x j := by
      rw [bondStretch_apply, Fin.val_succ, show j.1 + 1 + 1 = j1.1 + 1 from rfl,
        padDisp_succ_fin, padDisp_succ_fin, Function.update_self, Function.update_of_ne hjne]
    have hb2 : bondStretch (Function.update x j1 s) j.castSucc = bondStretch x j.castSucc := by
      rw [bondStretch_apply, bondStretch_apply, padDisp_update_of_ne x s (by simp [j1]),
        padDisp_update_of_ne x s (by simp [j1]; omega)]
    have hs1 : symDisorderStretch v (Function.update x j1 s) j.succ = v j1 * s - v j * x j := by
      rw [symDisorderStretch_eq_padDisp_mul, Fin.val_succ, show j.1 + 1 + 1 = j1.1 + 1 from rfl,
        padDisp_succ_fin, padDisp_succ_fin, padDisp_succ_fin, padDisp_succ_fin,
        Function.update_self, Function.update_of_ne hjne]
    have hs2 : symDisorderStretch v (Function.update x j1 s) j.castSucc =
        symDisorderStretch v x j.castSucc := by
      rw [symDisorderStretch_eq_padDisp_mul, symDisorderStretch_eq_padDisp_mul,
        padDisp_update_of_ne x s (by simp [j1]), padDisp_update_of_ne x s (by simp [j1]; omega)]
    rw [nonlinDisorderForce_apply, nonlinDisorderNonlinearForce_apply, hb1, hb2, hs1, hs2]
  rw [hEq]
  have hlin : HasDerivAt (fun s : ℝ ↦ s - x j - bondStretch x j.castSucc) 1 (x j1) := by
    simpa using ((hasDerivAt_id (x j1)).sub_const (x j)).sub_const (bondStretch x j.castSucc)
  have hsq : HasDerivAt (fun s : ℝ ↦ v j1 * s - v j * x j) (v j1) (x j1) := by
    simpa using ((hasDerivAt_id (x j1)).const_mul (v j1)).sub_const (v j * x j)
  have hpow : HasDerivAt
      (fun s : ℝ ↦ α * ((v j1 * s - v j * x j) ^ 2 - (symDisorderStretch v x j.castSucc) ^ 2))
      (2 * α * v j1 * (v j1 * x j1 - v j * x j)) (x j1) := by
    convert (((hsq.pow 2).sub_const _).const_mul α) using 1; ring
  exact hlin.add hpow

/-- Adjacent backward cross-partial of `nonlinDisorderForce`: differentiating the `(j + 1)`-th
force component with respect to coordinate `j` gives `1 + 2 α v_j (v_{j+1} x_{j+1} - v_j x_j)`. -/
theorem hasDerivAt_nonlinDisorderForce_update_self {N : ℕ} (α : ℝ) (v x : Fin N → ℝ)
    {j : Fin N} (hj : j.1 + 1 < N) :
    let j1 : Fin N := ⟨j.1 + 1, hj⟩
    HasDerivAt (fun s ↦ nonlinDisorderForce α v (Function.update x j s) j1)
      (1 + 2 * α * v j * (v j1 * x j1 - v j * x j)) (x j) := by
  intro j1
  have hjne : j1 ≠ j := Fin.ne_of_val_ne (by dsimp [j1]; omega)
  have hEq : (fun s ↦ nonlinDisorderForce α v (Function.update x j s) j1) =
      fun s ↦ (bondStretch x j1.succ - (x j1 - s)) +
        α * ((symDisorderStretch v x j1.succ) ^ 2 - (v j1 * x j1 - v j * s) ^ 2) := by
    ext s
    have hb1 : bondStretch (Function.update x j s) j1.succ = bondStretch x j1.succ := by
      rw [bondStretch_apply, bondStretch_apply, padDisp_update_of_ne x s (by simp [j1]; omega),
        padDisp_update_of_ne x s (by simp [j1])]
    have hb2 : bondStretch (Function.update x j s) j1.castSucc = x j1 - s := by
      rw [bondStretch_apply, Fin.val_castSucc, padDisp_succ_fin, show j1.1 = j.1 + 1 from rfl,
        padDisp_succ_fin, Function.update_of_ne hjne, Function.update_self]
    have hs1 : symDisorderStretch v (Function.update x j s) j1.succ =
        symDisorderStretch v x j1.succ := by
      rw [symDisorderStretch_eq_padDisp_mul, symDisorderStretch_eq_padDisp_mul,
        padDisp_update_of_ne x s (by simp [j1]; omega), padDisp_update_of_ne x s (by simp [j1])]
    have hs2 : symDisorderStretch v (Function.update x j s) j1.castSucc =
        v j1 * x j1 - v j * s := by
      rw [symDisorderStretch_eq_padDisp_mul, Fin.val_castSucc, padDisp_succ_fin, padDisp_succ_fin,
        show j1.1 = j.1 + 1 from rfl, padDisp_succ_fin, padDisp_succ_fin,
        Function.update_of_ne hjne, Function.update_self]
    rw [nonlinDisorderForce_apply, nonlinDisorderNonlinearForce_apply, hb1, hb2, hs1, hs2]
  rw [hEq]
  have hlin : HasDerivAt (fun s : ℝ ↦ bondStretch x j1.succ - (x j1 - s)) 1 (x j) := by
    simpa using (((hasDerivAt_id (x j)).const_sub (x j1)).const_sub (bondStretch x j1.succ))
  have harg : HasDerivAt (fun s : ℝ ↦ v j1 * x j1 - v j * s) (-v j) (x j) := by
    simpa using (((hasDerivAt_id (x j)).const_mul (v j)).const_sub (v j1 * x j1))
  have hnl : HasDerivAt
      (fun s : ℝ ↦ α * ((symDisorderStretch v x j1.succ) ^ 2 - (v j1 * x j1 - v j * s) ^ 2))
      (2 * α * v j * (v j1 * x j1 - v j * x j)) (x j) := by
    convert (((harg.pow 2).const_sub _).const_mul α) using 1; ring
  exact hlin.add hnl

private lemma hasDerivAt_update_pi {N : ℕ} (x : Fin N → ℝ) (b : Fin N) :
    HasDerivAt (fun s : ℝ ↦ Function.update x b s) (Pi.single b (1 : ℝ)) (x b) := by
  have hEq : (fun s : ℝ ↦ Function.update x b s) = fun s ↦ x + (s - x b) • Pi.single b (1 : ℝ) := by
    ext s i; by_cases hi : i = b <;> simp [hi, Function.update_of_ne]
  rw [hEq]
  have hd : HasDerivAt (fun s : ℝ ↦ s - x b) 1 (x b) := by
    simpa using (hasDerivAt_id (x b)).sub_const (x b)
  simpa using (hd.smul_const (Pi.single b (1 : ℝ))).const_add x

private lemma weighted_cross_partial_eq_of_potential {N : ℕ} {α : ℝ} {v w : Fin N → ℝ}
    {V : (Fin N → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    (hpot : ∀ x j, w j * nonlinDisorderForce α v x j = -fderiv ℝ V x (Pi.single j 1))
    {j : Fin N} (hj : j.1 + 1 < N) (x : Fin N → ℝ) :
    let j1 : Fin N := ⟨j.1 + 1, hj⟩
    w j * (1 + 2 * α * v j1 * (v j1 * x j1 - v j * x j)) =
      w j1 * (1 + 2 * α * v j * (v j1 * x j1 - v j * x j)) := by
  intro j1
  have hVc : ContDiffAt ℝ 2 V x := hV.contDiffAt
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hVc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym : fderiv ℝ (fderiv ℝ V) x (Pi.single j1 1) (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ V) x (Pi.single j 1) (Pi.single j1 1) :=
    (hVc.isSymmSndFDerivAt (by simp)).eq (Pi.single j1 1) (Pi.single j 1)
  have hline : ∀ a b : Fin N,
      HasDerivAt (fun s ↦ w a * nonlinDisorderForce α v (Function.update x b s) a)
        (-fderiv ℝ (fderiv ℝ V) x (Pi.single b 1) (Pi.single a 1)) (x b) := fun a b ↦ by
    let ev : ((Fin N → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)
    have hVline : HasDerivAt (fun s ↦ fderiv ℝ V (Function.update x b s) (Pi.single a 1))
        (fderiv ℝ (fderiv ℝ V) x (Pi.single b 1) (Pi.single a 1)) (x b) := by
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ V y (Pi.single a 1))
          (ev.comp (fderiv ℝ (fderiv ℝ V) x)) (Function.update x b (x b)) := by
        rw [Function.update_eq_self]
        exact ev.hasFDerivAt.comp x hf'_diff.hasFDerivAt
      simpa [ev] using! h1.comp_hasDerivAt (x b) (hasDerivAt_update_pi x b)
    rw [show (fun s ↦ w a * nonlinDisorderForce α v (Function.update x b s) a) =
        fun s ↦ -fderiv ℝ V (Function.update x b s) (Pi.single a 1) from
      funext fun s ↦ hpot (Function.update x b s) a]
    exact hVline.neg
  have h1 := (hline j j1).unique ((hasDerivAt_nonlinDisorderForce_update_succ α v x hj).const_mul
    (w j))
  have h2 := (hline j1 j).unique ((hasDerivAt_nonlinDisorderForce_update_self α v x hj).const_mul
    (w j1))
  linarith [hsym, h1, h2]

/-- **Non-Hamiltonian obstruction with arbitrary nonzero diagonal weights**: whenever `α ≠ 0`,
all weights `w j` are nonzero, and two adjacent tolerances `v j` and `v (j + 1)` differ, there
is no `C²` potential `V` satisfying `w j * nonlinDisorderForce α v x j = -∂_{x_j} V(x)`. -/
theorem not_exists_diagWeightedPotential_nonlinDisorderForce {N : ℕ} {α : ℝ} {v w : Fin N → ℝ}
    (hα : α ≠ 0) (hw : ∀ j, w j ≠ 0)
    (hv : ∃ j : Fin N, ∃ hj : j.1 + 1 < N, v j ≠ v ⟨j.1 + 1, hj⟩) :
    ¬ ∃ V : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 V ∧
      ∀ x j, w j * nonlinDisorderForce α v x j = -fderiv ℝ V x (Pi.single j 1) := by
  rintro ⟨V, hV, hpot⟩
  obtain ⟨j, hj, hvne⟩ := hv
  let j1 : Fin N := ⟨j.1 + 1, hj⟩
  have hjne : j ≠ j1 := Fin.ne_of_val_ne (by dsimp [j1]; omega)
  have h0 := weighted_cross_partial_eq_of_potential hV hpot hj (0 : Fin N → ℝ)
  simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero, mul_one] at h0
  have hne : ∀ y : ℝ, y ≠ 0 → 2 * w j * α * y * (v j1 - v j) ≠ 0 := fun y hy ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hw j)) hα) hy)
      (sub_ne_zero.mpr hvne.symm)
  by_cases hv1 : v j1 ≠ 0
  · have h1 := weighted_cross_partial_eq_of_potential hV hpot hj (Pi.single j1 (1 : ℝ))
    rw [show (⟨j.1 + 1, hj⟩ : Fin N) = j1 from rfl] at h1
    simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hjne, mul_zero, sub_zero] at h1
    exact hne (v j1) hv1 (by rw [← h0] at h1; linarith)
  · push Not at hv1
    have hvj : v j ≠ 0 := fun h0' ↦ hvne (h0'.trans hv1.symm)
    have h1 := weighted_cross_partial_eq_of_potential hV hpot hj (Pi.single j (1 : ℝ))
    rw [show (⟨j.1 + 1, hj⟩ : Fin N) = j1 from rfl] at h1
    simp only [Pi.single_eq_of_ne hjne.symm, mul_zero, zero_sub, Pi.single_eq_same,
      mul_one] at h1
    exact hne (v j) hvj (by rw [← h0] at h1; linarith)

/-- **Non-Hamiltonian obstruction (unweighted)**: whenever `α ≠ 0` and two adjacent tolerances
`v j` and `v (j + 1)` differ, `nonlinDisorderForce α v` admits no `C²` potential `V`. -/
theorem not_exists_potential_nonlinDisorderForce {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    (hα : α ≠ 0) (hv : ∃ j : Fin N, ∃ hj : j.1 + 1 < N, v j ≠ v ⟨j.1 + 1, hj⟩) :
    ¬ ∃ V : (Fin N → ℝ) → ℝ,
      ContDiff ℝ 2 V ∧ ∀ x j, nonlinDisorderForce α v x j = -fderiv ℝ V x (Pi.single j 1) := by
  intro ⟨V, hV, hpot⟩
  refine not_exists_diagWeightedPotential_nonlinDisorderForce (w := fun _ ↦ 1) hα
    (fun _ ↦ one_ne_zero) hv ⟨V, hV, fun x j ↦ ?_⟩
  simpa only [one_mul] using hpot x j

end NonHamiltonianObstruction

/-! ### 3. Equilibrium, Harmonic, and Joint Non-Hamiltonian Witnesses -/

section Witnesses

/-- Zero equilibrium solution witness for `IsNonlinDisorderSol`. -/
theorem isNonlinDisorderSol_zero (N : ℕ) (α : ℝ) (v : Fin N → ℝ) :
    IsNonlinDisorderSol N α v (fun _ _ ↦ 0) (fun _ _ ↦ 0) := fun t j ↦ by
  have hf0 : nonlinDisorderForce α v (fun _ ↦ (0 : ℝ)) j = 0 := by
    simp [nonlinDisorderForce_apply, nonlinDisorderNonlinearForce_apply, symDisorderStretch_apply,
      bondStretch_apply, padDisp_apply]
  exact ⟨hasDerivAt_const t (0 : ℝ), by rw [hf0]; exact hasDerivAt_const t (0 : ℝ)⟩

/-- Exact linear oscillatory solution witness for `IsNonlinDisorderSol` at `α = 0` and any
tolerance profile `v`. -/
theorem isNonlinDisorderSol_harmonicMode {N : ℕ} (v : Fin N → ℝ) (k : Fin N) (c : ℝ) :
    IsNonlinDisorderSol N 0 v (harmonicModeDisp N k c) (harmonicModeMom N k c) := fun t j ↦ by
  have h0 := isFputSol_harmonicMode k c
  rw [isFputSol_iff] at h0
  have hforce : nonlinDisorderForce 0 v (harmonicModeDisp N k c t) j =
      fputForce 0 (harmonicModeDisp N k c t) j := by
    rw [nonlinDisorderForce_apply, nonlinDisorderNonlinearForce_apply, zero_mul, add_zero,
      fputForce_apply]
    ring
  exact ⟨(h0 t j).1, by rw [hforce]; exact (h0 t j).2⟩

/-- **Joint witness for symmetric Hamiltonian and nonlinear-only non-Hamiltonian dynamics** at
`N = 3`, `τ = 20`, `α = 1 / 4`, `v₀ = ![4 / 5, 6 / 5, 4 / 5]`: both systems admit equilibrium
solutions and non-vanishing forces, the symmetric system conserves its positive Hamiltonian, and
no nonzero diagonal weight makes `nonlinDisorderForce` derive from a `C²` potential. -/
theorem disorder_ham_and_nonlin_witness :
    let v₀ : Fin 3 → ℝ := ![4 / 5, 6 / 5, 4 / 5]
    IsToleranceProfile 20 v₀ ∧ (∀ j, v₀ j ≠ 0) ∧
      IsSymDisorderHamSol 3 (1 / 4) v₀ (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      0 < symDisorderHamiltonian (1 / 4) v₀ (Pi.single 0 1) (Pi.single 1 1) ∧
      symDisorderForce (1 / 4) v₀ (Pi.single 0 1) ≠ 0 ∧
      IsNonlinDisorderSol 3 (1 / 4) v₀ (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      nonlinDisorderForce (1 / 4) v₀ (Pi.single 0 1) ≠ 0 ∧
      ∀ w : Fin 3 → ℝ, (∀ j, w j ≠ 0) →
        ¬ ∃ V : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 2 V ∧
          ∀ x j, w j * nonlinDisorderForce (1 / 4) v₀ x j = -fderiv ℝ V x (Pi.single j 1) := by
  intro v₀
  have htol : IsToleranceProfile 20 v₀ := (isToleranceProfile_iff 20 v₀).mpr fun j ↦ by
    fin_cases j <;> norm_num [v₀, Set.mem_Icc]
  have hv_ne : ∀ j, v₀ j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [v₀]
  have hHpos : 0 < symDisorderHamiltonian (1 / 4) v₀ (Pi.single 0 1) (Pi.single 1 1) := by
    rw [symDisorderHamiltonian_apply, symDisorderPotential_eq_sum_stretch, Fin.sum_univ_three,
      Fin.sum_univ_four]
    simp only [symDisorderStretch_eq_padDisp_mul, padDisp_apply, v₀]
    norm_num
  have hFsym : symDisorderForce (1 / 4) v₀ (Pi.single 0 1) ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 1
    simp only [symDisorderForce_eq_stretch, symDisorderStretch_eq_padDisp_mul, padDisp_apply,
      v₀, Pi.zero_apply] at h1
    norm_num at h1
  have hFnl : nonlinDisorderForce (1 / 4) v₀ (Pi.single 0 1) ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 1
    simp only [nonlinDisorderForce_apply, nonlinDisorderNonlinearForce_apply,
      symDisorderStretch_eq_padDisp_mul, bondStretch_apply, padDisp_apply, v₀,
      Pi.zero_apply] at h1
    norm_num at h1
  exact ⟨htol, hv_ne, isSymDisorderHamSol_zero 3 (1 / 4) v₀, hHpos, hFsym,
    isNonlinDisorderSol_zero 3 (1 / 4) v₀, hFnl, fun w hw ↦
      not_exists_diagWeightedPotential_nonlinDisorderForce (by norm_num) hw
        ⟨0, by decide, by norm_num [v₀]⟩⟩

end Witnesses

end Papers.arxiv_2212_05644
