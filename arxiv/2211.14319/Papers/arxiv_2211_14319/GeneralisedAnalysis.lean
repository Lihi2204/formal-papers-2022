module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Svanberg, "Theories with
   higher-order time derivatives and the Ostrogradsky ghost", arXiv:2211.14319 (v1),
   https://arxiv.org/abs/2211.14319. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.HigherEulerLagrange
public import PaperLib.Dynamics.Hamiltonian.Ostrogradsky
public import PaperLib.Dynamics.Hamiltonian.DegenerateLagrangian
public import PaperLib.Dynamics.Hamiltonian.DiracConstraints

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Matrix.Block

/-!
# Generalised Higher-Order Hamiltonian Analysis

Formalization under standard Lean axioms of Section 5 (`\label{sec:genHA}`, lines 808–849) of
Eleonora Svanberg's thesis *Theories with higher-order time derivatives and the Ostrogradsky ghost*
(`arXiv:2211.14319v1`).

## Main declarations

- **State reduction & augmented Lagrangian**: `genJetCoords`, `genJetCoords_def`,
  `genJetCoords_apply`, `genJetCoords_zero`, `genJetCoords_one`,
  `hasDerivAt_genJetCoords_castSucc`, `hasDerivAt_genJetCoords_last`, `snoc_genJetCoords_last`,
  `packGenState`, `unpackGenX`, `unpackGenLam`, `genAugmentedLagrangian`,
  `genAugmentedLagrangian_def`, `genAugmentedLagrangian_pack`,
  `genHigherEulerLagrange_eq_zero_iff`, `genLagrangeMultiplier_solution_eq_jet_momentum`.
- **Canonical momenta, primary constraints & degeneracy**:
  `canonicalMomenta_genAugmentedLagrangian_castSucc`,
  `canonicalMomenta_genAugmentedLagrangian_last`, `canonicalMomenta_genAugmentedLagrangian_lam`,
  `det_kineticMatrix_genAugmentedLagrangian_eq_zero`, `genPrimaryPsi`, `genPrimaryPi`,
  `genPrimaryConstraints`, `mem_constraintSurface_genPrimaryConstraints`,
  `legendre_image_mem_constraintSurface_gen`.
- **Repaired $n$-th order Dirac total Hamiltonian & consistency**: `genTotalHamiltonian`,
  `genTotalHamiltonian_def`, `genTotalHamiltonian_apply`,
  `genTotalHamiltonian_eq_ostrogradsky_add_constraints`, `genBaseHamiltonian`,
  `genTotalHamiltonian_eq_diracTotalHamiltonian`, `genTotalHamiltonian_on_constraintSurface`,
  `genTotalHamiltonian_indep_velocities_on_constraintSurface`,
  `phasePoissonBracket_genPrimaryPsi_genPrimaryPsi`,
  `phasePoissonBracket_genPrimaryPi_genPrimaryPi`,
  `phasePoissonBracket_genPrimaryPsi_genPrimaryPi`,
  `phasePoissonBracket_genPrimaryPi_genPrimaryPsi`, `det_diracBracketMatrix_gen`,
  `det_diracBracketMatrix_gen_ne_zero`, `isUnit_diracBracketMatrix_gen`,
  `inv_diracBracketMatrix_gen`, `existsUnique_multipliers_gen`,
  `existsUnique_multipliers_gen_components`, `existsUnique_multipliers_genBaseHamiltonian`,
  `scalarOstrogradskyHamiltonian_update_castSucc`,
  `genTotalHamiltonian_not_bddBelow_on_constraintSurface`,
  `exists_local_genTotalHamiltonian_not_bddBelow`.
- **Higher-order degenerate residual ghost ($n \ge 3$)**: `degenerateHigherReducedSurface`,
  `degenerateHigherReducedSurface_update_castSucc_castSucc`,
  `degenerate_primary_secondary_bracket_eq`, `degenerate_higherOrder_residual_ghost`,
  `degenerate_higherOrder_residual_ghost_on_surface`.

## Source correspondence

Corresponds to `text.tex`, Section 5 (`\label{sec:genHA}`,
lines 808–849): Eq. (5.1) (`genJetCoords`), Eq. (5.2) (`genAugmentedLagrangian`,
`genHigherEulerLagrange_eq_zero_iff`), Eqs. (5.3a)–(5.3b) (`\label{eq:defpk}`,
`canonicalMomenta_genAugmentedLagrangian_*`, `genPrimaryConstraints`), Eq. (5.5)
(`genTotalHamiltonian`, `isUnit_diracBracketMatrix_gen`, `existsUnique_multipliers_gen`,
`genTotalHamiltonian_not_bddBelow_on_constraintSurface`), and lines 846–847
(`degenerate_higherOrder_residual_ghost`). Source-errata counterexamples and sharp repairs live in
`Papers/arxiv-2211.14319/SourceErrata.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

/-! ### Private Calculus and Index Helpers -/

private lemma deriv_linear (a b x : ℝ) : deriv (fun s : ℝ ↦ a * s + b) x = a := by
  rw [deriv_add_const, deriv_const_mul_field, deriv_id'']; ring

private lemma differentiableAt_coordPos {N : ℕ} (i : Fin N)
    (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ w.1 i) z :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).differentiableAt

private lemma differentiableAt_coordVel {N : ℕ} (i : Fin N)
    (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ w.2 i) z :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).differentiableAt

private lemma fin_val_ne {n : ℕ} {a b : Fin n} (h : a.1 ≠ b.1) : a ≠ b :=
  fun heq ↦ h (congrArg Fin.val heq)

private lemma castAdd_ne_natAdd {m n : ℕ} (r : Fin m) (k : Fin n) :
    Fin.castAdd n r ≠ Fin.natAdd m k :=
  fin_val_ne (by simp; omega)

private lemma castAdd_inj {m n : ℕ} {a b : Fin m}
    (h : (Fin.castAdd n a : Fin (m + n)) = Fin.castAdd n b) : a = b :=
  Fin.ext (by have hv := congrArg Fin.val h; simpa using hv)

private lemma natAdd_inj {m n : ℕ} {a b : Fin n}
    (h : (Fin.natAdd m a : Fin (m + n)) = Fin.natAdd m b) : a = b :=
  Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)

private lemma sum_update_castSucc {m : ℕ} (f g : Fin m → ℝ) (p : Fin (m + 1) → ℝ)
    (k : Fin m) (s : ℝ) :
    (∑ j : Fin m, f j * (Function.update p k.castSucc s j.castSucc - g j)) =
      f k * s + (-f k * g k + ∑ j ∈ Finset.univ.erase k, f j * (p j.castSucc - g j)) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  have herase : (∑ j ∈ Finset.univ.erase k,
        f j * (Function.update p k.castSucc s j.castSucc - g j)) =
      ∑ j ∈ Finset.univ.erase k, f j * (p j.castSucc - g j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.castSucc_injective m h)]
  rw [herase]; ring

private lemma not_bddBelow_of_shift {α : Type*} (f : α → ℝ) (x₀ : α) (step : ℝ → α)
    (hstep : ∀ c : ℝ, f (step c) = f x₀ + c) :
    (∀ B : ℝ, ∃ x : α, f x < B) ∧ ¬ BddBelow (Set.range f) := by
  have hunbdd : ∀ B : ℝ, ∃ x : α, f x < B := fun B ↦
    ⟨step (B - f x₀ - 1), by rw [hstep]; linarith⟩
  refine ⟨hunbdd, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨x, hx⟩ := hunbdd (B - 1)
  have hge : B ≤ f x := hB ⟨x, rfl⟩
  linarith

private lemma contDiffAt_iteratedDeriv_real {m k r : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ r f t) (hmkr : m + k ≤ r) :
    ContDiffAt ℝ m (iteratedDeriv k f) t := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k)
    ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
      (hf.iteratedFDeriv_right (i := k) (m := m) (by exact_mod_cast hmkr))

/-! ### Higher-Order State Reduction and Augmented First-Order Lagrangian -/

section StateReduction

/-- The $n$-th order state reduction variables $x_k(t) = q^{(k)}(t)$ ($0 \le k \le m$,
where $n = m + 1$). -/
noncomputable def genJetCoords (m : ℕ) (φ : ℝ → ℝ) (t : ℝ) : Fin (m + 1) → ℝ :=
  jetProlongation m φ t

/-- Unfolding `genJetCoords`. -/
theorem genJetCoords_def (m : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    genJetCoords m φ t = jetProlongation m φ t := (rfl)

/-- Component evaluation $x_k(t) = \phi^{(k)}(t)$ for `genJetCoords`. -/
@[simp, grind =]
theorem genJetCoords_apply (m : ℕ) (φ : ℝ → ℝ) (t : ℝ) (k : Fin (m + 1)) :
    genJetCoords m φ t k = iteratedDeriv k.1 φ t := by
  rw [genJetCoords_def, jetProlongation_apply]

/-- Zeroth state variable $x_0(t) = \phi(t)$. -/
theorem genJetCoords_zero (m : ℕ) (φ : ℝ → ℝ) (t : ℝ) : genJetCoords m φ t 0 = φ t :=
  jetProlongation_zero m φ t

/-- First state variable $x_1(t) = \dot{\phi}(t)$ when $m \ge 1$. -/
theorem genJetCoords_one (m' : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    genJetCoords (m' + 1) φ t 1 = deriv φ t :=
  jetProlongation_one m' φ t

/-- First-order kinematic chain $\dot{x}_k(t) = x_{k+1}(t)$ for $0 \le k < m$. -/
theorem hasDerivAt_genJetCoords_castSucc {m : ℕ} {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ (m + 1) φ t) (k : Fin m) :
    HasDerivAt (fun s ↦ genJetCoords m φ s k.castSucc) (genJetCoords m φ t k.succ) t := by
  have hk : (1 : ℕ) + k.1 ≤ m + 1 := by have := k.2; omega
  have hcd : ContDiffAt ℝ 1 (iteratedDeriv k.1 φ) t := contDiffAt_iteratedDeriv_real hφ hk
  have hd := (hcd.differentiableAt one_ne_zero).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  simpa only [genJetCoords_apply, Fin.val_castSucc, Fin.val_succ] using hd

/-- Top state velocity $\dot{x}_m(t) = \phi^{(m+1)}(t)$. -/
theorem hasDerivAt_genJetCoords_last {m : ℕ} {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ (m + 2) φ t) :
    HasDerivAt (fun s ↦ genJetCoords m φ s (Fin.last m)) (iteratedDeriv (m + 1) φ t) t := by
  have hm : (1 : ℕ) + m ≤ m + 2 := by omega
  have hcd : ContDiffAt ℝ 1 (iteratedDeriv m φ) t := contDiffAt_iteratedDeriv_real hφ hm
  have hd := (hcd.differentiableAt one_ne_zero).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  simpa only [genJetCoords_apply, Fin.val_last] using hd

/-- Appending $\phi^{(m+1)}(t)$ to `genJetCoords m φ t` recovers $j^{m+1}\phi(t)$. -/
theorem snoc_genJetCoords_last (m : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    Fin.snoc (genJetCoords m φ t) (iteratedDeriv (m + 1) φ t) =
      jetProlongation (m + 1) φ t := by
  ext i; cases i using Fin.lastCases with | last => simp | cast r => simp

/-- Packing $x \in \mathbb{R}^{m+1}$ and $\lambda \in \mathbb{R}^m$ into
$\mathbb{R}^{(m + 1) + m}$. -/
def packGenState {m : ℕ} (x : Fin (m + 1) → ℝ) (lam : Fin m → ℝ) : Fin ((m + 1) + m) → ℝ :=
  Fin.append x lam

/-- Extracting the state block $x \in \mathbb{R}^{m+1}$ from a $(2m + 1)$-vector. -/
def unpackGenX {m : ℕ} (q : Fin ((m + 1) + m) → ℝ) : Fin (m + 1) → ℝ :=
  fun r ↦ q (Fin.castAdd m r)

/-- Extracting the Lagrange-multiplier block $\lambda \in \mathbb{R}^m$ from a $(2m + 1)$-vector. -/
def unpackGenLam {m : ℕ} (q : Fin ((m + 1) + m) → ℝ) : Fin m → ℝ :=
  fun k ↦ q (Fin.natAdd (m + 1) k)

theorem unpackGenX_apply {m : ℕ} (q : Fin ((m + 1) + m) → ℝ) (r : Fin (m + 1)) :
    unpackGenX q r = q (Fin.castAdd m r) := rfl

theorem unpackGenLam_apply {m : ℕ} (q : Fin ((m + 1) + m) → ℝ) (k : Fin m) :
    unpackGenLam q k = q (Fin.natAdd (m + 1) k) := rfl

@[simp, grind =]
theorem packGenState_castAdd {m : ℕ} (x : Fin (m + 1) → ℝ) (lam : Fin m → ℝ)
    (r : Fin (m + 1)) : packGenState x lam (Fin.castAdd m r) = x r :=
  Fin.append_left x lam r

@[simp, grind =]
theorem packGenState_natAdd {m : ℕ} (x : Fin (m + 1) → ℝ) (lam : Fin m → ℝ) (k : Fin m) :
    packGenState x lam (Fin.natAdd (m + 1) k) = lam k :=
  Fin.append_right x lam k

@[simp, grind =]
theorem unpackGenX_packGenState {m : ℕ} (x : Fin (m + 1) → ℝ) (lam : Fin m → ℝ) :
    unpackGenX (packGenState x lam) = x := by
  ext r; simp [unpackGenX]

@[simp, grind =]
theorem unpackGenLam_packGenState {m : ℕ} (x : Fin (m + 1) → ℝ) (lam : Fin m → ℝ) :
    unpackGenLam (packGenState x lam) = lam := by
  ext k; simp [unpackGenLam]

@[simp, grind =]
theorem packGenState_unpack {m : ℕ} (q : Fin ((m + 1) + m) → ℝ) :
    packGenState (unpackGenX q) (unpackGenLam q) = q := by
  ext i; cases i using Fin.addCases with
  | left r => simp [unpackGenX]
  | right k => simp [unpackGenLam]

@[simp]
theorem unpackGenX_update_castAdd {m : ℕ} (q : Fin ((m + 1) + m) → ℝ)
    (r : Fin (m + 1)) (s : ℝ) :
    unpackGenX (Function.update q (Fin.castAdd m r) s) = Function.update (unpackGenX q) r s := by
  ext j; by_cases hj : j = r
  · subst hj; simp [unpackGenX]
  · simp [unpackGenX, Function.update_of_ne (fun h ↦ hj (castAdd_inj h)),
      Function.update_of_ne hj]

@[simp]
theorem unpackGenLam_update_castAdd {m : ℕ} (q : Fin ((m + 1) + m) → ℝ)
    (r : Fin (m + 1)) (s : ℝ) :
    unpackGenLam (Function.update q (Fin.castAdd m r) s) = unpackGenLam q := by
  ext k; simp [unpackGenLam, Function.update_of_ne (castAdd_ne_natAdd r k).symm]

@[simp]
theorem unpackGenX_update_natAdd {m : ℕ} (q : Fin ((m + 1) + m) → ℝ) (k : Fin m) (s : ℝ) :
    unpackGenX (Function.update q (Fin.natAdd (m + 1) k) s) = unpackGenX q := by
  ext r; simp [unpackGenX, Function.update_of_ne (castAdd_ne_natAdd r k)]

@[simp]
theorem unpackGenLam_update_natAdd {m : ℕ} (q : Fin ((m + 1) + m) → ℝ) (k : Fin m) (s : ℝ) :
    unpackGenLam (Function.update q (Fin.natAdd (m + 1) k) s) =
      Function.update (unpackGenLam q) k s := by
  ext j; by_cases hj : j = k
  · subst hj; simp [unpackGenLam]
  · simp [unpackGenLam, Function.update_of_ne (fun h ↦ hj (natAdd_inj h)),
      Function.update_of_ne hj]

/-- The $(2m + 1)$-variable first-order augmented Lagrangian
$\widetilde{L}(x, \lambda, \dot{x}, \dot{\lambda}) = L(x_0, \dots, x_m, \dot{x}_m) +
\sum_{k=0}^{m-1} \lambda_k (\dot{x}_k - x_{k+1})$. -/
noncomputable def genAugmentedLagrangian {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) : ℝ :=
  scalarLagrangeMultiplierLagrangian L
    ((unpackGenX z.1, unpackGenLam z.1), (unpackGenX z.2, unpackGenLam z.2))

/-- Unfolding `genAugmentedLagrangian`. -/
theorem genAugmentedLagrangian_def {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    genAugmentedLagrangian L z =
      scalarLagrangeMultiplierLagrangian L
        ((unpackGenX z.1, unpackGenLam z.1), (unpackGenX z.2, unpackGenLam z.2)) := (rfl)

/-- Explicit formula for `genAugmentedLagrangian` on packed coordinates and velocities. -/
theorem genAugmentedLagrangian_pack {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (x v_x : Fin (m + 1) → ℝ) (lam v_lam : Fin m → ℝ) :
    genAugmentedLagrangian L (packGenState x lam, packGenState v_x v_lam) =
      L (Fin.snoc x (v_x (Fin.last m))) + ∑ k : Fin m, lam k * (v_x k.castSucc - x k.succ) := by
  simp [genAugmentedLagrangian_def, scalarLagrangeMultiplierLagrangian_def]

/-- Exact equivalence between $\mathcal{E}_{m+1}(L)(\phi)(t) = 0$ and the first-order
Euler--Lagrange equations for the augmented Lagrangian. -/
theorem genHigherEulerLagrange_eq_zero_iff {m : ℕ} {L : (Fin (m + 2) → ℝ) → ℝ}
    {φ : ℝ → ℝ} (hL : ContDiff ℝ (m + 2) L) (hφ : ContDiff ℝ (2 * (m + 1)) φ) :
    (∀ t : ℝ, scalarHigherEulerLagrange L φ t = 0) ↔
      ∃ (x : ℝ → (Fin (m + 1) → ℝ)) (lam : ℝ → (Fin m → ℝ)),
        ContDiff ℝ 2 x ∧ ContDiff ℝ 1 lam ∧ (∀ t : ℝ, x t 0 = φ t) ∧
        ∀ t : ℝ,
          HasDerivAt
            (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, lam s), v))
              (deriv (fun r ↦ (x r, lam r)) s))
            (fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
              (y, deriv (fun r ↦ (x r, lam r)) t)) (x t, lam t)) t :=
  scalarHigherEulerLagrange_eq_zero_iff_lagrangeMultiplier hL hφ

/-- Any solution $(x, \lambda)$ of the augmented first-order Euler--Lagrange system with
$x_0 = \phi$ coincides identically with `genJetCoords m φ` and the Ostrogradsky momenta. -/
theorem genLagrangeMultiplier_solution_eq_jet_momentum {m : ℕ} {L : (Fin (m + 2) → ℝ) → ℝ}
    {φ : ℝ → ℝ} (hL : ContDiff ℝ (m + 2) L) (hφ : ContDiff ℝ (2 * (m + 1)) φ)
    {x : ℝ → (Fin (m + 1) → ℝ)} {lam : ℝ → (Fin m → ℝ)}
    (hx_cd : ContDiff ℝ 2 x) (hlam_cd : ContDiff ℝ 1 lam) (hx0 : ∀ t : ℝ, x t 0 = φ t)
    (hEL_aug : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, lam s), v))
          (deriv (fun r ↦ (x r, lam r)) s))
        (fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
          (y, deriv (fun r ↦ (x r, lam r)) t)) (x t, lam t)) t) :
    (∀ t : ℝ, x t = genJetCoords m φ t) ∧
      (∀ t : ℝ, ∀ k : Fin m, lam t k = scalarOstrogradskyMomentum L φ k.castSucc t) :=
  lagrangeMultiplier_solution_eq_jetProlongation_momentum hL hφ hx_cd hlam_cd hx0 hEL_aug

end StateReduction

/-! ### Canonical Momenta, Primary Constraints, and Kinetic Degeneracy -/

section MomentaAndConstraints

/-- Canonical momenta $p_k = \partial \widetilde{L} / \partial \dot{x}_k = \lambda_k$ for
$0 \le k < m$. -/
theorem canonicalMomenta_genAugmentedLagrangian_castSucc {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) (k : Fin m) :
    canonicalMomenta (genAugmentedLagrangian L) z (Fin.castAdd m k.castSucc) =
      unpackGenLam z.1 k := by
  rw [canonicalMomenta_apply, coordVelPartial_apply]
  have hfun : (fun s : ℝ ↦ genAugmentedLagrangian L
        (z.1, Function.update z.2 (Fin.castAdd m k.castSucc) s)) =
      fun s : ℝ ↦ unpackGenLam z.1 k * s +
        (L (Fin.snoc (unpackGenX z.1) (unpackGenX z.2 (Fin.last m))) +
          (-unpackGenLam z.1 k * unpackGenX z.1 k.succ +
            ∑ j ∈ Finset.univ.erase k,
              unpackGenLam z.1 j * (unpackGenX z.2 j.castSucc - unpackGenX z.1 j.succ))) := by
    ext s
    rw [genAugmentedLagrangian_def, scalarLagrangeMultiplierLagrangian_def]
    dsimp only
    rw [unpackGenX_update_castAdd, Function.update_of_ne (Fin.castSucc_ne_last k).symm,
      sum_update_castSucc (unpackGenLam z.1) (fun j ↦ unpackGenX z.1 j.succ)]
    ring
  rw [hfun, deriv_linear]

/-- Top canonical momentum $p_m = \partial_{\dot{x}_m} L(x_0, \dots, x_m, \dot{x}_m)$. -/
theorem canonicalMomenta_genAugmentedLagrangian_last {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    canonicalMomenta (genAugmentedLagrangian L) z (Fin.castAdd m (Fin.last m)) =
      scalarJetPartial L
        (Fin.snoc (unpackGenX z.1) (unpackGenX z.2 (Fin.last m)))
        (Fin.last (m + 1)) := by
  rw [canonicalMomenta_apply, coordVelPartial_apply, scalarJetPartial_apply]
  have hfun : (fun s : ℝ ↦ genAugmentedLagrangian L
        (z.1, Function.update z.2 (Fin.castAdd m (Fin.last m)) s)) =
      fun s : ℝ ↦ L (Function.update
          (Fin.snoc (unpackGenX z.1) (unpackGenX z.2 (Fin.last m)))
          (Fin.last (m + 1)) s) +
        ∑ j : Fin m, unpackGenLam z.1 j * (unpackGenX z.2 j.castSucc - unpackGenX z.1 j.succ) := by
    ext s
    rw [genAugmentedLagrangian_def, scalarLagrangeMultiplierLagrangian_def]
    dsimp only
    rw [unpackGenX_update_castAdd]
    have hsnoc : Fin.snoc (unpackGenX z.1)
          (Function.update (unpackGenX z.2) (Fin.last m) s (Fin.last m)) =
        Function.update
          (Fin.snoc (unpackGenX z.1) (unpackGenX z.2 (Fin.last m)) : Fin (m + 2) → ℝ)
          (Fin.last (m + 1)) s := by
      ext i; cases i using Fin.lastCases with | last => simp | cast r => simp
    have hsum : (∑ j : Fin m, unpackGenLam z.1 j *
          (Function.update (unpackGenX z.2) (Fin.last m) s j.castSucc - unpackGenX z.1 j.succ)) =
        ∑ j : Fin m, unpackGenLam z.1 j * (unpackGenX z.2 j.castSucc - unpackGenX z.1 j.succ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
    rw [hsnoc, hsum]
  have hval : (Fin.snoc (unpackGenX z.1) (unpackGenX z.2 (Fin.last m)) : Fin (m + 2) → ℝ)
      (Fin.last (m + 1)) = z.2 (Fin.castAdd m (Fin.last m)) := by simp [unpackGenX]
  rw [hfun, hval, deriv_add_const]

/-- Multiplier conjugate momenta
$p_{\lambda_k} = \partial \widetilde{L} / \partial \dot{\lambda}_k = 0$ for $0 \le k < m$. -/
theorem canonicalMomenta_genAugmentedLagrangian_lam {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) (k : Fin m) :
    canonicalMomenta (genAugmentedLagrangian L) z (Fin.natAdd (m + 1) k) = 0 := by
  rw [canonicalMomenta_apply, coordVelPartial_apply]
  have hfun : (fun s : ℝ ↦ genAugmentedLagrangian L
        (z.1, Function.update z.2 (Fin.natAdd (m + 1) k) s)) =
      fun _ ↦ genAugmentedLagrangian L z := by
    ext s; simp [genAugmentedLagrangian_def, scalarLagrangeMultiplierLagrangian_def]
  rw [hfun, deriv_const]

/-- For $n = m + 1 \ge 2$ ($m = m' + 1$), the augmented first-order Lagrangian
$\widetilde{L}$ is always degenerate: $\det K_{\widetilde{L}}(z) = 0$. -/
theorem det_kineticMatrix_genAugmentedLagrangian_eq_zero {m' : ℕ}
    (L : (Fin ((m' + 1) + 2) → ℝ) → ℝ)
    (z : (Fin (((m' + 1) + 1) + (m' + 1)) → ℝ) × (Fin (((m' + 1) + 1) + (m' + 1)) → ℝ)) :
    (kineticMatrix (genAugmentedLagrangian L) z).det = 0 := by
  let j₀ : Fin (((m' + 1) + 1) + (m' + 1)) := Fin.natAdd ((m' + 1) + 1) 0
  rw [det_kineticMatrix_eq_zero_iff]
  refine ⟨Pi.single j₀ 1, fun h ↦ ?_, ?_⟩
  · have hv := congrFun h j₀; simp at hv
  · ext i; simp only [Pi.zero_apply]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
    · rw [Pi.single_eq_same, mul_one, kineticMatrix_apply, coordVelPartial_apply]
      have hconst : (fun s : ℝ ↦ coordVelPartial i (genAugmentedLagrangian L)
            (z.1, Function.update z.2 j₀ s)) =
          fun _ ↦ coordVelPartial i (genAugmentedLagrangian L) z := by
        ext s; by_cases hij : i = j₀
        · subst hij
          rw [← canonicalMomenta_apply, canonicalMomenta_genAugmentedLagrangian_lam,
            ← canonicalMomenta_apply, canonicalMomenta_genAugmentedLagrangian_lam]
        · simp only [coordVelPartial_apply, Function.update_of_ne hij]
          have hinv : ∀ t : ℝ,
              genAugmentedLagrangian L (z.1, Function.update (Function.update z.2 j₀ s) i t) =
                genAugmentedLagrangian L (z.1, Function.update z.2 i t) := fun t ↦ by
            rw [Function.update_comm (Ne.symm hij) s t z.2]
            simp [genAugmentedLagrangian_def, scalarLagrangeMultiplierLagrangian_def, j₀]
          simp_rw [hinv]
      rw [hconst, deriv_const]
    · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj

/-- Primary constraint $\psi_s(x, \lambda, p, p_\lambda) := p_s - \lambda_s$ ($0 \le s < m$). -/
def genPrimaryPsi {m : ℕ} (s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) : ℝ :=
  unpackGenX z.2 s.castSucc - unpackGenLam z.1 s

/-- Evaluation formula for `genPrimaryPsi`. -/
@[simp, grind =]
theorem genPrimaryPsi_apply {m : ℕ} (s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    genPrimaryPsi s z = z.2 (Fin.castAdd m s.castSucc) - z.1 (Fin.natAdd (m + 1) s) := (rfl)

/-- Primary constraint $\pi_s(x, \lambda, p, p_\lambda) := p_{\lambda_s}$ ($0 \le s < m$). -/
def genPrimaryPi {m : ℕ} (s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) : ℝ :=
  unpackGenLam z.2 s

/-- Evaluation formula for `genPrimaryPi`. -/
@[simp, grind =]
theorem genPrimaryPi_apply {m : ℕ} (s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    genPrimaryPi s z = z.2 (Fin.natAdd (m + 1) s) := (rfl)

/-- Combined family of $2m = 2(n - 1)$ primary constraints $(\psi_0, \dots, \psi_{m-1},
\pi_0, \dots, \pi_{m-1})$ on $(2m + 1)$-DOF phase space. -/
def genPrimaryConstraints {m : ℕ} (i : Fin (m + m))
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) : ℝ :=
  if h : i.1 < m then genPrimaryPsi ⟨i.1, h⟩ z else genPrimaryPi ⟨i.1 - m, by omega⟩ z

@[simp, grind =]
theorem genPrimaryConstraints_castAdd {m : ℕ} (r : Fin m) :
    genPrimaryConstraints (m := m) (Fin.castAdd m r) = genPrimaryPsi r := by
  ext z; simp [genPrimaryConstraints, r.2]

@[grind =]
theorem genPrimaryConstraints_natAdd {m : ℕ} (r : Fin m) :
    genPrimaryConstraints (m := m) (Fin.natAdd m r) = genPrimaryPi r := by
  ext z; dsimp only [genPrimaryConstraints]
  rw [dite_eq_right (by simp)]; congr 1; exact Fin.ext (by simp)

@[simp, grind =]
theorem genPrimaryConstraints_addNat {m : ℕ} (r : Fin m) :
    genPrimaryConstraints (m := m) (r.addNat m) = genPrimaryPi r := by
  rw [← Fin.natAdd_eq_addNat, genPrimaryConstraints_natAdd]

/-- Characterization of the primary constraint surface
$C = \{z \mid \forall s,\, \psi_s(z) = 0 \wedge \pi_s(z) = 0\}$. -/
theorem mem_constraintSurface_genPrimaryConstraints {m : ℕ}
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    z ∈ constraintSurface (genPrimaryConstraints (m := m)) ↔
      (∀ s : Fin m, unpackGenX z.2 s.castSucc = unpackGenLam z.1 s) ∧
        (∀ s : Fin m, unpackGenLam z.2 s = 0) := by
  rw [mem_constraintSurface]
  refine ⟨fun h ↦ ⟨fun s ↦ ?_, fun s ↦ ?_⟩, fun ⟨hpsi, hpi⟩ i ↦ ?_⟩
  · have hs := h (Fin.castAdd m s); rw [genPrimaryConstraints_castAdd] at hs
    exact sub_eq_zero.mp hs
  · have hs := h (Fin.natAdd m s); rw [genPrimaryConstraints_natAdd] at hs; exact hs
  · cases i using Fin.addCases with
    | left r => rw [genPrimaryConstraints_castAdd]; exact sub_eq_zero.mpr (hpsi r)
    | right r => rw [genPrimaryConstraints_natAdd]; exact hpi r

/-- Every point $(q, \partial_{\dot{q}} \widetilde{L}(q, v))$ in the Legendre image of
`genAugmentedLagrangian L` lies on the primary constraint surface. -/
theorem legendre_image_mem_constraintSurface_gen {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (q v : Fin ((m + 1) + m) → ℝ) :
    (q, canonicalMomenta (genAugmentedLagrangian L) (q, v)) ∈
      constraintSurface (genPrimaryConstraints (m := m)) := by
  rw [mem_constraintSurface_genPrimaryConstraints]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · dsimp only; rw [unpackGenX_apply, canonicalMomenta_genAugmentedLagrangian_castSucc]
  · dsimp only; rw [unpackGenLam_apply, canonicalMomenta_genAugmentedLagrangian_lam]

end MomentaAndConstraints

/-! ### Repaired $n$-th Order Dirac Total Hamiltonian and Non-Degenerate Consistency -/

section TotalHamiltonian

/-- The repaired $n$-th order Dirac total Hamiltonian ($n = m + 1$) with fiber Legendre inverse
$v_m(x, p_m)$ and primary constraint multipliers $(\mu, \nu)$. -/
noncomputable def genTotalHamiltonian {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ) (μ ν : Fin m → ℝ)
    (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ) : ℝ :=
  (∑ k : Fin m, p k.castSucc * v_x k.castSucc) + p (Fin.last m) * v_m x (p (Fin.last m)) +
    (∑ k : Fin m, p_lam k * v_lam k) - L (Fin.snoc x (v_m x (p (Fin.last m)))) -
    (∑ k : Fin m, lam k * (v_x k.castSucc - x k.succ)) +
    ∑ k : Fin m, (μ k * (p k.castSucc - lam k) + ν k * p_lam k)

/-- Unfolding `genTotalHamiltonian`. -/
theorem genTotalHamiltonian_def {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ) (μ ν : Fin m → ℝ)
    (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ) :
    genTotalHamiltonian L v_m μ ν x p lam p_lam v_x v_lam =
      (∑ k : Fin m, p k.castSucc * v_x k.castSucc) + p (Fin.last m) * v_m x (p (Fin.last m)) +
        (∑ k : Fin m, p_lam k * v_lam k) - L (Fin.snoc x (v_m x (p (Fin.last m)))) -
        (∑ k : Fin m, lam k * (v_x k.castSucc - x k.succ)) +
        ∑ k : Fin m, (μ k * (p k.castSucc - lam k) + ν k * p_lam k) := (rfl)

/-- Evaluation formula for `genTotalHamiltonian`. -/
@[simp, grind =]
theorem genTotalHamiltonian_apply {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ) (μ ν : Fin m → ℝ)
    (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ) :
    genTotalHamiltonian L v_m μ ν x p lam p_lam v_x v_lam =
      (∑ k : Fin m, p k.castSucc * v_x k.castSucc) + p (Fin.last m) * v_m x (p (Fin.last m)) +
        (∑ k : Fin m, p_lam k * v_lam k) - L (Fin.snoc x (v_m x (p (Fin.last m)))) -
        (∑ k : Fin m, lam k * (v_x k.castSucc - x k.succ)) +
        ∑ k : Fin m, (μ k * (p k.castSucc - lam k) + ν k * p_lam k) := (rfl)

/-- Algebraic decomposition of `genTotalHamiltonian` into `scalarOstrogradskyHamiltonian` plus
a linear combination of the $2m$ primary constraints $\psi_k$ and $\pi_k$. -/
theorem genTotalHamiltonian_eq_ostrogradsky_add_constraints {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (μ ν : Fin m → ℝ) (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ) :
    genTotalHamiltonian L v_m μ ν x p lam p_lam v_x v_lam =
      scalarOstrogradskyHamiltonian L v_m (x, p) +
        ∑ k : Fin m, ((v_x k.castSucc - x k.succ + μ k) * (p k.castSucc - lam k) +
          (v_lam k + ν k) * p_lam k) := by
  rw [genTotalHamiltonian_def, scalarOstrogradskyHamiltonian_apply]
  have hsum :
      (∑ k : Fin m, p k.castSucc * v_x k.castSucc) + (∑ k : Fin m, p_lam k * v_lam k) -
        (∑ k : Fin m, lam k * (v_x k.castSucc - x k.succ)) +
        (∑ k : Fin m, (μ k * (p k.castSucc - lam k) + ν k * p_lam k)) =
      (∑ k : Fin m, p k.castSucc * x k.succ) +
        ∑ k : Fin m, ((v_x k.castSucc - x k.succ + μ k) * (p k.castSucc - lam k) +
          (v_lam k + ν k) * p_lam k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Base Ostrogradsky Hamiltonian lifted to $(2m + 1)$-DOF phase space. -/
noncomputable def genBaseHamiltonian {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) : ℝ :=
  scalarOstrogradskyHamiltonian L v_m (unpackGenX z.1, unpackGenX z.2)

/-- Evaluation formula for `genBaseHamiltonian`. -/
@[simp, grind =]
theorem genBaseHamiltonian_apply {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    genBaseHamiltonian L v_m z =
      scalarOstrogradskyHamiltonian L v_m (unpackGenX z.1, unpackGenX z.2) := (rfl)

/-- Identification of `genTotalHamiltonian` with `diracTotalHamiltonian` on $(2m + 1)$-DOF
phase space. -/
theorem genTotalHamiltonian_eq_diracTotalHamiltonian {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (μ ν : Fin m → ℝ) (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ) :
    let mult : Fin (m + m) → (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ) → ℝ :=
      fun i _ ↦ if h : i.1 < m then v_x (Fin.castSucc ⟨i.1, h⟩) - x ⟨i.1 + 1, by omega⟩ + μ ⟨i.1, h⟩
        else v_lam ⟨i.1 - m, by omega⟩ + ν ⟨i.1 - m, by omega⟩
    genTotalHamiltonian L v_m μ ν x p lam p_lam v_x v_lam =
      diracTotalHamiltonian (genBaseHamiltonian L v_m) mult
        genPrimaryConstraints (packGenState x lam, packGenState p p_lam) := by
  intro mult
  rw [genTotalHamiltonian_eq_ostrogradsky_add_constraints, diracTotalHamiltonian_apply,
    genBaseHamiltonian_apply, unpackGenX_packGenState, unpackGenX_packGenState,
    Fin.sum_univ_add]
  refine congrArg (scalarOstrogradskyHamiltonian L v_m (x, p) + ·) ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : mult (Fin.castAdd m k) (packGenState x lam, packGenState p p_lam) =
      v_x k.castSucc - x k.succ + μ k := by
    dsimp only [mult]
    split_ifs with hk
    · congr 2
    · exact absurd k.2 hk
  have h2 : mult (Fin.natAdd m k) (packGenState x lam, packGenState p p_lam) =
      v_lam k + ν k := by
    dsimp only [mult]
    split_ifs with hk
    · exfalso; simp at hk
    · congr 1
      · apply congrArg; exact Fin.ext (by simp)
      · apply congrArg; exact Fin.ext (by simp)
  simp only [h1, h2, genPrimaryConstraints_castAdd, genPrimaryConstraints_natAdd,
    genPrimaryPsi_apply, genPrimaryPi_apply, packGenState_castAdd, packGenState_natAdd]

/-- On the primary constraint surface ($p_k = \lambda_k$ and $p_{\lambda_k} = 0$ for all
$k < m$), `genTotalHamiltonian` equals `scalarOstrogradskyHamiltonian L v_m (x, p)`. -/
theorem genTotalHamiltonian_on_constraintSurface {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (μ ν : Fin m → ℝ) (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ)
    (hpsi : ∀ k : Fin m, p k.castSucc = lam k) (hpi : ∀ k : Fin m, p_lam k = 0) :
    genTotalHamiltonian L v_m μ ν x p lam p_lam v_x v_lam =
      scalarOstrogradskyHamiltonian L v_m (x, p) := by
  rw [genTotalHamiltonian_eq_ostrogradsky_add_constraints]
  rw [Finset.sum_eq_zero fun k _ ↦ by rw [hpsi k, hpi k]; ring, add_zero]

/-- On the primary constraint surface, `genTotalHamiltonian` is independent of
$\dot{x}_0, \dots, \dot{x}_{m-1}$, $\dot{\lambda}_0, \dots, \dot{\lambda}_{m-1}$, $\mu$, and
$\nu$. -/
theorem genTotalHamiltonian_indep_velocities_on_constraintSurface {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (μ₁ μ₂ ν₁ ν₂ : Fin m → ℝ) (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x₁ v_x₂ : Fin (m + 1) → ℝ) (v_lam₁ v_lam₂ : Fin m → ℝ)
    (hpsi : ∀ k : Fin m, p k.castSucc = lam k) (hpi : ∀ k : Fin m, p_lam k = 0) :
    genTotalHamiltonian L v_m μ₁ ν₁ x p lam p_lam v_x₁ v_lam₁ =
      genTotalHamiltonian L v_m μ₂ ν₂ x p lam p_lam v_x₂ v_lam₂ := by
  rw [genTotalHamiltonian_on_constraintSurface L v_m μ₁ ν₁ x p lam p_lam v_x₁ v_lam₁ hpsi hpi,
    genTotalHamiltonian_on_constraintSurface L v_m μ₂ ν₂ x p lam p_lam v_x₂ v_lam₂ hpsi hpi]

/-- Canonical Poisson bracket $\{\psi_r, \psi_s\} = 0$. -/
theorem phasePoissonBracket_genPrimaryPsi_genPrimaryPsi {m : ℕ} (r s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    phasePoissonBracket (genPrimaryPsi r) (genPrimaryPsi s) z = 0 := by
  have hpsi_eq : ∀ u : Fin m, genPrimaryPsi u =
      fun w ↦ w.2 (Fin.castAdd m u.castSucc) - w.1 (Fin.natAdd (m + 1) u) := fun _ ↦ rfl
  rw [hpsi_eq r, hpsi_eq s,
    phasePoissonBracket_sub_left (differentiableAt_coordVel _ z) (differentiableAt_coordPos _ z),
    phasePoissonBracket_sub_right _ (differentiableAt_coordVel _ z) (differentiableAt_coordPos _ z),
    phasePoissonBracket_sub_right _ (differentiableAt_coordVel _ z) (differentiableAt_coordPos _ z)]
  simp only [phasePoissonBracket_coordVel_coordVel, phasePoissonBracket_coordVel_coordPos,
    phasePoissonBracket_coordPos_coordVel, phasePoissonBracket_coordPos_coordPos,
    castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, ↓reduceIte]
  ring

/-- Canonical Poisson bracket $\{\pi_r, \pi_s\} = 0$. -/
theorem phasePoissonBracket_genPrimaryPi_genPrimaryPi {m : ℕ} (r s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    phasePoissonBracket (genPrimaryPi r) (genPrimaryPi s) z = 0 := by
  have hpi_eq : ∀ u : Fin m, genPrimaryPi u = fun w ↦ w.2 (Fin.natAdd (m + 1) u) := fun _ ↦ rfl
  rw [hpi_eq r, hpi_eq s, phasePoissonBracket_coordVel_coordVel]

/-- Canonical Poisson bracket $\{\psi_r, \pi_s\} = -\delta_{rs}$. -/
theorem phasePoissonBracket_genPrimaryPsi_genPrimaryPi {m : ℕ} (r s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    phasePoissonBracket (genPrimaryPsi r) (genPrimaryPi s) z = if r = s then -1 else 0 := by
  have hpsi_eq : genPrimaryPsi r =
      fun w ↦ w.2 (Fin.castAdd m r.castSucc) - w.1 (Fin.natAdd (m + 1) r) := rfl
  have hpi_eq : genPrimaryPi s = fun w ↦ w.2 (Fin.natAdd (m + 1) s) := rfl
  rw [hpsi_eq, hpi_eq,
    phasePoissonBracket_sub_left (differentiableAt_coordVel _ z) (differentiableAt_coordPos _ z)]
  simp only [phasePoissonBracket_coordVel_coordVel, phasePoissonBracket_coordPos_coordVel,
    zero_sub]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : Fin.natAdd (m + 1) r ≠ Fin.natAdd (m + 1) s := fun h ↦ hrs (natAdd_inj h)
    simp [hrs, hne]

/-- Canonical Poisson bracket $\{\pi_r, \psi_s\} = \delta_{rs}$. -/
theorem phasePoissonBracket_genPrimaryPi_genPrimaryPsi {m : ℕ} (r s : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    phasePoissonBracket (genPrimaryPi r) (genPrimaryPsi s) z = if r = s then 1 else 0 := by
  rw [phasePoissonBracket_swap, phasePoissonBracket_genPrimaryPsi_genPrimaryPi]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs, Ne.symm hrs]

private lemma diracBracketMatrix_gen_submatrix {m : ℕ}
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    (diracBracketMatrix (genPrimaryConstraints (m := m)) z).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks 0 (-1) 1 0 := by
  have heq : ∀ u : Fin m, Fin.addNat u m = Fin.natAdd m u :=
    fun u ↦ Fin.ext (by simp [Nat.add_comm])
  ext i j
  rcases i with r | r <;> rcases j with s | s
  · simp [diracBracketMatrix_apply, phasePoissonBracket_genPrimaryPsi_genPrimaryPsi]
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      diracBracketMatrix_apply, genPrimaryConstraints_castAdd, genPrimaryConstraints_natAdd,
      phasePoissonBracket_genPrimaryPsi_genPrimaryPi, Matrix.fromBlocks_apply₁₂,
      Matrix.neg_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      diracBracketMatrix_apply, genPrimaryConstraints_natAdd, genPrimaryConstraints_castAdd,
      phasePoissonBracket_genPrimaryPi_genPrimaryPsi, Matrix.fromBlocks_apply₂₁,
      Matrix.one_apply]
  · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, diracBracketMatrix_apply,
      genPrimaryConstraints_natAdd, phasePoissonBracket_genPrimaryPi_genPrimaryPi,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

/-- The $2m \times 2m$ Dirac constraint bracket matrix $D$ of
$(\psi_0, \dots, \psi_{m-1}, \pi_0, \dots, \pi_{m-1})$ has determinant $1$. -/
theorem det_diracBracketMatrix_gen {m : ℕ}
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    (diracBracketMatrix (genPrimaryConstraints (m := m)) z).det = 1 := by
  let D := diracBracketMatrix (genPrimaryConstraints (m := m)) z
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks 0 (-1) 1 0
  let L₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks 1 1 0 1
  let L₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks 1 0 (-1) 1
  have hmul₁ : L₁ * B = Matrix.fromBlocks 1 (-1) 1 0 := by
    simp only [L₁, B, Matrix.fromBlocks_multiply, one_mul, zero_mul, add_zero, zero_add,
      mul_neg, mul_one, neg_zero]
  have hmul₂ : L₂ * (L₁ * B) = Matrix.fromBlocks 1 (-1) 0 1 := by
    rw [hmul₁]
    simp only [L₂, Matrix.fromBlocks_multiply, one_mul, zero_mul, add_zero, neg_mul,
      neg_add_cancel, neg_neg]
  have hL₁_det : L₁.det = 1 := by simp [L₁, Matrix.det_fromBlocks_zero₂₁]
  have hL₂_det : L₂.det = 1 := by simp [L₂, Matrix.det_fromBlocks_zero₁₂]
  have hdet_prod : (L₂ * (L₁ * B)).det = B.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL₂_det, hL₁_det, one_mul, one_mul]
  rw [hmul₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hdet_prod
  have hdet_eq : B.det = D.det := by
    change (Matrix.fromBlocks 0 (-1) 1 0).det = D.det
    rw [← diracBracketMatrix_gen_submatrix z]
    exact Matrix.det_submatrix_equiv_self finSumFinEquiv D
  rw [← hdet_eq, ← hdet_prod]

/-- Non-vanishing determinant $\det D(z) = 1 \neq 0$ for all $m \ge 0$ and all $z$. -/
theorem det_diracBracketMatrix_gen_ne_zero {m : ℕ}
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    (diracBracketMatrix (genPrimaryConstraints (m := m)) z).det ≠ 0 := by
  rw [det_diracBracketMatrix_gen]; exact one_ne_zero

/-- The $2m \times 2m$ Dirac constraint bracket matrix $D(z)$ is invertible (`IsUnit`) everywhere on
phase space. -/
theorem isUnit_diracBracketMatrix_gen {m : ℕ}
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    IsUnit (diracBracketMatrix (genPrimaryConstraints (m := m)) z) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_diracBracketMatrix_gen]; exact isUnit_one

/-- Explicit inverse $D(z)^{-1} = -D(z)$ of the symplectic primary constraint bracket matrix. -/
theorem inv_diracBracketMatrix_gen {m : ℕ}
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    (diracBracketMatrix (genPrimaryConstraints (m := m)) z)⁻¹ =
      -diracBracketMatrix (genPrimaryConstraints (m := m)) z := by
  apply Matrix.inv_eq_right_inv
  let D := diracBracketMatrix (genPrimaryConstraints (m := m)) z
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks 0 (-1) 1 0
  have hB : B * (-B) = 1 := by
    have hnegB : -B = Matrix.fromBlocks 0 1 (-1) 0 := by
      ext i j; rcases i with r | r <;> rcases j with s | s <;> simp [B]
    rw [hnegB]
    simp only [B, Matrix.fromBlocks_multiply, mul_zero, mul_neg, mul_one,
      neg_neg, neg_zero, zero_add, add_zero]
    ext i j; rcases i with r | r <;> rcases j with s | s <;> simp [Matrix.one_apply]
  ext i j
  change (D * (-D)) i j = (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp]
  have hcell := congrFun (congrFun hB (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  rw [Matrix.mul_apply] at hcell
  have hsub := diracBracketMatrix_gen_submatrix z
  have hsum : (∑ x : Fin m ⊕ Fin m, D i (finSumFinEquiv x) * (-D) (finSumFinEquiv x) j) =
      ∑ x : Fin m ⊕ Fin m, B (finSumFinEquiv.symm i) x * (-B) x (finSumFinEquiv.symm j) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 := congrFun (congrFun hsub (finSumFinEquiv.symm i)) x
    have h2 := congrFun (congrFun hsub x) (finSumFinEquiv.symm j)
    simp only [Matrix.submatrix_apply, finSumFinEquiv.apply_symm_apply] at h1 h2
    change diracBracketMatrix genPrimaryConstraints z i (finSumFinEquiv x) *
        -(diracBracketMatrix genPrimaryConstraints z (finSumFinEquiv x) j) =
      B (finSumFinEquiv.symm i) x * -(B x (finSumFinEquiv.symm j))
    rw [h1, h2]
  rw [hsum, hcell]
  simp [Matrix.one_apply]

/-- Uniqueness of all $2m$ primary constraint multipliers via
`existsUnique_multipliers_of_det_diracBracketMatrix_ne_zero` without constraining any phase-space
coordinates or momenta. -/
theorem existsUnique_multipliers_gen {m : ℕ}
    (H : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ) → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ))
    (mult : Fin (m + m) → ℝ) :
    (∀ r : Fin (m + m),
      phasePoissonBracket (genPrimaryConstraints (m := m) r) H z +
        ∑ s : Fin (m + m),
          diracBracketMatrix (genPrimaryConstraints (m := m)) z r s * mult s = 0) ↔
    mult = -(diracBracketMatrix (genPrimaryConstraints (m := m)) z)⁻¹.mulVec
      (fun r ↦ phasePoissonBracket (genPrimaryConstraints (m := m) r) H z) :=
  existsUnique_multipliers_of_det_diracBracketMatrix_ne_zero
    (det_diracBracketMatrix_gen_ne_zero z) mult

/-- Componentwise solution of the $2m$ Dirac consistency equations:
$\mu_{\mathrm{eff}, r} = -\{\pi_r, H\}(z)$ and $\nu_{\mathrm{eff}, r} = \{\psi_r, H\}(z)$. -/
theorem existsUnique_multipliers_gen_components {m : ℕ}
    (H : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ) → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ))
    (μ_eff ν_eff : Fin m → ℝ) :
    ((∀ r : Fin m,
        phasePoissonBracket (genPrimaryPsi r) H z +
          ∑ s : Fin m,
            (phasePoissonBracket (genPrimaryPsi r) (genPrimaryPsi s) z * μ_eff s +
              phasePoissonBracket (genPrimaryPsi r) (genPrimaryPi s) z * ν_eff s) = 0) ∧
      (∀ r : Fin m,
        phasePoissonBracket (genPrimaryPi r) H z +
          ∑ s : Fin m,
            (phasePoissonBracket (genPrimaryPi r) (genPrimaryPsi s) z * μ_eff s +
              phasePoissonBracket (genPrimaryPi r) (genPrimaryPi s) z * ν_eff s) = 0)) ↔
    (∀ r : Fin m, μ_eff r = -phasePoissonBracket (genPrimaryPi r) H z) ∧
      (∀ r : Fin m, ν_eff r = phasePoissonBracket (genPrimaryPsi r) H z) := by
  have h1 : ∀ r : Fin m,
      (∑ s : Fin m,
        (phasePoissonBracket (genPrimaryPsi r) (genPrimaryPsi s) z * μ_eff s +
          phasePoissonBracket (genPrimaryPsi r) (genPrimaryPi s) z * ν_eff s)) =
      -ν_eff r := fun r ↦ by
    rw [Finset.sum_eq_single r]
    · simp [phasePoissonBracket_genPrimaryPsi_genPrimaryPi]
    · intro s _ hsr
      simp [phasePoissonBracket_genPrimaryPsi_genPrimaryPsi,
        phasePoissonBracket_genPrimaryPsi_genPrimaryPi, Ne.symm hsr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have h2 : ∀ r : Fin m,
      (∑ s : Fin m,
        (phasePoissonBracket (genPrimaryPi r) (genPrimaryPsi s) z * μ_eff s +
          phasePoissonBracket (genPrimaryPi r) (genPrimaryPi s) z * ν_eff s)) =
      μ_eff r := fun r ↦ by
    rw [Finset.sum_eq_single r]
    · simp [phasePoissonBracket_genPrimaryPi_genPrimaryPsi]
    · intro s _ hsr
      simp [phasePoissonBracket_genPrimaryPi_genPrimaryPi,
        phasePoissonBracket_genPrimaryPi_genPrimaryPsi, Ne.symm hsr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  refine ⟨fun ⟨hpsi, hpi⟩ ↦ ⟨fun r ↦ ?_, fun r ↦ ?_⟩, fun ⟨hμ, hν⟩ ↦ ⟨fun r ↦ ?_, fun r ↦ ?_⟩⟩
  · have hr := hpi r; rw [h2 r] at hr; linarith
  · have hr := hpsi r; rw [h1 r] at hr; linarith
  · rw [h1 r, hν r]; ring
  · rw [h2 r, hμ r]; ring

/-- Since `genBaseHamiltonian L v_m` is independent of $\lambda$ and $p_\lambda$, every
multiplier constraint $\pi_r$ commutes with `genBaseHamiltonian L v_m`. -/
theorem phasePoissonBracket_genPrimaryPi_genBaseHamiltonian {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ) (r : Fin m)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ)) :
    phasePoissonBracket (genPrimaryPi r) (genBaseHamiltonian L v_m) z = 0 := by
  rw [phasePoissonBracket_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpi_eq : genPrimaryPi r = fun w ↦ w.2 (Fin.natAdd (m + 1) r) := rfl
  rw [hpi_eq, coordPosPartial_coordVel, coordVelPartial_coordVel, zero_mul, zero_sub]
  by_cases hi : i = Fin.natAdd (m + 1) r
  · subst hi
    simp only [↓reduceIte, one_mul, neg_eq_zero, coordPosPartial_apply]
    have hconst : (fun s : ℝ ↦ genBaseHamiltonian L v_m
          (Function.update z.1 (Fin.natAdd (m + 1) r) s, z.2)) =
        fun _ ↦ genBaseHamiltonian L v_m z := by ext s; simp
    rw [hconst, deriv_const]
  · simp [hi]

/-- For `genBaseHamiltonian L v_m`, the Dirac consistency equations uniquely determine all $2m$
multipliers as $\mu_{\mathrm{eff}, r} = 0$ and
$\nu_{\mathrm{eff}, r} = \{\psi_r, H_{\mathrm{base}}\}(z)$, leaving $p_0, \dots, p_{m-1}$
unconstrained. -/
theorem existsUnique_multipliers_genBaseHamiltonian {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (z : (Fin ((m + 1) + m) → ℝ) × (Fin ((m + 1) + m) → ℝ))
    (μ_eff ν_eff : Fin m → ℝ) :
    ((∀ r : Fin m,
        phasePoissonBracket (genPrimaryPsi r) (genBaseHamiltonian L v_m) z +
          ∑ s : Fin m,
            (phasePoissonBracket (genPrimaryPsi r) (genPrimaryPsi s) z * μ_eff s +
              phasePoissonBracket (genPrimaryPsi r) (genPrimaryPi s) z * ν_eff s) = 0) ∧
      (∀ r : Fin m,
        phasePoissonBracket (genPrimaryPi r) (genBaseHamiltonian L v_m) z +
          ∑ s : Fin m,
            (phasePoissonBracket (genPrimaryPi r) (genPrimaryPsi s) z * μ_eff s +
              phasePoissonBracket (genPrimaryPi r) (genPrimaryPi s) z * ν_eff s) = 0)) ↔
    (∀ r : Fin m, μ_eff r = 0) ∧
      (∀ r : Fin m,
        ν_eff r = phasePoissonBracket (genPrimaryPsi r) (genBaseHamiltonian L v_m) z) := by
  rw [existsUnique_multipliers_gen_components]
  simp only [phasePoissonBracket_genPrimaryPi_genBaseHamiltonian, neg_zero]

/-- Affine-linear shift identity in each canonical momentum $p_k$ ($0 \le k < m$): translating
$p_k \mapsto p_k + c$ adds $c \, x_{k+1}$ to `scalarOstrogradskyHamiltonian`. -/
theorem scalarOstrogradskyHamiltonian_update_castSucc {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (x p : Fin (m + 1) → ℝ) (k : Fin m) (c : ℝ) :
    scalarOstrogradskyHamiltonian L v_m (x, Function.update p k.castSucc (p k.castSucc + c)) =
      scalarOstrogradskyHamiltonian L v_m (x, p) + c * x k.succ := by
  simp only [scalarOstrogradskyHamiltonian_apply,
    Function.update_of_ne (Fin.castSucc_ne_last k).symm]
  have hsum := sum_update_castSucc (fun j : Fin m ↦ x j.succ) (fun _ ↦ 0) p k
    (p k.castSucc + c)
  simp only [sub_zero] at hsum
  have hcomm1 : (∑ j : Fin m,
        Function.update p k.castSucc (p k.castSucc + c) j.castSucc * x j.succ) =
      ∑ j : Fin m, x j.succ * Function.update p k.castSucc (p k.castSucc + c) j.castSucc :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcomm2 : (∑ j ∈ Finset.univ.erase k, x j.succ * p j.castSucc) =
      ∑ j ∈ Finset.univ.erase k, p j.castSucc * x j.succ :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hsplit : (∑ j : Fin m, p j.castSucc * x j.succ) =
      p k.castSucc * x k.succ + ∑ j ∈ Finset.univ.erase k, p j.castSucc * x j.succ :=
    (Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ p j.castSucc * x j.succ)
      (Finset.mem_univ k)).symm
  rw [hcomm1, hsum, hcomm2, hsplit]
  ring

/-- **Unboundedness from below on the primary constraint surface ($n = m + 1 \ge 2$).**
For any $m = m' + 1 \ge 1$ and any state $x_0$ with $(x_0)_1 \neq 0$, `genTotalHamiltonian`
restricted to $p_k = \lambda_k$, $p_{\lambda_k} = 0$ is unbounded from below. -/
theorem genTotalHamiltonian_not_bddBelow_on_constraintSurface {m' : ℕ}
    (L : (Fin ((m' + 1) + 2) → ℝ) → ℝ)
    (v_m : (Fin (m' + 2) → ℝ) → ℝ → ℝ)
    (μ ν : Fin (m' + 1) → ℝ) (x₀ : Fin (m' + 2) → ℝ)
    (v_x : Fin (m' + 2) → ℝ) (v_lam : Fin (m' + 1) → ℝ)
    (hx₁ : x₀ ⟨1, by omega⟩ ≠ 0) :
    (∀ B : ℝ, ∃ (p : Fin (m' + 2) → ℝ) (lam p_lam : Fin (m' + 1) → ℝ),
      (∀ k : Fin (m' + 1), p k.castSucc = lam k) ∧ (∀ k : Fin (m' + 1), p_lam k = 0) ∧
      genTotalHamiltonian L v_m μ ν x₀ p lam p_lam v_x v_lam < B) ∧
    ¬ BddBelow {y : ℝ | ∃ (p : Fin (m' + 2) → ℝ) (lam p_lam : Fin (m' + 1) → ℝ),
      (∀ k : Fin (m' + 1), p k.castSucc = lam k) ∧ (∀ k : Fin (m' + 1), p_lam k = 0) ∧
      genTotalHamiltonian L v_m μ ν x₀ p lam p_lam v_x v_lam = y} := by
  let S := {z : (Fin (m' + 2) → ℝ) × (Fin (m' + 1) → ℝ) × (Fin (m' + 1) → ℝ) //
    (∀ k : Fin (m' + 1), z.1 k.castSucc = z.2.1 k) ∧ (∀ k : Fin (m' + 1), z.2.2 k = 0)}
  let f : S → ℝ := fun z ↦ genTotalHamiltonian L v_m μ ν x₀ z.1.1 z.1.2.1 z.1.2.2 v_x v_lam
  let p_of : ℝ → Fin (m' + 2) → ℝ := fun c ↦ Function.update 0 (0 : Fin (m' + 1)).castSucc c
  let step : ℝ → S := fun c ↦
    ⟨(p_of c, fun k ↦ p_of c k.castSucc, 0), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hstep : ∀ c : ℝ, f (step c) = f (step 0) + c * x₀ ⟨1, by omega⟩ := fun c ↦ by
    dsimp only [f, step]
    rw [genTotalHamiltonian_on_constraintSurface L v_m μ ν x₀ _ _ 0 v_x v_lam
        (fun _ ↦ rfl) (fun _ ↦ rfl),
      genTotalHamiltonian_on_constraintSurface L v_m μ ν x₀ _ _ 0 v_x v_lam
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    have hp0 : p_of 0 = 0 := by
      ext i; dsimp only [p_of]
      by_cases hi : i = (0 : Fin (m' + 1)).castSucc
      · subst hi; simp
      · rw [Function.update_of_ne hi]
    have hpc : p_of c = Function.update (p_of 0) (0 : Fin (m' + 1)).castSucc
        (p_of 0 (0 : Fin (m' + 1)).castSucc + c) := by
      rw [hp0]; ext i; dsimp only [p_of]
      by_cases hi : i = (0 : Fin (m' + 1)).castSucc
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    rw [hpc, scalarOstrogradskyHamiltonian_update_castSucc]; rfl
  obtain ⟨hunbdd, hnbdd⟩ := not_bddBelow_of_shift f (step 0) (fun c ↦ step (c / x₀ ⟨1, by omega⟩))
    fun c ↦ by rw [hstep, div_mul_cancel₀ _ hx₁]
  refine ⟨fun B ↦ ?_, fun ⟨B, hB⟩ ↦ hnbdd ⟨B, fun y ⟨z, hy⟩ ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := hunbdd B; exact ⟨z.1.1, z.1.2.1, z.1.2.2, z.2.1, z.2.2, hz⟩
  · subst hy; exact hB ⟨z.1.1, z.1.2.1, z.1.2.2, z.2.1, z.2.2, rfl⟩

/-- Local inverse-function-theorem instantiation for the $n$-th order Dirac total Hamiltonian. -/
theorem exists_local_genTotalHamiltonian_not_bddBelow {m' r : ℕ} (hr : 1 ≤ r)
    {L : (Fin ((m' + 1) + 2) → ℝ) → ℝ} {Q₀ : Fin (m' + 2) → ℝ} {v₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hderiv : deriv (fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v)
      (Fin.last ((m' + 1) + 1))) v₀ ≠ 0)
    (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    ∃ (W : Set ((Fin (m' + 2) → ℝ) × ℝ)) (v_m : (Fin (m' + 2) → ℝ) → ℝ → ℝ),
      IsOpen W ∧
      (Q₀, scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry v_m) W ∧
      (∀ p ∈ W,
        scalarJetPartial L (Fin.snoc p.1 (v_m p.1 p.2)) (Fin.last ((m' + 1) + 1)) = p.2) ∧
      v_m Q₀ (scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) = v₀ ∧
      ∀ (μ ν : Fin (m' + 1) → ℝ) (v_x : Fin (m' + 2) → ℝ) (v_lam : Fin (m' + 1) → ℝ),
        (∀ B : ℝ, ∃ (p : Fin (m' + 2) → ℝ) (lam p_lam : Fin (m' + 1) → ℝ),
          (∀ k : Fin (m' + 1), p k.castSucc = lam k) ∧ (∀ k : Fin (m' + 1), p_lam k = 0) ∧
          (Q₀, p (Fin.last (m' + 1))) ∈ W ∧
          genTotalHamiltonian L v_m μ ν Q₀ p lam p_lam v_x v_lam < B) ∧
        ¬ BddBelow {y : ℝ | ∃ (p : Fin (m' + 2) → ℝ) (lam p_lam : Fin (m' + 1) → ℝ),
          (∀ k : Fin (m' + 1), p k.castSucc = lam k) ∧ (∀ k : Fin (m' + 1), p_lam k = 0) ∧
          (Q₀, p (Fin.last (m' + 1))) ∈ W ∧
          genTotalHamiltonian L v_m μ ν Q₀ p lam p_lam v_x v_lam = y} := by
  obtain ⟨W, v_m, hW_open, hp₀_W, hv_cd, hv_inv, hv_base⟩ :=
    exists_local_scalarOstrogradskyInverse_of_deriv_ne_zero hr hL hderiv
  refine ⟨W, v_m, hW_open, hp₀_W, hv_cd, hv_inv, hv_base, fun μ ν v_x v_lam ↦ ?_⟩
  let p_top : ℝ := scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))
  let p_base : Fin (m' + 2) → ℝ := Function.update 0 (Fin.last (m' + 1)) p_top
  have hlast_ne : (Fin.last (m' + 1) : Fin (m' + 2)) ≠ (0 : Fin (m' + 1)).castSucc :=
    (Fin.castSucc_ne_last 0).symm
  let S := {z : (Fin (m' + 2) → ℝ) × (Fin (m' + 1) → ℝ) × (Fin (m' + 1) → ℝ) //
    (∀ k : Fin (m' + 1), z.1 k.castSucc = z.2.1 k) ∧ (∀ k : Fin (m' + 1), z.2.2 k = 0) ∧
      (Q₀, z.1 (Fin.last (m' + 1))) ∈ W}
  let f : S → ℝ := fun z ↦ genTotalHamiltonian L v_m μ ν Q₀ z.1.1 z.1.2.1 z.1.2.2 v_x v_lam
  let p_of : ℝ → Fin (m' + 2) → ℝ := fun c ↦
    Function.update p_base (0 : Fin (m' + 1)).castSucc (p_base (0 : Fin (m' + 1)).castSucc + c)
  have hp_last : ∀ c : ℝ, p_of c (Fin.last (m' + 1)) = p_top := fun c ↦ by
    dsimp only [p_of, p_base]
    rw [Function.update_of_ne hlast_ne, Function.update_self]
  let step : ℝ → S := fun c ↦
    ⟨(p_of c, fun k ↦ p_of c k.castSucc, 0), fun _ ↦ rfl, fun _ ↦ rfl,
      by change (Q₀, p_of c (Fin.last (m' + 1))) ∈ W; rw [hp_last]; exact hp₀_W⟩
  have hstep : ∀ c : ℝ, f (step c) = f (step 0) + c * Q₀ ⟨1, by omega⟩ := fun c ↦ by
    dsimp only [f, step]
    rw [genTotalHamiltonian_on_constraintSurface L v_m μ ν Q₀ _ _ 0 v_x v_lam
        (fun _ ↦ rfl) (fun _ ↦ rfl),
      genTotalHamiltonian_on_constraintSurface L v_m μ ν Q₀ _ _ 0 v_x v_lam
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
    have hp0 : p_of 0 = p_base := by simp [p_of]
    have hpc : p_of c = Function.update (p_of 0) (0 : Fin (m' + 1)).castSucc
        (p_of 0 (0 : Fin (m' + 1)).castSucc + c) := by rw [hp0]
    rw [hpc, scalarOstrogradskyHamiltonian_update_castSucc]; rfl
  obtain ⟨hunbdd, hnbdd⟩ := not_bddBelow_of_shift f (step 0) (fun c ↦ step (c / Q₀ ⟨1, by omega⟩))
    fun c ↦ by rw [hstep, div_mul_cancel₀ _ hQ₁]
  refine ⟨fun B ↦ ?_, fun ⟨B, hB⟩ ↦ hnbdd ⟨B, fun y ⟨z, hy⟩ ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := hunbdd B; exact ⟨z.1.1, z.1.2.1, z.1.2.2, z.2.1, z.2.2.1, z.2.2.2, hz⟩
  · subst hy; exact hB ⟨z.1.1, z.1.2.1, z.1.2.2, z.2.1, z.2.2.1, z.2.2.2, rfl⟩

end TotalHamiltonian

/-! ### Higher-Order Degenerate Residual Ghost ($n \ge 3$) -/

section DegenerateResidualGhost

/-- Reduced constraint submanifold for an $n$-th order degenerate system ($n = m'' + 3 \ge 3$,
$m = m'' + 2 \ge 2$) on which $p_m = \mathcal{P}(x)$ and $p_{m-1} = \vartheta(x, p_m)$. -/
def degenerateHigherReducedSurface {m'' : ℕ}
    (P : (Fin (m'' + 3) → ℝ) → ℝ)
    (θ : (Fin (m'' + 3) → ℝ) → ℝ → ℝ) :
    Set ((Fin (m'' + 3) → ℝ) × (Fin (m'' + 3) → ℝ)) :=
  {z | z.2 (Fin.last (m'' + 2)) = P z.1 ∧
    z.2 (Fin.last (m'' + 1)).castSucc = θ z.1 (z.2 (Fin.last (m'' + 2)))}

/-- Membership characterization for `degenerateHigherReducedSurface`. -/
@[simp, grind =]
theorem mem_degenerateHigherReducedSurface {m'' : ℕ}
    {P : (Fin (m'' + 3) → ℝ) → ℝ} {θ : (Fin (m'' + 3) → ℝ) → ℝ → ℝ}
    {z : (Fin (m'' + 3) → ℝ) × (Fin (m'' + 3) → ℝ)} :
    z ∈ degenerateHigherReducedSurface P θ ↔
      z.2 (Fin.last (m'' + 2)) = P z.1 ∧
        z.2 (Fin.last (m'' + 1)).castSucc = θ z.1 (z.2 (Fin.last (m'' + 2))) :=
  Iff.rfl

/-- For every lower momentum index $j \in \{0, \dots, m - 2\}$ (`j : Fin (m'' + 1)`),
`degenerateHigherReducedSurface P θ` is invariant under $p_j \mapsto p_j + c$. -/
theorem degenerateHigherReducedSurface_update_castSucc_castSucc {m'' : ℕ}
    {P : (Fin (m'' + 3) → ℝ) → ℝ} {θ : (Fin (m'' + 3) → ℝ) → ℝ → ℝ}
    {z : (Fin (m'' + 3) → ℝ) × (Fin (m'' + 3) → ℝ)}
    (hz : z ∈ degenerateHigherReducedSurface P θ) (j : Fin (m'' + 1)) (c : ℝ) :
    (z.1, Function.update z.2 j.castSucc.castSucc (z.2 j.castSucc.castSucc + c)) ∈
      degenerateHigherReducedSurface P θ := by
  rw [mem_degenerateHigherReducedSurface] at hz ⊢
  dsimp only
  have h1 : j.castSucc.castSucc ≠ Fin.last (m'' + 2) :=
    fin_val_ne (by simp [Fin.val_last]; omega)
  have h2 : j.castSucc.castSucc ≠ (Fin.last (m'' + 1)).castSucc :=
    fin_val_ne (by simp [Fin.val_last]; omega)
  rw [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
  exact hz

/-- Secondary constraint generation from $\chi(x, p) = p_m - \mathcal{P}(x) \approx 0$ for
$m = m'' + 2 \ge 2$: $\{\chi, H_{\mathrm{Ostro}}\}(x, p) = 0$ solves uniquely for $p_{m-1}$ in
terms of $(x, p_m)$, leaving $p_0, \dots, p_{m-2}$ unconstrained. -/
theorem degenerate_primary_secondary_bracket_eq {m'' : ℕ}
    (L : (Fin (m'' + 4) → ℝ) → ℝ) (v_m : (Fin (m'' + 3) → ℝ) → ℝ → ℝ)
    (P : (Fin (m'' + 3) → ℝ) → ℝ) (x p : Fin (m'' + 3) → ℝ)
    (hh_x : DifferentiableAt ℝ
      (fun x' : Fin (m'' + 3) → ℝ ↦
        p (Fin.last (m'' + 2)) * v_m x' (p (Fin.last (m'' + 2))) -
          L (Fin.snoc x' (v_m x' (p (Fin.last (m'' + 2)))))) x) :
    let h_m : (Fin (m'' + 3) → ℝ) → ℝ → ℝ :=
      fun x' p_m ↦ p_m * v_m x' p_m - L (Fin.snoc x' (v_m x' p_m))
    (phasePoissonBracket (fun z ↦ z.2 (Fin.last (m'' + 2)) - P z.1)
      (scalarOstrogradskyHamiltonian L v_m) (x, p) = 0 ↔
    p (Fin.last (m'' + 1)).castSucc =
      -deriv (fun s ↦ h_m (Function.update x (Fin.last (m'' + 2)) s) (p (Fin.last (m'' + 2))))
        (x (Fin.last (m'' + 2))) -
      (∑ k : Fin (m'' + 2), deriv (fun s ↦ P (Function.update x k.castSucc s)) (x k.castSucc) *
        x k.succ) -
      deriv (fun s ↦ P (Function.update x (Fin.last (m'' + 2)) s)) (x (Fin.last (m'' + 2))) *
        deriv (fun s ↦ h_m x s) (p (Fin.last (m'' + 2)))) := by
  intro h_m
  let χ : (Fin (m'' + 3) → ℝ) × (Fin (m'' + 3) → ℝ) → ℝ :=
    fun z ↦ z.2 (Fin.last (m'' + 2)) - P z.1
  let H : (Fin (m'' + 3) → ℝ) × (Fin (m'' + 3) → ℝ) → ℝ :=
    scalarOstrogradskyHamiltonian L v_m
  have hχ_pos : ∀ r : Fin (m'' + 3),
      coordPosPartial r χ (x, p) = -deriv (fun s ↦ P (Function.update x r s)) (x r) := fun r ↦ by
    rw [coordPosPartial_apply]
    have hfun : (fun s : ℝ ↦ χ (Function.update x r s, p)) =
        fun s : ℝ ↦ p (Fin.last (m'' + 2)) + (-P (Function.update x r s)) :=
      funext fun s ↦ by simp [χ, sub_eq_add_neg]
    rw [hfun, deriv_const_add, deriv.fun_neg]
  have hχ_vel : ∀ r : Fin (m'' + 3),
      coordVelPartial r χ (x, p) = if r = Fin.last (m'' + 2) then 1 else 0 := fun r ↦ by
    rw [coordVelPartial_apply]
    by_cases hr : r = Fin.last (m'' + 2)
    · subst hr
      have hfun : (fun s : ℝ ↦ χ (x, Function.update p (Fin.last (m'' + 2)) s)) =
          fun s : ℝ ↦ 1 * s + (-P x) := funext fun s ↦ by simp [χ, sub_eq_add_neg]
      rw [hfun, deriv_linear, ite_eq_left rfl]
    · have hfun : (fun s : ℝ ↦ χ (x, Function.update p r s)) = fun _ ↦ χ (x, p) :=
        funext fun s ↦ by simp [χ, Function.update_of_ne (Ne.symm hr)]
      rw [hfun, deriv_const, ite_eq_right hr]
  have hH_vel_cast : ∀ k : Fin (m'' + 2), coordVelPartial k.castSucc H (x, p) = x k.succ :=
    fun k ↦ by
      rw [coordVelPartial_apply]
      have hfun : (fun s : ℝ ↦ H (x, Function.update p k.castSucc s)) =
          fun s : ℝ ↦ x k.succ * s +
            ((∑ j ∈ Finset.univ.erase k, x j.succ * p j.castSucc) +
              h_m x (p (Fin.last (m'' + 2)))) := funext fun s ↦ by
        simp only [H, h_m, scalarOstrogradskyHamiltonian_apply,
          Function.update_of_ne (Fin.castSucc_ne_last k).symm]
        have hsum := sum_update_castSucc (fun j : Fin (m'' + 2) ↦ x j.succ) (fun _ ↦ 0) p k s
        simp only [sub_zero] at hsum
        rw [Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, hsum]; ring
      rw [hfun, deriv_linear]
  have hH_vel_last : coordVelPartial (Fin.last (m'' + 2)) H (x, p) =
      deriv (fun s ↦ h_m x s) (p (Fin.last (m'' + 2))) := by
    rw [coordVelPartial_apply]
    have hfun : (fun s : ℝ ↦ H (x, Function.update p (Fin.last (m'' + 2)) s)) =
        fun s : ℝ ↦ h_m x s + ∑ k : Fin (m'' + 2), p k.castSucc * x k.succ := funext fun s ↦ by
      simp only [H, h_m, scalarOstrogradskyHamiltonian_apply, Function.update_self]
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [Function.update_of_ne (Fin.castSucc_ne_last k)]]
      ring
    rw [hfun, deriv_add_const]
  have hH_pos_last : coordPosPartial (Fin.last (m'' + 2)) H (x, p) =
      p (Fin.last (m'' + 1)).castSucc +
        deriv (fun s ↦ h_m (Function.update x (Fin.last (m'' + 2)) s) (p (Fin.last (m'' + 2))))
          (x (Fin.last (m'' + 2))) := by
    rw [coordPosPartial_apply]
    have hfun : (fun s : ℝ ↦ H (Function.update x (Fin.last (m'' + 2)) s, p)) =
        fun s : ℝ ↦ (p (Fin.last (m'' + 1)).castSucc * s +
          (∑ j : Fin (m'' + 1), p j.castSucc.castSucc * x j.castSucc.succ)) +
          h_m (Function.update x (Fin.last (m'' + 2)) s) (p (Fin.last (m'' + 2))) :=
      funext fun s ↦ by
        simp only [H, h_m, scalarOstrogradskyHamiltonian_apply]
        rw [Fin.sum_univ_castSucc]
        have htail : (∑ j : Fin (m'' + 1),
              p j.castSucc.castSucc * Function.update x (Fin.last (m'' + 2)) s j.castSucc.succ) =
            ∑ j : Fin (m'' + 1), p j.castSucc.castSucc * x j.castSucc.succ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Function.update_of_ne (fin_val_ne (by simp [Fin.val_last]; omega))]
        have hlast_succ : (Fin.last (m'' + 1)).succ = Fin.last (m'' + 2) := Fin.ext (by simp)
        rw [htail, hlast_succ, Function.update_self]; ring
    have hd_lin : HasDerivAt
        (fun s : ℝ ↦ p (Fin.last (m'' + 1)).castSucc * s +
          (∑ j : Fin (m'' + 1), p j.castSucc.castSucc * x j.castSucc.succ))
        (p (Fin.last (m'' + 1)).castSucc) (x (Fin.last (m'' + 2))) := by
      simpa using ((hasDerivAt_id (x (Fin.last (m'' + 2)))).const_mul
        (p (Fin.last (m'' + 1)).castSucc)).add_const
          (∑ j : Fin (m'' + 1), p j.castSucc.castSucc * x j.castSucc.succ)
    have hupd_deriv : HasDerivAt (fun s : ℝ ↦ Function.update x (Fin.last (m'' + 2)) s)
        (Pi.single (Fin.last (m'' + 2)) 1) (x (Fin.last (m'' + 2))) := by
      convert (hasFDerivAt_update x (i := Fin.last (m'' + 2)) (x (Fin.last (m'' + 2)))).hasDerivAt
        using 1
      ext i; rcases eq_or_ne i (Fin.last (m'' + 2)) with rfl | hi
      · simp
      · simp [hi]
    have hh_diff : DifferentiableAt ℝ
        (fun s : ℝ ↦ h_m (Function.update x (Fin.last (m'' + 2)) s) (p (Fin.last (m'' + 2))))
        (x (Fin.last (m'' + 2))) := by
      have hh_x' : DifferentiableAt ℝ
          (fun x' : Fin (m'' + 3) → ℝ ↦ h_m x' (p (Fin.last (m'' + 2))))
          (Function.update x (Fin.last (m'' + 2)) (x (Fin.last (m'' + 2)))) := by
        simpa only [Function.update_eq_self] using hh_x
      exact (hh_x'.hasFDerivAt.comp_hasDerivAt _ hupd_deriv).differentiableAt
    rw [hfun, deriv_fun_add hd_lin.differentiableAt hh_diff, hd_lin.deriv]
  rw [phasePoissonBracket_def, Fin.sum_univ_castSucc]
  have hcast : (∑ k : Fin (m'' + 2),
        (coordPosPartial k.castSucc χ (x, p) * coordVelPartial k.castSucc H (x, p) -
          coordVelPartial k.castSucc χ (x, p) * coordPosPartial k.castSucc H (x, p))) =
      -(∑ k : Fin (m'' + 2),
        deriv (fun s ↦ P (Function.update x k.castSucc s)) (x k.castSucc) * x k.succ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hχ_pos k.castSucc, hH_vel_cast k, hχ_vel k.castSucc,
      ite_eq_right (Fin.castSucc_ne_last k), zero_mul, sub_zero, neg_mul]
  rw [hcast, hχ_pos (Fin.last (m'' + 2)), hH_vel_last, hχ_vel (Fin.last (m'' + 2)),
    ite_eq_left rfl, one_mul, hH_pos_last]
  constructor <;> intro h <;> linarith

/-- **Higher-order degenerate residual ghost ($n \ge 3$).**
For $n = m + 1 \ge 3$ ($m = m'' + 2 \ge 2$), even after a primary constraint $\chi = p_m -
\mathcal{P}(x) \approx 0$ generates a secondary constraint fixing $p_{m-1} = \vartheta(x, p_m)$,
`scalarOstrogradskyHamiltonian L v_m` remains affine-linear in $p_0, \dots, p_{m-2}$ and is still
unbounded from below on every $p_0$-translation-invariant subset $U$ containing a state with
$x_1 \neq 0$. -/
theorem degenerate_higherOrder_residual_ghost {m'' : ℕ}
    (L : (Fin (m'' + 4) → ℝ) → ℝ) (v_m : (Fin (m'' + 3) → ℝ) → ℝ → ℝ)
    {U : Set ((Fin (m'' + 3) → ℝ) × (Fin (m'' + 3) → ℝ))}
    (hinv : ∀ z ∈ U, ∀ c : ℝ, (z.1, Function.update z.2 0 (z.2 0 + c)) ∈ U)
    {x₀ p₀ : Fin (m'' + 3) → ℝ} (hz₀ : (x₀, p₀) ∈ U) (hx₁ : x₀ ⟨1, by omega⟩ ≠ 0) :
    (∀ B : ℝ, ∃ z ∈ U, scalarOstrogradskyHamiltonian L v_m z < B) ∧
      ¬ BddBelow (scalarOstrogradskyHamiltonian L v_m '' U) := by
  let step : ℝ → U := fun c ↦
    ⟨(x₀, Function.update p₀ 0 (p₀ 0 + c / x₀ ⟨1, by omega⟩)), hinv (x₀, p₀) hz₀ _⟩
  have hstep : ∀ c : ℝ, scalarOstrogradskyHamiltonian L v_m (step c).1 =
      scalarOstrogradskyHamiltonian L v_m (step 0).1 + c := fun c ↦ by
    dsimp only [step]
    have hp0 : Function.update p₀ 0 (p₀ 0 + 0 / x₀ ⟨1, by omega⟩) = p₀ := by simp
    rw [hp0]
    have h0 : (0 : Fin (m'' + 3)) = (0 : Fin (m'' + 2)).castSucc := rfl
    rw [h0, scalarOstrogradskyHamiltonian_update_castSucc]
    have hsucc : (0 : Fin (m'' + 2)).succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hsucc, div_mul_cancel₀ _ hx₁]
  obtain ⟨hunbdd, hnbdd⟩ := not_bddBelow_of_shift
    (fun z : U ↦ scalarOstrogradskyHamiltonian L v_m z.1) (step 0) step hstep
  refine ⟨fun B ↦ ?_, fun ⟨B, hB⟩ ↦ hnbdd ⟨B, fun y ⟨z, hy⟩ ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := hunbdd B; exact ⟨z.1, z.2, hz⟩
  · subst hy; exact hB (mem_image_of_mem _ z.2)

/-- Specialization of `degenerate_higherOrder_residual_ghost` to
`degenerateHigherReducedSurface`. -/
theorem degenerate_higherOrder_residual_ghost_on_surface {m'' : ℕ}
    (L : (Fin (m'' + 4) → ℝ) → ℝ) (v_m : (Fin (m'' + 3) → ℝ) → ℝ → ℝ)
    (P : (Fin (m'' + 3) → ℝ) → ℝ) (θ : (Fin (m'' + 3) → ℝ) → ℝ → ℝ)
    {x₀ : Fin (m'' + 3) → ℝ} (hx₁ : x₀ ⟨1, by omega⟩ ≠ 0) :
    (∀ B : ℝ, ∃ z ∈ degenerateHigherReducedSurface P θ,
      scalarOstrogradskyHamiltonian L v_m z < B) ∧
    ¬ BddBelow (scalarOstrogradskyHamiltonian L v_m '' degenerateHigherReducedSurface P θ) := by
  let p₀ : Fin (m'' + 3) → ℝ :=
    Function.update
      (Function.update 0 (Fin.last (m'' + 2)) (P x₀))
      (Fin.last (m'' + 1)).castSucc (θ x₀ (P x₀))
  have hz₀ : (x₀, p₀) ∈ degenerateHigherReducedSurface P θ := by
    rw [mem_degenerateHigherReducedSurface]; dsimp only
    have hne : (Fin.last (m'' + 2) : Fin (m'' + 3)) ≠ (Fin.last (m'' + 1)).castSucc :=
      (Fin.castSucc_ne_last (Fin.last (m'' + 1))).symm
    have hlast : p₀ (Fin.last (m'' + 2)) = P x₀ := by simp [p₀, Function.update_of_ne hne]
    refine ⟨hlast, ?_⟩; rw [hlast]; simp [p₀]
  exact degenerate_higherOrder_residual_ghost L v_m
    (fun z hz c ↦ by
      have h0 : (0 : Fin (m'' + 3)) = (0 : Fin (m'' + 1)).castSucc.castSucc := rfl
      rw [h0]; exact degenerateHigherReducedSurface_update_castSucc_castSucc hz 0 c)
    hz₀ hx₁

end DegenerateResidualGhost

end Papers.arxiv_2211_14319
