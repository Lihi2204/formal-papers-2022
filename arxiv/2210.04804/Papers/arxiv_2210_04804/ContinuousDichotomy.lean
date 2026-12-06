module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import Papers.arxiv_2210_04804.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Continuous-Time Polynomial Dichotomies, Time-One Discretization, and Dichotomy Spectrum

Continuous-time linear evolution families on `[1, ∞)`, nonuniform and norm-family strong polynomial
dichotomies, Lyapunov norm equivalence, time-one discretization equivalence, and equality of
continuous and discrete polynomial dichotomy spectra from Section 4 (`\label{sec: continuous time
case}`, `main.tex:1093-1288`) of Backes, Dragičević, and Zhang (`arXiv:2210.04804v1`), stated over
an arbitrary real Banach space `X`.

## Main declarations

* `Papers.arxiv_2210_04804.clampIciOne`, `Papers.arxiv_2210_04804.contLinearEvol`,
  `Papers.arxiv_2210_04804.contLinearEvolCLE`, `Papers.arxiv_2210_04804.IsLinearODESolOnIciOne`,
  `Papers.arxiv_2210_04804.IsLinearODESolOnIciOne.eq_contLinearEvol`,
  `Papers.arxiv_2210_04804.contTimeOneOp`, `Papers.arxiv_2210_04804.pnatCocycle_contTimeOneOp`:
  evolution family `T(t, s)` of `x' = A(t) x` on `[1, ∞)` and time-one discretization `A_n`.
* `Papers.arxiv_2210_04804.HasContNonunifStrongPolyDichotomyWith`,
  `Papers.arxiv_2210_04804.HasContNonunifStrongPolyDichotomy`,
  `Papers.arxiv_2210_04804.HasContUnifStrongPolyDichotomy`,
  `Papers.arxiv_2210_04804.HasContPolyGrowthWith`, `Papers.arxiv_2210_04804.HasContPolyGrowth`,
  `Papers.arxiv_2210_04804.HasContStrongPolyDichotomyWith`,
  `Papers.arxiv_2210_04804.HasContStrongPolyDichotomy`: continuous-time dichotomy predicates.
* `Papers.arxiv_2210_04804.contPolyRescaleGen`,
  `Papers.arxiv_2210_04804.contLinearEvol_contPolyRescaleGen`,
  `Papers.arxiv_2210_04804.contPolyDichotomySpectrum`: rescaled ODE and spectrum `Σ_{PD,A(·),S}`.
* `Papers.arxiv_2210_04804.contLyapunovNormFamily`,
  `Papers.arxiv_2210_04804.contLyapunovNormFamily_spec`,
  `Papers.arxiv_2210_04804.hasContNonunifStrongPolyDichotomy_iff_exists_normFamily`: Lyapunov norm
  family construction and equivalence.
* `Papers.arxiv_2210_04804.hasContStrongPolyDichotomy_iff_discrete`,
  `Papers.arxiv_2210_04804.contPolyDichotomySpectrum_eq_polyDichotomySpectrum`: continuous-versus-
  discrete dichotomy and spectrum equivalences.

## Source correspondence

* `main.tex` (`arXiv:2210.04804v1`):
  * Equations `\eqref{LDE}`, `\eqref{AN}`, `\eqref{AT}` (`main.tex:1097-1100, 1197, 1206`):
    `contLinearEvol`, `IsLinearODESolOnIciOne`, `contTimeOneOp`, `pnatCocycle_contTimeOneOp`.
  * Definitions 7–8 `\label{def: nonunif pol dich continuous}` (`main.tex:1110-1154`):
    `HasContNonunifStrongPolyDichotomy`, `HasContUnifStrongPolyDichotomy`, `HasContPolyGrowth`,
    `HasContStrongPolyDichotomy`.
  * Proposition 5 `\label{prop: equiv nonunifXnorms cont}` (`main.tex:1157-1185`):
    `contLyapunovNormFamily`, `contLyapunovNormFamily_spec`,
    `hasContNonunifStrongPolyDichotomy_iff_exists_normFamily`.
  * Proposition 6 `\label{prop: equiv pol dich contXdisc}` (`main.tex:1189-1252`):
    `hasContStrongPolyDichotomy_iff_discrete`.
  * Equation `\eqref{LDE2}`, Remark (`main.tex:1256-1276`), and Corollary 3 Part 1
    `\label{cor: equal spectrum cont}` (`main.tex:1281-1287`): `contPolyRescaleGen`,
    `contLinearEvol_contPolyRescaleGen`, `contTimeOneOp_contPolyRescaleGen`,
    `contPolyDichotomySpectrum`, `contPolyDichotomySpectrum_eq_polyDichotomySpectrum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04804

open Dynamics Set

/-! ### 1. Continuous-time linear ODE evolution family on `[1, ∞)` and time-one discretization -/

section Clamp

/-- Extension of `A : ℝ → α` from `[1, ∞)` to `ℝ` by clamping `t ↦ A (max t 1)`. -/
def clampIciOne {α : Type*} (A : ℝ → α) (t : ℝ) : α := A (max t 1)

lemma clampIciOne_def {α : Type*} (A : ℝ → α) (t : ℝ) : clampIciOne A t = A (max t 1) := by rfl

@[simp] lemma clampIciOne_apply {α : Type*} (A : ℝ → α) (t : ℝ) :
    clampIciOne A t = A (max t 1) := by rfl

lemma clampIciOne_of_one_le {α : Type*} (A : ℝ → α) {t : ℝ} (ht : 1 ≤ t) :
    clampIciOne A t = A t := by rw [clampIciOne_apply, max_eq_left ht]

lemma clampIciOne_of_le_one {α : Type*} (A : ℝ → α) {t : ℝ} (ht : t ≤ 1) :
    clampIciOne A t = A 1 := by rw [clampIciOne_apply, max_eq_right ht]

/-- If `A` is continuous on `[1, ∞)`, then `clampIciOne A` is continuous on all of `ℝ`. -/
theorem continuous_clampIciOne {α : Type*} [TopologicalSpace α] {A : ℝ → α}
    (hA : ContinuousOn A (Ici 1)) : Continuous (clampIciOne A) :=
  hA.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 1

end Clamp

section ContLinearEvolDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Evolution family `T(t, s)` of `x' = A(t) x` on `[1, ∞)` (`\eqref{LDE}`, `main.tex:1097`). -/
noncomputable def contLinearEvol (A : ℝ → (X →L[ℝ] X)) (t s : ℝ) : X →L[ℝ] X :=
  linearODEEvol (clampIciOne A) t s

lemma contLinearEvol_def (A : ℝ → (X →L[ℝ] X)) (t s : ℝ) :
    contLinearEvol A t s = linearODEEvol (clampIciOne A) t s := by rfl

/-- Predicate that `x : ℝ → X` solves `x' = A(t) x` on `[1, ∞)` (`\eqref{LDE}`). -/
def IsLinearODESolOnIciOne (A : ℝ → (X →L[ℝ] X)) (x : ℝ → X) : Prop :=
  ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt x (A t (x t)) (Ici 1) t

lemma isLinearODESolOnIciOne_def (A : ℝ → (X →L[ℝ] X)) (x : ℝ → X) :
    IsLinearODESolOnIciOne A x =
      (∀ t : ℝ, 1 ≤ t → HasDerivWithinAt x (A t (x t)) (Ici 1) t) := by rfl

@[simp] lemma isLinearODESolOnIciOne_iff {A : ℝ → (X →L[ℝ] X)} {x : ℝ → X} :
    IsLinearODESolOnIciOne A x ↔
      ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt x (A t (x t)) (Ici 1) t := by rfl

end ContLinearEvolDefs

section ContLinearEvolComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- `contLinearEvol A` is the global linear ODE propagator for `clampIciOne A`. -/
theorem isLinearODEEvol_contLinearEvol {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) :
    IsLinearODEEvol (clampIciOne A) (contLinearEvol A) :=
  isLinearODEEvol_linearODEEvol (continuous_clampIciOne hA)

/-- Invertible continuous linear equivalence induced by `contLinearEvol A t s`. -/
noncomputable def contLinearEvolCLE {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t s : ℝ) : X ≃L[ℝ] X :=
  (isLinearODEEvol_contLinearEvol hA).equiv (continuous_clampIciOne hA) t s

lemma contLinearEvolCLE_def {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) (t s : ℝ) :
    contLinearEvolCLE hA t s =
      (isLinearODEEvol_contLinearEvol hA).equiv (continuous_clampIciOne hA) t s := by rfl

@[simp] lemma contLinearEvolCLE_apply {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t s : ℝ) (x : X) : contLinearEvolCLE hA t s x = contLinearEvol A t s x :=
  (isLinearODEEvol_contLinearEvol hA).equiv_apply (continuous_clampIciOne hA) t s x

@[simp] lemma contLinearEvolCLE_symm_apply {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t s : ℝ) (x : X) : (contLinearEvolCLE hA t s).symm x = contLinearEvol A s t x :=
  (isLinearODEEvol_contLinearEvol hA).equiv_symm_apply (continuous_clampIciOne hA) t s x

@[simp] lemma coe_contLinearEvolCLE {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t s : ℝ) : (contLinearEvolCLE hA t s : X →L[ℝ] X) = contLinearEvol A t s := by
  ext x; exact contLinearEvolCLE_apply hA t s x

/-- Diagonal identity `T(t, t) = Id` for `contLinearEvol`. -/
theorem contLinearEvol_self {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) (t : ℝ) :
    contLinearEvol A t t = ContinuousLinearMap.id ℝ X :=
  (isLinearODEEvol_contLinearEvol hA).diag t

lemma contLinearEvol_self_apply {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t : ℝ) (x : X) : contLinearEvol A t t x = x :=
  DFunLike.congr_fun (contLinearEvol_self hA t) x

/-- Evolution composition law `T(t, s) ∘ T(s, r) = T(t, r)` for `contLinearEvol`. -/
theorem contLinearEvol_comp {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) (t s r : ℝ) :
    (contLinearEvol A t s).comp (contLinearEvol A s r) = contLinearEvol A t r :=
  (isLinearODEEvol_contLinearEvol hA).comp (continuous_clampIciOne hA) t s r

lemma contLinearEvol_comp_apply {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t s r : ℝ) (x : X) : contLinearEvol A t s (contLinearEvol A s r x) = contLinearEvol A t r x :=
  (isLinearODEEvol_contLinearEvol hA).comp_apply (continuous_clampIciOne hA) t s r x

/-- Inverse identity `T(t, s) ∘ T(s, t) = Id` for `contLinearEvol`. -/
theorem contLinearEvol_comp_symm {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) (t s : ℝ) :
    (contLinearEvol A t s).comp (contLinearEvol A s t) = ContinuousLinearMap.id ℝ X :=
  (isLinearODEEvol_contLinearEvol hA).comp_symm (continuous_clampIciOne hA) t s

lemma contLinearEvol_symm_apply {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t s : ℝ) (x : X) : contLinearEvol A t s (contLinearEvol A s t x) = x :=
  (isLinearODEEvol_contLinearEvol hA).comp_symm_apply (continuous_clampIciOne hA) t s x

/-- First-variable derivative `∂_t T(t, s) = A(t) ∘ T(t, s)` for `t ≥ 1`. -/
theorem contLinearEvol_hasDerivAt_fst {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    {t : ℝ} (ht : 1 ≤ t) (s : ℝ) :
    HasDerivAt (fun τ ↦ contLinearEvol A τ s) ((A t).comp (contLinearEvol A t s)) t := by
  simpa only [clampIciOne_of_one_le A ht] using
    (isLinearODEEvol_contLinearEvol hA).hasDerivAt_fst t s

/-- Second-variable derivative `∂_s T(t, s) = -(T(t, s) ∘ A(s))` for `s ≥ 1`. -/
theorem contLinearEvol_hasDerivAt_snd {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (t : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (fun σ ↦ contLinearEvol A t σ) (-((contLinearEvol A t s).comp (A s))) s := by
  simpa only [clampIciOne_of_one_le A hs] using
    (isLinearODEEvol_contLinearEvol hA).hasDerivAt_snd (continuous_clampIciOne hA) t s

/-- Every trajectory `t ↦ T(t, s) v` solves `x' = A(t) x` on `[1, ∞)`. -/
theorem isLinearODESolOnIciOne_contLinearEvol {A : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Ici 1)) (s : ℝ) (v : X) :
    IsLinearODESolOnIciOne A (fun t ↦ contLinearEvol A t s v) := by
  rw [isLinearODESolOnIciOne_iff]; intro t ht
  simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
    ((contLinearEvol_hasDerivAt_fst hA ht s).clm_apply (hasDerivAt_const t v)).hasDerivWithinAt

/-- Uniqueness on `[1, ∞)`: any solution of `x' = A(t) x` satisfies `x(t) = T(t, s) x(s)`. -/
theorem IsLinearODESolOnIciOne.eq_contLinearEvol {A : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Ici 1)) {x : ℝ → X} (hx : IsLinearODESolOnIciOne A x)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) : x t = contLinearEvol A t s (x s) := by
  rw [isLinearODESolOnIciOne_iff] at hx
  let g : ℝ → X := fun σ ↦ contLinearEvol A t σ (x σ)
  have hg : ∀ σ ∈ Ici (1 : ℝ), HasDerivWithinAt g 0 (Ici 1) σ := fun σ hσ ↦ by
    simpa only [g, neg_apply, ContinuousLinearMap.comp_apply, neg_add_cancel] using
      ((contLinearEvol_hasDerivAt_snd hA t hσ).hasDerivWithinAt (s := Ici 1)).clm_apply (hx σ hσ)
  have hfderiv : ∀ σ ∈ Ici (1 : ℝ), fderivWithin ℝ g (Ici 1) σ = 0 := fun σ hσ ↦ by
    rw [(hg σ hσ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 1 σ hσ)]; ext; simp
  simpa only [g, contLinearEvol_self_apply hA t] using
    (convex_Ici 1).is_const_of_fderivWithin_eq_zero
      (fun σ hσ ↦ (hg σ hσ).differentiableWithinAt) hfderiv ht hs

/-- Time-one discretization `A_n := T(n + 1, n)` on `ℕ+` (`\eqref{AN}`, `main.tex:1197`). -/
noncomputable def contTimeOneOp (A : ℝ → (X →L[ℝ] X)) (hA : ContinuousOn A (Ici 1))
    (n : ℕ+) : X ≃L[ℝ] X := contLinearEvolCLE hA ((n : ℝ) + 1) (n : ℝ)

lemma contTimeOneOp_def (A : ℝ → (X →L[ℝ] X)) (hA : ContinuousOn A (Ici 1)) (n : ℕ+) :
    contTimeOneOp A hA n = contLinearEvolCLE hA ((n : ℝ) + 1) (n : ℝ) := by rfl

@[simp] lemma contTimeOneOp_apply (A : ℝ → (X →L[ℝ] X)) (hA : ContinuousOn A (Ici 1))
    (n : ℕ+) (x : X) : contTimeOneOp A hA n x = contLinearEvol A ((n : ℝ) + 1) (n : ℝ) x :=
  contLinearEvolCLE_apply hA ((n : ℝ) + 1) (n : ℝ) x

@[simp] lemma contTimeOneOp_symm_apply (A : ℝ → (X →L[ℝ] X)) (hA : ContinuousOn A (Ici 1))
    (n : ℕ+) (x : X) : (contTimeOneOp A hA n).symm x = contLinearEvol A (n : ℝ) ((n : ℝ) + 1) x :=
  contLinearEvolCLE_symm_apply hA ((n : ℝ) + 1) (n : ℝ) x

@[simp] lemma coe_contTimeOneOp (A : ℝ → (X →L[ℝ] X)) (hA : ContinuousOn A (Ici 1)) (n : ℕ+) :
    (contTimeOneOp A hA n : X →L[ℝ] X) = contLinearEvol A ((n : ℝ) + 1) (n : ℝ) :=
  coe_contLinearEvolCLE hA ((n : ℝ) + 1) (n : ℝ)

/-- Cocycle identity `\cA(m, n) = T(m, n)` for `contTimeOneOp` (`\eqref{AT}`, `main.tex:1206`). -/
theorem pnatCocycle_contTimeOneOp (A : ℝ → (X →L[ℝ] X)) (hA : ContinuousOn A (Ici 1))
    (m n : ℕ+) (x : X) :
    pnatCocycle (contTimeOneOp A hA) m n x = contLinearEvol A (m : ℝ) (n : ℝ) x := by
  have hfwd : ∀ (d : ℕ) (k : ℕ+) (z : X),
      pnatCocycle (contTimeOneOp A hA) ⟨(k : ℕ) + d, by positivity⟩ k z =
        contLinearEvol A (((k : ℕ) + d : ℕ) : ℝ) (k : ℝ) z := by
    intro d; induction d with
    | zero =>
      intro k z; have hk : (⟨(k : ℕ) + 0, by positivity⟩ : ℕ+) = k := Subtype.ext (Nat.add_zero k)
      rw [hk, pnatCocycle_self, ContinuousLinearEquiv.refl_apply, Nat.add_zero,
        contLinearEvol_self_apply hA]
    | succ d ih =>
      intro k z; let m' : ℕ+ := ⟨(k : ℕ) + d, by positivity⟩
      have hsucc : (⟨(k : ℕ) + (d + 1), by positivity⟩ : ℕ+) = m' + (1 : ℕ+) :=
        Subtype.ext (Nat.add_assoc (k : ℕ) d 1).symm
      rw [hsucc, pnatCocycle_add_one_left, ih k z, contTimeOneOp_apply,
        show ((((k : ℕ) + (d + 1) : ℕ) : ℝ)) = (m' : ℝ) + 1 by simp [m', Nat.cast_add, add_assoc]]
      exact contLinearEvol_comp_apply hA ((m' : ℝ) + 1) (m' : ℝ) (k : ℝ) z
  rcases le_total n m with hnm | hmn
  · have hm : m = ⟨(n : ℕ) + ((m : ℕ) - (n : ℕ)), by positivity⟩ :=
      Subtype.ext (Nat.add_sub_of_le hnm).symm
    have h := hfwd ((m : ℕ) - (n : ℕ)) n x; rw [← hm] at h
    rwa [show (((n : ℕ) + ((m : ℕ) - (n : ℕ)) : ℕ) : ℝ) = (m : ℝ) by
      exact_mod_cast Nat.add_sub_of_le hnm] at h
  · have hn : n = ⟨(m : ℕ) + ((n : ℕ) - (m : ℕ)), by positivity⟩ :=
      Subtype.ext (Nat.add_sub_of_le hmn).symm
    have h := hfwd ((n : ℕ) - (m : ℕ)) m (pnatCocycle (contTimeOneOp A hA) m n x)
    rw [← hn, pnatCocycle_comp_apply, pnatCocycle_self, ContinuousLinearEquiv.refl_apply,
      show (((m : ℕ) + ((n : ℕ) - (m : ℕ)) : ℕ) : ℝ) = (n : ℝ) by
        exact_mod_cast Nat.add_sub_of_le hmn] at h
    simpa only [contLinearEvol_symm_apply hA (m : ℝ) (n : ℝ)] using
      (congrArg (contLinearEvol A (m : ℝ) (n : ℝ)) h).symm

lemma coe_pnatCocycle_contTimeOneOp (A : ℝ → (X →L[ℝ] X)) (hA : ContinuousOn A (Ici 1))
    (m n : ℕ+) :
    (pnatCocycle (contTimeOneOp A hA) m n : X →L[ℝ] X) = contLinearEvol A (m : ℝ) (n : ℝ) := by
  ext x; exact pnatCocycle_contTimeOneOp A hA m n x

end ContLinearEvolComplete

/-! ### 2. Continuous-time polynomial dichotomies, rescaled generator, and spectrum -/

section ContDichotomyDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Nonuniform strong polynomial dichotomy on `[1, ∞)` with explicit projections `P` and constants
`K > 0`, `0 < lam ≤ a`, `0 ≤ ε`. -/
def HasContNonunifStrongPolyDichotomyWith (A P : ℝ → (X →L[ℝ] X)) (K a lam ε : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧ (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      ‖(contLinearEvol A t s).comp (P s)‖ ≤ K * (t / s) ^ (-lam) * s ^ ε ∧
      ‖(contLinearEvol A s t).comp (ContinuousLinearMap.id ℝ X - P t)‖ ≤
        K * (t / s) ^ (-lam) * t ^ ε) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      ‖contLinearEvol A t s‖ ≤ K * (t / s) ^ a * s ^ ε ∧
      ‖contLinearEvol A s t‖ ≤ K * (t / s) ^ a * t ^ ε)

lemma hasContNonunifStrongPolyDichotomyWith_def (A P : ℝ → (X →L[ℝ] X)) (K a lam ε : ℝ) :
    HasContNonunifStrongPolyDichotomyWith A P K a lam ε =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧ (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖(contLinearEvol A t s).comp (P s)‖ ≤ K * (t / s) ^ (-lam) * s ^ ε ∧
          ‖(contLinearEvol A s t).comp (ContinuousLinearMap.id ℝ X - P t)‖ ≤
            K * (t / s) ^ (-lam) * t ^ ε) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖contLinearEvol A t s‖ ≤ K * (t / s) ^ a * s ^ ε ∧
          ‖contLinearEvol A s t‖ ≤ K * (t / s) ^ a * t ^ ε)) := by rfl

@[simp] lemma hasContNonunifStrongPolyDichotomyWith_iff {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ} :
    HasContNonunifStrongPolyDichotomyWith A P K a lam ε ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧ 0 ≤ ε ∧ (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖(contLinearEvol A t s).comp (P s)‖ ≤ K * (t / s) ^ (-lam) * s ^ ε ∧
          ‖(contLinearEvol A s t).comp (ContinuousLinearMap.id ℝ X - P t)‖ ≤
            K * (t / s) ^ (-lam) * t ^ ε) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          ‖contLinearEvol A t s‖ ≤ K * (t / s) ^ a * s ^ ε ∧
          ‖contLinearEvol A s t‖ ≤ K * (t / s) ^ a * t ^ ε) := by rfl

/-- Nonuniform strong polynomial dichotomy on `[1, ∞)`. -/
def HasContNonunifStrongPolyDichotomy (A : ℝ → (X →L[ℝ] X)) : Prop :=
  ∃ P K a lam ε, HasContNonunifStrongPolyDichotomyWith A P K a lam ε

lemma hasContNonunifStrongPolyDichotomy_def (A : ℝ → (X →L[ℝ] X)) :
    HasContNonunifStrongPolyDichotomy A =
      ∃ P K a lam ε, HasContNonunifStrongPolyDichotomyWith A P K a lam ε := by rfl

@[simp] lemma hasContNonunifStrongPolyDichotomy_iff {A : ℝ → (X →L[ℝ] X)} :
    HasContNonunifStrongPolyDichotomy A ↔
      ∃ P K a lam ε, HasContNonunifStrongPolyDichotomyWith A P K a lam ε := by rfl

/-- Uniform strong polynomial dichotomy on `[1, ∞)` (`ε = 0`, `main.tex:1131-1132`). -/
def HasContUnifStrongPolyDichotomy (A : ℝ → (X →L[ℝ] X)) : Prop :=
  ∃ P K a lam, HasContNonunifStrongPolyDichotomyWith A P K a lam 0

lemma hasContUnifStrongPolyDichotomy_def (A : ℝ → (X →L[ℝ] X)) :
    HasContUnifStrongPolyDichotomy A =
      ∃ P K a lam, HasContNonunifStrongPolyDichotomyWith A P K a lam 0 := by rfl

@[simp] lemma hasContUnifStrongPolyDichotomy_iff {A : ℝ → (X →L[ℝ] X)} :
    HasContUnifStrongPolyDichotomy A ↔
      ∃ P K a lam, HasContNonunifStrongPolyDichotomyWith A P K a lam 0 := by rfl

/-- Bounded polynomial growth on `[1, ∞)` with respect to `S` (`\eqref{bnd-norm}`). -/
def HasContPolyGrowthWith (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) (K a : ℝ) : Prop :=
  0 < K ∧ 0 < a ∧ ∀ t s : ℝ, 1 ≤ s → s ≤ t →
    (∀ x : X, S t (contLinearEvol A t s x) ≤ K * (t / s) ^ a * S s x) ∧
    (∀ x : X, S s (contLinearEvol A s t x) ≤ K * (t / s) ^ a * S t x)

lemma hasContPolyGrowthWith_def (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) (K a : ℝ) :
    HasContPolyGrowthWith S A K a = (0 < K ∧ 0 < a ∧ ∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (∀ x : X, S t (contLinearEvol A t s x) ≤ K * (t / s) ^ a * S s x) ∧
      (∀ x : X, S s (contLinearEvol A s t x) ≤ K * (t / s) ^ a * S t x)) := by rfl

@[simp] lemma hasContPolyGrowthWith_iff {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)} {K a : ℝ} :
    HasContPolyGrowthWith S A K a ↔ 0 < K ∧ 0 < a ∧ ∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (∀ x : X, S t (contLinearEvol A t s x) ≤ K * (t / s) ^ a * S s x) ∧
      (∀ x : X, S s (contLinearEvol A s t x) ≤ K * (t / s) ^ a * S t x) := by rfl

/-- Existential bounded polynomial growth on `[1, ∞)` with respect to `S` (`\eqref{bnd-norm}`). -/
def HasContPolyGrowth (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) : Prop :=
  ∃ K a : ℝ, HasContPolyGrowthWith S A K a

lemma hasContPolyGrowth_def (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) :
    HasContPolyGrowth S A = ∃ K a : ℝ, HasContPolyGrowthWith S A K a := by rfl

@[simp] lemma hasContPolyGrowth_iff {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)} :
    HasContPolyGrowth S A ↔ ∃ K a : ℝ, HasContPolyGrowthWith S A K a := by rfl

/-- Strong polynomial dichotomy on `[1, ∞)` with respect to `S` and explicit parameters
(`main.tex:1135-1154`). -/
def HasContStrongPolyDichotomyWith (S : ℝ → ModuleNorm ℝ X) (A P : ℝ → (X →L[ℝ] X))
    (K a lam : ℝ) : Prop :=
  0 < K ∧ 0 < lam ∧ lam ≤ a ∧ (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (∀ x : X, S t (contLinearEvol A t s (P s x)) ≤ K * (t / s) ^ (-lam) * S s x) ∧
      (∀ x : X, S s (contLinearEvol A s t ((ContinuousLinearMap.id ℝ X - P t) x)) ≤
        K * (t / s) ^ (-lam) * S t x)) ∧
    (∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (∀ x : X, S t (contLinearEvol A t s x) ≤ K * (t / s) ^ a * S s x) ∧
      (∀ x : X, S s (contLinearEvol A s t x) ≤ K * (t / s) ^ a * S t x))

lemma hasContStrongPolyDichotomyWith_def (S : ℝ → ModuleNorm ℝ X) (A P : ℝ → (X →L[ℝ] X))
    (K a lam : ℝ) :
    HasContStrongPolyDichotomyWith S A P K a lam =
      (0 < K ∧ 0 < lam ∧ lam ≤ a ∧ (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (∀ x : X, S t (contLinearEvol A t s (P s x)) ≤ K * (t / s) ^ (-lam) * S s x) ∧
          (∀ x : X, S s (contLinearEvol A s t ((ContinuousLinearMap.id ℝ X - P t) x)) ≤
            K * (t / s) ^ (-lam) * S t x)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (∀ x : X, S t (contLinearEvol A t s x) ≤ K * (t / s) ^ a * S s x) ∧
          (∀ x : X, S s (contLinearEvol A s t x) ≤ K * (t / s) ^ a * S t x))) := by rfl

@[simp] lemma hasContStrongPolyDichotomyWith_iff {S : ℝ → ModuleNorm ℝ X}
    {A P : ℝ → (X →L[ℝ] X)} {K a lam : ℝ} :
    HasContStrongPolyDichotomyWith S A P K a lam ↔
      0 < K ∧ 0 < lam ∧ lam ≤ a ∧ (∀ t : ℝ, 1 ≤ t → IsIdempotentElem (P t)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (∀ x : X, S t (contLinearEvol A t s (P s x)) ≤ K * (t / s) ^ (-lam) * S s x) ∧
          (∀ x : X, S s (contLinearEvol A s t ((ContinuousLinearMap.id ℝ X - P t) x)) ≤
            K * (t / s) ^ (-lam) * S t x)) ∧
        (∀ t s : ℝ, 1 ≤ s → s ≤ t →
          (∀ x : X, S t (contLinearEvol A t s x) ≤ K * (t / s) ^ a * S s x) ∧
          (∀ x : X, S s (contLinearEvol A s t x) ≤ K * (t / s) ^ a * S t x)) := by rfl

/-- Strong polynomial dichotomy on `[1, ∞)` with respect to a norm family `S`
(`main.tex:1135-1154`). -/
def HasContStrongPolyDichotomy (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) : Prop :=
  ∃ P K a lam, HasContStrongPolyDichotomyWith S A P K a lam

lemma hasContStrongPolyDichotomy_def (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) :
    HasContStrongPolyDichotomy S A = ∃ P K a lam, HasContStrongPolyDichotomyWith S A P K a lam := by
  rfl

@[simp] lemma hasContStrongPolyDichotomy_iff {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)} :
    HasContStrongPolyDichotomy S A ↔ ∃ P K a lam, HasContStrongPolyDichotomyWith S A P K a lam := by
  rfl

lemma HasContStrongPolyDichotomy.hasContPolyGrowth {S : ℝ → ModuleNorm ℝ X}
    {A : ℝ → (X →L[ℝ] X)} (h : HasContStrongPolyDichotomy S A) : HasContPolyGrowth S A := by
  obtain ⟨_, K, a, lam, hd⟩ := (hasContStrongPolyDichotomy_iff).mp h
  obtain ⟨hK, hlam, hle, _, _, _, hbg⟩ := (hasContStrongPolyDichotomyWith_iff).mp hd
  exact (hasContPolyGrowth_iff).mpr ⟨K, a, (hasContPolyGrowthWith_iff).mpr
    ⟨hK, hlam.trans_le hle, hbg⟩⟩

/-- Polynomially rescaled generator `A(t) - (τ / t) Id` on `[1, ∞)` (`\eqref{LDE2}`). -/
noncomputable def contPolyRescaleGen (τ : ℝ) (A : ℝ → (X →L[ℝ] X)) (t : ℝ) : X →L[ℝ] X :=
  A t - (τ / t) • ContinuousLinearMap.id ℝ X

lemma contPolyRescaleGen_def (τ : ℝ) (A : ℝ → (X →L[ℝ] X)) (t : ℝ) :
    contPolyRescaleGen τ A t = A t - (τ / t) • ContinuousLinearMap.id ℝ X := by rfl

@[simp] lemma contPolyRescaleGen_apply (τ : ℝ) (A : ℝ → (X →L[ℝ] X)) (t : ℝ) (x : X) :
    contPolyRescaleGen τ A t x = A t x - (τ / t) • x := by simp [contPolyRescaleGen_def]

@[simp] lemma contPolyRescaleGen_zero (A : ℝ → (X →L[ℝ] X)) : contPolyRescaleGen 0 A = A := by
  funext t; simp [contPolyRescaleGen_def]

/-- Continuity of `contPolyRescaleGen τ A` on `[1, ∞)` when `A` is continuous on `[1, ∞)`. -/
theorem continuousOn_contPolyRescaleGen (τ : ℝ) {A : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Ici 1)) : ContinuousOn (contPolyRescaleGen τ A) (Ici 1) :=
  hA.sub ((continuousOn_const.div continuousOn_id fun _ ht ↦ (zero_lt_one.trans_le ht).ne').smul
    continuousOn_const)

/-- Continuous-time polynomial dichotomy spectrum `Σ_{PD, A(·), S} ⊆ ℝ` (`main.tex:1256-1261`). -/
def contPolyDichotomySpectrum (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) : Set ℝ :=
  {τ : ℝ | ¬ HasContStrongPolyDichotomy S (contPolyRescaleGen τ A)}

lemma contPolyDichotomySpectrum_def (S : ℝ → ModuleNorm ℝ X) (A : ℝ → (X →L[ℝ] X)) :
    contPolyDichotomySpectrum S A =
      {τ : ℝ | ¬ HasContStrongPolyDichotomy S (contPolyRescaleGen τ A)} := by rfl

@[simp] lemma mem_contPolyDichotomySpectrum_iff {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)}
    {τ : ℝ} :
    τ ∈ contPolyDichotomySpectrum S A ↔
      ¬ HasContStrongPolyDichotomy S (contPolyRescaleGen τ A) := by rfl

lemma zero_notMem_contPolyDichotomySpectrum {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)}
    (h : HasContStrongPolyDichotomy S A) : (0 : ℝ) ∉ contPolyDichotomySpectrum S A := by
  simpa [mem_contPolyDichotomySpectrum_iff] using h

end ContDichotomyDefs

section ContRescaleComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Forward intertwining `P(t) ∘ T(t, s) = T(t, s) ∘ P(s)` (`1 ≤ s ≤ t`) extends to `t, s ≥ 1`. -/
theorem contLinearEvol_comp_proj {A P : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hP : ∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s))
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (contLinearEvol A t s).comp (P s) = (P t).comp (contLinearEvol A t s) := by
  rcases le_total s t with hst | hts
  · exact (hP t s hs hst).symm
  · ext x
    have hx := DFunLike.congr_fun (hP s t ht hts) (contLinearEvol A t s x)
    simp only [ContinuousLinearMap.comp_apply, contLinearEvol_symm_apply hA s t] at hx
    simpa only [ContinuousLinearMap.comp_apply, contLinearEvol_symm_apply hA t s] using
      congrArg (contLinearEvol A t s) hx

lemma contLinearEvol_proj_apply {A P : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hP : ∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s))
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (x : X) :
    contLinearEvol A t s (P s x) = P t (contLinearEvol A t s x) :=
  DFunLike.congr_fun (contLinearEvol_comp_proj hA hP ht hs) x

lemma contLinearEvol_id_sub_proj_apply {A P : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (hP : ∀ t s : ℝ, 1 ≤ s → s ≤ t →
      (P t).comp (contLinearEvol A t s) = (contLinearEvol A t s).comp (P s))
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (x : X) :
    contLinearEvol A t s ((ContinuousLinearMap.id ℝ X - P s) x) =
      (ContinuousLinearMap.id ℝ X - P t) (contLinearEvol A t s x) := by
  simp [map_sub, contLinearEvol_proj_apply hA hP ht hs x]

/-- Evolution family of `x' = (A(t) - (τ / t) Id) x` on `[1, ∞)`:
`T_τ(t, s) = (t / s)^{-τ} • T(t, s)` (`main.tex:1263-1266`). -/
theorem contLinearEvol_contPolyRescaleGen {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (τ : ℝ) {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    contLinearEvol (contPolyRescaleGen τ A) t s = ((t / s) ^ (-τ)) • contLinearEvol A t s := by
  ext v
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  let x : ℝ → X := fun r ↦ ((r / s) ^ (-τ)) • contLinearEvol A r s v
  have hx_sol : IsLinearODESolOnIciOne (contPolyRescaleGen τ A) x := by
    rw [isLinearODESolOnIciOne_iff]; intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hd_pow : HasDerivAt (fun u : ℝ ↦ (u / s) ^ (-τ)) (-(τ / r) * (r / s) ^ (-τ)) r :=
      (HasDerivAt.comp r (Real.hasDerivAt_rpow_const (p := -τ) (Or.inl (div_pos hr_pos hs_pos).ne'))
        ((hasDerivAt_id' r).div_const s)).congr_deriv <| by
        rw [Real.rpow_sub_one (div_pos hr_pos hs_pos).ne' (-τ)]; field_simp [hr_pos.ne', hs_pos.ne']
    have hd_evol : HasDerivAt (fun u ↦ contLinearEvol A u s v)
        (A r (contLinearEvol A r s v)) r := by
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        (contLinearEvol_hasDerivAt_fst hA hr s).clm_apply (hasDerivAt_const r v)
    refine ((hd_pow.smul hd_evol).congr_deriv ?_).hasDerivWithinAt
    dsimp only [x]
    rw [contPolyRescaleGen_apply, map_smul, smul_smul, neg_mul, neg_smul, mul_comm (τ / r),
      sub_eq_add_neg]
  simpa [x, div_self hs_pos.ne', contLinearEvol_self_apply hA s] using
    (hx_sol.eq_contLinearEvol (continuousOn_contPolyRescaleGen τ hA) ht hs).symm

/-- Discretizing `contPolyRescaleGen τ A` yields `polyRescaleSeq τ (contTimeOneOp A hA)`
(`main.tex:1268-1270`). -/
theorem contTimeOneOp_contPolyRescaleGen {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1))
    (τ : ℝ) :
    contTimeOneOp (contPolyRescaleGen τ A) (continuousOn_contPolyRescaleGen τ hA) =
      polyRescaleSeq τ (contTimeOneOp A hA) := by
  funext n; ext x; have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  rw [contTimeOneOp_apply, contLinearEvol_contPolyRescaleGen hA τ (by linarith) hn1, smul_apply,
    polyRescaleSeq_apply, contTimeOneOp_apply]

/-- Bounded polynomial growth with respect to `S` is preserved under `contPolyRescaleGen τ`. -/
theorem HasContPolyGrowth.contPolyRescaleGen {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)}
    (hbg : HasContPolyGrowth S A) (hA : ContinuousOn A (Ici 1)) (τ : ℝ) :
    HasContPolyGrowth S (contPolyRescaleGen τ A) := by
  rw [hasContPolyGrowth_iff] at hbg ⊢
  obtain ⟨K, a, hbgw⟩ := hbg
  obtain ⟨hK, ha, hbounds⟩ := (hasContPolyGrowthWith_iff).mp hbgw
  refine ⟨K, a + |τ|, (hasContPolyGrowthWith_iff).mpr ⟨hK, by positivity, fun t s hs hst ↦ ?_⟩⟩
  have ht : 1 ≤ t := hs.trans hst
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hts_ge : 1 ≤ t / s := (one_le_div hs_pos).mpr hst
  have hts_pos : 0 < t / s := by positivity
  obtain ⟨hfwd, hbwd⟩ := hbounds t s hs hst
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [contLinearEvol_contPolyRescaleGen hA τ ht hs, smul_apply, (S t).apply_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hfwd x) (by positivity)).trans <|
      (by rw [Real.rpow_add hts_pos]; ring : _ = K * (t / s) ^ (a + -τ) * S s x).trans_le <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hts_ge (by linarith [neg_le_abs τ])) hK.le)
        ((S s).apply_nonneg x)
  · rw [contLinearEvol_contPolyRescaleGen hA τ hs ht, smul_apply, (S s).apply_smul,
      Real.norm_of_nonneg (by positivity), ← inv_div, Real.inv_rpow hts_pos.le,
      ← Real.rpow_neg hts_pos.le, neg_neg]
    exact (mul_le_mul_of_nonneg_left (hbwd x) (by positivity)).trans <|
      (by rw [Real.rpow_add hts_pos]; ring : _ = K * (t / s) ^ (a + τ) * S t x).trans_le <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hts_ge (by linarith [le_abs_self τ])) hK.le)
        ((S t).apply_nonneg x)

end ContRescaleComplete

/-! ### 3. Continuous Lyapunov norm family and Lyapunov norm equivalence -/

private lemma div_rpow_split {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (p : ℝ) :
    (r / t) ^ p = (r / s) ^ p * (s / t) ^ p := by
  rw [← Real.mul_rpow (div_nonneg hr.le hs.le) (div_nonneg hs.le ht.le), div_mul_div_cancel₀ hs.ne']

private lemma inv_div_rpow {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : ℝ) :
    (s / t) ^ p = (t / s) ^ (-p) := by
  rw [← inv_div, Real.inv_rpow (div_nonneg ht.le hs.le), ← Real.rpow_neg (div_nonneg ht.le hs.le)]

private lemma idem_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : X →L[ℝ] X} (hL : IsIdempotentElem L) (x : X) : L (L x) = L x :=
  DFunLike.congr_fun hL x

section LyapunovNormFamily

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma cancel_rpow_bound {u C D : ℝ} (hu : 0 < u) (p : ℝ) {L : X →L[ℝ] X}
    (hL : ‖L‖ ≤ C * u ^ (-p) * D) : u ^ p * ‖L‖ ≤ C * D := by
  calc u ^ p * ‖L‖ ≤ u ^ p * (C * u ^ (-p) * D) :=
        mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hu.le p)
    _ = C * (u ^ p * u ^ (-p)) * D := by ring
    _ = C * D := by rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma mkSupSeminorm_mem_upperBounds {I : Set ℝ} {w : ℝ → ℝ} (hw : ∀ r ∈ I, 0 ≤ w r)
    {T : ℝ → (X →L[ℝ] X)} {Q : X →L[ℝ] X} {M : ℝ}
    (hBdd : ∀ r ∈ I, w r * ‖(T r).comp Q‖ ≤ M) (x : X) :
    M * ‖x‖ ∈ upperBounds ((fun r ↦ w r * ‖T r (Q x)‖) '' I) := by
  rintro _ ⟨r, hr, rfl⟩
  exact (mul_le_mul_of_nonneg_left (((T r).comp Q).le_opNorm x) (hw r hr)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hBdd r hr) (norm_nonneg x)))

private noncomputable def mkSupSeminorm {I : Set ℝ} (hI : I.Nonempty) (w : ℝ → ℝ)
    (hw : ∀ r ∈ I, 0 ≤ w r) (T : ℝ → (X →L[ℝ] X)) (Q : X →L[ℝ] X) (M : ℝ)
    (hBdd : ∀ r ∈ I, w r * ‖(T r).comp Q‖ ≤ M) : Seminorm ℝ X :=
  Seminorm.ofSMulLE (fun x ↦ sSup ((fun r ↦ w r * ‖T r (Q x)‖) '' I))
    (have ⟨r₀, hr₀⟩ := hI
     le_antisymm (csSup_le (hI.image _) fun _ ⟨r, _, h⟩ ↦ by simp [← h])
       (le_csSup ⟨M * ‖(0 : X)‖, mkSupSeminorm_mem_upperBounds hw hBdd 0⟩ ⟨r₀, hr₀, by simp⟩))
    (fun x y ↦ csSup_le (hI.image _) fun _ ⟨r, hr, h⟩ ↦ h ▸ by
      calc w r * ‖T r (Q (x + y))‖ ≤ w r * ‖T r (Q x)‖ + w r * ‖T r (Q y)‖ := by
            rw [map_add, map_add, ← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw r hr)
        _ ≤ _ + _ := add_le_add
            (le_csSup ⟨_, mkSupSeminorm_mem_upperBounds hw hBdd x⟩ ⟨r, hr, rfl⟩)
            (le_csSup ⟨_, mkSupSeminorm_mem_upperBounds hw hBdd y⟩ ⟨r, hr, rfl⟩))
    (fun c x ↦ csSup_le (hI.image _) <| by
      rintro _ ⟨r, hr, rfl⟩; dsimp only
      rw [map_smul, map_smul, norm_smul,
        show w r * (‖c‖ * ‖T r (Q x)‖) = ‖c‖ * (w r * ‖T r (Q x)‖) by ring]
      exact mul_le_mul_of_nonneg_left
        (le_csSup ⟨_, mkSupSeminorm_mem_upperBounds hw hBdd x⟩ ⟨r, hr, rfl⟩) (norm_nonneg c))

private noncomputable def contLyapRay (A : ℝ → (X →L[ℝ] X)) {t : ℝ} (ht : 1 ≤ t) (p : ℝ)
    (Q : X →L[ℝ] X) (M : ℝ)
    (hBdd : ∀ r ∈ Ici t, (r / t) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M) : Seminorm ℝ X :=
  mkSupSeminorm nonempty_Ici (fun r ↦ (r / t) ^ p)
    (fun _ (hr : t ≤ _) ↦ Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    (fun r ↦ contLinearEvol A r t) Q M hBdd

private lemma le_contLyapRay {A : ℝ → (X →L[ℝ] X)} {t r : ℝ} (ht : 1 ≤ t) {p : ℝ}
    {Q : X →L[ℝ] X} {M : ℝ}
    {hBdd : ∀ r ∈ Ici t, (r / t) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M}
    (hr : t ≤ r) (x : X) :
    (r / t) ^ p * ‖contLinearEvol A r t (Q x)‖ ≤ contLyapRay A ht p Q M hBdd x :=
  le_csSup ⟨_, mkSupSeminorm_mem_upperBounds
    (fun _ (hr' : t ≤ _) ↦ Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _) hBdd x⟩
    ⟨r, hr, rfl⟩

private lemma contLyapRay_le {A : ℝ → (X →L[ℝ] X)} {t B : ℝ} (ht : 1 ≤ t) {p : ℝ}
    {Q : X →L[ℝ] X} {M : ℝ}
    {hBdd : ∀ r ∈ Ici t, (r / t) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M} {x : X}
    (hB : ∀ r : ℝ, t ≤ r → (r / t) ^ p * ‖contLinearEvol A r t (Q x)‖ ≤ B) :
    contLyapRay A ht p Q M hBdd x ≤ B :=
  csSup_le (nonempty_Ici.image _) fun _ ⟨r, hr, h'⟩ ↦ h' ▸ hB r hr

private lemma contLyapRay_le_mul_norm {A : ℝ → (X →L[ℝ] X)} {t : ℝ} (ht : 1 ≤ t) {p : ℝ}
    {Q : X →L[ℝ] X} {M : ℝ}
    {hBdd : ∀ r ∈ Ici t, (r / t) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M} (x : X) :
    contLyapRay A ht p Q M hBdd x ≤ M * ‖x‖ :=
  csSup_le (nonempty_Ici.image _) (mkSupSeminorm_mem_upperBounds
    (fun _ (hr' : t ≤ _) ↦ Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _) hBdd x)

private noncomputable def contLyapSeg (A : ℝ → (X →L[ℝ] X)) {t : ℝ} (ht : 1 ≤ t) (p : ℝ)
    (Q : X →L[ℝ] X) (M : ℝ)
    (hBdd : ∀ r ∈ Icc 1 t, (t / r) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M) : Seminorm ℝ X :=
  mkSupSeminorm (nonempty_Icc.mpr ht) (fun r ↦ (t / r) ^ p)
    (fun _ ⟨hr1, _⟩ ↦ Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    (fun r ↦ contLinearEvol A r t) Q M hBdd

private lemma le_contLyapSeg {A : ℝ → (X →L[ℝ] X)} {t r : ℝ} (ht : 1 ≤ t) {p : ℝ}
    {Q : X →L[ℝ] X} {M : ℝ}
    {hBdd : ∀ r ∈ Icc 1 t, (t / r) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M}
    (hr : r ∈ Icc 1 t) (x : X) :
    (t / r) ^ p * ‖contLinearEvol A r t (Q x)‖ ≤ contLyapSeg A ht p Q M hBdd x :=
  le_csSup ⟨_, mkSupSeminorm_mem_upperBounds
    (fun _ (hr' : _ ∈ Icc 1 t) ↦
      Real.rpow_nonneg (div_nonneg (by linarith [hr'.1]) (by linarith [hr'.1])) _) hBdd x⟩
    ⟨r, hr, rfl⟩

private lemma contLyapSeg_le {A : ℝ → (X →L[ℝ] X)} {t B : ℝ} (ht : 1 ≤ t) {p : ℝ}
    {Q : X →L[ℝ] X} {M : ℝ}
    {hBdd : ∀ r ∈ Icc 1 t, (t / r) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M} {x : X}
    (hB : ∀ r ∈ Icc 1 t, (t / r) ^ p * ‖contLinearEvol A r t (Q x)‖ ≤ B) :
    contLyapSeg A ht p Q M hBdd x ≤ B :=
  csSup_le ((nonempty_Icc.mpr ht).image _) fun _ ⟨r, hr, h'⟩ ↦ h' ▸ hB r hr

private lemma contLyapSeg_le_mul_norm {A : ℝ → (X →L[ℝ] X)} {t : ℝ} (ht : 1 ≤ t) {p : ℝ}
    {Q : X →L[ℝ] X} {M : ℝ}
    {hBdd : ∀ r ∈ Icc 1 t, (t / r) ^ p * ‖(contLinearEvol A r t).comp Q‖ ≤ M} (x : X) :
    contLyapSeg A ht p Q M hBdd x ≤ M * ‖x‖ :=
  csSup_le ((nonempty_Icc.mpr ht).image _) (mkSupSeminorm_mem_upperBounds
    (fun _ (hr' : _ ∈ Icc 1 t) ↦
      Real.rpow_nonneg (div_nonneg (by linarith [hr'.1]) (by linarith [hr'.1])) _) hBdd x)

private noncomputable def contLyapS1 {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) {t : ℝ} (ht : 1 ≤ t) :
    Seminorm ℝ X :=
  contLyapRay A ht lam (P t) (K * t ^ (2 * ε)) fun r (hr : t ≤ r) ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    obtain ⟨hK, _, _, hε, _, _, hd, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp h
    exact (cancel_rpow_bound (div_pos (ht_pos.trans_le hr) ht_pos) lam (hd r t ht hr).1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hK.le)

private noncomputable def contLyapU1 {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) {t : ℝ} (ht : 1 ≤ t) :
    Seminorm ℝ X :=
  contLyapSeg A ht lam (ContinuousLinearMap.id ℝ X - P t) (K * t ^ (2 * ε)) fun r ⟨hr1, hrt⟩ ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    obtain ⟨hK, _, _, hε, _, _, hd, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp h
    exact (cancel_rpow_bound (div_pos ht_pos (zero_lt_one.trans_le hr1)) lam
      (hd t r hr1 hrt).2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hK.le)

section Complete

variable [CompleteSpace X]

private lemma norm_proj_le {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ} (hA : ContinuousOn A (Ici 1))
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) {t : ℝ} (ht : 1 ≤ t) :
    ‖P t‖ ≤ K * t ^ ε ∧ ‖ContinuousLinearMap.id ℝ X - P t‖ ≤ K * t ^ ε := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨_, _, _, _, _, _, hd, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp h
  simpa only [contLinearEvol_self hA t, ContinuousLinearMap.id_comp, div_self ht_pos.ne',
    Real.one_rpow, mul_one] using hd t t ht le_rfl

private noncomputable def contLyapS2 {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1)) (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {t : ℝ} (ht : 1 ≤ t) : Seminorm ℝ X :=
  contLyapSeg A ht (-a) (P t) (K ^ 2 * t ^ (2 * ε)) fun r ⟨hr1, hrt⟩ ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    obtain ⟨hK, _, _, _, _, _, _, hbg⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp h
    have hcomp : ‖(contLinearEvol A r t).comp (P t)‖ ≤
        (K * t ^ ε) * (t / r) ^ (-(-a)) * (K * t ^ ε) := by
      rw [neg_neg]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hbg t r hr1 hrt).2
        (norm_proj_le hA h ht).1 (norm_nonneg _) (by positivity))).trans_eq (by ring)
    refine (cancel_rpow_bound (div_pos ht_pos hr_pos) (-a) hcomp).trans_eq ?_
    rw [show K * t ^ ε * (K * t ^ ε) = K ^ 2 * (t ^ ε * t ^ ε) by ring,
      ← Real.rpow_add ht_pos, two_mul]

private noncomputable def contLyapU2 {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1)) (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {t : ℝ} (ht : 1 ≤ t) : Seminorm ℝ X :=
  contLyapRay A ht (-a) (ContinuousLinearMap.id ℝ X - P t) (K ^ 2 * t ^ (2 * ε))
    fun r (hr : t ≤ r) ↦ by
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hr_pos : 0 < r := ht_pos.trans_le hr
      obtain ⟨hK, _, _, _, _, _, _, hbg⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp h
      have hcomp : ‖(contLinearEvol A r t).comp (ContinuousLinearMap.id ℝ X - P t)‖ ≤
          (K * t ^ ε) * (r / t) ^ (-(-a)) * (K * t ^ ε) := by
        rw [neg_neg]
        exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hbg r t ht hr).1
          (norm_proj_le hA h ht).2 (norm_nonneg _) (by positivity))).trans_eq (by ring)
      refine (cancel_rpow_bound (div_pos hr_pos ht_pos) (-a) hcomp).trans_eq ?_
      rw [show K * t ^ ε * (K * t ^ ε) = K ^ 2 * (t ^ ε * t ^ ε) by ring,
        ← Real.rpow_add ht_pos, two_mul]

private lemma norm_le_contLyapSum {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1)) (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {t : ℝ} (ht : 1 ≤ t) (x : X) :
    ‖x‖ ≤ (contLyapS1 h ht x + contLyapS2 hA h ht x) +
      (contLyapU1 h ht x + contLyapU2 hA h ht x) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hs1 : ‖P t x‖ ≤ contLyapS1 h ht x := by
    have h0 : (t / t) ^ lam * ‖contLinearEvol A t t (P t x)‖ ≤ contLyapS1 h ht x :=
      le_contLyapRay ht le_rfl x
    simpa only [div_self ht_pos.ne', Real.one_rpow, one_mul, contLinearEvol_self_apply hA t]
      using h0
  have hu1 : ‖(ContinuousLinearMap.id ℝ X - P t) x‖ ≤ contLyapU1 h ht x := by
    have h0 : (t / t) ^ lam *
        ‖contLinearEvol A t t ((ContinuousLinearMap.id ℝ X - P t) x)‖ ≤ contLyapU1 h ht x :=
      le_contLyapSeg ht ⟨ht, le_rfl⟩ x
    simpa only [div_self ht_pos.ne', Real.one_rpow, one_mul, contLinearEvol_self_apply hA t]
      using h0
  have htri : ‖x‖ ≤ ‖P t x‖ + ‖(ContinuousLinearMap.id ℝ X - P t) x‖ := by
    simpa using norm_add_le (P t x) ((ContinuousLinearMap.id ℝ X - P t) x)
  linarith [apply_nonneg (contLyapS2 hA h ht) x, apply_nonneg (contLyapU2 hA h ht) x]

/-- Explicit continuous-time Lyapunov norm family `‖·‖_t := ‖·‖_t^s + ‖·‖_t^u` for `t ≥ 1`
(`main.tex:1170-1182`), extended by `ModuleNorm.ambient ℝ X` for `t < 1`. -/
noncomputable def contLyapunovNormFamily {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) (t : ℝ) : ModuleNorm ℝ X :=
  if ht : 1 ≤ t then
    { (contLyapS1 h ht + contLyapS2 hA h ht) + (contLyapU1 h ht + contLyapU2 hA h ht) with
      eq_zero_of_map_eq_zero' := fun x hx ↦
        norm_le_zero_iff.mp ((norm_le_contLyapSum hA h ht x).trans_eq hx) }
  else ModuleNorm.ambient ℝ X

private lemma contLyap_apply_of_one_le {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) {t : ℝ} (ht : 1 ≤ t) (x : X) :
    contLyapunovNormFamily hA h t x = (contLyapS1 h ht x + contLyapS2 hA h ht x) +
      (contLyapU1 h ht x + contLyapU2 hA h ht x) := by
  simp only [contLyapunovNormFamily, ht, ↓reduceDIte]; rfl

/-- Explicit supremum expansion of `contLyapunovNormFamily` for `t ≥ 1` (`main.tex:1170-1182`). -/
theorem contLyapunovNormFamily_of_one_le {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) {t : ℝ} (ht : 1 ≤ t) (x : X) :
    contLyapunovNormFamily hA h t x =
      (sSup ((fun r ↦ (r / t) ^ lam * ‖contLinearEvol A r t (P t x)‖) '' Ici t) +
        sSup ((fun r ↦ (t / r) ^ (-a) * ‖contLinearEvol A r t (P t x)‖) '' Icc 1 t)) +
      (sSup ((fun r ↦ (t / r) ^ lam *
          ‖contLinearEvol A r t ((ContinuousLinearMap.id ℝ X - P t) x)‖) '' Icc 1 t) +
        sSup ((fun r ↦ (r / t) ^ (-a) *
          ‖contLinearEvol A r t ((ContinuousLinearMap.id ℝ X - P t) x)‖) '' Ici t)) := by
  rw [contLyap_apply_of_one_le hA h ht x]; rfl

private lemma contLyap_proj_fwd {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1)) (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {t s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (x : X) :
    contLyapunovNormFamily hA h t (contLinearEvol A t s (P s x)) ≤
      2 * (t / s) ^ (-lam) * contLyapunovNormFamily hA h s x := by
  obtain ⟨_, hlam, hlam_le, _, hIdem, hInter, _, _⟩ :=
    (hasContNonunifStrongPolyDichotomyWith_iff).mp h
  have ht : 1 ≤ t := hs.trans hst
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  set y := contLinearEvol A t s (P s x)
  have hPy : P t y = y := by
    rw [← contLinearEvol_proj_apply hA hInter ht hs (P s x), idem_apply (hIdem s hs) x]
  have hQy : (ContinuousLinearMap.id ℝ X - P t) y = 0 := by simp [hPy]
  rw [contLyap_apply_of_one_le hA h ht y, contLyap_apply_of_one_le hA h hs x]
  have hu1_0 : contLyapU1 h ht y = 0 :=
    le_antisymm (contLyapSeg_le ht fun _ _ ↦ by simp [hQy]) (apply_nonneg _ y)
  have hu2_0 : contLyapU2 hA h ht y = 0 :=
    le_antisymm (contLyapRay_le ht fun _ _ ↦ by simp [hQy]) (apply_nonneg _ y)
  have hs1_le : contLyapS1 h ht y ≤ (t / s) ^ (-lam) * (contLyapS1 h hs x + contLyapS2 hA h hs x) :=
    contLyapRay_le ht fun r hr ↦ by
      rw [hPy, contLinearEvol_comp_apply hA r t s,
        div_rpow_split (ht_pos.trans_le hr) hs_pos ht_pos lam, inv_div_rpow hs_pos ht_pos lam,
        mul_comm ((r / s) ^ lam), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_contLyapRay hs (hst.trans hr) x).trans (le_add_of_nonneg_right (apply_nonneg _ x)))
        (by positivity)
  have hs2_le : contLyapS2 hA h ht y ≤
      (t / s) ^ (-lam) * (contLyapS1 h hs x + contLyapS2 hA h hs x) :=
    contLyapSeg_le ht fun r ⟨hr1, hrt⟩ ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      rw [hPy, contLinearEvol_comp_apply hA r t s]
      rcases le_total s r with hsr | hrs
      · have hexp : (t / r) ^ (-a) ≤ (t / s) ^ (-lam) * (r / s) ^ lam :=
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr_pos).mpr hrt)
            (show -a ≤ -lam by linarith)).trans_eq
            (by rw [← inv_div_rpow hr_pos ht_pos lam, div_rpow_split hr_pos hs_pos ht_pos lam,
              inv_div_rpow hs_pos ht_pos lam, mul_comm])
        exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            ((le_contLyapRay hs hsr x).trans (le_add_of_nonneg_right (apply_nonneg _ x)))
            (by positivity)
      · rw [div_rpow_split ht_pos hs_pos hr_pos (-a), mul_assoc]
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs_pos).mpr hst) (by linarith))
          (by positivity)).trans (mul_le_mul_of_nonneg_left
            ((le_contLyapSeg hs ⟨hr1, hrs⟩ x).trans (le_add_of_nonneg_left (apply_nonneg _ x)))
            (by positivity))
  have hu_nn : 0 ≤ (t / s) ^ (-lam) * (contLyapU1 h hs x + contLyapU2 hA h hs x) :=
    mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ x) (apply_nonneg _ x))
  linarith

private lemma contLyap_proj_bwd {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1)) (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {t s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (x : X) :
    contLyapunovNormFamily hA h s (contLinearEvol A s t (P t x)) ≤
      2 * (t / s) ^ a * contLyapunovNormFamily hA h t x := by
  obtain ⟨_, _, hlam_le, _, hIdem, hInter, _, _⟩ :=
    (hasContNonunifStrongPolyDichotomyWith_iff).mp h
  have ht : 1 ≤ t := hs.trans hst
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  set y := contLinearEvol A s t (P t x)
  have hPy : P s y = y := by
    rw [← contLinearEvol_proj_apply hA hInter hs ht (P t x), idem_apply (hIdem t ht) x]
  have hQy : (ContinuousLinearMap.id ℝ X - P s) y = 0 := by simp [hPy]
  rw [contLyap_apply_of_one_le hA h hs y, contLyap_apply_of_one_le hA h ht x]
  have hu1_0 : contLyapU1 h hs y = 0 :=
    le_antisymm (contLyapSeg_le hs fun _ _ ↦ by simp [hQy]) (apply_nonneg _ y)
  have hu2_0 : contLyapU2 hA h hs y = 0 :=
    le_antisymm (contLyapRay_le hs fun _ _ ↦ by simp [hQy]) (apply_nonneg _ y)
  have hs1_le : contLyapS1 h hs y ≤ (t / s) ^ a * (contLyapS1 h ht x + contLyapS2 hA h ht x) :=
    contLyapRay_le hs fun r hr ↦ by
      have hr_pos : 0 < r := hs_pos.trans_le hr
      rw [hPy, contLinearEvol_comp_apply hA r s t]
      rcases le_total t r with htr | hrt
      · rw [div_rpow_split hr_pos ht_pos hs_pos lam, mul_comm ((r / t) ^ lam), mul_assoc]
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs_pos).mpr hst) hlam_le)
          (by positivity)).trans (mul_le_mul_of_nonneg_left
            ((le_contLyapRay ht htr x).trans (le_add_of_nonneg_right (apply_nonneg _ x)))
            (by positivity))
      · have hexp : (r / s) ^ lam ≤ (t / s) ^ a * (t / r) ^ (-a) :=
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs_pos).mpr hr) hlam_le).trans_eq
            (by rw [div_rpow_split hr_pos ht_pos hs_pos a, inv_div_rpow hr_pos ht_pos a, mul_comm])
        exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            ((le_contLyapSeg ht ⟨hs.trans hr, hrt⟩ x).trans
              (le_add_of_nonneg_left (apply_nonneg _ x))) (by positivity)
  have hs2_le : contLyapS2 hA h hs y ≤ (t / s) ^ a * (contLyapS1 h ht x + contLyapS2 hA h ht x) :=
    contLyapSeg_le hs fun r ⟨hr1, hrs⟩ ↦ by
      rw [hPy, contLinearEvol_comp_apply hA r s t,
        div_rpow_split hs_pos ht_pos (zero_lt_one.trans_le hr1) (-a),
        inv_div_rpow hs_pos ht_pos (-a), neg_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_contLyapSeg ht ⟨hr1, hrs.trans hst⟩ x).trans
        (le_add_of_nonneg_left (apply_nonneg _ x))) (by positivity)
  have hu_nn : 0 ≤ (t / s) ^ a * (contLyapU1 h ht x + contLyapU2 hA h ht x) :=
    mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ x) (apply_nonneg _ x))
  linarith

private lemma contLyap_compl_bwd {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1)) (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {t s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (x : X) :
    contLyapunovNormFamily hA h s
        (contLinearEvol A s t ((ContinuousLinearMap.id ℝ X - P t) x)) ≤
      2 * (t / s) ^ (-lam) * contLyapunovNormFamily hA h t x := by
  obtain ⟨_, hlam, hlam_le, _, hIdem, hInter, _, _⟩ :=
    (hasContNonunifStrongPolyDichotomyWith_iff).mp h
  have ht : 1 ≤ t := hs.trans hst
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let Q : ℝ → (X →L[ℝ] X) := fun τ ↦ ContinuousLinearMap.id ℝ X - P τ
  set y := contLinearEvol A s t (Q t x)
  have hPy : P s y = 0 := by
    rw [← contLinearEvol_proj_apply hA hInter hs ht (Q t x)]
    simp [Q, map_sub, idem_apply (hIdem t ht) x]
  have hQy : Q s y = y := by simp [Q, hPy]
  rw [contLyap_apply_of_one_le hA h hs y, contLyap_apply_of_one_le hA h ht x]
  have hs1_0 : contLyapS1 h hs y = 0 :=
    le_antisymm (contLyapRay_le hs fun _ _ ↦ by simp [hPy]) (apply_nonneg _ y)
  have hs2_0 : contLyapS2 hA h hs y = 0 :=
    le_antisymm (contLyapSeg_le hs fun _ _ ↦ by simp [hPy]) (apply_nonneg _ y)
  have hu1_le : contLyapU1 h hs y ≤ (t / s) ^ (-lam) * (contLyapU1 h ht x + contLyapU2 hA h ht x) :=
    contLyapSeg_le hs fun r ⟨hr1, hrs⟩ ↦ by
      change (s / r) ^ lam * ‖contLinearEvol A r s (Q s y)‖ ≤ _
      rw [hQy, contLinearEvol_comp_apply hA r s t,
        div_rpow_split hs_pos ht_pos (zero_lt_one.trans_le hr1) lam,
        inv_div_rpow hs_pos ht_pos lam, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_contLyapSeg ht ⟨hr1, hrs.trans hst⟩ x).trans
        (le_add_of_nonneg_right (apply_nonneg _ x))) (by positivity)
  have hu2_le : contLyapU2 hA h hs y ≤
      (t / s) ^ (-lam) * (contLyapU1 h ht x + contLyapU2 hA h ht x) :=
    contLyapRay_le hs fun r hr ↦ by
      have hr_pos : 0 < r := hs_pos.trans_le hr
      change (r / s) ^ (-a) * ‖contLinearEvol A r s (Q s y)‖ ≤ _
      rw [hQy, contLinearEvol_comp_apply hA r s t]
      rcases le_total r t with hrt | htr
      · have hexp : (r / s) ^ (-a) ≤ (t / s) ^ (-lam) * (t / r) ^ lam :=
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs_pos).mpr hr)
            (show -a ≤ -lam by linarith)).trans_eq
            (by rw [← inv_div_rpow hs_pos hr_pos lam, div_rpow_split hs_pos ht_pos hr_pos lam,
              inv_div_rpow hs_pos ht_pos lam])
        exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            ((le_contLyapSeg ht ⟨hs.trans hr, hrt⟩ x).trans
              (le_add_of_nonneg_right (apply_nonneg _ x))) (by positivity)
      · rw [div_rpow_split hr_pos ht_pos hs_pos (-a), mul_comm ((r / t) ^ (-a)), mul_assoc]
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs_pos).mpr hst) (by linarith))
          (by positivity)).trans (mul_le_mul_of_nonneg_left
            ((le_contLyapRay ht htr x).trans (le_add_of_nonneg_left (apply_nonneg _ x)))
            (by positivity))
  have hs_nn : 0 ≤ (t / s) ^ (-lam) * (contLyapS1 h ht x + contLyapS2 hA h ht x) :=
    mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ x) (apply_nonneg _ x))
  linarith

private lemma contLyap_compl_fwd {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1)) (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε)
    {t s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (x : X) :
    contLyapunovNormFamily hA h t
        (contLinearEvol A t s ((ContinuousLinearMap.id ℝ X - P s) x)) ≤
      2 * (t / s) ^ a * contLyapunovNormFamily hA h s x := by
  obtain ⟨_, _, hlam_le, _, hIdem, hInter, _, _⟩ :=
    (hasContNonunifStrongPolyDichotomyWith_iff).mp h
  have ht : 1 ≤ t := hs.trans hst
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let Q : ℝ → (X →L[ℝ] X) := fun τ ↦ ContinuousLinearMap.id ℝ X - P τ
  set y := contLinearEvol A t s (Q s x)
  have hPy : P t y = 0 := by
    rw [← contLinearEvol_proj_apply hA hInter ht hs (Q s x)]
    simp [Q, map_sub, idem_apply (hIdem s hs) x]
  have hQy : Q t y = y := by simp [Q, hPy]
  rw [contLyap_apply_of_one_le hA h ht y, contLyap_apply_of_one_le hA h hs x]
  have hs1_0 : contLyapS1 h ht y = 0 :=
    le_antisymm (contLyapRay_le ht fun _ _ ↦ by simp [hPy]) (apply_nonneg _ y)
  have hs2_0 : contLyapS2 hA h ht y = 0 :=
    le_antisymm (contLyapSeg_le ht fun _ _ ↦ by simp [hPy]) (apply_nonneg _ y)
  have hu1_le : contLyapU1 h ht y ≤ (t / s) ^ a * (contLyapU1 h hs x + contLyapU2 hA h hs x) :=
    contLyapSeg_le ht fun r ⟨hr1, hrt⟩ ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      change (t / r) ^ lam * ‖contLinearEvol A r t (Q t y)‖ ≤ _
      rw [hQy, contLinearEvol_comp_apply hA r t s]
      rcases le_total r s with hrs | hsr
      · rw [div_rpow_split ht_pos hs_pos hr_pos lam, mul_assoc]
        exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs_pos).mpr hst) hlam_le)
          (by positivity)).trans (mul_le_mul_of_nonneg_left
            ((le_contLyapSeg hs ⟨hr1, hrs⟩ x).trans (le_add_of_nonneg_right (apply_nonneg _ x)))
            (by positivity))
      · have hexp : (t / r) ^ lam ≤ (t / s) ^ a * (r / s) ^ (-a) :=
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr_pos).mpr hrt) hlam_le).trans_eq
            (by rw [div_rpow_split ht_pos hs_pos hr_pos a, inv_div_rpow hs_pos hr_pos a])
        exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            ((le_contLyapRay hs hsr x).trans (le_add_of_nonneg_left (apply_nonneg _ x)))
            (by positivity)
  have hu2_le : contLyapU2 hA h ht y ≤ (t / s) ^ a * (contLyapU1 h hs x + contLyapU2 hA h hs x) :=
    contLyapRay_le ht fun r hr ↦ by
      change (r / t) ^ (-a) * ‖contLinearEvol A r t (Q t y)‖ ≤ _
      rw [hQy, contLinearEvol_comp_apply hA r t s,
        div_rpow_split (ht_pos.trans_le hr) hs_pos ht_pos (-a), inv_div_rpow hs_pos ht_pos (-a),
        neg_neg, mul_comm ((r / s) ^ (-a)), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_contLyapRay hs (hst.trans hr) x).trans
        (le_add_of_nonneg_left (apply_nonneg _ x))) (by positivity)
  have hs_nn : 0 ≤ (t / s) ^ a * (contLyapS1 h hs x + contLyapS2 hA h hs x) :=
    mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ x) (apply_nonneg _ x))
  linarith

/-- Norm comparison and strong polynomial dichotomy with constant `4` for
`contLyapunovNormFamily` (`main.tex:1170-1184, 290-342`). -/
theorem contLyapunovNormFamily_spec {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) :
    (∀ t : ℝ, 1 ≤ t → ∀ x : X,
      ‖x‖ ≤ contLyapunovNormFamily hA h t x ∧
        contLyapunovNormFamily hA h t x ≤ 2 * (K + K ^ 2) * t ^ (2 * ε) * ‖x‖) ∧
      HasContStrongPolyDichotomyWith (contLyapunovNormFamily hA h) A P 4 a lam := by
  obtain ⟨_, hlam, hlam_le, _, hIdem, hInter, _, _⟩ :=
    (hasContNonunifStrongPolyDichotomyWith_iff).mp h
  refine ⟨fun t ht x ↦ ?_, (hasContStrongPolyDichotomyWith_iff).mpr
    ⟨by norm_num, hlam, hlam_le, hIdem, hInter, fun t s hs hst ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩,
      fun t s hs hst ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · rw [contLyap_apply_of_one_le hA h ht x]
    refine ⟨norm_le_contLyapSum hA h ht x, ?_⟩
    have hs1 : contLyapS1 h ht x ≤ K * t ^ (2 * ε) * ‖x‖ := contLyapRay_le_mul_norm ht x
    have hs2 : contLyapS2 hA h ht x ≤ K ^ 2 * t ^ (2 * ε) * ‖x‖ := contLyapSeg_le_mul_norm ht x
    have hu1 : contLyapU1 h ht x ≤ K * t ^ (2 * ε) * ‖x‖ := contLyapSeg_le_mul_norm ht x
    have hu2 : contLyapU2 hA h ht x ≤ K ^ 2 * t ^ (2 * ε) * ‖x‖ := contLyapRay_le_mul_norm ht x
    linarith
  · have h0 : 0 ≤ (t / s) ^ (-lam) * contLyapunovNormFamily hA h s x :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
        ((contLyapunovNormFamily hA h s).apply_nonneg x)
    linarith [contLyap_proj_fwd hA h hs hst x]
  · have h0 : 0 ≤ (t / s) ^ (-lam) * contLyapunovNormFamily hA h t x :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
        ((contLyapunovNormFamily hA h t).apply_nonneg x)
    linarith [contLyap_compl_bwd hA h hs hst x]
  · have hexp : (t / s) ^ (-lam) ≤ (t / s) ^ a :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_div (zero_lt_one.trans_le hs)).mpr hst)
        (by linarith)
    have hdec : contLinearEvol A t s x = contLinearEvol A t s (P s x) +
        contLinearEvol A t s ((ContinuousLinearMap.id ℝ X - P s) x) := by
      rw [← map_add]; congr 1; simp
    have htri := (hdec ▸ (contLyapunovNormFamily hA h t).apply_add_le _ _).trans
      (add_le_add (contLyap_proj_fwd hA h hs hst x) (contLyap_compl_fwd hA h hs hst x))
    linarith [mul_le_mul_of_nonneg_right hexp ((contLyapunovNormFamily hA h s).apply_nonneg x)]
  · have hexp : (t / s) ^ (-lam) ≤ (t / s) ^ a :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_div (zero_lt_one.trans_le hs)).mpr hst)
        (by linarith)
    have hdec : contLinearEvol A s t x = contLinearEvol A s t (P t x) +
        contLinearEvol A s t ((ContinuousLinearMap.id ℝ X - P t) x) := by
      rw [← map_add]; congr 1; simp
    have htri := (hdec ▸ (contLyapunovNormFamily hA h s).apply_add_le _ _).trans
      (add_le_add (contLyap_proj_bwd hA h hs hst x) (contLyap_compl_bwd hA h hs hst x))
    linarith [mul_le_mul_of_nonneg_right hexp ((contLyapunovNormFamily hA h t).apply_nonneg x)]

/-- Every norm in `contLyapunovNormFamily hA h` is equivalent to the ambient norm on `X`. -/
theorem isEquivToNorm_contLyapunovNormFamily {A P : ℝ → (X →L[ℝ] X)} {K a lam ε : ℝ}
    (hA : ContinuousOn A (Ici 1))
    (h : HasContNonunifStrongPolyDichotomyWith A P K a lam ε) (t : ℝ) :
    (contLyapunovNormFamily hA h t).IsEquivToNorm := by
  by_cases ht : 1 ≤ t
  · obtain ⟨hK, _, _, _, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp h
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    refine (ModuleNorm.isEquivToNorm_iff).mpr
      ⟨1, zero_lt_one, 2 * (K + K ^ 2) * t ^ (2 * ε), by positivity, fun x ↦ ?_⟩
    rw [one_mul]; exact (contLyapunovNormFamily_spec hA h).1 t ht x
  · simp only [contLyapunovNormFamily, ht, ↓reduceDIte]
    exact ModuleNorm.isEquivToNorm_ambient

/-- Equivalence of nonuniform strong polynomial dichotomy and strong polynomial dichotomy with
respect to a polynomially tempered norm family on `[1, ∞)`
(`\label{prop: equiv nonunifXnorms cont}`, `main.tex:1157-1185`). -/
theorem hasContNonunifStrongPolyDichotomy_iff_exists_normFamily {A : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Ici 1)) :
    HasContNonunifStrongPolyDichotomy A ↔
      ∃ (S : ℝ → ModuleNorm ℝ X) (C δ : ℝ), 0 < C ∧ 0 ≤ δ ∧
        (∀ t : ℝ, 1 ≤ t → ∀ x : X, ‖x‖ ≤ S t x ∧ S t x ≤ C * t ^ δ * ‖x‖) ∧
        HasContStrongPolyDichotomy S A := by
  rw [hasContNonunifStrongPolyDichotomy_iff]
  constructor
  · rintro ⟨P, K, a, lam, ε, h⟩
    obtain ⟨hK, _, _, hε, _, _, _, _⟩ := (hasContNonunifStrongPolyDichotomyWith_iff).mp h
    obtain ⟨hnorm, hdich⟩ := contLyapunovNormFamily_spec hA h
    exact ⟨contLyapunovNormFamily hA h, 2 * (K + K ^ 2), 2 * ε, by positivity, by positivity,
      hnorm, (hasContStrongPolyDichotomy_iff).mpr ⟨P, 4, a, lam, hdich⟩⟩
  · rintro ⟨S, C, δ, hC, hδ, hS, hdichS⟩
    obtain ⟨P, K, a, lam, hdich⟩ := (hasContStrongPolyDichotomy_iff).mp hdichS
    obtain ⟨hK, hlam, hlam_le, hIdem, hInter, hd, hbg⟩ :=
      (hasContStrongPolyDichotomyWith_iff).mp hdich
    refine ⟨P, C * K, a, lam, δ, (hasContNonunifStrongPolyDichotomyWith_iff).mpr
      ⟨mul_pos hC hK, hlam, hlam_le, hδ, hIdem, hInter, fun t s hs hst ↦ ?_, fun t s hs hst ↦ ?_⟩⟩
    · have ht : 1 ≤ t := hs.trans hst; have : 0 < s := zero_lt_one.trans_le hs
      refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
          ((hS t ht _).1.trans ((hd t s hs hst).1 x)).trans
            ((mul_le_mul_of_nonneg_left (hS s hs x).2 (by positivity)).trans_eq (by ring)),
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
          ((hS s hs _).1.trans ((hd t s hs hst).2 x)).trans
            ((mul_le_mul_of_nonneg_left (hS t ht x).2 (by positivity)).trans_eq (by ring))⟩
    · have ht : 1 ≤ t := hs.trans hst; have : 0 < s := zero_lt_one.trans_le hs
      refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
          ((hS t ht _).1.trans ((hbg t s hs hst).1 x)).trans
            ((mul_le_mul_of_nonneg_left (hS s hs x).2 (by positivity)).trans_eq (by ring)),
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
          ((hS s hs _).1.trans ((hbg t s hs hst).2 x)).trans
            ((mul_le_mul_of_nonneg_left (hS t ht x).2 (by positivity)).trans_eq (by ring))⟩

end Complete

end LyapunovNormFamily

/-! ### 4. Time-one discretization equivalence and equality of polynomial dichotomy spectra -/

section DiscretizationEquiv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private noncomputable def pnatFloorIciOne (t : ℝ) : ℕ+ := ⟨max ⌊t⌋₊ 1, by positivity⟩

private lemma pnatFloorIciOne_le {t : ℝ} (ht : 1 ≤ t) :
    ((pnatFloorIciOne t : ℕ+) : ℝ) ≤ t := by
  change ((max ⌊t⌋₊ 1 : ℕ) : ℝ) ≤ t
  rw [max_eq_left (Nat.floor_pos.mpr ht)]; exact Nat.floor_le (by linarith)

private lemma lt_pnatFloorIciOne_add_one {t : ℝ} (ht : 1 ≤ t) :
    t < ((pnatFloorIciOne t : ℕ+) : ℝ) + 1 := by
  change t < ((max ⌊t⌋₊ 1 : ℕ) : ℝ) + 1
  rw [max_eq_left (Nat.floor_pos.mpr ht)]; exact Nat.lt_floor_add_one t

private lemma pnatFloorIciOne_mono {s t : ℝ} (hst : s ≤ t) :
    pnatFloorIciOne s ≤ pnatFloorIciOne t := max_le_max_right 1 (Nat.floor_mono hst)

/-- Under bounded polynomial growth `HasContPolyGrowth S A`, `x' = A(t) x` admits a strong
polynomial dichotomy with respect to `S` iff `contTimeOneOp A hA` admits a strong polynomial
dichotomy with respect to `n ↦ S n`. -/
theorem hasContStrongPolyDichotomy_iff_discrete {S : ℝ → ModuleNorm ℝ X} {A : ℝ → (X →L[ℝ] X)}
    (hA : ContinuousOn A (Ici 1)) (hbg : HasContPolyGrowth S A) :
    HasContStrongPolyDichotomy S A ↔
      HasStrongPolyDichotomy (fun n : ℕ+ ↦ S (n : ℝ)) (contTimeOneOp A hA) := by
  rw [hasContStrongPolyDichotomy_iff, hasStrongPolyDichotomy_iff]
  constructor
  · rintro ⟨P, K, a, lam, h⟩
    obtain ⟨hK, hlam, hlam_le, hIdem, hInter, hd, hbnd⟩ :=
      (hasContStrongPolyDichotomyWith_iff).mp h
    refine ⟨fun n : ℕ+ ↦ P (n : ℝ), K, a, lam, (hasStrongPolyDichotomyWith_iff).mpr
      ⟨hK, hlam, hlam_le, fun n ↦ hIdem (n : ℝ) (Nat.one_le_cast.mpr n.pos), fun n ↦ ?_,
        fun m n hnm ↦ ?_, fun m n hnm ↦ ?_⟩⟩
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
      rw [coe_contTimeOneOp, show (((n + 1 : ℕ+) : ℕ) : ℝ) = (n : ℝ) + 1 by simp [Nat.cast_add]]
      exact (hInter ((n : ℝ) + 1) (n : ℝ) hn1 (by linarith)).symm
    · simp only [pnatCocycle_contTimeOneOp]
      exact hd (m : ℝ) (n : ℝ) (Nat.one_le_cast.mpr n.pos) (Nat.cast_le.mpr hnm)
    · simp only [pnatCocycle_contTimeOneOp]
      exact hbnd (m : ℝ) (n : ℝ) (Nat.one_le_cast.mpr n.pos) (Nat.cast_le.mpr hnm)
  · rintro ⟨Pd, K, a, lam, hd⟩
    obtain ⟨K₀, a₀, hbgw⟩ := (hasContPolyGrowth_iff).mp hbg
    obtain ⟨hK₀, ha₀, hbg_est⟩ := (hasContPolyGrowthWith_iff).mp hbgw
    obtain ⟨hK, hlam, _, hIdem_d, hInter_d, hd_est, _⟩ := (hasStrongPolyDichotomyWith_iff).mp hd
    let P : ℝ → (X →L[ℝ] X) := fun t ↦ (contLinearEvol A t (pnatFloorIciOne t : ℝ)).comp
      ((Pd (pnatFloorIciOne t)).comp (contLinearEvol A (pnatFloorIciOne t : ℝ) t))
    let K' : ℝ := max K₀ (K₀ ^ 2 * K * (4 : ℝ) ^ a₀ * (2 : ℝ) ^ lam)
    have hK'_pos : 0 < K' := lt_max_of_lt_left hK₀
    have h24 : (2 : ℝ) ^ a₀ * (2 : ℝ) ^ a₀ = (4 : ℝ) ^ a₀ := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    refine ⟨P, K', max a₀ lam, lam, (hasContStrongPolyDichotomyWith_iff).mpr
      ⟨hK'_pos, hlam, le_max_right a₀ lam, fun t _ ↦ ?_, fun t s _ _ ↦ ?_,
        fun t s hs hst ↦ ?_, fun t s hs hst ↦ ?_⟩⟩
    · ext x; let n := pnatFloorIciOne t
      change P t (P t x) = P t x; dsimp only [P, ContinuousLinearMap.comp_apply]
      rw [contLinearEvol_symm_apply hA (n : ℝ) t, idem_apply (hIdem_d n) _]
    · ext x; let m := pnatFloorIciOne t; let n := pnatFloorIciOne s
      dsimp only [P, ContinuousLinearMap.comp_apply]
      rw [contLinearEvol_comp_apply hA m t s, ← contLinearEvol_comp_apply hA m n s,
        ← pnatCocycle_contTimeOneOp A hA m n, ← pnatCocycle_proj_apply hInter_d m n,
        pnatCocycle_contTimeOneOp A hA m n, contLinearEvol_comp_apply hA t m n,
        ← contLinearEvol_comp_apply hA t s n]
    · have ht : 1 ≤ t := hs.trans hst
      let m := pnatFloorIciOne t; let n := pnatFloorIciOne s
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
      have hm_le : (m : ℝ) ≤ t := pnatFloorIciOne_le ht
      have ht_lt : t < (m : ℝ) + 1 := lt_pnatFloorIciOne_add_one ht
      have hn_le : (n : ℝ) ≤ s := pnatFloorIciOne_le hs
      have hs_lt : s < (n : ℝ) + 1 := lt_pnatFloorIciOne_add_one hs
      have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm1
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hs_pos : 0 < s := zero_lt_one.trans_le hs
      have htm_pow : (t / (m : ℝ)) ^ a₀ ≤ (2 : ℝ) ^ a₀ :=
        Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hm_pos).mpr (by linarith)) ha₀.le
      have hsn_pow : (s / (n : ℝ)) ^ a₀ ≤ (2 : ℝ) ^ a₀ :=
        Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn_pos).mpr (by linarith)) ha₀.le
      have hmn_pow : ((m : ℝ) / (n : ℝ)) ^ (-lam) ≤ (2 : ℝ) ^ lam * (t / s) ^ (-lam) := by
        rw [← inv_div_rpow hn_pos hm_pos lam, ← inv_div_rpow hs_pos ht_pos lam,
          ← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hm_pos).mpr ?_) hlam.le
        calc (n : ℝ) ≤ (s / t) * t := by rw [div_mul_cancel₀ s ht_pos.ne']; exact hn_le
          _ ≤ (s / t) * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * (s / t) * (m : ℝ) := by ring
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · have hform : contLinearEvol A t s (P s x) = contLinearEvol A t (m : ℝ)
            (pnatCocycle (contTimeOneOp A hA) m n (Pd n (contLinearEvol A (n : ℝ) s x))) := by
          dsimp only [P, ContinuousLinearMap.comp_apply, m, n]
          rw [pnatCocycle_contTimeOneOp A hA, contLinearEvol_comp_apply hA,
            contLinearEvol_comp_apply hA]
        rw [hform]
        calc S t _ ≤ K₀ * (t / (m : ℝ)) ^ a₀ * S (m : ℝ) _ := (hbg_est t (m : ℝ) hm1 hm_le).1 _
          _ ≤ K₀ * (t / (m : ℝ)) ^ a₀ * (K * ((m : ℝ) / (n : ℝ)) ^ (-lam) *
                (K₀ * (s / (n : ℝ)) ^ a₀ * S s x)) := mul_le_mul_of_nonneg_left
              (((hd_est m n (pnatFloorIciOne_mono hst)).1 _).trans
                (mul_le_mul_of_nonneg_left ((hbg_est s (n : ℝ) hn1 hn_le).2 x) (by positivity)))
              (by positivity)
          _ ≤ K₀ * (2 : ℝ) ^ a₀ *
                (K * ((2 : ℝ) ^ lam * (t / s) ^ (-lam)) * (K₀ * (2 : ℝ) ^ a₀ * S s x)) := by gcongr
          _ = K₀ ^ 2 * K * (4 : ℝ) ^ a₀ * (2 : ℝ) ^ lam * (t / s) ^ (-lam) * S s x := by
              rw [← h24]; ring
          _ ≤ K' * (t / s) ^ (-lam) * S s x := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ((S s).apply_nonneg x)
      · have hform : contLinearEvol A s t ((ContinuousLinearMap.id ℝ X - P t) x) =
            contLinearEvol A s (n : ℝ) (pnatCocycle (contTimeOneOp A hA) n m
              ((ContinuousLinearMap.id ℝ X - Pd m) (contLinearEvol A (m : ℝ) t x))) := by
          dsimp only [P, m, n]
          simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
            map_sub, pnatCocycle_contTimeOneOp A hA, contLinearEvol_comp_apply hA]
        rw [hform]
        calc S s _ ≤ K₀ * (s / (n : ℝ)) ^ a₀ * S (n : ℝ) _ := (hbg_est s (n : ℝ) hn1 hn_le).1 _
          _ ≤ K₀ * (s / (n : ℝ)) ^ a₀ * (K * ((m : ℝ) / (n : ℝ)) ^ (-lam) *
                (K₀ * (t / (m : ℝ)) ^ a₀ * S t x)) := mul_le_mul_of_nonneg_left
              (((hd_est m n (pnatFloorIciOne_mono hst)).2 _).trans
                (mul_le_mul_of_nonneg_left ((hbg_est t (m : ℝ) hm1 hm_le).2 x) (by positivity)))
              (by positivity)
          _ ≤ K₀ * (2 : ℝ) ^ a₀ *
                (K * ((2 : ℝ) ^ lam * (t / s) ^ (-lam)) * (K₀ * (2 : ℝ) ^ a₀ * S t x)) := by gcongr
          _ = K₀ ^ 2 * K * (4 : ℝ) ^ a₀ * (2 : ℝ) ^ lam * (t / s) ^ (-lam) * S t x := by
              rw [← h24]; ring
          _ ≤ K' * (t / s) ^ (-lam) * S t x := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ((S t).apply_nonneg x)
    · have hs_pos : 0 < s := zero_lt_one.trans_le hs
      have hpow : K₀ * (t / s) ^ a₀ ≤ K' * (t / s) ^ max a₀ lam :=
        mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs_pos).mpr hst) (le_max_left a₀ lam))
          (Real.rpow_nonneg (div_nonneg (by linarith) hs_pos.le) _) hK'_pos.le
      exact ⟨fun x ↦ ((hbg_est t s hs hst).1 x).trans
          (mul_le_mul_of_nonneg_right hpow ((S s).apply_nonneg x)),
        fun x ↦ ((hbg_est t s hs hst).2 x).trans
          (mul_le_mul_of_nonneg_right hpow ((S t).apply_nonneg x))⟩

/-- Under bounded polynomial growth `HasContPolyGrowth S A`, the continuous-time polynomial
dichotomy spectrum `Σ_{PD, A(·), S}` equals the discrete polynomial dichotomy spectrum of
`contTimeOneOp A hA` (`\label{cor: equal spectrum cont}`, `main.tex:1281-1286`). -/
theorem contPolyDichotomySpectrum_eq_polyDichotomySpectrum {S : ℝ → ModuleNorm ℝ X}
    {A : ℝ → (X →L[ℝ] X)} (hA : ContinuousOn A (Ici 1)) (hbg : HasContPolyGrowth S A) :
    contPolyDichotomySpectrum S A =
      polyDichotomySpectrum (fun n : ℕ+ ↦ S (n : ℝ)) (contTimeOneOp A hA) := by
  ext τ
  rw [mem_contPolyDichotomySpectrum_iff, mem_polyDichotomySpectrum_iff,
    hasContStrongPolyDichotomy_iff_discrete (continuousOn_contPolyRescaleGen τ hA)
      (hbg.contPolyRescaleGen hA τ),
    contTimeOneOp_contPolyRescaleGen hA τ]

end DiscretizationEquiv

end Papers.arxiv_2210_04804
