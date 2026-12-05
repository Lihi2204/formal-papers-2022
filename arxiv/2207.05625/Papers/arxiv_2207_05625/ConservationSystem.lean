module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v1),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Geochemical Conservation System, Fréchet Jacobians, and Self-Similar Reduction

Formalization of the multicomponent two-phase porous-media conservation laws, exact Fréchet
Jacobian matrices, and self-similar rarefaction reduction from Sections 1 and 3 of A. C.
Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions
in geochemical modeling* (`arXiv:2207.05625v1`), proved under standard Lean axioms.

On the canonical state space `StateSpace m = ℝ × EuclideanSpace ℝ (Fin m) × ℝ` representing water
saturation `s`, chemical composition `y`, and Darcy velocity `u`, this module defines the species
accumulation `G_j(s, y, u)`, fractional-flow base flux `F_j(s, y)`, total species flux
`u F_j(s, y)`, and inter-phase concentration jump `[ρ_i](y)`, proves exact Fréchet derivatives
represented by the `(m + 2) × (m + 2)` block Jacobian matrices `B` and `A`, and establishes that a
smooth self-similar wave `U(x, t) = Uhat (x / t)` (`t ≠ 0`) satisfies the conservation PDE system
if and only if its tangent vector solves the generalized eigenvalue problem `A r = (x / t) B r`.

## Main declarations

- `Papers.arxiv_2207_05625.StateSpace`, `Papers.arxiv_2207_05625.stateTangent`,
  `Papers.arxiv_2207_05625.stateVec`, `Papers.arxiv_2207_05625.eq_stateVec`,
  `Papers.arxiv_2207_05625.stateVec_eq_zero_iff`: canonical `(s, y, u)` state space and block
  coordinate vector in `Fin (m + 2) → ℝ`.
- `Papers.arxiv_2207_05625.accumulationMap`, `Papers.arxiv_2207_05625.fluxBaseMap`,
  `Papers.arxiv_2207_05625.fluxMap`, `Papers.arxiv_2207_05625.rhoJump`: species accumulation,
  fractional-flow base flux, total Darcy species flux, and inter-phase concentration jump.
- `Papers.arxiv_2207_05625.jacobianB`, `Papers.arxiv_2207_05625.jacobianA`,
  `Papers.arxiv_2207_05625.jacobianA_eq_paper_of_fderiv_y_eq_zero`,
  `Papers.arxiv_2207_05625.stateRowCLM`: accumulation and flux Jacobian matrices, reduction when
  `∂_y f = 0`, and continuous linear row functionals on `StateSpace m`.
- `Papers.arxiv_2207_05625.hasFDerivAt_accumulation`,
  `Papers.arxiv_2207_05625.fderiv_accumulation_apply`,
  `Papers.arxiv_2207_05625.hasFDerivAt_flux`,
  `Papers.arxiv_2207_05625.fderiv_flux_apply`: exact Fréchet differentiability and directional
  evaluation of the accumulation and flux maps.
- `Papers.arxiv_2207_05625.hasDerivAt_selfSimilar_accumulation`,
  `Papers.arxiv_2207_05625.hasDerivAt_selfSimilar_flux`,
  `Papers.arxiv_2207_05625.selfSimilar_conservation_eq_zero_iff`: chain-rule temporal and
  spatial derivatives along `Uhat (x / t)` and equivalence of the self-similar conservation
  system with the generalized eigenvalue equation `A r = (x / t) • (B r)`.

## Source correspondence

- Equations `\eqref{eqt}`, `\eqref{fluxac}`, `\eqref{eq1}`, `\eqref{acful}`, `\eqref{diferenca}`
  (`Surfacecomplexx1.tex`, lines 139–174, 259–290): `StateSpace`, `accumulationMap`,
  `fluxBaseMap`, `fluxMap`, `rhoJump`.
- Equations `\eqref{matrixB}`, `\eqref{matrixA}` (`Surfacecomplexx1.tex`, lines 279–286):
  `jacobianB`, `jacobianA`, `jacobianA_eq_paper_of_fderiv_y_eq_zero`, `stateRowCLM`,
  `hasFDerivAt_accumulation`, `fderiv_accumulation_apply`, `hasFDerivAt_flux`,
  `fderiv_flux_apply`.
- Equations `\eqref{eqt}`, `\eqref{eqt2}`, `\eqref{ge1}` (`Surfacecomplexx1.tex`, lines 139–193):
  `hasDerivAt_selfSimilar_accumulation`, `hasDerivAt_selfSimilar_flux`,
  `selfSimilar_conservation_eq_zero_iff`.

## Formalization Notes

- `\eqref{matrixA}` (`Surfacecomplexx1.tex`, lines 283–285) omits the composition chain-rule term
  `u [\rho_i] \partial_{y_k} f(s, y)` in the middle columns `A_{i, k + 1}`; `jacobianA` includes
  this exact Fréchet derivative term so `hasFDerivAt_flux` holds for general composition-dependent
  fractional flows `f(s, y)`, and `jacobianA_eq_paper_of_fderiv_y_eq_zero` recovers the displayed
  formula when `fderiv ℝ (f s) y = 0`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix

/-! ### State Space, Coordinate Embedding, and Conservation Maps -/

/-- Canonical state space `(s, y, u)` for two-phase flow with `m` independent chemical composition
variables: water saturation `s`, composition `y : EuclideanSpace ℝ (Fin m)`, and Darcy velocity
`u`. -/
abbrev StateSpace (m : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin m) × ℝ

section StateAPI

variable {m : ℕ}

/-- Tangent vector `(r₁, WithLp.toLp 2 v, rᵤ)` in `StateSpace m`. -/
def stateTangent (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) : StateSpace m := (r₁, WithLp.toLp 2 v, rᵤ)

/-- Definitional unfolding of `stateTangent`. -/
lemma stateTangent_def (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    stateTangent r₁ v rᵤ = (r₁, WithLp.toLp 2 v, rᵤ) := rfl

@[simp, grind =] lemma stateTangent_fst (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    (stateTangent r₁ v rᵤ).1 = r₁ := rfl

@[simp, grind =] lemma stateTangent_snd_fst (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    (stateTangent r₁ v rᵤ).2.1 = WithLp.toLp 2 v := rfl

@[simp, grind =] lemma stateTangent_snd_snd (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    (stateTangent r₁ v rᵤ).2.2 = rᵤ := rfl

/-- Block coordinate vector in `Fin (m + 2) → ℝ` sending `0 ↦ r₁`, `k.succ.castSucc ↦ v k`, and
`Fin.last (m + 1) ↦ rᵤ`. -/
def stateVec (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) : Fin (m + 2) → ℝ := Fin.cons r₁ (Fin.snoc v rᵤ)

/-- Definitional unfolding of `stateVec`. -/
lemma stateVec_def (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    stateVec r₁ v rᵤ = Fin.cons r₁ (Fin.snoc v rᵤ) := rfl

@[simp, grind =] lemma stateVec_zero (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    stateVec r₁ v rᵤ 0 = r₁ := by simp [stateVec]

@[simp, grind =] lemma stateVec_castSucc_succ (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) (k : Fin m) :
    stateVec r₁ v rᵤ k.castSucc.succ = v k := by rw [stateVec, Fin.cons_succ, Fin.snoc_castSucc]

/-- Evaluation of `stateVec` on the middle composition index `k.succ.castSucc`. -/
lemma stateVec_middle (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) (k : Fin m) :
    stateVec r₁ v rᵤ k.succ.castSucc = v k := by simp

@[simp, grind =] lemma stateVec_last (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    stateVec r₁ v rᵤ (Fin.last (m + 1)) = rᵤ := by
  rw [stateVec, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

private lemma forall_fin_add_two {P : Fin (m + 2) → Prop} :
    (∀ j : Fin (m + 2), P j) ↔ P 0 ∧ (∀ k : Fin m, P k.succ.castSucc) ∧ P (Fin.last (m + 1)) := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ']; simp_rw [Fin.succ_castSucc, Fin.succ_last]

private lemma sum_fin_add_two (g : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), g j = g 0 + (∑ k : Fin m, g k.succ.castSucc) + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [Fin.succ_castSucc, Fin.succ_last, add_assoc]

/-- Block coordinate decomposition of any vector `r : Fin (m + 2) → ℝ`. -/
lemma eq_stateVec (r : Fin (m + 2) → ℝ) :
    r = stateVec (r 0) (fun k ↦ r k.succ.castSucc) (r (Fin.last (m + 1))) := by
  ext j; revert j; rw [forall_fin_add_two]; simp

@[simp, grind =] lemma stateVec_eq_zero_iff {r₁ : ℝ} {v : Fin m → ℝ} {rᵤ : ℝ} :
    stateVec r₁ v rᵤ = 0 ↔ r₁ = 0 ∧ v = 0 ∧ rᵤ = 0 := by
  rw [funext_iff, forall_fin_add_two]; simp [funext_iff]

end StateAPI

section ConservationAndJacobians

variable {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ)

/-- Species accumulation
`G_j(s, y, u) = φ ρ_{wj}(y) s + φ ρ_{oj}(y) (1 - s) + (1 - φ) ρ_{rj}(y)`. -/
def accumulationMap (p : StateSpace m) (j : Fin (m + 2)) : ℝ :=
  φ * rw p.2.1 j * p.1 + φ * ro p.2.1 j * (1 - p.1) + (1 - φ) * rr p.2.1 j

/-- Definitional unfolding of `accumulationMap`. -/
lemma accumulationMap_def (p : StateSpace m) (j : Fin (m + 2)) :
    accumulationMap φ rw ro rr p j =
      φ * rw p.2.1 j * p.1 + φ * ro p.2.1 j * (1 - p.1) + (1 - φ) * rr p.2.1 j := rfl

@[simp, grind =] lemma accumulationMap_mk (j : Fin (m + 2)) :
    accumulationMap φ rw ro rr (s, y, u) j =
      φ * rw y j * s + φ * ro y j * (1 - s) + (1 - φ) * rr y j := rfl

/-- Fractional-flow base flux `F_j(s, y) = ρ_{wj}(y) f(s, y) + ρ_{oj}(y) (1 - f(s, y))`. -/
def fluxBaseMap (j : Fin (m + 2)) : ℝ := rw y j * f s y + ro y j * (1 - f s y)

/-- Definitional unfolding of `fluxBaseMap`. -/
lemma fluxBaseMap_def (j : Fin (m + 2)) :
    fluxBaseMap rw ro f s y j = rw y j * f s y + ro y j * (1 - f s y) := rfl

/-- Total species flux `u F_j(s, y)` evaluated at `p = (s, y, u) : StateSpace m`. -/
def fluxMap (p : StateSpace m) (j : Fin (m + 2)) : ℝ := p.2.2 * fluxBaseMap rw ro f p.1 p.2.1 j

/-- Definitional unfolding of `fluxMap`. -/
lemma fluxMap_def (p : StateSpace m) (j : Fin (m + 2)) :
    fluxMap rw ro f p j = p.2.2 * fluxBaseMap rw ro f p.1 p.2.1 j := rfl

@[simp, grind =] lemma fluxMap_mk (j : Fin (m + 2)) :
    fluxMap rw ro f (s, y, u) j = u * fluxBaseMap rw ro f s y j := rfl

/-- Inter-phase concentration jump `[ρ_i](y) = ρ_{wi}(y) - ρ_{oi}(y)`. -/
def rhoJump (i : Fin (m + 2)) : ℝ := rw y i - ro y i

/-- Definitional unfolding of `rhoJump`. -/
lemma rhoJump_def (i : Fin (m + 2)) : rhoJump rw ro y i = rw y i - ro y i := rfl

/-! ### Exact Jacobian Matrices and Fréchet Differentiability -/

private lemma euclideanSpace_eq_sum_single (w : EuclideanSpace ℝ (Fin m)) :
    w = ∑ k : Fin m, w k • EuclideanSpace.single k (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_euclideanSpace (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    L w = ∑ k : Fin m, L (EuclideanSpace.single k 1) * w.ofLp k := by
  conv_lhs => rw [euclideanSpace_eq_sum_single w]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_real_apply (g : ℝ → ℝ) (t r₁ : ℝ) :
    fderiv ℝ g t r₁ = r₁ * deriv g t := by
  conv_lhs => rw [← mul_one r₁, ← smul_eq_mul]
  rw [map_smul, smul_eq_mul, deriv]

/-- Accumulation Jacobian matrix `B(s, y) = DG(s, y, u)` on `Fin (m + 2)`. -/
def jacobianB : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i ↦ stateVec (φ * rhoJump rw ro y i)
    (fun k ↦ φ * fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * s +
      φ * fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - s) +
      (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1)) 0

/-- Definitional unfolding of `jacobianB`. -/
lemma jacobianB_def :
    jacobianB φ rw ro rr s y = Matrix.of fun i ↦ stateVec (φ * rhoJump rw ro y i)
      (fun k ↦ φ * fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * s +
        φ * fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - s) +
        (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1)) 0 := rfl

@[simp, grind =] lemma jacobianB_zero (i : Fin (m + 2)) :
    jacobianB φ rw ro rr s y i 0 = φ * rhoJump rw ro y i := by simp [jacobianB]

@[simp, grind =] lemma jacobianB_castSucc_succ (i : Fin (m + 2)) (k : Fin m) :
    jacobianB φ rw ro rr s y i k.castSucc.succ =
      φ * fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * s +
      φ * fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - s) +
      (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) := by simp [jacobianB]

/-- Middle-column entry of `jacobianB` at `k.succ.castSucc`. -/
lemma jacobianB_middle (i : Fin (m + 2)) (k : Fin m) :
    jacobianB φ rw ro rr s y i k.succ.castSucc =
      φ * fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * s +
      φ * fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - s) +
      (1 - φ) * fderiv ℝ (fun z ↦ rr z i) y (EuclideanSpace.single k 1) := by simp

@[simp, grind =] lemma jacobianB_last (i : Fin (m + 2)) :
    jacobianB φ rw ro rr s y i (Fin.last (m + 1)) = 0 := by simp [jacobianB]

/-- Flux Jacobian matrix `A(s, y, u) = D(uF)(s, y, u)` on `Fin (m + 2)`, including the exact
composition derivative term `u * [ρ_i] * ∂_{y_k} f(s, y)` in the middle columns. -/
def jacobianA : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i ↦ stateVec (u * rhoJump rw ro y i * deriv (fun t ↦ f t y) s)
    (fun k ↦ u * (fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * f s y +
      fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - f s y) +
      rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1)))
    (fluxBaseMap rw ro f s y i)

/-- Definitional unfolding of `jacobianA`. -/
lemma jacobianA_def :
    jacobianA rw ro f s y u = Matrix.of fun i ↦ stateVec
      (u * rhoJump rw ro y i * deriv (fun t ↦ f t y) s)
      (fun k ↦ u * (fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * f s y +
        fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - f s y) +
        rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1)))
      (fluxBaseMap rw ro f s y i) := rfl

@[simp, grind =] lemma jacobianA_zero (i : Fin (m + 2)) :
    jacobianA rw ro f s y u i 0 = u * rhoJump rw ro y i * deriv (fun t ↦ f t y) s := by
  simp [jacobianA]

@[simp, grind =] lemma jacobianA_castSucc_succ (i : Fin (m + 2)) (k : Fin m) :
    jacobianA rw ro f s y u i k.castSucc.succ =
      u * (fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * f s y +
        fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - f s y) +
        rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1)) := by simp [jacobianA]

/-- Middle-column entry of `jacobianA` at `k.succ.castSucc`. -/
lemma jacobianA_middle (i : Fin (m + 2)) (k : Fin m) :
    jacobianA rw ro f s y u i k.succ.castSucc =
      u * (fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * f s y +
        fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - f s y) +
        rhoJump rw ro y i * fderiv ℝ (f s) y (EuclideanSpace.single k 1)) := by simp

@[simp, grind =] lemma jacobianA_last (i : Fin (m + 2)) :
    jacobianA rw ro f s y u i (Fin.last (m + 1)) = fluxBaseMap rw ro f s y i := by
  simp [jacobianA]

/-- When `f s` has zero Fréchet derivative with respect to composition `y`, `jacobianA` reduces to
the uncoupled composition formula without the `u * [ρ_i] * ∂_{y_k} f` term. -/
theorem jacobianA_eq_paper_of_fderiv_y_eq_zero (hf_y : fderiv ℝ (f s) y = 0) :
    jacobianA rw ro f s y u = Matrix.of fun i ↦ stateVec
      (u * rhoJump rw ro y i * deriv (fun t ↦ f t y) s)
      (fun k ↦ u * (fderiv ℝ (fun z ↦ rw z i) y (EuclideanSpace.single k 1) * f s y +
        fderiv ℝ (fun z ↦ ro z i) y (EuclideanSpace.single k 1) * (1 - f s y)))
      (fluxBaseMap rw ro f s y i) := by
  ext i j; revert j; rw [forall_fin_add_two]
  exact ⟨by simp, fun k ↦ by simp [hf_y], by simp⟩

/-- Continuous linear functional on `StateSpace m` representing row `i` of `M`. -/
def stateRowCLM (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (i : Fin (m + 2)) :
    StateSpace m →L[ℝ] ℝ :=
  M i 0 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ) +
    (∑ k : Fin m, M i k.succ.castSucc •
      (EuclideanSpace.proj k).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))) +
    M i (Fin.last (m + 1)) •
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))

/-- Definitional unfolding of `stateRowCLM`. -/
lemma stateRowCLM_def (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (i : Fin (m + 2)) :
    stateRowCLM M i =
      M i 0 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ) +
        (∑ k : Fin m, M i k.succ.castSucc •
          (EuclideanSpace.proj k).comp
            ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))) +
        M i (Fin.last (m + 1)) •
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))) := rfl

@[simp, grind =] lemma stateRowCLM_apply (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (i : Fin (m + 2)) (p : StateSpace m) :
    stateRowCLM M i p = (M *ᵥ stateVec p.1 p.2.1 p.2.2) i := by
  rw [stateRowCLM, mulVec, dotProduct, sum_fin_add_two]; simp [smul_eq_mul]

end ConservationAndJacobians

section FDerivTheorems

variable {m : ℕ} {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ} {y : EuclideanSpace ℝ (Fin m)}
  {u : ℝ} {i : Fin (m + 2)}

private def stateSyCLM (m : ℕ) : StateSpace m →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))

private lemma hasFDerivAt_state_f (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y)) :
    HasFDerivAt (fun p : StateSpace m ↦ f p.1 p.2.1)
      ((fderiv ℝ (Function.uncurry f) (s, y)).comp (stateSyCLM m)) (s, y, u) :=
  show HasFDerivAt (Function.uncurry f ∘ fun p : StateSpace m ↦ (p.1, p.2.1)) _ (s, y, u) from
    hf.hasFDerivAt.comp (s, y, u)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp (s, y, u) hasFDerivAt_snd))

private lemma fderiv_state_f_apply (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (p : StateSpace m) :
    ((fderiv ℝ (Function.uncurry f) (s, y)).comp (stateSyCLM m)) p =
      p.1 * deriv (fun t ↦ f t y) s + fderiv ℝ (f s) y p.2.1 := by
  have hsplit := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf (p.1, p.2.1)
  simp only [Function.uncurry_apply_pair] at hsplit
  simp only [stateSyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hsplit,
    fderiv_real_apply (fun x ↦ f x y) s p.1]

private lemma hasFDerivAt_state_y (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    HasFDerivAt (fun p : StateSpace m ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))) (s, y, u) :=
  hasFDerivAt_fst.comp (s, y, u) hasFDerivAt_snd

private lemma hasFDerivAt_state_u (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    HasFDerivAt (fun p : StateSpace m ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))) (s, y, u) :=
  hasFDerivAt_snd.comp (s, y, u) hasFDerivAt_snd

/-- Exact Fréchet derivative of `accumulationMap` at `(s, y, u)` via `jacobianB`. -/
theorem hasFDerivAt_accumulation
    (hrw : DifferentiableAt ℝ (fun z ↦ rw z i) y)
    (hro : DifferentiableAt ℝ (fun z ↦ ro z i) y)
    (hrr : DifferentiableAt ℝ (fun z ↦ rr z i) y) :
    HasFDerivAt (fun p : StateSpace m ↦ accumulationMap φ rw ro rr p i)
      (stateRowCLM (jacobianB φ rw ro rr s y) i) (s, y, u) := by
  have hy := hasFDerivAt_state_y s y u
  have hs : HasFDerivAt (fun p : StateSpace m ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)) (s, y, u) := hasFDerivAt_fst
  have h1 := ((hrw.hasFDerivAt.comp (s, y, u) hy).const_mul φ).mul hs
  have h2 := ((hro.hasFDerivAt.comp (s, y, u) hy).const_mul φ).mul
    ((hasFDerivAt_const (1 : ℝ) (s, y, u)).sub hs)
  have h3 := (hrr.hasFDerivAt.comp (s, y, u) hy).const_mul (1 - φ)
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun ⟨r₁, w, rᵤ⟩ ↦ ?_)
  rw [stateRowCLM_apply, mulVec, dotProduct, sum_fin_add_two]
  simp only [jacobianB_zero, jacobianB_middle, jacobianB_last, stateVec_zero, stateVec_middle,
    stateVec_last, add_apply, smul_apply, sub_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul,
    rhoJump, clm_apply_euclideanSpace _ w]
  dsimp only [Pi.sub_apply]
  suffices hsum : s * (φ * ∑ k : Fin m, (fderiv ℝ (fun z ↦ rw z i) y)
        (EuclideanSpace.single k 1) * w.ofLp k) +
      (1 - s) * (φ * ∑ k : Fin m, (fderiv ℝ (fun z ↦ ro z i) y)
        (EuclideanSpace.single k 1) * w.ofLp k) +
      (1 - φ) * ∑ k : Fin m, (fderiv ℝ (fun z ↦ rr z i) y)
        (EuclideanSpace.single k 1) * w.ofLp k =
      ∑ k : Fin m, (φ * (fderiv ℝ (fun z ↦ rw z i) y) (EuclideanSpace.single k 1) * s +
        φ * (fderiv ℝ (fun z ↦ ro z i) y) (EuclideanSpace.single k 1) * (1 - s) +
        (1 - φ) * (fderiv ℝ (fun z ↦ rr z i) y) (EuclideanSpace.single k 1)) * w.ofLp k by
    linarith [hsum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Directional evaluation of `fderiv ℝ (fun p ↦ accumulationMap φ rw ro rr p i) (s, y, u)` on
`(r₁, WithLp.toLp 2 v, rᵤ)` equals row `i` of `jacobianB *ᵥ stateVec r₁ v rᵤ`. -/
theorem fderiv_accumulation_apply
    (hrw : DifferentiableAt ℝ (fun z ↦ rw z i) y) (hro : DifferentiableAt ℝ (fun z ↦ ro z i) y)
    (hrr : DifferentiableAt ℝ (fun z ↦ rr z i) y) (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    fderiv ℝ (fun p : StateSpace m ↦ accumulationMap φ rw ro rr p i) (s, y, u)
      (r₁, WithLp.toLp 2 v, rᵤ) = (jacobianB φ rw ro rr s y *ᵥ stateVec r₁ v rᵤ) i := by
  simp [(hasFDerivAt_accumulation hrw hro hrr).fderiv]

/-- Exact Fréchet derivative of `fluxMap` at `(s, y, u)` via `jacobianA`. -/
theorem hasFDerivAt_flux
    (hrw : DifferentiableAt ℝ (fun z ↦ rw z i) y) (hro : DifferentiableAt ℝ (fun z ↦ ro z i) y)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y)) :
    HasFDerivAt (fun p : StateSpace m ↦ fluxMap rw ro f p i)
      (stateRowCLM (jacobianA rw ro f s y u) i) (s, y, u) := by
  have hy := hasFDerivAt_state_y s y u
  have hf_comp := hasFDerivAt_state_f (u := u) hf
  have hbase := ((hrw.hasFDerivAt.comp (s, y, u) hy).mul hf_comp).add
    ((hro.hasFDerivAt.comp (s, y, u) hy).mul ((hasFDerivAt_const (1 : ℝ) (s, y, u)).sub hf_comp))
  refine ((hasFDerivAt_state_u s y u).mul hbase).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨r₁, w, rᵤ⟩ ↦ ?_)
  rw [stateRowCLM_apply, mulVec, dotProduct, sum_fin_add_two]
  simp only [jacobianA_zero, jacobianA_middle, jacobianA_last, stateVec_zero, stateVec_middle,
    stateVec_last, add_apply, smul_apply, sub_apply, zero_apply,
    fderiv_state_f_apply hf (r₁, w, rᵤ), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul,
    rhoJump, fluxBaseMap, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
    clm_apply_euclideanSpace _ w]
  suffices hsum :
      u * (rw y i * ∑ k : Fin m, (fderiv ℝ (f s) y) (EuclideanSpace.single k 1) * w.ofLp k +
        f s y * ∑ k : Fin m,
          (fderiv ℝ (fun z ↦ rw z i) y) (EuclideanSpace.single k 1) * w.ofLp k +
        (ro y i * (0 - ∑ k : Fin m, (fderiv ℝ (f s) y) (EuclideanSpace.single k 1) * w.ofLp k) +
        (1 - f s y) * ∑ k : Fin m,
          (fderiv ℝ (fun z ↦ ro z i) y) (EuclideanSpace.single k 1) * w.ofLp k)) =
      ∑ k : Fin m, u * ((fderiv ℝ (fun z ↦ rw z i) y) (EuclideanSpace.single k 1) * f s y +
        (fderiv ℝ (fun z ↦ ro z i) y) (EuclideanSpace.single k 1) * (1 - f s y) +
        (rw y i - ro y i) * (fderiv ℝ (f s) y) (EuclideanSpace.single k 1)) * w.ofLp k by
    linarith [hsum]
  rw [zero_sub, mul_neg]
  simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Directional evaluation of `fderiv ℝ (fun p ↦ fluxMap rw ro f p i) (s, y, u)` on
`(r₁, WithLp.toLp 2 v, rᵤ)` equals row `i` of `jacobianA *ᵥ stateVec r₁ v rᵤ`. -/
theorem fderiv_flux_apply
    (hrw : DifferentiableAt ℝ (fun z ↦ rw z i) y) (hro : DifferentiableAt ℝ (fun z ↦ ro z i) y)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y)) (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    fderiv ℝ (fun p : StateSpace m ↦ fluxMap rw ro f p i) (s, y, u) (r₁, WithLp.toLp 2 v, rᵤ) =
      (jacobianA rw ro f s y u *ᵥ stateVec r₁ v rᵤ) i := by
  simp [(hasFDerivAt_flux hrw hro hf).fderiv]

end FDerivTheorems

/-! ### Self-Similar Conservation PDE Reduction -/

section SelfSimilarReduction

variable {m : ℕ} {φ : ℝ} {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}

private lemma hasDerivAt_const_div (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ ↦ x / τ) (-(x / t ^ 2)) t := by
  simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv ht).const_mul x

/-- Chain-rule time derivative of species accumulation along a self-similar profile `Uhat (x / τ)`
at `t ≠ 0`, yielding `-(x / t ^ 2)` times row `j` of `jacobianB *ᵥ stateVec dU.1 dU.2.1 dU.2.2`.
-/
theorem hasDerivAt_selfSimilar_accumulation
    {Uhat : ℝ → StateSpace m} {dU : StateSpace m} {x t : ℝ} {j : Fin (m + 2)}
    (ht : t ≠ 0) (hUhat : HasDerivAt Uhat dU (x / t))
    (hrw : DifferentiableAt ℝ (fun z ↦ rw z j) (Uhat (x / t)).2.1)
    (hro : DifferentiableAt ℝ (fun z ↦ ro z j) (Uhat (x / t)).2.1)
    (hrr : DifferentiableAt ℝ (fun z ↦ rr z j) (Uhat (x / t)).2.1) :
    HasDerivAt (fun τ ↦ accumulationMap φ rw ro rr (Uhat (x / τ)) j)
      (-(x / t ^ 2) * (jacobianB φ rw ro rr (Uhat (x / t)).1 (Uhat (x / t)).2.1 *ᵥ
        stateVec dU.1 dU.2.1 dU.2.2) j) t := by
  have hcompU : HasDerivAt (fun τ ↦ Uhat (x / τ)) (-(x / t ^ 2) • dU) t :=
    HasDerivAt.scomp t hUhat (hasDerivAt_const_div x ht)
  have hacc : HasFDerivAt (fun p : StateSpace m ↦ accumulationMap φ rw ro rr p j)
      (stateRowCLM (jacobianB φ rw ro rr (Uhat (x / t)).1 (Uhat (x / t)).2.1) j) (Uhat (x / t)) :=
    hasFDerivAt_accumulation hrw hro hrr
  have hchain := hacc.comp_hasDerivAt t hcompU
  rw [map_smul, stateRowCLM_apply, smul_eq_mul] at hchain
  exact hchain

/-- Chain-rule spatial derivative of total species flux along a self-similar profile
`Uhat (χ / t)` at `x`, yielding `(1 / t)` times row `j` of
`jacobianA *ᵥ stateVec dU.1 dU.2.1 dU.2.2`. -/
theorem hasDerivAt_selfSimilar_flux
    {Uhat : ℝ → StateSpace m} {dU : StateSpace m} {x t : ℝ} {j : Fin (m + 2)}
    (hUhat : HasDerivAt Uhat dU (x / t))
    (hrw : DifferentiableAt ℝ (fun z ↦ rw z j) (Uhat (x / t)).2.1)
    (hro : DifferentiableAt ℝ (fun z ↦ ro z j) (Uhat (x / t)).2.1)
    (hf : DifferentiableAt ℝ (Function.uncurry f) ((Uhat (x / t)).1, (Uhat (x / t)).2.1)) :
    HasDerivAt (fun χ ↦ fluxMap rw ro f (Uhat (χ / t)) j)
      ((1 / t) * (jacobianA rw ro f (Uhat (x / t)).1 (Uhat (x / t)).2.1 (Uhat (x / t)).2.2 *ᵥ
        stateVec dU.1 dU.2.1 dU.2.2) j) x := by
  have hcompU : HasDerivAt (fun χ ↦ Uhat (χ / t)) ((1 / t) • dU) x :=
    HasDerivAt.scomp x hUhat ((hasDerivAt_id x).div_const t)
  have hflux : HasFDerivAt (fun p : StateSpace m ↦ fluxMap rw ro f p j)
      (stateRowCLM (jacobianA rw ro f (Uhat (x / t)).1 (Uhat (x / t)).2.1 (Uhat (x / t)).2.2) j)
      (Uhat (x / t)) :=
    hasFDerivAt_flux hrw hro hf
  have hchain := hflux.comp_hasDerivAt x hcompU
  rw [map_smul, stateRowCLM_apply, smul_eq_mul] at hchain
  exact hchain

/-- Equivalence between the one-dimensional conservation PDE system along a differentiable
self-similar profile `U(x, t) = Uhat (x / t)` at `t ≠ 0` and the generalized eigenvalue equation
`A r = (x / t) • (B r)` for `r = stateVec dU.1 dU.2.1 dU.2.2`. -/
theorem selfSimilar_conservation_eq_zero_iff
    {Uhat : ℝ → StateSpace m} {dU : StateSpace m} {x t : ℝ}
    (ht : t ≠ 0) (hUhat : HasDerivAt Uhat dU (x / t))
    (hrw : ∀ j, DifferentiableAt ℝ (fun z ↦ rw z j) (Uhat (x / t)).2.1)
    (hro : ∀ j, DifferentiableAt ℝ (fun z ↦ ro z j) (Uhat (x / t)).2.1)
    (hrr : ∀ j, DifferentiableAt ℝ (fun z ↦ rr z j) (Uhat (x / t)).2.1)
    (hf : DifferentiableAt ℝ (Function.uncurry f) ((Uhat (x / t)).1, (Uhat (x / t)).2.1)) :
    (∀ j, deriv (fun τ ↦ accumulationMap φ rw ro rr (Uhat (x / τ)) j) t +
        deriv (fun χ ↦ fluxMap rw ro f (Uhat (χ / t)) j) x = 0) ↔
      jacobianA rw ro f (Uhat (x / t)).1 (Uhat (x / t)).2.1 (Uhat (x / t)).2.2 *ᵥ
          stateVec dU.1 dU.2.1 dU.2.2 =
        (x / t) • (jacobianB φ rw ro rr (Uhat (x / t)).1 (Uhat (x / t)).2.1 *ᵥ
          stateVec dU.1 dU.2.1 dU.2.2) := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [(hasDerivAt_selfSimilar_accumulation (φ := φ) ht hUhat (hrw j) (hro j) (hrr j)).deriv,
    (hasDerivAt_selfSimilar_flux hUhat (hrw j) (hro j) hf).deriv, Pi.smul_apply, smul_eq_mul]
  have hfac :
      -(x / t ^ 2) * (jacobianB φ rw ro rr (Uhat (x / t)).1 (Uhat (x / t)).2.1 *ᵥ
          stateVec dU.1 dU.2.1 dU.2.2) j +
        (1 / t) * (jacobianA rw ro f (Uhat (x / t)).1 (Uhat (x / t)).2.1 (Uhat (x / t)).2.2 *ᵥ
          stateVec dU.1 dU.2.1 dU.2.2) j =
      (1 / t) *
        ((jacobianA rw ro f (Uhat (x / t)).1 (Uhat (x / t)).2.1 (Uhat (x / t)).2.2 *ᵥ
            stateVec dU.1 dU.2.1 dU.2.2) j -
          (x / t) * (jacobianB φ rw ro rr (Uhat (x / t)).1 (Uhat (x / t)).2.1 *ᵥ
            stateVec dU.1 dU.2.1 dU.2.2) j) := by
    field_simp
    ring
  rw [hfac, mul_eq_zero, or_iff_right (one_div_ne_zero ht), sub_eq_zero]

end SelfSimilarReduction

end Papers.arxiv_2207_05625
