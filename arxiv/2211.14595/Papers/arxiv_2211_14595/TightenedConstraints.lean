module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, "Tube-based
Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization",
arXiv:2211.14595 (v1), https://arxiv.org/abs/2211.14595. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2211_14595.Reformulation

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tightened Pointwise-Max State Constraints and Conservativeness Analysis

Formalization of Section 4.3 (`Eqs. \eqref{eq:new_state_constraints}`--`\eqref{eq:seq_lin_MPC_new}`,
lines 579--642) of Zhong, del Rio-Chanona, and Petsagkourakis (`arXiv:2211.14595v1`), including:

1. **Stacked horizon state vector and block-diagonal constraint operator**:
   `Papers.arxiv_2211_14595.stackedHorizonStateVec` ($x_{[1:N]\mid k}$),
   `Papers.arxiv_2211_14595.stackedHorizonStateMatrix` (block-diagonal $\tilde{F}$),
   `Papers.arxiv_2211_14595.stackedHorizonStateRhs` ($\tilde{f}$), and exact affine-in-disturbance
   expansion lemmas `Papers.arxiv_2211_14595.stackedHorizonStateMatrix_mulVec_sub_eq`.
2. **Exact conic/LP reformulation of the tightened pointwise-max state constraint**:
   `drTightenedStateConstraint_iff_conicDual` and
   `tightened_conic_reformulation_feasible_iff` establishing exact equivalence
   between `IsTightenedTubeDrmpcFeasible` (`\eqref{eq:new_state_constraints}`) and
   `IsTightenedConicDrmpcFeasible` (`\eqref{eq:seq_lin_MPC_new}`).
3. **Exchanging $\mathbb{E}_{\mathbb{P}_k}$ and $\max_j$ (pointwise-max conservativeness)**:
   proofs that `IsTightenedTubeDrmpcFeasible` implies
   `IsApproxTubeDrmpcFeasible` (`tightened_feasible_imp_approx_feasible`),
   `IsTightenedConicDrmpcFeasible` implies `IsConicTubeDrmpcFeasible`
   (`tightened_conic_imp_conic_feasible`), optimal value ordering
   (`conic_optVal_le_tightened_optVal`), and strict gap
   (`tightened_strict_gap_witness`).

## Main declarations

- `Papers.arxiv_2211_14595.TightenedStateIdx`
- `Papers.arxiv_2211_14595.stackedHorizonStateVec`,
  `Papers.arxiv_2211_14595.stackedHorizonStateMatrix`,
  `Papers.arxiv_2211_14595.stackedHorizonStateRhs`,
  `Papers.arxiv_2211_14595.tightenedStateDualVec`,
  `Papers.arxiv_2211_14595.tightenedStateNomOffset`,
  `Papers.arxiv_2211_14595.stackedHorizonStateMatrix_mulVec_sub_eq`
- `Papers.arxiv_2211_14595.IsTightenedTubeDrmpcFeasible`,
  `Papers.arxiv_2211_14595.isTightenedTubeDrmpcFeasible_def`,
  `Papers.arxiv_2211_14595.IsTightenedConicDrmpcFeasible`,
  `Papers.arxiv_2211_14595.isTightenedConicDrmpcFeasible_def`,
  `Papers.arxiv_2211_14595.drTightenedStateConstraint_iff_conicDual`,
  `Papers.arxiv_2211_14595.tightened_conic_reformulation_feasible_iff`
- `Papers.arxiv_2211_14595.tightened_feasible_imp_approx_feasible`,
  `Papers.arxiv_2211_14595.tightened_conic_imp_conic_feasible`,
  `Papers.arxiv_2211_14595.conic_optVal_le_tightened_optVal`,
  `Papers.arxiv_2211_14595.tightened_strict_gap_witness`

## Source correspondence

All references are to `main.tex` (`arXiv:2211.14595v1`):

- Section 4.3 stacked state operator and tightened distributionally robust constraint
  `\eqref{eq:new_state_constraints}` (lines 579--595):
  `Papers.arxiv_2211_14595.TightenedStateIdx`,
  `Papers.arxiv_2211_14595.stackedHorizonStateVec`,
  `Papers.arxiv_2211_14595.stackedHorizonStateMatrix`,
  `Papers.arxiv_2211_14595.stackedHorizonStateRhs`,
  `Papers.arxiv_2211_14595.IsTightenedTubeDrmpcFeasible`.
- Section 4.3 conic/LP dual reformulation `\eqref{eq:seq_lin_MPC_new}` (lines 597--632):
  `Papers.arxiv_2211_14595.IsTightenedConicDrmpcFeasible`,
  `Papers.arxiv_2211_14595.drTightenedStateConstraint_iff_conicDual`,
  `Papers.arxiv_2211_14595.tightened_conic_reformulation_feasible_iff`.
- Section 4.3 conservativeness comparison via exchanging $\mathbb{E}_{\mathbb{P}_k}$ and $\max_j$
  (lines 634--635):
  `Papers.arxiv_2211_14595.tightened_feasible_imp_approx_feasible`,
  `Papers.arxiv_2211_14595.tightened_conic_imp_conic_feasible`,
  `Papers.arxiv_2211_14595.conic_optVal_le_tightened_optVal`,
  `Papers.arxiv_2211_14595.tightened_strict_gap_witness`.

## Formalization Notes

- In lines 585--589, $\tilde{F}$ is typeset as horizontal blocks `[F ... F F_N]^T` rather than
  the block-diagonal operator `stackedHorizonStateMatrix`; in lines 625--629, the displayed dual
  indexes `(λ_j, s_{jl})` by constraint row `j`, whereas the exact Mohajerin Esfahani--Kuhn dual
  of `\eqref{eq:new_state_constraints}` uses a shared scalar `lam` and per-sample `s l`
  (see `Errata.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_14595

open MeasureTheory
open scoped ENNReal Matrix

/-! ### 1. Stacked Horizon State Vector and Block-Diagonal Constraint Operator -/

section StackedStateOperator

/-- Index type for the `(N - 1) * nF + nFN` stacked horizon state constraints in Section 4.3
(`\eqref{eq:new_state_constraints}`, line 583): stage constraints `(i, j)` for steps `1, ..., N - 1`
(`Sum.inl (i, j)`) together with terminal constraints `j` at step `N` (`Sum.inr j`). -/
abbrev TightenedStateIdx (N nF nFN : ℕ) : Type := (Fin (N - 1) × Fin nF) ⊕ Fin nFN

/-- Stacked future state trajectory `x_{[1:N]|k} = [x_{1|k}^T, ..., x_{N|k}^T]^T` over steps
`1, ..., N` (`Fin N × Fin nx → ℝ`, Section 4.3, line 593). -/
def stackedHorizonStateVec (N : ℕ) {nx : ℕ} (x : ℕ → Fin nx → ℝ) : Fin N × Fin nx → ℝ :=
  Matrix.stackVec fun i : Fin N ↦ x (i.1 + 1)

/-- Definitional equality for `Papers.arxiv_2211_14595.stackedHorizonStateVec`. -/
theorem stackedHorizonStateVec_def (N : ℕ) {nx : ℕ} (x : ℕ → Fin nx → ℝ) :
    stackedHorizonStateVec N x = Matrix.stackVec fun i : Fin N ↦ x (i.1 + 1) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.stackedHorizonStateVec`. -/
@[simp, grind =]
lemma stackedHorizonStateVec_apply (N : ℕ) {nx : ℕ} (x : ℕ → Fin nx → ℝ) (i : Fin N) (r : Fin nx) :
    stackedHorizonStateVec N x (i, r) = x (i.1 + 1) r := rfl

/-- Block-diagonal state constraint matrix `\tilde{F} = diag(F, ..., F, FN)` acting on the stacked
predicted state vector `x_{[1:N]|k}` over steps `1, ..., N - 1` (`F`) and step `N` (`FN`)
(Section 4.3, lines 585--589). -/
def stackedHorizonStateMatrix (N : ℕ) {nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ) :
    Matrix (TightenedStateIdx N nF nFN) (Fin N × Fin nx) ℝ :=
  Matrix.of fun q col ↦
    match q with
    | Sum.inl (i, j) => if col.1.1 = i.1 then F j col.2 else 0
    | Sum.inr j => if col.1.1 = N - 1 then FN j col.2 else 0

/-- Definitional equality for `Papers.arxiv_2211_14595.stackedHorizonStateMatrix`. -/
theorem stackedHorizonStateMatrix_def (N : ℕ) {nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ) :
    stackedHorizonStateMatrix N F FN =
      Matrix.of fun q col ↦
        match q with
        | Sum.inl (i, j) => if col.1.1 = i.1 then F j col.2 else 0
        | Sum.inr j => if col.1.1 = N - 1 then FN j col.2 else 0 := rfl

/-- Stage block entry evaluation of `Papers.arxiv_2211_14595.stackedHorizonStateMatrix`. -/
@[simp, grind =]
lemma stackedHorizonStateMatrix_inl {N nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ)
    (i : Fin (N - 1)) (j : Fin nF) (t : Fin N) (r : Fin nx) :
    stackedHorizonStateMatrix N F FN (Sum.inl (i, j)) (t, r) =
      if t.1 = i.1 then F j r else 0 := rfl

/-- Terminal block entry evaluation of `Papers.arxiv_2211_14595.stackedHorizonStateMatrix`. -/
@[simp, grind =]
lemma stackedHorizonStateMatrix_inr {N nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ)
    (j : Fin nFN) (t : Fin N) (r : Fin nx) :
    stackedHorizonStateMatrix N F FN (Sum.inr j) (t, r) =
      if t.1 = N - 1 then FN j r else 0 := rfl

/-- Stacked horizon right-hand-side vector `\tilde{f} = [f^T, ..., f^T, fN^T]^T` matching
`stackedHorizonStateMatrix` (Section 4.3, lines 589--593). -/
def stackedHorizonStateRhs {N nF nFN : ℕ} (f : Fin nF → ℝ) (fN : Fin nFN → ℝ) :
    TightenedStateIdx N nF nFN → ℝ :=
  Sum.elim (fun p ↦ f p.2) fN

/-- Definitional equality for `Papers.arxiv_2211_14595.stackedHorizonStateRhs`. -/
theorem stackedHorizonStateRhs_def {N nF nFN : ℕ} (f : Fin nF → ℝ) (fN : Fin nFN → ℝ) :
    stackedHorizonStateRhs f fN = Sum.elim (fun p : Fin (N - 1) × Fin nF ↦ f p.2) fN := rfl

/-- Stage entry evaluation of `Papers.arxiv_2211_14595.stackedHorizonStateRhs`. -/
@[simp, grind =]
lemma stackedHorizonStateRhs_inl {N nF nFN : ℕ} (f : Fin nF → ℝ) (fN : Fin nFN → ℝ)
    (i : Fin (N - 1)) (j : Fin nF) :
    stackedHorizonStateRhs (N := N) (nFN := nFN) f fN (Sum.inl (i, j)) = f j := rfl

/-- Terminal entry evaluation of `Papers.arxiv_2211_14595.stackedHorizonStateRhs`. -/
@[simp, grind =]
lemma stackedHorizonStateRhs_inr {N nF nFN : ℕ} (f : Fin nF → ℝ) (fN : Fin nFN → ℝ)
    (j : Fin nFN) :
    stackedHorizonStateRhs (N := N) (nF := nF) f fN (Sum.inr j) = fN j := rfl

/-- Row `q` of `(\tilde{F} D_x)^T` giving the linear sensitivity of the `q`-th stacked state
constraint with respect to the stacked horizon disturbance `ξ : Fin N × Fin nw → ℝ`
(`I_q^T (\tilde{F} D_x)` in `\eqref{eq:seq_lin_MPC_new}`, line 627). -/
def tightenedStateDualVec (N : ℕ) {nx nw nF nFN : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ) :
    TightenedStateIdx N nF nFN → Fin N × Fin nw → ℝ
  | Sum.inl (i, j) =>
      if hi : i.1 + 1 < N + 1 then stateDualVec Acl D F ⟨i.1 + 1, hi⟩ j else 0
  | Sum.inr j => stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j

/-- Definitional equality for `Papers.arxiv_2211_14595.tightenedStateDualVec`. -/
theorem tightenedStateDualVec_def (N : ℕ) {nx nw nF nFN : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ)
    (q : TightenedStateIdx N nF nFN) :
    tightenedStateDualVec N Acl D F FN q =
      match q with
      | Sum.inl (i, j) =>
          if hi : i.1 + 1 < N + 1 then stateDualVec Acl D F ⟨i.1 + 1, hi⟩ j else 0
      | Sum.inr j => stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j := rfl

/-- Stage row evaluation of `Papers.arxiv_2211_14595.tightenedStateDualVec`. -/
@[simp]
lemma tightenedStateDualVec_inl {N nx nw nF nFN : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ)
    (i : Fin (N - 1)) (j : Fin nF) (hi : i.1 + 1 < N + 1) :
    tightenedStateDualVec N Acl D F FN (Sum.inl (i, j)) =
      stateDualVec Acl D F ⟨i.1 + 1, hi⟩ j := by
  simp only [tightenedStateDualVec]
  split_ifs
  rfl

/-- Terminal row evaluation of `Papers.arxiv_2211_14595.tightenedStateDualVec`. -/
@[simp, grind =]
lemma tightenedStateDualVec_inr {N nx nw nF nFN : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (FN : Matrix (Fin nFN) (Fin nx) ℝ)
    (j : Fin nFN) :
    tightenedStateDualVec N Acl D F FN (Sum.inr j) =
      stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j := rfl

/-- Row `q` of `\tilde{F} z_{[1:N]} - \tilde{f}` giving the nominal state constraint residual
(`I_q^T (\tilde{F} z - \tilde{f})` in `\eqref{eq:seq_lin_MPC_new}`, line 626). -/
def tightenedStateNomOffset (N : ℕ) {nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) : TightenedStateIdx N nF nFN → ℝ
  | Sum.inl (i, j) => (F j) ⬝ᵥ z (i.1 + 1) - f j
  | Sum.inr j => (FN j) ⬝ᵥ z N - fN j

/-- Definitional equality for `Papers.arxiv_2211_14595.tightenedStateNomOffset`. -/
theorem tightenedStateNomOffset_def (N : ℕ) {nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) (q : TightenedStateIdx N nF nFN) :
    tightenedStateNomOffset N F f FN fN z q =
      match q with
      | Sum.inl (i, j) => (F j) ⬝ᵥ z (i.1 + 1) - f j
      | Sum.inr j => (FN j) ⬝ᵥ z N - fN j := rfl

/-- Stage row evaluation of `Papers.arxiv_2211_14595.tightenedStateNomOffset`. -/
@[simp, grind =]
lemma tightenedStateNomOffset_inl {N nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) (i : Fin (N - 1)) (j : Fin nF) :
    tightenedStateNomOffset N F f FN fN z (Sum.inl (i, j)) =
      (F j) ⬝ᵥ z (i.1 + 1) - f j := rfl

/-- Terminal row evaluation of `Papers.arxiv_2211_14595.tightenedStateNomOffset`. -/
@[simp, grind =]
lemma tightenedStateNomOffset_inr {N nx nF nFN : ℕ}
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) (j : Fin nFN) :
    tightenedStateNomOffset N F f FN fN z (Sum.inr j) = (FN j) ⬝ᵥ z N - fN j := rfl

private lemma stackVec_stepDisturbance_eq {N nw : ℕ} (η : Fin N × Fin nw → ℝ) :
    Matrix.stackVec (fun m : Fin N ↦ stepDisturbance η m.1) = η := by
  ext ⟨m, c⟩
  simp

private lemma errorTubeState_stepDisturbance_eq_mulVec {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (η : Fin N × Fin nw → ℝ) {i : ℕ} (hi : i ≤ N) :
    errorTubeState Acl D (stepDisturbance η) i =
      disturbanceStateConvBlock N Acl D ⟨i, Nat.lt_succ_of_le hi⟩ *ᵥ η := by
  rw [errorTubeState_eq_disturbanceStateConvBlock_mulVec N Acl D (stepDisturbance η) hi,
    stackVec_stepDisturbance_eq]

/-- Block-diagonal action `\tilde{F} x_{[1:N]} - \tilde{f}` on stage rows `Sum.inl (i, j)` and
terminal rows `Sum.inr j`. -/
theorem stackedHorizonStateMatrix_mulVec_sub_apply {N nx nF nFN : ℕ} (hN : 0 < N)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (x : ℕ → Fin nx → ℝ) (q : TightenedStateIdx N nF nFN) :
    ((stackedHorizonStateMatrix N F FN *ᵥ stackedHorizonStateVec N x) -
        stackedHorizonStateRhs (N := N) f fN) q =
      match q with
      | Sum.inl (i, j) => (F j) ⬝ᵥ x (i.1 + 1) - f j
      | Sum.inr j => (FN j) ⬝ᵥ x N - fN j := by
  rcases q with ⟨i, j⟩ | j
  · have hiN : i.1 < N := Nat.lt_of_lt_pred i.2
    let t₀ : Fin N := ⟨i.1, hiN⟩
    change (stackedHorizonStateMatrix N F FN *ᵥ stackedHorizonStateVec N x) (Sum.inl (i, j)) -
        stackedHorizonStateRhs f fN (Sum.inl (i, j)) = (F j) ⬝ᵥ x (i.1 + 1) - f j
    rw [stackedHorizonStateRhs_inl, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hsum : (∑ t : Fin N, ∑ r : Fin nx,
        stackedHorizonStateMatrix N F FN (Sum.inl (i, j)) (t, r) *
          stackedHorizonStateVec N x (t, r)) = ∑ r : Fin nx, F j r * x (i.1 + 1) r := by
      rw [Finset.sum_eq_single t₀]
      · simp [t₀]
      · intro t _ ht
        have hne : t.1 ≠ i.1 := fun h ↦ ht (Fin.ext h)
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ t₀))
    rw [hsum]
    rfl
  · let tN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have htN1 : tN.1 + 1 = N := Nat.sub_add_cancel hN
    change (stackedHorizonStateMatrix N F FN *ᵥ stackedHorizonStateVec N x) (Sum.inr j) -
        stackedHorizonStateRhs f fN (Sum.inr j) = (FN j) ⬝ᵥ x N - fN j
    rw [stackedHorizonStateRhs_inr, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hsum : (∑ t : Fin N, ∑ r : Fin nx,
        stackedHorizonStateMatrix N F FN (Sum.inr j) (t, r) *
          stackedHorizonStateVec N x (t, r)) = ∑ r : Fin nx, FN j r * x N r := by
      rw [Finset.sum_eq_single tN]
      · simp [tN, htN1]
      · intro t _ ht
        have hne : t.1 ≠ N - 1 := fun h ↦ ht (Fin.ext h)
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ tN))
    rw [hsum]
    rfl

/-- Affine disturbance decomposition of `(\tilde{F}(z_{[1:N]} + e_{[1:N]}(\eta)) - \tilde{f})_q`
as `tightenedStateDualVec N Acl D F FN q ⬝ᵥ \eta + tightenedStateNomOffset N F f FN fN z q`. -/
theorem stackedHorizonStateMatrix_mulVec_sub_eq {N nx nw nF nFN : ℕ} (hN : 0 < N)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) (η : Fin N × Fin nw → ℝ)
    (q : TightenedStateIdx N nF nFN) :
    ((stackedHorizonStateMatrix N F FN *ᵥ
          stackedHorizonStateVec N (fun k ↦ z k + errorTubeState Acl D (stepDisturbance η) k)) -
        stackedHorizonStateRhs (N := N) f fN) q =
      tightenedStateDualVec N Acl D F FN q ⬝ᵥ η +
        tightenedStateNomOffset N F f FN fN z q := by
  rw [stackedHorizonStateMatrix_mulVec_sub_apply hN]
  rcases q with ⟨i, j⟩ | j <;> dsimp only
  · have hi1 : i.1 + 1 ≤ N := by omega
    have hi2 : i.1 + 1 < N + 1 := Nat.lt_succ_of_le hi1
    rw [errorTubeState_stepDisturbance_eq_mulVec N Acl D η hi1,
      tightenedStateDualVec_inl Acl D F FN i j hi2, tightenedStateNomOffset_inl]
    change (F j) ⬝ᵥ (z (i.1 + 1) + disturbanceStateConvBlock N Acl D ⟨i.1 + 1, hi2⟩ *ᵥ η) - f j =
      stateDualVec Acl D F ⟨i.1 + 1, hi2⟩ j ⬝ᵥ η + ((F j) ⬝ᵥ z (i.1 + 1) - f j)
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change (F j) ⬝ᵥ z (i.1 + 1) + stateDualVec Acl D F ⟨i.1 + 1, hi2⟩ j ⬝ᵥ η - f j =
      stateDualVec Acl D F ⟨i.1 + 1, hi2⟩ j ⬝ᵥ η + ((F j) ⬝ᵥ z (i.1 + 1) - f j)
    ring
  · rw [errorTubeState_stepDisturbance_eq_mulVec N Acl D η le_rfl,
      tightenedStateDualVec_inr, tightenedStateNomOffset_inr]
    change (FN j) ⬝ᵥ (z N + disturbanceStateConvBlock N Acl D ⟨N, Nat.lt_succ_self N⟩ *ᵥ η) -
        fN j = stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j ⬝ᵥ η + ((FN j) ⬝ᵥ z N - fN j)
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change (FN j) ⬝ᵥ z N + stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j ⬝ᵥ η - fN j =
      stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j ⬝ᵥ η + ((FN j) ⬝ᵥ z N - fN j)
    ring

end StackedStateOperator

/-! ### 2. Tightened Pointwise-Max DRMPC Formulation and Conic/LP Reformulation -/

section TightenedReformulation

/-- Tightened distributionally robust tube-based MPC feasibility
(`\eqref{eq:new_state_constraints}`, lines 581--595). -/
def IsTightenedTubeDrmpcFeasible {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hkne : (Finset.univ : Finset (TightenedStateIdx N nF nFN)).Nonempty)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : Prop :=
  let Acl := A + B * K
  let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
  let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
  let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
    Finset.univ.sup' hkne (fun q ↦
      ((stackedHorizonStateMatrix N F FN *ᵥ
          stackedHorizonStateVec N
            (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) k)) -
        stackedHorizonStateRhs (N := N) f fN) q) ∂P
  z 0 = xk ∧
    (∀ i : Fin N, z (i.1 + 1) = A *ᵥ z i.1 + B *ᵥ v i.1 + δ) ∧
    BddAbove (eval '' Pset) ∧
    sSup (eval '' Pset) ≤ 0 ∧
    (∀ i : Fin N, ∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
      G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v i.1) ≤ g)

/-- Definitional equality for `Papers.arxiv_2211_14595.IsTightenedTubeDrmpcFeasible`. -/
theorem isTightenedTubeDrmpcFeasible_def {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hkne : (Finset.univ : Finset (TightenedStateIdx N nF nFN)).Nonempty)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    IsTightenedTubeDrmpcFeasible hkne A B D K δ xk Hw hw ξHat ε F f FN fN G g z v =
      (let Acl := A + B * K
      let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
      let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
      let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
        Finset.univ.sup' hkne (fun q ↦
          ((stackedHorizonStateMatrix N F FN *ᵥ
              stackedHorizonStateVec N
                (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) k)) -
            stackedHorizonStateRhs (N := N) f fN) q) ∂P
      z 0 = xk ∧
        (∀ i : Fin N, z (i.1 + 1) = A *ᵥ z i.1 + B *ᵥ v i.1 + δ) ∧
        BddAbove (eval '' Pset) ∧
        sSup (eval '' Pset) ≤ 0 ∧
        (∀ i : Fin N, ∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
          G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v i.1) ≤ g)) := rfl

/-- Finite-dimensional conic/linear program feasibility predicate for the tightened pointwise-max
state formulation (`\eqref{eq:seq_lin_MPC_new}`, Section 4.3, lines 598--632). -/
def IsTightenedConicDrmpcFeasible {N nx nu nw nh Nk nF nFN nG : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : Prop :=
  let Acl := A + B * K
  z 0 = xk ∧
    (∀ i : Fin N, z (i.1 + 1) = A *ᵥ z i.1 + B *ᵥ v i.1 + δ) ∧
    (∀ (i : Fin N) (j : Fin nG),
      ∃ ξDual : Fin N × Fin nh → ℝ,
        0 ≤ ξDual ∧
        (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec Acl D K G i j ∧
        ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v i.1) j) ∧
    ∃ (lam : ℝ) (s : Fin Nk → ℝ)
        (γ : Fin Nk → TightenedStateIdx N nF nFN → Fin N × Fin nh → ℝ),
      0 ≤ lam ∧
      lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
      ∀ (l : Fin Nk) (q : TightenedStateIdx N nF nFN),
        0 ≤ γ l q ∧
        ((stackedHorizonStateMatrix N F FN *ᵥ
            stackedHorizonStateVec N
              (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (ξHat l)) k)) -
          stackedHorizonStateRhs (N := N) f fN) q +
          γ l q ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
        ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l q -
          tightenedStateDualVec N Acl D F FN q)‖ ≤ lam

/-- Definitional equality for `Papers.arxiv_2211_14595.IsTightenedConicDrmpcFeasible`. -/
theorem isTightenedConicDrmpcFeasible_def {N nx nu nw nh Nk nF nFN nG : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v =
      (let Acl := A + B * K
      z 0 = xk ∧
        (∀ i : Fin N, z (i.1 + 1) = A *ᵥ z i.1 + B *ᵥ v i.1 + δ) ∧
        (∀ (i : Fin N) (j : Fin nG),
          ∃ ξDual : Fin N × Fin nh → ℝ,
            0 ≤ ξDual ∧
            (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec Acl D K G i j ∧
            ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v i.1) j) ∧
        ∃ (lam : ℝ) (s : Fin Nk → ℝ)
            (γ : Fin Nk → TightenedStateIdx N nF nFN → Fin N × Fin nh → ℝ),
          0 ≤ lam ∧
          lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
          ∀ (l : Fin Nk) (q : TightenedStateIdx N nF nFN),
            0 ≤ γ l q ∧
            ((stackedHorizonStateMatrix N F FN *ᵥ
                stackedHorizonStateVec N
                  (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (ξHat l)) k)) -
              stackedHorizonStateRhs (N := N) f fN) q +
              γ l q ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
            ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l q -
              tightenedStateDualVec N Acl D F FN q)‖ ≤ lam) := rfl

/-- **Exact Wasserstein LP dual reformulation of the tightened pointwise-max state constraint**
(Section 4.3, Eqs. `\eqref{eq:new_state_constraints}` and `\eqref{eq:seq_lin_MPC_new}`):
for `Nk ≥ 1` supported samples `ξHat l ∈ horizonDisturbanceSupport N Hw hw` and radius `ε ≥ 0`,
`\sup_{P ∈ B_ε(\hat{P})} E_P [\max_q (\tilde{F} x_{[1:N]} - \tilde{f})_q] ≤ 0` (with upper
boundedness over `B_ε(\hat{P})`) holds if and only if there exist dual variables
`lam ≥ 0`, `s : Fin Nk → ℝ`, and `γ : Fin Nk → TightenedStateIdx N nF nFN → Fin N × Fin nh → ℝ`
solving the finite-dimensional linear constraints. -/
theorem drTightenedStateConstraint_iff_conicDual {N nx nw nh Nk nF nFN : ℕ} (hN : 0 < N)
    [NeZero Nk] (hkne : (Finset.univ : Finset (TightenedStateIdx N nF nFN)).Nonempty)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (z : ℕ → Fin nx → ℝ) :
    (let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
      let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
      let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
        Finset.univ.sup' hkne (fun q ↦
          ((stackedHorizonStateMatrix N F FN *ᵥ
              stackedHorizonStateVec N
                (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) k)) -
            stackedHorizonStateRhs (N := N) f fN) q) ∂P
      BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0) ↔
    ∃ (lam : ℝ) (s : Fin Nk → ℝ)
        (γ : Fin Nk → TightenedStateIdx N nF nFN → Fin N × Fin nh → ℝ),
      0 ≤ lam ∧
      lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
      ∀ (l : Fin Nk) (q : TightenedStateIdx N nF nFN),
        0 ≤ γ l q ∧
        ((stackedHorizonStateMatrix N F FN *ᵥ
            stackedHorizonStateVec N
              (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (ξHat l)) k)) -
          stackedHorizonStateRhs (N := N) f fN) q +
          γ l q ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
        ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l q -
          tightenedStateDualVec N Acl D F FN q)‖ ≤ lam := by
  dsimp only
  let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
  have hwProb : IsWeightVec (uniformSampleWeights Nk) := isWeightVec_uniformSampleWeights Nk
  let a : TightenedStateIdx N nF nFN → Fin N × Fin nw → ℝ :=
    tightenedStateDualVec N Acl D F FN
  let b : TightenedStateIdx N nF nFN → ℝ :=
    tightenedStateNomOffset N F f FN fN z
  have hPset :
      wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε =
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
          (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε := by
    rw [wassersteinAmbiguitySet_eq_chanceConstrained]
    rfl
  have heval :
      (fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
        Finset.univ.sup' hkne (fun q ↦
          ((stackedHorizonStateMatrix N F FN *ᵥ
              stackedHorizonStateVec N
                (fun k ↦ z k + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) k)) -
            stackedHorizonStateRhs (N := N) f fN) q) ∂P) =
      fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
        Finset.univ.sup' hkne (fun q ↦ a q ⬝ᵥ WithLp.ofLp ξ + b q) ∂P := by
    ext P
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    congr 2
    ext q
    exact stackedHorizonStateMatrix_mulVec_sub_eq hN Acl D F f FN fN z (WithLp.ofLp ξ) q
  rw [hPset, heval]
  have hbdd_auto :
      BddAbove ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
        Finset.univ.sup' hkne (fun q ↦ a q ⬝ᵥ WithLp.ofLp ξ + b q) ∂P) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
          (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) := by
    let gFn : PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ) → ℝ :=
      fun ξ ↦ Finset.univ.sup' hkne (fun q ↦ a q ⬝ᵥ WithLp.ofLp ξ + b q)
    let L := Finset.univ.sup fun j ↦ ‖Optimization.piLpDotFunctional 1 (a j)‖₊
    have hClip : LipschitzWith L gFn :=
      Optimization.lipschitzWith_finsetSup_dotProduct (p := (1 : ℝ≥0∞)) hkne a b
    refine Optimization.bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth hwProb hε
      hClip.continuous.measurable (C₁ := |gFn 0|) (C₂ := (L : ℝ)) fun ξ _ ↦ ?_
    have hdist : dist (gFn ξ) (gFn 0) ≤ (L : ℝ) * dist ξ 0 := hClip.dist_le_mul ξ 0
    rw [Real.dist_eq, dist_zero_right] at hdist
    have habs : |gFn ξ| ≤ |gFn ξ - gFn 0| + |gFn 0| := by
      have htri := abs_sub_abs_le_abs_sub (gFn ξ) (gFn 0)
      linarith
    linarith
  have hdual := Optimization.sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff
    (p := 1) (q := ∞) hkne hξ hwProb hε a b 0
  rw [← horizonDisturbanceSupport_def N Hw hw] at hdual
  have hand :
      (BddAbove ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
          Finset.univ.sup' hkne (fun q ↦ a q ⬝ᵥ WithLp.ofLp ξ + b q) ∂P) ''
          ChanceConstrained.wassersteinAmbiguityBall 1
            (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
            (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) ∧
        sSup ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
          Finset.univ.sup' hkne (fun q ↦ a q ⬝ᵥ WithLp.ofLp ξ + b q) ∂P) ''
          ChanceConstrained.wassersteinAmbiguityBall 1
            (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
            (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) ≤ 0) ↔
      sSup ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
          Finset.univ.sup' hkne (fun q ↦ a q ⬝ᵥ WithLp.ofLp ξ + b q) ∂P) ''
          ChanceConstrained.wassersteinAmbiguityBall 1
            (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
            (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) ≤ 0 :=
    and_iff_right hbdd_auto
  rw [hand, hdual]
  refine exists_congr fun lam ↦ exists_congr fun s ↦ exists_congr fun γ ↦
    and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp [uniformSampleWeights_apply, Finset.mul_sum]
  · refine forall₂_congr fun l q ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
    have hsub := stackedHorizonStateMatrix_mulVec_sub_eq hN Acl D F f FN fN z (ξHat l) q
    rw [← hsub]

/-- **Section 4.3 Exact Conic/LP Reformulation** (`\eqref{eq:new_state_constraints}` ↔
`\eqref{eq:seq_lin_MPC_new}`, lines 581--632): for nonempty constraint index set and `Nk ≥ 1`
supported samples, the tightened distributionally robust tube MPC problem is feasible if and only if
its finite-dimensional conic/LP dual is feasible. -/
theorem tightened_conic_reformulation_feasible_iff {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (hkne : (Finset.univ : Finset (TightenedStateIdx N nF nFN)).Nonempty)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    IsTightenedTubeDrmpcFeasible hkne A B D K δ xk Hw hw ξHat ε F f FN fN G g z v ↔
      IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v := by
  have hSupportNe : (horizonDisturbanceSupport N Hw hw).Nonempty := ⟨ξHat 0, hξ 0⟩
  rw [IsTightenedTubeDrmpcFeasible, IsTightenedConicDrmpcFeasible]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hstate := drTightenedStateConstraint_iff_conicDual hN hkne (A + B * K) D Hw hw hξ hε
    F f FN fN z
  dsimp only at hstate
  have hin :
      (∀ i : Fin N, ∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
        G *ᵥ (K *ᵥ errorTubeState (A + B * K) D (stepDisturbance ξ) i.1 + v i.1) ≤ g) ↔
      (∀ (i : Fin N) (j : Fin nG),
        ∃ ξDual : Fin N × Fin nh → ℝ,
          0 ≤ ξDual ∧
          (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec (A + B * K) D K G i j ∧
          ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v i.1) j) :=
    forall_congr' fun i ↦
      worstCaseInputConstraint_iff_dual (A + B * K) D K hSupportNe G g (v i.1) i
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hin.mp h3, hstate.mp ⟨h1, h2⟩⟩,
    fun ⟨h3, h12⟩ ↦ let ⟨h1, h2⟩ := hstate.mpr h12; ⟨h1, h2, hin.mpr h3⟩⟩

end TightenedReformulation

/-! ### 3. Conservativeness via Exchanging Expectation and Pointwise Maximum -/

section ConservativenessComparison

/-- **Exchanging $\mathbb{E}_{\mathbb{P}_k}$ and $\max_j$ (stochastic form, Section 4.3,
line 634)**: every trajectory `(z, v)` feasible for the tightened pointwise-max formulation
`IsTightenedTubeDrmpcFeasible` (`\eqref{eq:new_state_constraints}`) is also feasible for the
per-constraint formulation `IsApproxTubeDrmpcFeasible` (`\eqref{eq:approx_prob}`). -/
theorem tightened_feasible_imp_approx_feasible {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (hkne : (Finset.univ : Finset (TightenedStateIdx N nF nFN)).Nonempty)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hTight :
      IsTightenedTubeDrmpcFeasible hkne A B D K δ xk Hw hw ξHat ε F f FN fN G g z v) :
    IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v := by
  have hConic :
      IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v :=
    (tightened_conic_reformulation_feasible_iff hN hkne A B D K δ xk Hw hw hξ hε
      F f FN fN G g z v).mp hTight
  rw [exact_reformulation_feasible_iff hN A B D K δ xk Hw hw hξ hε F f FN fN G g z v]
  rcases hConic with ⟨hz0, hdyn, hin, lam, s, γ, hlam, hsum, hcon⟩
  refine ⟨hz0, hdyn, hin, fun i j ↦ ?_, fun j ↦ ?_⟩
  · have hi : i.1 + 1 < N + 1 := by omega
    let iSub : Fin (N - 1) := ⟨i.1, by omega⟩
    let q : TightenedStateIdx N nF nFN := Sum.inl (iSub, j)
    refine ⟨lam, s, fun l ↦ γ l q, hlam, hsum, fun l ↦ ?_⟩
    obtain ⟨hγ0, hslack, hnorm⟩ := hcon l q
    have hslack' :
        ((F j) ⬝ᵥ (z (i.1 + 1) +
            disturbanceStateConvBlock N (A + B * K) D ⟨i.1 + 1, hi⟩ *ᵥ ξHat l) - f j) +
          γ l q ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l := by
      have hsub := stackedHorizonStateMatrix_mulVec_sub_eq hN (A + B * K) D F f FN fN z
        (ξHat l) q
      rw [tightenedStateDualVec_inl (A + B * K) D F FN iSub j hi,
        tightenedStateNomOffset_inl] at hsub
      have hsam :
          stateDualVec (A + B * K) D F ⟨i.1 + 1, hi⟩ j ⬝ᵥ ξHat l +
            ((F j) ⬝ᵥ z (i.1 + 1) - f j) =
          (F j) ⬝ᵥ (z (i.1 + 1) +
            disturbanceStateConvBlock N (A + B * K) D ⟨i.1 + 1, hi⟩ *ᵥ ξHat l) - f j := by
        rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change stateDualVec (A + B * K) D F ⟨i.1 + 1, hi⟩ j ⬝ᵥ ξHat l +
            ((F j) ⬝ᵥ z (i.1 + 1) - f j) =
          (F j) ⬝ᵥ z (i.1 + 1) +
            stateDualVec (A + B * K) D F ⟨i.1 + 1, hi⟩ j ⬝ᵥ ξHat l - f j
        ring
      rw [hsub, hsam] at hslack
      exact hslack
    have hnorm' :
        ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l q -
          stateDualVec (A + B * K) D F ⟨i.1 + 1, hi⟩ j)‖ ≤ lam := by
      simpa [q, iSub, tightenedStateDualVec_inl (A + B * K) D F FN iSub j hi] using hnorm
    exact ⟨hγ0, hslack', hnorm'⟩
  · let q : TightenedStateIdx N nF nFN := Sum.inr j
    refine ⟨lam, s, fun l ↦ γ l q, hlam, hsum, fun l ↦ ?_⟩
    obtain ⟨hγ0, hslack, hnorm⟩ := hcon l q
    have hslack' :
        ((FN j) ⬝ᵥ (z N +
            disturbanceStateConvBlock N (A + B * K) D ⟨N, Nat.lt_succ_self N⟩ *ᵥ ξHat l) -
          fN j) + γ l q ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l := by
      have hsub := stackedHorizonStateMatrix_mulVec_sub_eq hN (A + B * K) D F f FN fN z
        (ξHat l) q
      rw [tightenedStateDualVec_inr, tightenedStateNomOffset_inr] at hsub
      have hsam :
          stateDualVec (A + B * K) D FN ⟨N, Nat.lt_succ_self N⟩ j ⬝ᵥ ξHat l +
            ((FN j) ⬝ᵥ z N - fN j) =
          (FN j) ⬝ᵥ (z N +
            disturbanceStateConvBlock N (A + B * K) D ⟨N, Nat.lt_succ_self N⟩ *ᵥ ξHat l) -
          fN j := by
        rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change stateDualVec (A + B * K) D FN ⟨N, Nat.lt_succ_self N⟩ j ⬝ᵥ ξHat l +
            ((FN j) ⬝ᵥ z N - fN j) =
          (FN j) ⬝ᵥ z N +
            stateDualVec (A + B * K) D FN ⟨N, Nat.lt_succ_self N⟩ j ⬝ᵥ ξHat l - fN j
        ring
      rw [hsub, hsam] at hslack
      exact hslack
    exact ⟨hγ0, hslack', hnorm⟩

/-- **Exchanging $\mathbb{E}_{\mathbb{P}_k}$ and $\max_j$ (conic/LP dual form, Section 4.3,
line 634)**: every trajectory `(z, v)` feasible for `IsTightenedConicDrmpcFeasible`
(`\eqref{eq:seq_lin_MPC_new}`) is also feasible for `IsConicTubeDrmpcFeasible`
(`\eqref{eq:seq_lin_MPC}`). -/
theorem tightened_conic_imp_conic_feasible {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (hkne : (Finset.univ : Finset (TightenedStateIdx N nF nFN)).Nonempty)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hTight : IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v) :
    IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g z v := by
  rw [← exact_reformulation_feasible_iff hN A B D K δ xk Hw hw hξ hε F f FN fN G g z v]
  exact tightened_feasible_imp_approx_feasible hN hkne A B D K δ xk Hw hw hξ hε
    F f FN fN G g
    ((tightened_conic_reformulation_feasible_iff hN hkne A B D K δ xk Hw hw hξ hε
      F f FN fN G g z v).mpr hTight)

/-- **Optimal value conservativeness inequality (Section 4.3, line 634)**: because tightening the
state constraints via `\eqref{eq:new_state_constraints}` shrinks the feasible trajectory set, the
infimal objective of `\eqref{eq:seq_lin_MPC}` is less than or equal to that of the tightened conic
program whenever the tightened problem is feasible and the conic objective is bounded below. -/
theorem conic_optVal_le_tightened_optVal {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (hkne : (Finset.univ : Finset (TightenedStateIdx N nF nFN)).Nonempty)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (hneTight : ∃ p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ),
      IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2)
    (hbddConic : BddBelow ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
      tubeConicDetObj N Q R Qf p.1 p.2) ''
      {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2})) :
    sInf ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
        tubeConicDetObj N Q R Qf p.1 p.2) ''
        {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2}) ≤
      sInf ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
        tubeConicDetObj N Q R Qf p.1 p.2) ''
        {p | IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat ε
          F f FN fN G g p.1 p.2}) := by
  obtain ⟨p₀, hp₀⟩ := hneTight
  refine le_csInf ⟨_, ⟨p₀, hp₀, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact csInf_le hbddConic
    ⟨p, tightened_conic_imp_conic_feasible hN hkne A B D K δ xk Hw hw hξ hε
      F f FN fN G g hp, rfl⟩

/-- **Strictness of the Section 4.3 conservativeness gap**: there exist concrete problem data
(`N = 1`, `nx = 1`, `nw = 1`, `Nk = 2`, `nF = 0`, `nFN = 2`, `nG = 1`, `ε = 1 / 2`) for which the
zero control trajectory is strictly feasible for `IsConicTubeDrmpcFeasible`
(`\eqref{eq:seq_lin_MPC}`) yet infeasible for `IsTightenedConicDrmpcFeasible`
(`\eqref{eq:new_state_constraints}`). -/
theorem tightened_strict_gap_witness :
    ∃ (hN : (0 : ℕ) < 1)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (δ xk : Fin 1 → ℝ) (Hw : Matrix (Fin 2) (Fin 1) ℝ) (hw : Fin 2 → ℝ)
      (ξHat : Fin 2 → Fin 1 × Fin 1 → ℝ)
      (F : Matrix (Fin 0) (Fin 1) ℝ) (f : Fin 0 → ℝ)
      (FN : Matrix (Fin 2) (Fin 1) ℝ) (fN : Fin 2 → ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (g : Fin 1 → ℝ)
      (z v : ℕ → Fin 1 → ℝ),
      (∀ l : Fin 2, ξHat l ∈ horizonDisturbanceSupport 1 Hw hw) ∧
      IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat (1 / 2) F f FN fN G g z v ∧
      ¬ IsTightenedConicDrmpcFeasible A B D K δ xk Hw hw ξHat (1 / 2)
        F f FN fN G g z v := by
  have hN : (0 : ℕ) < 1 := Nat.zero_lt_one
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := 0
  let δ : Fin 1 → ℝ := 0
  let xk : Fin 1 → ℝ := 0
  let Hw : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else -1
  let hw : Fin 2 → ℝ := fun _ ↦ 2
  let ξHat : Fin 2 → Fin 1 × Fin 1 → ℝ := fun l _ ↦ if l.1 = 0 then -1 else 1
  have hξ : ∀ l : Fin 2, ξHat l ∈ horizonDisturbanceSupport 1 Hw hw := by
    intro l
    rw [mem_horizonDisturbanceSupport_iff]
    rintro ⟨t, r⟩
    fin_cases l <;> fin_cases t <;> fin_cases r <;>
      simp only [horizonPolyMatrix_apply, horizonPolyRhs_apply, Hw, hw, ξHat, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.isValue] <;> norm_num
  let F : Matrix (Fin 0) (Fin 1) ℝ := ![]
  let f : Fin 0 → ℝ := Fin.elim0
  let FN : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 2 else -2
  let fN : Fin 2 → ℝ := fun _ ↦ 11 / 10
  let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let g : Fin 1 → ℝ := fun _ ↦ 1
  let z : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let v : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  refine ⟨hN, A, B, D, K, δ, xk, Hw, hw, ξHat, F, f, FN, fN, G, g, z, v, hξ, ?_, ?_⟩
  · refine ⟨rfl, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    · ext r; fin_cases r; simp [z, v, A, B, δ]
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · ext ⟨t, r⟩
        fin_cases i; fin_cases j; fin_cases t; fin_cases r
        simp [K, G, Matrix.mulVec, dotProduct]
      · fin_cases i; fin_cases j
        simp [g, G, v, Matrix.mulVec, dotProduct]
    · fin_cases j
      · refine ⟨2, fun l : Fin 2 ↦ if l.1 = 0 then -(31 : ℝ) / 10 else 9 / 10,
          fun _ _ ↦ 0, by norm_num, ?_, fun l ↦ ?_⟩
        · simp only [Fin.sum_univ_two, Fin.isValue]
          norm_num
        · refine ⟨le_rfl, ?_, ?_⟩
          · fin_cases l <;>
              simp [FN, fN, z, D, A, B, K, ξHat, Matrix.mulVec, dotProduct] <;> norm_num
          · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]
            rintro ⟨t, r⟩
            fin_cases t; fin_cases r
            simp [FN, D, A, B, K, Matrix.mulVec, dotProduct]
      · refine ⟨2, fun l : Fin 2 ↦ if l.1 = 0 then (9 : ℝ) / 10 else -(31 : ℝ) / 10,
          fun _ _ ↦ 0, by norm_num, ?_, fun l ↦ ?_⟩
        · simp only [Fin.sum_univ_two, Fin.isValue]
          norm_num
        · refine ⟨le_rfl, ?_, ?_⟩
          · fin_cases l <;>
              simp [FN, fN, z, D, A, B, K, ξHat, Matrix.mulVec, dotProduct] <;> norm_num
          · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]
            rintro ⟨t, r⟩
            fin_cases t; fin_cases r
            simp [FN, D, A, B, K, Matrix.mulVec, dotProduct]
  · rintro ⟨_, _, _, lam, s, γ, hlam, hsum, hcon⟩
    have h0 := (hcon 0 (Sum.inr 1)).2.1
    have h1 := (hcon 1 (Sum.inr 0)).2.1
    have hdot0 : 0 ≤ γ 0 (Sum.inr 1) ⬝ᵥ
        (horizonPolyRhs 1 hw - horizonPolyMatrix 1 Hw *ᵥ ξHat 0) :=
      Finset.sum_nonneg fun q _ ↦
        mul_nonneg ((hcon 0 (Sum.inr 1)).1 q) (sub_nonneg.mpr (hξ 0 q))
    have hdot1 : 0 ≤ γ 1 (Sum.inr 0) ⬝ᵥ
        (horizonPolyRhs 1 hw - horizonPolyMatrix 1 Hw *ᵥ ξHat 1) :=
      Finset.sum_nonneg fun q _ ↦
        mul_nonneg ((hcon 1 (Sum.inr 0)).1 q) (sub_nonneg.mpr (hξ 1 q))
    rw [stackedHorizonStateMatrix_mulVec_sub_apply hN] at h0 h1
    dsimp only at h0 h1
    have h0val : (FN 1) ⬝ᵥ
        (z 1 + errorTubeState (A + B * K) D (stepDisturbance (ξHat 0)) 1) - fN 1 = 9 / 10 := by
      simp [FN, fN, z, D, ξHat, Matrix.mulVec, dotProduct]
      norm_num
    have h1val : (FN 0) ⬝ᵥ
        (z 1 + errorTubeState (A + B * K) D (stepDisturbance (ξHat 1)) 1) - fN 0 = 9 / 10 := by
      simp [FN, fN, z, D, ξHat, Matrix.mulVec, dotProduct]
      norm_num
    rw [h0val] at h0
    rw [h1val] at h1
    simp only [Fin.sum_univ_two, Fin.isValue] at hsum
    linarith [hlam, hdot0, hdot1]

end ConservativenessComparison

end Papers.arxiv_2211_14595
