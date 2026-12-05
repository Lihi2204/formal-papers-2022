module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.StateFeedbackOCP

/-!
# Output-Feedback Difference-Operator Realization and Data-Driven MPC Formulation

Formalizes Subsection 4.1 of Klöppelt, Berberich, Allgöwer, and Müller
(`arXiv:2203.07055v1`), including:

1. **Difference-operator I/O representation and extended-state realization
   (–)**: explicit non-minimal companion state
   `ξ_k = [u_{k-n}; ...; u_{k-1}; y_{k-n}; ...; y_{k-1}]`, exact equivalence between the
   difference-operator recurrence and `(Ã, B̃, C̃, D, Ẽ)`, pre-stabilized feedback
   `u_k = K̃ ξ_k + ν_k`, and cumulated disturbance bounds `δ_k` / `δ̄_k`.
2. **Output-feedback optimal control problem (,
   –)**: decision tuple `(α, σ, ν̄, ȳ)` over horizon
   `L + n`, `n`-step initial and terminal conditions, open-loop tightened input and output
   constraints, and attainment of the minimum
   `J_L^*(ν̄_{[0,n-1]}(t-n), y_{[t-n,t-1]})`.

## Main declarations

- `ExtIdx`, `assembleExtState`, `extStateInputs`, `extStateOutputs`.
- `diffOpOutputStep`, `IsDiffOpTrajectory`, `extCompanionA`, `extCompanionB`, `extCompanionC`,
  `extCompanionE`, `extCompanion_step_eq`.
- `preStabInputOF`, `preStabMatrixOF`, `preStabOutputMatrixOF`, `IsDisturbedExtTrajectory`,
  `cumulatedDisturbanceOF`, `disturbanceBoundOF`, `norm_cumulatedDisturbanceOF_le`,
  `undisturbedExtState`.
- `DecisionOF`, `stageCostOF`, `objectiveOF`, `IsFeasibleOF`, `feasibleSetOF`, `optimalValueOF`,
  `IsOptimalOF`, `exists_optimal_of`.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`), Subsection 4.1:
- , : `diffOpOutputStep`, `IsDiffOpTrajectory`,
  `extCompanionA`, `extCompanionB`, `extCompanionC`, `extCompanionE`, `extCompanion_step_eq`.
- –: `preStabInputOF`, `preStabMatrixOF`,
  `preStabOutputMatrixOF`, `cumulatedDisturbanceOF`, `disturbanceBoundOF`,
  `norm_cumulatedDisturbanceOF_le`.
-  (–): `DecisionOF`,
  `objectiveOF`, `IsFeasibleOF`, `optimalValueOF`, `exists_optimal_of`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix

/-! ### 1. Difference-operator dynamics and extended-state realization -/

section ExtendedStateRealization

/-- Index type `(Fin dim × m) ⊕ (Fin dim × p)` for the extended state
`ξ_k = [u_{k-n}; ...; u_{k-1}; y_{k-n}; ...; y_{k-1}]`. -/
abbrev ExtIdx (dim : ℕ) (m p : Type*) :=
  (Fin dim × m) ⊕ (Fin dim × p)

/-- Assemble the extended state `ξ_k = [uWin; yWin]` from past `dim`-step input and output
windows. -/
def assembleExtState {dim : ℕ} {m p : Type*}
    (uWin : Fin dim → m → ℝ) (yWin : Fin dim → p → ℝ) : ExtIdx dim m p → ℝ :=
  Sum.elim (fun q : Fin dim × m ↦ uWin q.1 q.2) (fun q : Fin dim × p ↦ yWin q.1 q.2)

/-- Definitional expansion of `assembleExtState`. -/
theorem assembleExtState_def {dim : ℕ} {m p : Type*}
    (uWin : Fin dim → m → ℝ) (yWin : Fin dim → p → ℝ) :
    assembleExtState uWin yWin =
      Sum.elim (fun q : Fin dim × m ↦ uWin q.1 q.2) (fun q : Fin dim × p ↦ yWin q.1 q.2) := rfl

/-- Extract the past input window from an extended state vector. -/
def extStateInputs {dim : ℕ} {m p : Type*} (xi : ExtIdx dim m p → ℝ) : Fin dim → m → ℝ :=
  fun j r ↦ xi (Sum.inl (j, r))

/-- Definitional expansion of `extStateInputs`. -/
theorem extStateInputs_def {dim : ℕ} {m p : Type*} (xi : ExtIdx dim m p → ℝ) :
    extStateInputs xi = fun j r ↦ xi (Sum.inl (j, r)) := rfl

/-- Extract the past output window from an extended state vector. -/
def extStateOutputs {dim : ℕ} {m p : Type*} (xi : ExtIdx dim m p → ℝ) : Fin dim → p → ℝ :=
  fun j s ↦ xi (Sum.inr (j, s))

@[simp]
lemma extStateInputs_assembleExtState {dim : ℕ} {m p : Type*}
    (uWin : Fin dim → m → ℝ) (yWin : Fin dim → p → ℝ) :
    extStateInputs (assembleExtState uWin yWin) = uWin := rfl

@[simp]
lemma extStateOutputs_assembleExtState {dim : ℕ} {m p : Type*}
    (uWin : Fin dim → m → ℝ) (yWin : Fin dim → p → ℝ) :
    extStateOutputs (assembleExtState uWin yWin) = yWin := rfl

/-- One-step output evaluation of the difference operator:
`y_k = -∑_{j=0}^{n-1} A_{j+1} y_{k-n+j} + D u_k + ∑_{j=0}^{n-1} B_{j+1} u_{k-n+j} + w̃_k`. -/
def diffOpOutputStep {m p : Type*} [Fintype m] [Fintype p] (dim : ℕ)
    (ACoeff : Fin dim → Matrix p p ℝ) (BCoeff : Fin dim → Matrix p m ℝ) (D : Matrix p m ℝ)
    (uPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (uCurr : m → ℝ) (wTilde : p → ℝ) : p → ℝ :=
  -(∑ j : Fin dim, ACoeff j *ᵥ yPast j) + D *ᵥ uCurr +
    (∑ j : Fin dim, BCoeff j *ᵥ uPast j) + wTilde

/-- Definitional expansion of `diffOpOutputStep`. -/
theorem diffOpOutputStep_def {m p : Type*} [Fintype m] [Fintype p] (dim : ℕ)
    (ACoeff : Fin dim → Matrix p p ℝ) (BCoeff : Fin dim → Matrix p m ℝ) (D : Matrix p m ℝ)
    (uPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (uCurr : m → ℝ) (wTilde : p → ℝ) :
    diffOpOutputStep dim ACoeff BCoeff D uPast yPast uCurr wTilde =
      -(∑ j : Fin dim, ACoeff j *ᵥ yPast j) + D *ᵥ uCurr +
        (∑ j : Fin dim, BCoeff j *ᵥ uPast j) + wTilde := rfl

/-- Trajectory predicate stating that `(u, y)` satisfies the difference operator
 under disturbance sequence `w̃` on `{dim, ..., T - 1}`. -/
def IsDiffOpTrajectory {m p : Type*} [Fintype m] [Fintype p] (dim : ℕ)
    (ACoeff : Fin dim → Matrix p p ℝ) (BCoeff : Fin dim → Matrix p m ℝ) (D : Matrix p m ℝ)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (wTilde : ℕ → p → ℝ) (T : ℕ) : Prop :=
  ∀ k : ℕ, dim ≤ k → k < T →
    y k = diffOpOutputStep dim ACoeff BCoeff D
      (fun j ↦ u (k - dim + j.1)) (fun j ↦ y (k - dim + j.1)) (u k) (wTilde k)

/-- Companion state matrix `Ã` of the non-minimal extended-state realization. -/
def extCompanionA {dim : ℕ} {m p : Type*} [DecidableEq m] [DecidableEq p]
    (ACoeff : Fin dim → Matrix p p ℝ) (BCoeff : Fin dim → Matrix p m ℝ) :
    Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl (j, r), Sum.inl (l, r') =>
      if j.1 + 1 = l.1 ∧ r = r' then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (j, s), Sum.inl (l, r') =>
      if j.1 + 1 = dim then BCoeff l s r' else 0
    | Sum.inr (j, s), Sum.inr (l, s') =>
      if j.1 + 1 < dim then
        if j.1 + 1 = l.1 ∧ s = s' then 1 else 0
      else
        -ACoeff l s s'

/-- Companion input matrix `B̃` of the non-minimal extended-state realization. -/
def extCompanionB {dim : ℕ} {m p : Type*} [DecidableEq m] (D : Matrix p m ℝ) :
    Matrix (ExtIdx dim m p) m ℝ :=
  Matrix.of fun row q ↦
    match row with
    | Sum.inl (j, r) => if j.1 + 1 = dim ∧ r = q then 1 else 0
    | Sum.inr (j, s) => if j.1 + 1 = dim then D s q else 0

/-- Companion output matrix `C̃` of the non-minimal extended-state realization. -/
def extCompanionC {dim : ℕ} {m p : Type*}
    (ACoeff : Fin dim → Matrix p p ℝ) (BCoeff : Fin dim → Matrix p m ℝ) :
    Matrix p (ExtIdx dim m p) ℝ :=
  Matrix.of fun s col ↦
    match col with
    | Sum.inl (l, r) => BCoeff l s r
    | Sum.inr (l, s') => -ACoeff l s s'

/-- Companion disturbance matrix `Ẽ` of the non-minimal extended-state realization. -/
def extCompanionE {dim : ℕ} {m p : Type*} [DecidableEq p] :
    Matrix (ExtIdx dim m p) p ℝ :=
  Matrix.of fun row q ↦
    match row with
    | Sum.inl _ => 0
    | Sum.inr (j, s) => if j.1 + 1 = dim ∧ s = q then 1 else 0

/-- Exact equivalence between one step of the companion realization `(Ã, B̃, C̃, D, Ẽ)` and the
difference operator . -/
theorem extCompanion_step_eq {dim : ℕ} {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (ACoeff : Fin dim → Matrix p p ℝ) (BCoeff : Fin dim → Matrix p m ℝ) (D : Matrix p m ℝ)
    (uWin : Fin dim → m → ℝ) (yWin : Fin dim → p → ℝ) (uCurr : m → ℝ) (wTilde : p → ℝ) :
    let yNext := diffOpOutputStep dim ACoeff BCoeff D uWin yWin uCurr wTilde
    let uWinNext : Fin dim → m → ℝ := fun j ↦
      if hj : j.1 + 1 < dim then uWin ⟨j.1 + 1, hj⟩ else uCurr
    let yWinNext : Fin dim → p → ℝ := fun j ↦
      if hj : j.1 + 1 < dim then yWin ⟨j.1 + 1, hj⟩ else yNext
    extCompanionA ACoeff BCoeff *ᵥ assembleExtState uWin yWin +
        extCompanionB D *ᵥ uCurr + extCompanionE *ᵥ wTilde =
      assembleExtState uWinNext yWinNext ∧
    extCompanionC ACoeff BCoeff *ᵥ assembleExtState uWin yWin + D *ᵥ uCurr + wTilde = yNext := by
  intro yNext uWinNext yWinNext
  constructor
  · ext (⟨j, r⟩ | ⟨j, s⟩)
    · simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        extCompanionA, extCompanionB, extCompanionE, assembleExtState, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hj : j.1 + 1 < dim
      · have hne : ¬ (j.1 + 1 = dim) := by omega
        have hsum :
            (∑ x : Fin dim, ∑ x_1 : m,
              (if j.1 + 1 = x.1 ∧ r = x_1 then (1 : ℝ) else 0) * uWin x x_1) =
            uWin ⟨j.1 + 1, hj⟩ r := by
          rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro r' _ hr'; simp [Ne.symm hr']
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · intro l _ hl
            refine Finset.sum_eq_zero fun r' _ ↦ ?_
            have hl' : j.1 + 1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
            simp [hl']
          · intro hl; exact absurd (Finset.mem_univ _) hl
        have hb0 : (∑ x : m, (if j.1 + 1 = dim ∧ r = x then (1 : ℝ) else 0) * uCurr x) = 0 := by
          simp [hne]
        rw [hsum, hb0]
        simp [uWinNext, hj]
      · have heq : j.1 + 1 = dim := by omega
        have ha0 :
            (∑ x : Fin dim, ∑ x_1 : m,
              (if j.1 + 1 = x.1 ∧ r = x_1 then (1 : ℝ) else 0) * uWin x x_1) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
          have : ¬ (j.1 + 1 = l.1) := by omega
          simp [this]
        have hb :
            (∑ x : m, (if j.1 + 1 = dim ∧ r = x then (1 : ℝ) else 0) * uCurr x) = uCurr r := by
          rw [Finset.sum_eq_single r]
          · simp [heq]
          · intro r' _ hr'; simp [Ne.symm hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [ha0, hb]
        simp [uWinNext, hj]
    · simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        extCompanionA, extCompanionB, extCompanionE, assembleExtState, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr]
      by_cases hj : j.1 + 1 < dim
      · have hne : ¬ (j.1 + 1 = dim) := by omega
        have hsum_y :
            (∑ x : Fin dim, ∑ x_1 : p,
              (if j.1 + 1 < dim then if j.1 + 1 = x.1 ∧ s = x_1 then (1 : ℝ) else 0
               else -ACoeff x s x_1) * yWin x x_1) =
            yWin ⟨j.1 + 1, hj⟩ s := by
          simp only [hj]
          rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
          · rw [Finset.sum_eq_single s]
            · simp
            · intro s' _ hs'; simp [Ne.symm hs']
            · intro hs; exact absurd (Finset.mem_univ s) hs
          · intro l _ hl
            refine Finset.sum_eq_zero fun s' _ ↦ ?_
            have hl' : j.1 + 1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
            simp [hl']
          · intro hl; exact absurd (Finset.mem_univ _) hl
        rw [hsum_y]
        simp [hj, hne, yWinNext]
      · have heq : j.1 + 1 = dim := by omega
        have he :
            (∑ x : p, (if j.1 + 1 = dim ∧ s = x then (1 : ℝ) else 0) * wTilde x) = wTilde s := by
          rw [Finset.sum_eq_single s]
          · simp [heq]
          · intro s' _ hs'; simp [Ne.symm hs']
          · intro hs; exact absurd (Finset.mem_univ s) hs
        have hy_sum :
            (∑ x : Fin dim, ∑ x_1 : p,
              (if j.1 + 1 < dim then if j.1 + 1 = x.1 ∧ s = x_1 then (1 : ℝ) else 0
               else -ACoeff x s x_1) * yWin x x_1) =
            -(∑ x : Fin dim, (ACoeff x *ᵥ yWin x) s) := by
          simp only [hj, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, mulVec, dotProduct]
        rw [he, hy_sum]
        simp only [heq, ↓reduceIte, yWinNext, yNext, diffOpOutputStep]
        simp only [lt_irrefl, ↓reduceDIte, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
          mulVec, dotProduct]
        abel
  · ext s
    simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      extCompanionC, assembleExtState, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      yNext, diffOpOutputStep, Pi.neg_apply, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib]
    abel

end ExtendedStateRealization

/-! ### 2. Pre-stabilized output-feedback dynamics and cumulated disturbances -/

section PreStabOutputFeedback

/-- Pre-stabilized output-feedback control law `u_k = K̃ ξ_k + ν_k`. -/
def preStabInputOF {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) (xi : ExtIdx dim m p → ℝ) (nu : m → ℝ) : m → ℝ :=
  KTilde *ᵥ xi + nu

theorem preStabInputOF_def {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) (xi : ExtIdx dim m p → ℝ) (nu : m → ℝ) :
    preStabInputOF KTilde xi nu = KTilde *ᵥ xi + nu := rfl

/-- Pre-stabilized extended state transition matrix `Ã_K = Ã + B̃ K̃`. -/
def preStabMatrixOF {dim : ℕ} {m p : Type*} [Fintype m]
    (ATilde : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (BTilde : Matrix (ExtIdx dim m p) m ℝ)
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) :
    Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ :=
  ATilde + BTilde * KTilde

theorem preStabMatrixOF_def {dim : ℕ} {m p : Type*} [Fintype m]
    (ATilde : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (BTilde : Matrix (ExtIdx dim m p) m ℝ)
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) :
    preStabMatrixOF ATilde BTilde KTilde = ATilde + BTilde * KTilde := rfl

/-- Pre-stabilized extended output matrix `C̃_K = C̃ + D K̃`. -/
def preStabOutputMatrixOF {dim : ℕ} {m p : Type*} [Fintype m]
    (CTilde : Matrix p (ExtIdx dim m p) ℝ) (D : Matrix p m ℝ)
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) : Matrix p (ExtIdx dim m p) ℝ :=
  CTilde + D * KTilde

theorem preStabOutputMatrixOF_def {dim : ℕ} {m p : Type*} [Fintype m]
    (CTilde : Matrix p (ExtIdx dim m p) ℝ) (D : Matrix p m ℝ)
    (KTilde : Matrix m (ExtIdx dim m p) ℝ) :
    preStabOutputMatrixOF CTilde D KTilde = CTilde + D * KTilde := rfl

/-- Trajectory relation for the pre-stabilized extended output-feedback system
:
`ξ_{k+1} = Ã_K ξ_k + B̃ ν_k + Ẽ w̃_k` and `y_k = C̃_K ξ_k + D ν_k + w̃_k`. -/
def IsDisturbedExtTrajectory {dim : ℕ} {m p : Type*} [Fintype m] [Fintype p]
    (ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (BTilde : Matrix (ExtIdx dim m p) m ℝ)
    (CTildeK : Matrix p (ExtIdx dim m p) ℝ)
    (D : Matrix p m ℝ)
    (ETilde : Matrix (ExtIdx dim m p) p ℝ)
    (xi : ℕ → ExtIdx dim m p → ℝ) (nu : ℕ → m → ℝ)
    (y wTilde : ℕ → p → ℝ) (T : ℕ) : Prop :=
  (∀ k < T, xi (k + 1) = ATildeK *ᵥ xi k + BTilde *ᵥ nu k + ETilde *ᵥ wTilde k) ∧
  (∀ k < T, y k = CTildeK *ᵥ xi k + D *ᵥ nu k + wTilde k)

/-- Cumulated extended-state disturbance `δ_k = ∑_{i=0}^{k-1} Ã_K^{k-1-i} Ẽ w̃_i`. -/
def cumulatedDisturbanceOF {dim : ℕ} {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (ETilde : Matrix (ExtIdx dim m p) p ℝ)
    (wTilde : ℕ → p → ℝ) (k : ℕ) : ExtIdx dim m p → ℝ :=
  ∑ i ∈ Finset.range k, (ATildeK ^ (k - 1 - i)) *ᵥ (ETilde *ᵥ wTilde i)

theorem cumulatedDisturbanceOF_def {dim : ℕ} {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ)
    (ETilde : Matrix (ExtIdx dim m p) p ℝ)
    (wTilde : ℕ → p → ℝ) (k : ℕ) :
    cumulatedDisturbanceOF ATildeK ETilde wTilde k =
      ∑ i ∈ Finset.range k, (ATildeK ^ (k - 1 - i)) *ᵥ (ETilde *ᵥ wTilde i) := rfl

/-- Scalar upper bound `δ̄_k = ∑_{i=0}^{k-1} η_A^{k-1-i} w̃_max`. -/
def disturbanceBoundOF (etaA wTildeMax : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (etaA ^ (k - 1 - i)) * wTildeMax

/-- Definitional expansion of `disturbanceBoundOF`. -/
theorem disturbanceBoundOF_def (etaA wTildeMax : ℝ) (k : ℕ) :
    disturbanceBoundOF etaA wTildeMax k =
      ∑ i ∈ Finset.range k, (etaA ^ (k - 1 - i)) * wTildeMax := rfl

lemma disturbanceBoundOF_nonneg {etaA wTildeMax : ℝ} (heta : 0 ≤ etaA) (hw : 0 ≤ wTildeMax)
    (k : ℕ) : 0 ≤ disturbanceBoundOF etaA wTildeMax k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg heta _) hw

@[simp]
lemma disturbanceBoundOF_zero (etaA wTildeMax : ℝ) :
    disturbanceBoundOF etaA wTildeMax 0 = 0 := by
  simp [disturbanceBoundOF]

lemma disturbanceBoundOF_succ (etaA wTildeMax : ℝ) (k : ℕ) :
    disturbanceBoundOF etaA wTildeMax (k + 1) =
      etaA * disturbanceBoundOF etaA wTildeMax k + wTildeMax := by
  simp only [disturbanceBoundOF, Finset.sum_range_succ, Finset.mul_sum]
  have hlast : etaA ^ (k + 1 - 1 - k) * wTildeMax = wTildeMax := by
    have : k + 1 - 1 - k = 0 := by omega
    rw [this, pow_zero, one_mul]
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
  rw [hexp, pow_succ']
  ring

private lemma maxRowL1Norm_pow_le_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ℕ) :
    Matrix.maxRowL1Norm (M ^ k) ≤ (Matrix.maxRowL1Norm M) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    refine (Matrix.maxRowL1Norm_le_iff _).mpr ⟨zero_le_one, fun i ↦ ?_⟩
    simp only [Matrix.rowL1Norm_def, Matrix.one_apply, Real.norm_eq_abs]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact le_trans (Matrix.maxRowL1Norm_mul_le_of_seminormed M (M ^ k))
      (mul_le_mul_of_nonneg_left ih (Matrix.maxRowL1Norm_nonneg M))

/-- Propagated extended-state disturbance bound `‖δ_k‖_∞ ≤ δ̄_k`. -/
theorem norm_cumulatedDisturbanceOF_le {dim : ℕ} {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {ATildeK : Matrix (ExtIdx dim m p) (ExtIdx dim m p) ℝ}
    {ETilde : Matrix (ExtIdx dim m p) p ℝ}
    {etaA wTildeMax : ℝ}
    (hetaA : Matrix.maxRowL1Norm ATildeK ≤ etaA)
    (hetaE : Matrix.maxRowL1Norm ETilde ≤ 1)
    {wTilde : ℕ → p → ℝ} {k : ℕ}
    (hw : ∀ i < k, inDisturbanceBox wTildeMax (wTilde i)) :
    ‖cumulatedDisturbanceOF ATildeK ETilde wTilde k‖ ≤ disturbanceBoundOF etaA wTildeMax k := by
  have hetaA_nn : 0 ≤ etaA := le_trans (Matrix.maxRowL1Norm_nonneg ATildeK) hetaA
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi ↦ ?_)
  have hik : i < k := Finset.mem_range.mp hi
  have hpow : Matrix.maxRowL1Norm (ATildeK ^ (k - 1 - i)) ≤ etaA ^ (k - 1 - i) :=
    le_trans (maxRowL1Norm_pow_le_local ATildeK (k - 1 - i))
      (pow_le_pow_left₀ (Matrix.maxRowL1Norm_nonneg ATildeK) hetaA _)
  have hEw : ‖ETilde *ᵥ wTilde i‖ ≤ wTildeMax := by
    refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul ETilde (wTilde i)) ?_
    calc
      Matrix.maxRowL1Norm ETilde * ‖wTilde i‖ ≤ 1 * wTildeMax :=
        mul_le_mul hetaE (hw i hik) (norm_nonneg _) zero_le_one
      _ = wTildeMax := one_mul _
  refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _) ?_
  exact mul_le_mul hpow hEw (norm_nonneg _) (pow_nonneg hetaA_nn _)

end PreStabOutputFeedback

/-! ### 3. Output-feedback OCP and existence of minimizers -/

section OutputFeedbackOCP

/-- Decision tuple `(α, σ, ν̄, ȳ)` for the output-feedback OCP with
past initialization horizon `dim` and prediction horizon `L`. -/
abbrev DecisionOF (m p : Type*) (L dim M : ℕ) :=
  (Fin M → ℝ) × (Fin (L + dim) → p → ℝ) × (Fin (L + dim) → m → ℝ) × (Fin (L + dim) → p → ℝ)

/-- Stage cost `‖ν̄_k‖_R^2 + ‖ȳ_k‖_Q^2` in . -/
def stageCostOF {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (nu : m → ℝ) (y : p → ℝ) : ℝ :=
  nu ⬝ᵥ (R *ᵥ nu) + y ⬝ᵥ (Q *ᵥ y)

/-- Definitional expansion of `stageCostOF`. -/
theorem stageCostOF_def {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (nu : m → ℝ) (y : p → ℝ) :
    stageCostOF Q R nu y = nu ⬝ᵥ (R *ᵥ nu) + y ⬝ᵥ (Q *ᵥ y) := rfl

/-- Total objective function `J_L` of the output-feedback OCP. -/
noncomputable def objectiveOF {m p : Type*} [Fintype m] [Fintype p] {L dim M : ℕ}
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (lamAlpha lamSigma wTildeMax : ℝ)
    (z : DecisionOF m p L dim M) : ℝ :=
  (∑ k : Fin L,
    stageCostOF Q R (z.2.2.1 ⟨dim + k.1, by omega⟩) (z.2.2.2 ⟨dim + k.1, by omega⟩)) +
    lamAlpha * wTildeMax * (∑ j : Fin M, (z.1 j) ^ 2) +
    (lamSigma / wTildeMax) * (∑ k : Fin (L + dim), ∑ s : p, (z.2.1 k s) ^ 2)

/-- Definitional expansion of `objectiveOF`. -/
theorem objectiveOF_def {m p : Type*} [Fintype m] [Fintype p] {L dim M : ℕ}
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (lamAlpha lamSigma wTildeMax : ℝ)
    (z : DecisionOF m p L dim M) :
    objectiveOF Q R lamAlpha lamSigma wTildeMax z =
      (∑ k : Fin L,
        stageCostOF Q R (z.2.2.1 ⟨dim + k.1, by omega⟩) (z.2.2.2 ⟨dim + k.1, by omega⟩)) +
        lamAlpha * wTildeMax * (∑ j : Fin M, (z.1 j) ^ 2) +
        (lamSigma / wTildeMax) * (∑ k : Fin (L + dim), ∑ s : p, (z.2.1 k s) ^ 2) := rfl

/-- Feasibility predicate for the output-feedback OCP
(–) given past input/output prefix
`(nuPast, yPast)` and extended state `xi_t`. -/
def IsFeasibleOF {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar wTildeMax uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi_t : ExtIdx dim m p → ℝ)
    (z : DecisionOF m p L dim (N + 1 - (L + dim))) : Prop :=
  (∀ (k : Fin (L + dim)) (r : m),
    (Matrix.colBlockHankel nu_d (L + dim) (N + 1 - (L + dim)) *ᵥ z.1) (k, r) = z.2.2.1 k r) ∧
  (∀ (k : Fin (L + dim)) (s : p),
    (Matrix.colBlockHankel y_d (L + dim) (N + 1 - (L + dim)) *ᵥ z.1) (k, s) =
      z.2.2.2 k s + z.2.1 k s) ∧
  (∀ k : Fin dim,
    z.2.2.1 ⟨k.1, by omega⟩ = nuPast k ∧ z.2.2.2 ⟨k.1, by omega⟩ = yPast k) ∧
  (∀ k : Fin dim,
    z.2.2.1 (Fin.natAdd L k) = 0 ∧ z.2.2.2 (Fin.natAdd L k) = 0) ∧
  (∀ k : Fin (L - dim),
    kTilBar * (etaA ^ k.1) * ‖xi_t‖ +
      kTilBar * (∑ i : Fin k.1,
        (etaA ^ (k.1 - 1 - i.1)) * etaB * ‖z.2.2.1 ⟨dim + i.1, by omega⟩‖) +
      ‖z.2.2.1 ⟨dim + k.1, by omega⟩‖ +
      kTilBar * disturbanceBoundOF etaA wTildeMax k.1 ≤ uMax) ∧
  (∀ k : Fin (L - dim),
    etaC * (etaA ^ k.1) * ‖xi_t‖ +
      etaC * (∑ i : Fin k.1,
        (etaA ^ (k.1 - 1 - i.1)) * etaB * ‖z.2.2.1 ⟨dim + i.1, by omega⟩‖) +
      etaD * ‖z.2.2.1 ⟨dim + k.1, by omega⟩‖ +
      etaC * disturbanceBoundOF etaA wTildeMax k.1 ≤ yMax)

/-- Feasible set of `DecisionOF` tuples for . -/
def feasibleSetOF {m p : Type*} [Fintype m] [Fintype p]
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar wTildeMax uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi_t : ExtIdx dim m p → ℝ) :
    Set (DecisionOF m p L dim (N + 1 - (L + dim))) :=
  {z | IsFeasibleOF nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
    nuPast yPast xi_t z}

/-- Optimal value `J_L^*(ν̄_{[0,n-1]}(t-n), y_{[t-n,t-1]})` of the output-feedback OCP. -/
noncomputable def optimalValueOF {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (lamAlpha lamSigma wTildeMax : ℝ)
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi_t : ExtIdx dim m p → ℝ) : ℝ :=
  sInf (objectiveOF Q R lamAlpha lamSigma wTildeMax ''
    feasibleSetOF nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
      nuPast yPast xi_t)

/-- Predicate stating that `zStar` is an optimal feasible solution to . -/
def IsOptimalOF {m p : Type*} [Fintype m] [Fintype p]
    (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (lamAlpha lamSigma wTildeMax : ℝ)
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi_t : ExtIdx dim m p → ℝ)
    (zStar : DecisionOF m p L dim (N + 1 - (L + dim))) : Prop :=
  IsFeasibleOF nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
    nuPast yPast xi_t zStar ∧
  objectiveOF Q R lamAlpha lamSigma wTildeMax zStar =
    optimalValueOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD kTilBar
      uMax yMax nuPast yPast xi_t

private lemma finsupp_quad_eq_dotProduct_mulVec_of {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    (Finsupp.equivFunOnFinite.symm x).sum
      (fun i xi ↦ (Finsupp.equivFunOnFinite.symm x).sum fun j xj ↦ star xi * Q i j * xj) =
      x ⬝ᵥ (Q *ᵥ x) := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_trivial, Finsupp.equivFunOnFinite_symm_apply_apply]
  ring

private lemma posSemidef_dotProduct_mulVec_nonneg_of {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  classical
  have h := hQ.2 (Finsupp.equivFunOnFinite.symm x)
  rwa [finsupp_quad_eq_dotProduct_mulVec_of] at h

private lemma continuous_finset_sum_of {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have h1 : Continuous (fun a ↦ f i a + ∑ j ∈ s, f j a) :=
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1

lemma objectiveOF_nonneg {m p : Type*} [Fintype m] [Fintype p] {L dim M : ℕ}
    {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {lamAlpha lamSigma wTildeMax : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hla : 0 ≤ lamAlpha) (hls : 0 ≤ lamSigma)
    (hw : 0 < wTildeMax) (z : DecisionOF m p L dim M) :
    0 ≤ objectiveOF Q R lamAlpha lamSigma wTildeMax z := by
  unfold objectiveOF stageCostOF
  have h1 : 0 ≤ ∑ k : Fin L,
      (z.2.2.1 ⟨dim + k.1, by omega⟩ ⬝ᵥ (R *ᵥ z.2.2.1 ⟨dim + k.1, by omega⟩) +
       z.2.2.2 ⟨dim + k.1, by omega⟩ ⬝ᵥ (Q *ᵥ z.2.2.2 ⟨dim + k.1, by omega⟩)) :=
    Finset.sum_nonneg fun k _ ↦
      add_nonneg (posSemidef_dotProduct_mulVec_nonneg_of hR.posSemidef _)
        (posSemidef_dotProduct_mulVec_nonneg_of hQ.posSemidef _)
  have h2 : 0 ≤ lamAlpha * wTildeMax * (∑ j : Fin M, (z.1 j) ^ 2) := by
    have : 0 ≤ ∑ j : Fin M, (z.1 j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have h3 : 0 ≤ (lamSigma / wTildeMax) * (∑ k : Fin (L + dim), ∑ s : p, (z.2.1 k s) ^ 2) := by
    have : 0 ≤ ∑ k : Fin (L + dim), ∑ s : p, (z.2.1 k s) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  linarith

/-- Whenever the output-feedback OCP is feasible (with `Q ≻ 0`, `R ≻ 0`,
`λ_α > 0`, `λ_σ > 0`, `w̃_max > 0`), the infimum `J_L^*` is attained by an optimal feasible
solution. -/
theorem exists_optimal_of {m p : Type*} [Fintype m] [Fintype p]
    {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {lamAlpha lamSigma wTildeMax : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hla : 0 < lamAlpha) (hls : 0 < lamSigma)
    (hw : 0 < wTildeMax)
    (nu_d : ℕ → m → ℝ) (y_d : ℕ → p → ℝ) (N L dim : ℕ)
    (etaA etaB etaC etaD kTilBar uMax yMax : ℝ)
    (nuPast : Fin dim → m → ℝ) (yPast : Fin dim → p → ℝ)
    (xi_t : ExtIdx dim m p → ℝ)
    (hfeas : (feasibleSetOF nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
      nuPast yPast xi_t).Nonempty) :
    ∃ zStar, IsOptimalOF Q R lamAlpha lamSigma wTildeMax nu_d y_d N L dim etaA etaB etaC etaD
      kTilBar uMax yMax nuPast yPast xi_t zStar := by
  classical
  let F := feasibleSetOF nu_d y_d N L dim etaA etaB etaC etaD kTilBar wTildeMax uMax yMax
    nuPast yPast xi_t
  obtain ⟨z₀, hz₀⟩ := hfeas
  let M₀ : ℝ := objectiveOF Q R lamAlpha lamSigma wTildeMax z₀
  let Kset : Set (DecisionOF m p L dim (N + 1 - (L + dim))) :=
    {z ∈ F | objectiveOF Q R lamAlpha lamSigma wTildeMax z ≤ M₀}
  have hobj_cont : Continuous (objectiveOF Q R lamAlpha lamSigma wTildeMax :
      DecisionOF m p L dim (N + 1 - (L + dim)) → ℝ) := by
    unfold objectiveOF stageCostOF
    refine ((continuous_finset_sum_of _ _ fun k _ ↦ ?_).add ?_).add ?_
    · have hnu : Continuous (fun z : DecisionOF m p L dim (N + 1 - (L + dim)) ↦
          z.2.2.1 ⟨dim + k.1, by omega⟩) :=
        (continuous_apply (⟨dim + k.1, by omega⟩ : Fin (L + dim))).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hy : Continuous (fun z : DecisionOF m p L dim (N + 1 - (L + dim)) ↦
          z.2.2.2 ⟨dim + k.1, by omega⟩) :=
        (continuous_apply (⟨dim + k.1, by omega⟩ : Fin (L + dim))).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
      refine Continuous.add ?_ ?_
      · simp only [dotProduct, mulVec]
        refine continuous_finset_sum_of _ _ fun r _ ↦ ((continuous_apply r).comp hnu).mul ?_
        exact continuous_finset_sum_of _ _ fun s _ ↦
          continuous_const.mul ((continuous_apply s).comp hnu)
      · simp only [dotProduct, mulVec]
        refine continuous_finset_sum_of _ _ fun i _ ↦ ((continuous_apply i).comp hy).mul ?_
        exact continuous_finset_sum_of _ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hy)
    · refine continuous_const.mul (continuous_finset_sum_of _ _ fun j _ ↦ ?_)
      exact ((continuous_apply j).comp continuous_fst).pow 2
    · refine continuous_const.mul (continuous_finset_sum_of _ _ fun k _ ↦
        continuous_finset_sum_of _ _ fun s _ ↦ ?_)
      have hsig : Continuous (fun z : DecisionOF m p L dim (N + 1 - (L + dim)) ↦ z.2.1 k) :=
        (continuous_apply k).comp (continuous_fst.comp continuous_snd)
      exact ((continuous_apply s).comp hsig).pow 2
  have hF_closed : IsClosed F := by
    have h1 : IsClosed {z : DecisionOF m p L dim (N + 1 - (L + dim)) |
        ∀ (k : Fin (L + dim)) (r : m),
          (Matrix.colBlockHankel nu_d (L + dim) (N + 1 - (L + dim)) *ᵥ z.1) (k, r) =
            z.2.2.1 k r} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_iInter fun r ↦ isClosed_eq ?_ ?_
      · simp only [mulVec, dotProduct]
        exact continuous_finset_sum_of _ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_fst)
      · exact (continuous_apply r).comp ((continuous_apply k).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have h2 : IsClosed {z : DecisionOF m p L dim (N + 1 - (L + dim)) |
        ∀ (k : Fin (L + dim)) (s : p),
          (Matrix.colBlockHankel y_d (L + dim) (N + 1 - (L + dim)) *ᵥ z.1) (k, s) =
            z.2.2.2 k s + z.2.1 k s} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_iInter fun s ↦ isClosed_eq ?_ ?_
      · simp only [mulVec, dotProduct]
        exact continuous_finset_sum_of _ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_fst)
      · have hy : Continuous (fun z : DecisionOF m p L dim (N + 1 - (L + dim)) ↦ z.2.2.2 k) :=
          (continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
        have hsig : Continuous (fun z : DecisionOF m p L dim (N + 1 - (L + dim)) ↦ z.2.1 k) :=
          (continuous_apply k).comp (continuous_fst.comp continuous_snd)
        exact ((continuous_apply s).comp hy).add ((continuous_apply s).comp hsig)
    have h3 : IsClosed {z : DecisionOF m p L dim (N + 1 - (L + dim)) |
        ∀ k : Fin dim,
          z.2.2.1 ⟨k.1, by omega⟩ = nuPast k ∧ z.2.2.2 ⟨k.1, by omega⟩ = yPast k} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ (isClosed_eq ?_ continuous_const).inter
        (isClosed_eq ?_ continuous_const)
      · exact (continuous_apply (⟨k.1, by omega⟩ : Fin (L + dim))).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      · exact (continuous_apply (⟨k.1, by omega⟩ : Fin (L + dim))).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have h4 : IsClosed {z : DecisionOF m p L dim (N + 1 - (L + dim)) |
        ∀ k : Fin dim,
          z.2.2.1 (Fin.natAdd L k) = 0 ∧ z.2.2.2 (Fin.natAdd L k) = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ (isClosed_eq ?_ continuous_const).inter
        (isClosed_eq ?_ continuous_const)
      · exact (continuous_apply (Fin.natAdd L k)).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      · exact (continuous_apply (Fin.natAdd L k)).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have h5 : IsClosed {z : DecisionOF m p L dim (N + 1 - (L + dim)) |
        ∀ k : Fin (L - dim),
          kTilBar * (etaA ^ k.1) * ‖xi_t‖ +
            kTilBar * (∑ i : Fin k.1,
              (etaA ^ (k.1 - 1 - i.1)) * etaB * ‖z.2.2.1 ⟨dim + i.1, by omega⟩‖) +
            ‖z.2.2.1 ⟨dim + k.1, by omega⟩‖ +
            kTilBar * disturbanceBoundOF etaA wTildeMax k.1 ≤ uMax} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
      refine ((continuous_const.add
        (continuous_const.mul (continuous_finset_sum_of _ _ fun i _ ↦ ?_))).add
        (((continuous_apply (⟨dim + k.1, by omega⟩ : Fin (L + dim))).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).norm)).add continuous_const
      exact continuous_const.mul (((continuous_apply (⟨dim + i.1, by omega⟩ : Fin (L + dim))).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).norm)
    have h6 : IsClosed {z : DecisionOF m p L dim (N + 1 - (L + dim)) |
        ∀ k : Fin (L - dim),
          etaC * (etaA ^ k.1) * ‖xi_t‖ +
            etaC * (∑ i : Fin k.1,
              (etaA ^ (k.1 - 1 - i.1)) * etaB * ‖z.2.2.1 ⟨dim + i.1, by omega⟩‖) +
            etaD * ‖z.2.2.1 ⟨dim + k.1, by omega⟩‖ +
            etaC * disturbanceBoundOF etaA wTildeMax k.1 ≤ yMax} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
      refine ((continuous_const.add
        (continuous_const.mul (continuous_finset_sum_of _ _ fun i _ ↦ ?_))).add
        (continuous_const.mul (((continuous_apply (⟨dim + k.1, by omega⟩ : Fin (L + dim))).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).norm))).add continuous_const
      exact continuous_const.mul (((continuous_apply (⟨dim + i.1, by omega⟩ : Fin (L + dim))).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).norm)
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hK_closed : IsClosed Kset := hF_closed.inter (isClosed_le hobj_cont continuous_const)
  obtain ⟨cQ, hcQ, hQ_lb⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hQ
  obtain ⟨cR, hcR, hR_lb⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hR
  let bPast : ℝ := max (‖nuPast‖) (‖yPast‖)
  have hK_bdd : Bornology.IsBounded Kset := by
    rw [isBounded_iff_forall_norm_le]
    let B : ℝ := max 1 (max bPast (max (Real.sqrt (M₀ / (lamAlpha * wTildeMax)))
      (max (Real.sqrt (M₀ / (lamSigma / wTildeMax)))
        (max (Real.sqrt (M₀ / cR)) (Real.sqrt (M₀ / cQ))))))
    refine ⟨B, fun z hz ↦ ?_⟩
    obtain ⟨hzF, hzM⟩ := hz
    have hM₀_nn : 0 ≤ M₀ := le_trans (objectiveOF_nonneg hQ hR hla.le hls.le hw z) hzM
    have hstage_nn : ∀ k : Fin L, 0 ≤
        stageCostOF Q R (z.2.2.1 ⟨dim + k.1, by omega⟩) (z.2.2.2 ⟨dim + k.1, by omega⟩) :=
      fun k ↦ add_nonneg (posSemidef_dotProduct_mulVec_nonneg_of hR.posSemidef _)
        (posSemidef_dotProduct_mulVec_nonneg_of hQ.posSemidef _)
    have hsum_stage_nn : 0 ≤ ∑ k : Fin L,
        stageCostOF Q R (z.2.2.1 ⟨dim + k.1, by omega⟩) (z.2.2.2 ⟨dim + k.1, by omega⟩) :=
      Finset.sum_nonneg fun k _ ↦ hstage_nn k
    have ha_nn : 0 ≤ lamAlpha * wTildeMax * (∑ j : Fin (N + 1 - (L + dim)), (z.1 j) ^ 2) := by
      have : 0 ≤ ∑ j : Fin (N + 1 - (L + dim)), (z.1 j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    have hs_nn : 0 ≤ (lamSigma / wTildeMax) * (∑ k : Fin (L + dim), ∑ s : p, (z.2.1 k s) ^ 2) := by
      have : 0 ≤ ∑ k : Fin (L + dim), ∑ s : p, (z.2.1 k s) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    have h1_le_B : (1 : ℝ) ≤ B := le_max_left _ _
    have hB_nn : 0 ≤ B := le_trans zero_le_one h1_le_B
    have hz1 : ‖z.1‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro j
      have hsq : (z.1 j) ^ 2 ≤ M₀ / (lamAlpha * wTildeMax) := by
        have h1 : lamAlpha * wTildeMax * (z.1 j) ^ 2 ≤ M₀ := by
          calc
            lamAlpha * wTildeMax * (z.1 j) ^ 2
                ≤ lamAlpha * wTildeMax * (∑ j' : Fin (N + 1 - (L + dim)), (z.1 j') ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (by positivity)
            _ ≤ objectiveOF Q R lamAlpha lamSigma wTildeMax z := by
              unfold objectiveOF
              linarith
            _ ≤ M₀ := hzM
        exact (le_div_iff₀' (mul_pos hla hw)).mpr h1
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact le_trans (Real.sqrt_le_sqrt hsq)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hz2 : ‖z.2.1‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro k
      rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro s
      have hsq : (z.2.1 k s) ^ 2 ≤ M₀ / (lamSigma / wTildeMax) := by
        have h1 : (lamSigma / wTildeMax) * (z.2.1 k s) ^ 2 ≤ M₀ := by
          calc
            (lamSigma / wTildeMax) * (z.2.1 k s) ^ 2
                ≤ (lamSigma / wTildeMax) * (∑ k' : Fin (L + dim), ∑ s' : p, (z.2.1 k' s') ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hls.le hw.le)
              exact le_trans
                (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s))
                (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  (Finset.mem_univ k))
            _ ≤ objectiveOF Q R lamAlpha lamSigma wTildeMax z := by
              unfold objectiveOF
              linarith
            _ ≤ M₀ := hzM
        exact (le_div_iff₀' (div_pos hls hw)).mpr h1
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact le_trans (Real.sqrt_le_sqrt hsq)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hz3 : ‖z.2.2.1‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro k
      by_cases hk : k.1 < dim
      · let k0 : Fin dim := ⟨k.1, hk⟩
        have hkeq : k = (⟨k0.1, Nat.lt_of_lt_of_le hk (Nat.le_add_left dim L)⟩ : Fin (L + dim)) :=
          Fin.ext rfl
        rw [hkeq, (hzF.2.2.1 k0).1]
        exact le_trans (norm_le_pi_norm nuPast k0)
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · let kL : Fin L := ⟨k.1 - dim, by omega⟩
        have hkeq : k = (⟨dim + kL.1, by omega⟩ : Fin (L + dim)) := Fin.ext (by dsimp [kL]; omega)
        rw [hkeq, pi_norm_le_iff_of_nonneg hB_nn]
        intro r
        have hsq : (z.2.2.1 ⟨dim + kL.1, by omega⟩ r) ^ 2 ≤ M₀ / cR := by
          have h1 : cR * (z.2.2.1 ⟨dim + kL.1, by omega⟩ r) ^ 2 ≤ M₀ := by
            calc
              cR * (z.2.2.1 ⟨dim + kL.1, by omega⟩ r) ^ 2
                  ≤ cR * (∑ r' : m, (z.2.2.1 ⟨dim + kL.1, by omega⟩ r') ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)) hcR.le
              _ ≤ z.2.2.1 ⟨dim + kL.1, by omega⟩ ⬝ᵥ
                    (R *ᵥ z.2.2.1 ⟨dim + kL.1, by omega⟩) := hR_lb _
              _ ≤ stageCostOF Q R
                    (z.2.2.1 ⟨dim + kL.1, by omega⟩) (z.2.2.2 ⟨dim + kL.1, by omega⟩) :=
                le_add_of_nonneg_right (posSemidef_dotProduct_mulVec_nonneg_of hQ.posSemidef _)
              _ ≤ ∑ k' : Fin L,
                    stageCostOF Q R (z.2.2.1 ⟨dim + k'.1, by omega⟩)
                      (z.2.2.2 ⟨dim + k'.1, by omega⟩) :=
                Finset.single_le_sum (fun k' _ ↦ hstage_nn k') (Finset.mem_univ kL)
              _ ≤ objectiveOF Q R lamAlpha lamSigma wTildeMax z := by
                unfold objectiveOF
                linarith
              _ ≤ M₀ := hzM
          exact (le_div_iff₀' hcR).mpr h1
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact le_trans (Real.sqrt_le_sqrt hsq)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have hz4 : ‖z.2.2.2‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro k
      by_cases hk : k.1 < dim
      · let k0 : Fin dim := ⟨k.1, hk⟩
        have hkeq : k = (⟨k0.1, Nat.lt_of_lt_of_le hk (Nat.le_add_left dim L)⟩ : Fin (L + dim)) :=
          Fin.ext rfl
        rw [hkeq, (hzF.2.2.1 k0).2]
        exact le_trans (norm_le_pi_norm yPast k0)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · let kL : Fin L := ⟨k.1 - dim, by omega⟩
        have hkeq : k = (⟨dim + kL.1, by omega⟩ : Fin (L + dim)) := Fin.ext (by dsimp [kL]; omega)
        rw [hkeq, pi_norm_le_iff_of_nonneg hB_nn]
        intro s
        have hsq : (z.2.2.2 ⟨dim + kL.1, by omega⟩ s) ^ 2 ≤ M₀ / cQ := by
          have h1 : cQ * (z.2.2.2 ⟨dim + kL.1, by omega⟩ s) ^ 2 ≤ M₀ := by
            calc
              cQ * (z.2.2.2 ⟨dim + kL.1, by omega⟩ s) ^ 2
                  ≤ cQ * (∑ s' : p, (z.2.2.2 ⟨dim + kL.1, by omega⟩ s') ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)) hcQ.le
              _ ≤ z.2.2.2 ⟨dim + kL.1, by omega⟩ ⬝ᵥ
                    (Q *ᵥ z.2.2.2 ⟨dim + kL.1, by omega⟩) := hQ_lb _
              _ ≤ stageCostOF Q R
                    (z.2.2.1 ⟨dim + kL.1, by omega⟩) (z.2.2.2 ⟨dim + kL.1, by omega⟩) :=
                le_add_of_nonneg_left (posSemidef_dotProduct_mulVec_nonneg_of hR.posSemidef _)
              _ ≤ ∑ k' : Fin L,
                    stageCostOF Q R (z.2.2.1 ⟨dim + k'.1, by omega⟩)
                      (z.2.2.2 ⟨dim + k'.1, by omega⟩) :=
                Finset.single_le_sum (fun k' _ ↦ hstage_nn k') (Finset.mem_univ kL)
              _ ≤ objectiveOF Q R lamAlpha lamSigma wTildeMax z := by
                unfold objectiveOF
                linarith
              _ ≤ M₀ := hzM
          exact (le_div_iff₀' hcQ).mpr h1
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact le_trans (Real.sqrt_le_sqrt hsq)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    exact max_le hz1 (max_le hz2 (max_le hz3 hz4))
  have hK_comp : IsCompact Kset := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : Kset.Nonempty := ⟨z₀, hz₀, le_rfl⟩
  obtain ⟨zStar, hzStarK, hzStarMin⟩ := hK_comp.exists_isMinOn hK_ne hobj_cont.continuousOn
  refine ⟨zStar, hzStarK.1, ?_⟩
  have hbdd : BddBelow (objectiveOF Q R lamAlpha lamSigma wTildeMax '' F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact objectiveOF_nonneg hQ hR hla.le hls.le hw z
  have hne_im : (objectiveOF Q R lamAlpha lamSigma wTildeMax '' F).Nonempty :=
    ⟨objectiveOF Q R lamAlpha lamSigma wTildeMax z₀, z₀, hz₀, rfl⟩
  unfold optimalValueOF
  apply le_antisymm
  · refine le_csInf hne_im ?_
    rintro _ ⟨z, hzF, rfl⟩
    by_cases hzM : objectiveOF Q R lamAlpha lamSigma wTildeMax z ≤ M₀
    · exact hzStarMin ⟨hzF, hzM⟩
    · exact le_trans hzStarK.2 (le_of_not_ge hzM)
  · exact csInf_le hbdd ⟨zStar, hzStarK.1, rfl⟩

end OutputFeedbackOCP

end Papers.arxiv_2203_07055
