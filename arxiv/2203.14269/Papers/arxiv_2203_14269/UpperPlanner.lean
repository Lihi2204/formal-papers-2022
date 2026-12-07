module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Koegel, Mohamed Ibrahim, Christian
   Kallies, Rolf Findeisen, "Safe Hierarchical Model Predictive Control and Planning for
   Autonomous Systems", arXiv:2203.14269 (v1), https://arxiv.org/abs/2203.14269v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14269.Formulation

/-!
# Upper-Layer Moving Horizon Reference Planner and Recursive Feasibility

This module formalizes Section 3.1 of `arXiv:2203.14269v1`:

1. **Inter-sample constraint consistency (Assumption 3)**: `IsInterSampleConsistent`, the
   direct polyhedral realization `directInterSampleSet`, and
   `isInterSampleConsistent_directInterSampleSet`.
2. **Terminal positive-invariant sets and terminal control laws (Assumption 4)**:
   `IsTerminalInvariant` and the nominal steady-state construction
   `steadyStateTerminal_isTerminalInvariant`.
3. **Upper-layer moving horizon optimization problem `\mathcal{P}(x(k_p M))`**:
   $\ell_\infty$-norm cost `upperPlanCost`, nonnegativity `upperPlanCost_nonneg`, and full
   constraint feasibility `IsUpperPlanFeasible` (Eqs. (7c)–(7i)).
4. **Inter-sampled reference trajectory**: repaired Eq. (10) `interSampleRef` (`m = 0..j-1` with
   `A^m` instead of the off-by-one `m = 0..j` with `A^{m-1}`), boundary identities
   `interSampleRef_zero`, `interSampleRef_succ`, `interSampleRef_period`, and robust inter-sample
   obstacle avoidance `interSampleRef_state_and_obstacle_safe` (Eq. (11)).
5. **Recursive feasibility of the upper-layer planner (Proposition 1 & Remark 1)**:
   `shiftedPlanState`, `shiftedPlanInput`, `upperPlan_recursive_feasible`,
   and `openLoopPlan_recursive_feasible`.

## Main declarations

- `IsInterSampleConsistent`, `directInterSampleSet`, `isInterSampleConsistent_directInterSampleSet`.
- `IsTerminalInvariant`, `steadyStateTerminal_isTerminalInvariant`.
- `upperPlanCost`, `upperPlanCost_nonneg`, `IsUpperPlanFeasible`, `UpperPlanProblemFeasible`,
  `IsOpenLoopUpperPlanFeasible`.
- `interSampleRef`, `interSampleRef_zero`, `interSampleRef_succ`, `interSampleRef_period`,
  `interSampleRef_state_and_obstacle_safe`.
- `shiftedPlanState`, `shiftedPlanInput`, `upperPlan_recursive_feasible`,
  `openLoopPlan_recursive_feasible`, `openLoopPlan_recursive_feasible_step`,
  `isUpperPlanFeasible_of_isOpenLoopUpperPlanFeasible`.

## Source correspondence

Corresponds to `arXiv:2203.14269v1` (`paper.tex`), Section 3.1:
- Assumption 3, Eqs. (8a)–(8b): `IsInterSampleConsistent`,
  `directInterSampleSet`, `isInterSampleConsistent_directInterSampleSet`.
- Assumption 4, Eqs. (9a)–(9e): `IsTerminalInvariant`,
  `steadyStateTerminal_isTerminalInvariant`.
- Eqs. (7a)–(7i) and unnumbered objective `J_p`: `upperPlanCost`,
  `upperPlanCost_nonneg`, `IsUpperPlanFeasible`, `UpperPlanProblemFeasible`.
- Eqs. (10)–(11): `interSampleRef`,
  `interSampleRef_state_and_obstacle_safe`.
- Proposition 1: `upperPlan_recursive_feasible`.
- Remark 1: `openLoopPlan_recursive_feasible`.

## Formalization Notes

In `arXiv:2203.14269v1`, Section 3.1, Eq. (10) writes
`∑_{m=0}^j A^{m-1} B u_p^\star(k_p | k_p)`, which uses `A^{-1}` at `m = 0` (undefined when `A`
is singular) and shifts the horizon index by one. `interSampleRef` implements the intended
zero-order hold propagation `A^j x_p^\star + (∑_{m=0}^{j-1} A^m B) u_p^\star`.
-/

public section

open Matrix
open scoped Pointwise

namespace Papers.arxiv_2203_14269

section UpperCost

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Upper-layer planning $\ell_\infty$-norm objective `J_p` (Section 3.1, unnumbered):
`‖x_goal - x_p(N)‖_∞ + ∑_{j=0}^{N-1} (α_x ‖x_p(j)‖_∞ + α_u ‖u_p(j)‖_∞)`. -/
def upperPlanCost (x_goal : n → ℝ) (α_x α_u : ℝ) (N : ℕ)
    (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) : ℝ :=
  ‖x_goal - x_p N‖ + ∑ j ∈ Finset.range N, (α_x * ‖x_p j‖ + α_u * ‖u_p j‖)

/-- Definitional expression for `upperPlanCost`. -/
theorem upperPlanCost_def (x_goal : n → ℝ) (α_x α_u : ℝ) (N : ℕ)
    (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) :
    upperPlanCost x_goal α_x α_u N x_p u_p =
      ‖x_goal - x_p N‖ + ∑ j ∈ Finset.range N, (α_x * ‖x_p j‖ + α_u * ‖u_p j‖) := by rfl

/-- Nonnegativity of `upperPlanCost` whenever stage weights `α_x ≥ 0` and `α_u ≥ 0`. -/
theorem upperPlanCost_nonneg {x_goal : n → ℝ} {α_x α_u : ℝ}
    (hαx : 0 ≤ α_x) (hαu : 0 ≤ α_u) (N : ℕ)
    (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) :
    0 ≤ upperPlanCost x_goal α_x α_u N x_p u_p := by
  unfold upperPlanCost
  refine add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact add_nonneg (mul_nonneg hαx (norm_nonneg _)) (mul_nonneg hαu (norm_nonneg _))

end UpperCost

section UpperPlanner

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-! ### 1. Inter-sample constraints (Assumption 3) -/

/-- Inter-sample consistency (Assumption 3): membership `(x_p, u_p) ∈ 𝕀_i` implies that at every
fast intermediate step `1 ≤ ℓ < M`, the nominal state `A^ℓ x_p + (∑_{r=0}^{ℓ-1} A^r B) u_p` lies
in `𝕏_i ⊖ ℤ_i` and its output avoids `𝕆 ⊕ (-C) ℤ_i`. -/
@[expose]
def IsInterSampleConsistent (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Oset : Set (p → ℝ)) (M : ℕ) (mode : OperatingMode n m) (Z : ContractSet n)
    (Iset : Set ((n → ℝ) × (m → ℝ))) : Prop :=
  ∀ x_p u_p, (x_p, u_p) ∈ Iset →
    ∀ l : ℕ, 1 ≤ l → l < M →
      planStateMat A l *ᵥ x_p + planInputMat A B l *ᵥ u_p ∈
          Set.minkowskiSub mode.stateSet Z.set ∧
        C *ᵥ (planStateMat A l *ᵥ x_p + planInputMat A B l *ᵥ u_p) ∉
          Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z.set)

/-- Direct specification of the inter-sample constraint set `𝕀_i` by Eqs. (8a)–(8b). -/
@[expose]
def directInterSampleSet (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Oset : Set (p → ℝ)) (M : ℕ) (mode : OperatingMode n m) (Z : ContractSet n) :
    Set ((n → ℝ) × (m → ℝ)) :=
  {q | ∀ l : ℕ, 1 ≤ l → l < M →
    planStateMat A l *ᵥ q.1 + planInputMat A B l *ᵥ q.2 ∈
        Set.minkowskiSub mode.stateSet Z.set ∧
      C *ᵥ (planStateMat A l *ᵥ q.1 + planInputMat A B l *ᵥ q.2) ∉
        Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z.set)}

omit [Fintype p] in
/-- The direct inter-sample set `directInterSampleSet` satisfies `IsInterSampleConsistent`. -/
theorem isInterSampleConsistent_directInterSampleSet
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Oset : Set (p → ℝ)) (M : ℕ) (mode : OperatingMode n m) (Z : ContractSet n) :
    IsInterSampleConsistent A B C Oset M mode Z (directInterSampleSet A B C Oset M mode Z) := by
  intro _ _ h l hl1 hlM
  have hmem := h l hl1 hlM
  exact ⟨(hmem.1 : _ ∈ Set.minkowskiSub mode.stateSet Z.set), hmem.2⟩

/-! ### 2. Terminal sets and terminal control laws (Assumption 4) -/

/-- Terminal positive invariance and constraint compatibility (Assumption 4) for mode `i`:
every `x_p ∈ 𝕏_i^f` is mapped into `𝕏_i^f` by `A_p x_p + B_p κ_i^f(x_p)` and satisfies the
tightened state, input, inter-sample, and enlarged-obstacle constraints. -/
@[expose]
def IsTerminalInvariant (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (Oset : Set (p → ℝ)) (M : ℕ) (mode : OperatingMode n m)
    (Z : ContractSet n) (Iset : Set ((n → ℝ) × (m → ℝ)))
    (Xf : Set (n → ℝ)) (κf : (n → ℝ) → m → ℝ) : Prop :=
  ∀ x_p ∈ Xf,
    planStateMat A M *ᵥ x_p + planInputMat A B M *ᵥ κf x_p ∈ Xf ∧
    x_p ∈ Set.minkowskiSub mode.stateSet Z.set ∧
    κf x_p ∈ Set.minkowskiSub mode.inputSet ((fun z : n → ℝ ↦ K *ᵥ z) '' Z.set) ∧
    (x_p, κf x_p) ∈ Iset ∧
    C *ᵥ x_p ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z.set)

omit [Fintype p] in
/-- Nominal steady-state construction of a terminal set: any equilibrium
`x_eq = A_p x_eq + B_p u_eq` satisfying the tightened stage, inter-sample, and obstacle
constraints yields a valid singleton terminal set `{x_eq}` with constant terminal control
`fun _ ↦ u_eq`. -/
theorem steadyStateTerminal_isTerminalInvariant
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M : ℕ} {mode : OperatingMode n m}
    {Z : ContractSet n} {Iset : Set ((n → ℝ) × (m → ℝ))}
    {x_eq : n → ℝ} {u_eq : m → ℝ}
    (heq : planStateMat A M *ᵥ x_eq + planInputMat A B M *ᵥ u_eq = x_eq)
    (hx : x_eq ∈ Set.minkowskiSub mode.stateSet Z.set)
    (hu : u_eq ∈ Set.minkowskiSub mode.inputSet ((fun z : n → ℝ ↦ K *ᵥ z) '' Z.set))
    (hisc : (x_eq, u_eq) ∈ Iset)
    (hobs : C *ᵥ x_eq ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' Z.set)) :
    IsTerminalInvariant A B C K Oset M mode Z Iset {x_eq} (fun _ ↦ u_eq) := by
  intro x_p hx_p
  rw [Set.mem_singleton_iff] at hx_p
  subst hx_p
  exact ⟨Set.mem_singleton_iff.mpr heq, hx, hu, hisc, hobs⟩

/-! ### 3. Upper-layer moving horizon planning problem -/

/-- Feasibility of a candidate triple `(i, x_p, u_p)` for the upper-layer moving horizon planning
problem `\mathcal{P}(x_init)` (Eqs. (7c)–(7i)). -/
@[expose]
def IsUpperPlanFeasible {Nw : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (Oset : Set (p → ℝ)) (M N : ℕ)
    (modes : Fin Nw → OperatingMode n m) (Z : Fin Nw → ContractSet n)
    (Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))) (Xf : Fin Nw → Set (n → ℝ))
    (x_init : n → ℝ) (i : Fin Nw) (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) : Prop :=
  x_init - x_p 0 ∈ (Z i).set ∧
  (∀ j < N, x_p (j + 1) = planStateMat A M *ᵥ x_p j + planInputMat A B M *ᵥ u_p j) ∧
  (∀ j < N, x_p j ∈ Set.minkowskiSub (modes i).stateSet (Z i).set) ∧
  (∀ j < N, u_p j ∈ Set.minkowskiSub (modes i).inputSet
    ((fun z : n → ℝ ↦ K *ᵥ z) '' (Z i).set)) ∧
  (∀ j < N, C *ᵥ x_p j ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i).set)) ∧
  (∀ j < N, (x_p j, u_p j) ∈ Iset i) ∧
  x_p N ∈ Xf i

/-- Existence of a feasible operating mode and nominal plan `(i, x_p, u_p)` for
`\mathcal{P}(x_init)`. -/
@[expose]
def UpperPlanProblemFeasible {Nw : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (Oset : Set (p → ℝ)) (M N : ℕ)
    (modes : Fin Nw → OperatingMode n m) (Z : Fin Nw → ContractSet n)
    (Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))) (Xf : Fin Nw → Set (n → ℝ))
    (x_init : n → ℝ) : Prop :=
  ∃ (i : Fin Nw) (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ),
    IsUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_init i x_p u_p

/-- Feasibility of a candidate triple `(i, x_p, u_p)` for the open-loop upper-layer planning
problem without plant feedback (`k_p > 0`, Remark 1), replacing the initial feedback inclusion
`x(k_p M) - x_p(0) ∈ ℤ_i` with the continuity equality `x_p(0) = x_prev_next`. -/
@[expose]
def IsOpenLoopUpperPlanFeasible {Nw : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (K : Matrix m n ℝ) (Oset : Set (p → ℝ)) (M N : ℕ)
    (modes : Fin Nw → OperatingMode n m) (Z : Fin Nw → ContractSet n)
    (Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))) (Xf : Fin Nw → Set (n → ℝ))
    (x_prev_next : n → ℝ) (i : Fin Nw) (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) : Prop :=
  x_p 0 = x_prev_next ∧
  (∀ j < N, x_p (j + 1) = planStateMat A M *ᵥ x_p j + planInputMat A B M *ᵥ u_p j) ∧
  (∀ j < N, x_p j ∈ Set.minkowskiSub (modes i).stateSet (Z i).set) ∧
  (∀ j < N, u_p j ∈ Set.minkowskiSub (modes i).inputSet
    ((fun z : n → ℝ ↦ K *ᵥ z) '' (Z i).set)) ∧
  (∀ j < N, C *ᵥ x_p j ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i).set)) ∧
  (∀ j < N, (x_p j, u_p j) ∈ Iset i) ∧
  x_p N ∈ Xf i

/-! ### 4. Inter-sampled reference trajectory -/

/-- Inter-sampled reference trajectory over one planning interval `j ∈ {0, ..., M}` (repaired
Eq. (10)): `x_ref(j) = A^j x_p(0) + (∑_{r=0}^{j-1} A^r B) u_p(0)`. -/
def interSampleRef (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x_p0 : n → ℝ) (u_p0 : m → ℝ) (j : ℕ) : n → ℝ :=
  planStateMat A j *ᵥ x_p0 + planInputMat A B j *ᵥ u_p0

/-- Definitional expression for `interSampleRef`. -/
theorem interSampleRef_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x_p0 : n → ℝ) (u_p0 : m → ℝ) (j : ℕ) :
    interSampleRef A B x_p0 u_p0 j =
      planStateMat A j *ᵥ x_p0 + planInputMat A B j *ᵥ u_p0 := by rfl

/-- At `j = 0`, `interSampleRef` equals the initial planned state `x_p0`. -/
@[simp, grind =]
lemma interSampleRef_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x_p0 : n → ℝ) (u_p0 : m → ℝ) :
    interSampleRef A B x_p0 u_p0 0 = x_p0 := by
  simp [interSampleRef, planStateMat_zero, planInputMat_zero]

/-- One-step fast-scale propagation of `interSampleRef`. -/
@[simp, grind =]
lemma interSampleRef_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x_p0 : n → ℝ) (u_p0 : m → ℝ) (j : ℕ) :
    interSampleRef A B x_p0 u_p0 (j + 1) =
      A *ᵥ interSampleRef A B x_p0 u_p0 j + B *ᵥ u_p0 := by
  unfold interSampleRef
  rw [← controlTrajectory_const_period, Matrix.controlTrajectory_succ,
    controlTrajectory_const_period]

/-- At `j = M`, `interSampleRef` reaches the next slow-rate planned state
`A_p x_p0 + B_p u_p0`. -/
lemma interSampleRef_period (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x_p0 : n → ℝ) (u_p0 : m → ℝ) (M : ℕ) :
    interSampleRef A B x_p0 u_p0 M =
      planStateMat A M *ᵥ x_p0 + planInputMat A B M *ᵥ u_p0 := by rfl

omit [Fintype p] in
/-- Guaranteed tightened state inclusion and robust obstacle avoidance along the entire
inter-sampled reference `j ∈ {0, ..., M}` (Eq. (11)). -/
theorem interSampleRef_state_and_obstacle_safe {Nw : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M N : ℕ}
    {modes : Fin Nw → OperatingMode n m} {Z : Fin Nw → ContractSet n}
    {Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))} {Xf : Fin Nw → Set (n → ℝ)}
    {κf : Fin Nw → (n → ℝ) → m → ℝ}
    {x_init : n → ℝ} {i : Fin Nw} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ}
    (hN : 0 < N)
    (hisc : IsInterSampleConsistent A B C Oset M (modes i) (Z i) (Iset i))
    (hterm : IsTerminalInvariant A B C K Oset M (modes i) (Z i) (Iset i) (Xf i) (κf i))
    (hfeas : IsUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_init i x_p u_p)
    {j : ℕ} (hj : j ≤ M) :
    interSampleRef A B (x_p 0) (u_p 0) j ∈ Set.minkowskiSub (modes i).stateSet (Z i).set ∧
      C *ᵥ interSampleRef A B (x_p 0) (u_p 0) j ∉
        Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i).set) := by
  rcases hfeas with ⟨_, hdyn, hX, _, hY, hI, hXf⟩
  by_cases hj0 : j = 0
  · subst hj0
    rw [interSampleRef_zero]
    exact ⟨hX 0 hN, hY 0 hN⟩
  · by_cases hjM : j = M
    · subst hjM
      rw [interSampleRef_period, ← hdyn 0 hN]
      by_cases h1N : 1 < N
      · exact ⟨hX 1 h1N, hY 1 h1N⟩
      · have hN1 : N = 1 := by omega
        subst hN1
        obtain ⟨_, hxN, _, _, hyN⟩ := hterm (x_p 1) hXf
        exact ⟨hxN, hyN⟩
    · exact hisc (x_p 0) (u_p 0) (hI 0 hN) j (by omega) (by omega)

/-! ### 5. Recursive feasibility of the upper-layer planner (Proposition 1 & Remark 1) -/

/-- Shifted state sequence for the next planning instant `k_p + 1`, appending one step of the
terminal control law `κ_i^f(x_p(N))` at the end of the horizon. -/
def shiftedPlanState (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M N : ℕ)
    (κf : (n → ℝ) → m → ℝ) (x_p : ℕ → n → ℝ) (j : ℕ) : n → ℝ :=
  if j < N then x_p (j + 1)
  else planStateMat A M *ᵥ x_p N + planInputMat A B M *ᵥ κf (x_p N)

/-- Definitional expression for `shiftedPlanState`. -/
theorem shiftedPlanState_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M N : ℕ)
    (κf : (n → ℝ) → m → ℝ) (x_p : ℕ → n → ℝ) (j : ℕ) :
    shiftedPlanState A B M N κf x_p j =
      if j < N then x_p (j + 1)
      else planStateMat A M *ᵥ x_p N + planInputMat A B M *ᵥ κf (x_p N) := by rfl

/-- Shifted input sequence for the next planning instant `k_p + 1`, appending `κ_i^f(x_p(N))`
at index `N - 1`. -/
def shiftedPlanInput (N : ℕ) (κf : (n → ℝ) → m → ℝ)
    (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) (j : ℕ) : m → ℝ :=
  if j + 1 < N then u_p (j + 1) else κf (x_p N)

omit [Fintype n] [DecidableEq n] [Fintype m] in
/-- Definitional expression for `shiftedPlanInput`. -/
theorem shiftedPlanInput_def (N : ℕ) (κf : (n → ℝ) → m → ℝ)
    (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) (j : ℕ) :
    shiftedPlanInput N κf x_p u_p j =
      if j + 1 < N then u_p (j + 1) else κf (x_p N) := by rfl

omit [Fintype p] in
/-- **Proposition 1: Recursive feasibility of the upper-layer planner.**
Under terminal invariance (Assumption 4) and contract satisfaction `x((k_p + 1) M) - x_p(1) ∈ ℤ_i`,
feasibility of `\mathcal{P}(x(k_p M))` implies feasibility of `\mathcal{P}(x((k_p + 1) M))`
with the same operating mode `i`. -/
theorem upperPlan_recursive_feasible {Nw : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M N : ℕ}
    {modes : Fin Nw → OperatingMode n m} {Z : Fin Nw → ContractSet n}
    {Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))} {Xf : Fin Nw → Set (n → ℝ)}
    {κf : Fin Nw → (n → ℝ) → m → ℝ}
    {x_curr x_next : n → ℝ} {i : Fin Nw} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ}
    (hN : 0 < N)
    (hterm : IsTerminalInvariant A B C K Oset M (modes i) (Z i) (Iset i) (Xf i) (κf i))
    (hfeas : IsUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_curr i x_p u_p)
    (hcontract : SatisfiesContract (Z i) x_next (x_p 1)) :
    IsUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_next i
      (shiftedPlanState A B M N (κf i) x_p) (shiftedPlanInput N (κf i) x_p u_p) := by
  rcases hfeas with ⟨_, hdyn, hX, hU, hY, hI, hXf⟩
  obtain ⟨hf_inv, hf_X, hf_U, hf_I, hf_Y⟩ := hterm (x_p N) hXf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [shiftedPlanState, hN] using hcontract
  · intro j hj
    by_cases hj1 : j + 1 < N
    · simp only [shiftedPlanState, shiftedPlanInput, hj, hj1, ↓reduceIte]
      exact hdyn (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      simp only [shiftedPlanState, shiftedPlanInput, hj, hj1, ↓reduceIte]
      rw [hjN]
  · intro j hj
    simp only [shiftedPlanState, hj, ↓reduceIte]
    by_cases hj1 : j + 1 < N
    · exact hX (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      rwa [hjN]
  · intro j hj
    simp only [shiftedPlanInput]
    by_cases hj1 : j + 1 < N
    · simp only [hj1, ↓reduceIte]
      exact hU (j + 1) hj1
    · simp only [hj1, ↓reduceIte]
      exact hf_U
  · intro j hj
    simp only [shiftedPlanState, hj, ↓reduceIte]
    by_cases hj1 : j + 1 < N
    · exact hY (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      rwa [hjN]
  · intro j hj
    simp only [shiftedPlanState, shiftedPlanInput, hj, ↓reduceIte]
    by_cases hj1 : j + 1 < N
    · simp only [hj1, ↓reduceIte]
      exact hI (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      simp only [hj1, ↓reduceIte]
      rwa [hjN]
  · simp only [shiftedPlanState, lt_irrefl, ↓reduceIte]
    exact hf_inv

omit [Fintype p] in
private theorem openLoopPlan_recursive_feasible_core {Nw : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M N : ℕ}
    {modes : Fin Nw → OperatingMode n m} {Z : Fin Nw → ContractSet n}
    {Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))} {Xf : Fin Nw → Set (n → ℝ)}
    {κf : Fin Nw → (n → ℝ) → m → ℝ}
    {i : Fin Nw} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ}
    (hN : 0 < N)
    (hterm : IsTerminalInvariant A B C K Oset M (modes i) (Z i) (Iset i) (Xf i) (κf i))
    (hdyn : ∀ j < N, x_p (j + 1) = planStateMat A M *ᵥ x_p j + planInputMat A B M *ᵥ u_p j)
    (hX : ∀ j < N, x_p j ∈ Set.minkowskiSub (modes i).stateSet (Z i).set)
    (hU : ∀ j < N, u_p j ∈ Set.minkowskiSub (modes i).inputSet
      ((fun z : n → ℝ ↦ K *ᵥ z) '' (Z i).set))
    (hY : ∀ j < N, C *ᵥ x_p j ∉ Oset + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i).set))
    (hI : ∀ j < N, (x_p j, u_p j) ∈ Iset i)
    (hXf : x_p N ∈ Xf i) :
    IsOpenLoopUpperPlanFeasible A B C K Oset M N modes Z Iset Xf (x_p 1) i
      (shiftedPlanState A B M N (κf i) x_p) (shiftedPlanInput N (κf i) x_p u_p) := by
  obtain ⟨hf_inv, _, hf_U, _, _⟩ := hterm (x_p N) hXf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [shiftedPlanState, hN]
  · intro j hj
    by_cases hj1 : j + 1 < N
    · simp only [shiftedPlanState, shiftedPlanInput, hj, hj1, ↓reduceIte]
      exact hdyn (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      simp only [shiftedPlanState, shiftedPlanInput, hj, hj1, ↓reduceIte]
      rw [hjN]
  · intro j hj
    simp only [shiftedPlanState, hj, ↓reduceIte]
    by_cases hj1 : j + 1 < N
    · exact hX (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      rwa [hjN]
  · intro j hj
    simp only [shiftedPlanInput]
    by_cases hj1 : j + 1 < N
    · simp only [hj1, ↓reduceIte]
      exact hU (j + 1) hj1
    · simp only [hj1, ↓reduceIte]
      exact hf_U
  · intro j hj
    simp only [shiftedPlanState, hj, ↓reduceIte]
    by_cases hj1 : j + 1 < N
    · exact hY (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      rwa [hjN]
  · intro j hj
    simp only [shiftedPlanState, shiftedPlanInput, hj, ↓reduceIte]
    by_cases hj1 : j + 1 < N
    · simp only [hj1, ↓reduceIte]
      exact hI (j + 1) hj1
    · have hjN : j + 1 = N := by omega
      simp only [hj1, ↓reduceIte]
      rwa [hjN]
  · simp only [shiftedPlanState, lt_irrefl, ↓reduceIte]
    exact hf_inv

omit [Fintype p] in
/-- **Remark 1: Open-loop planning without state feedback.**
Replacing the initial state-feedback inclusion `x((k_p + 1) M) - x_p'(0) ∈ ℤ_i` by the exact
nominal continuity condition `x_p'(0) = x_p(1)` (`IsOpenLoopUpperPlanFeasible`) preserves
feasibility of the shifted plan from `k_p = 0` (`IsUpperPlanFeasible`) without requiring plant
state measurements or `0 ∈ ℤ_i`. -/
theorem openLoopPlan_recursive_feasible {Nw : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M N : ℕ}
    {modes : Fin Nw → OperatingMode n m} {Z : Fin Nw → ContractSet n}
    {Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))} {Xf : Fin Nw → Set (n → ℝ)}
    {κf : Fin Nw → (n → ℝ) → m → ℝ}
    {x_curr : n → ℝ} {i : Fin Nw} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ}
    (hN : 0 < N)
    (hterm : IsTerminalInvariant A B C K Oset M (modes i) (Z i) (Iset i) (Xf i) (κf i))
    (hfeas : IsUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_curr i x_p u_p) :
    IsOpenLoopUpperPlanFeasible A B C K Oset M N modes Z Iset Xf (x_p 1) i
      (shiftedPlanState A B M N (κf i) x_p) (shiftedPlanInput N (κf i) x_p u_p) := by
  rcases hfeas with ⟨_, hdyn, hX, hU, hY, hI, hXf⟩
  exact openLoopPlan_recursive_feasible_core hN hterm hdyn hX hU hY hI hXf

omit [Fintype p] in
/-- **Remark 1 (open-loop step):** Recursive feasibility of `IsOpenLoopUpperPlanFeasible` from
step `k_p > 0` to `k_p + 1`. -/
theorem openLoopPlan_recursive_feasible_step {Nw : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M N : ℕ}
    {modes : Fin Nw → OperatingMode n m} {Z : Fin Nw → ContractSet n}
    {Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))} {Xf : Fin Nw → Set (n → ℝ)}
    {κf : Fin Nw → (n → ℝ) → m → ℝ}
    {x_prev_next : n → ℝ} {i : Fin Nw} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ}
    (hN : 0 < N)
    (hterm : IsTerminalInvariant A B C K Oset M (modes i) (Z i) (Iset i) (Xf i) (κf i))
    (hfeas : IsOpenLoopUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_prev_next i x_p u_p) :
    IsOpenLoopUpperPlanFeasible A B C K Oset M N modes Z Iset Xf (x_p 1) i
      (shiftedPlanState A B M N (κf i) x_p) (shiftedPlanInput N (κf i) x_p u_p) := by
  rcases hfeas with ⟨_, hdyn, hX, hU, hY, hI, hXf⟩
  exact openLoopPlan_recursive_feasible_core hN hterm hdyn hX hU hY hI hXf

omit [Fintype p] in
/-- An open-loop feasible plan `IsOpenLoopUpperPlanFeasible` with `x_p(0) = x_prev_next`
satisfies `IsUpperPlanFeasible` at plant state `x_curr` whenever the tracking error satisfies
`SatisfiesContract (Z i) x_curr x_prev_next`. -/
theorem isUpperPlanFeasible_of_isOpenLoopUpperPlanFeasible {Nw : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {Oset : Set (p → ℝ)} {M N : ℕ}
    {modes : Fin Nw → OperatingMode n m} {Z : Fin Nw → ContractSet n}
    {Iset : Fin Nw → Set ((n → ℝ) × (m → ℝ))} {Xf : Fin Nw → Set (n → ℝ)}
    {x_curr x_prev_next : n → ℝ} {i : Fin Nw} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ}
    (hcontract : SatisfiesContract (Z i) x_curr x_prev_next)
    (hopen : IsOpenLoopUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_prev_next i x_p u_p) :
    IsUpperPlanFeasible A B C K Oset M N modes Z Iset Xf x_curr i x_p u_p := by
  rcases hopen with ⟨hx0, hdyn, hX, hU, hY, hI, hXf⟩
  refine ⟨?_, hdyn, hX, hU, hY, hI, hXf⟩
  simpa [hx0] using hcontract

end UpperPlanner

end Papers.arxiv_2203_14269
