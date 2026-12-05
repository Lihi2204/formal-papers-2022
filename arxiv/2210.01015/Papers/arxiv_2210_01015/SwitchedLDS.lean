module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqian Guo, Zhitao Li, "Robust Set
   Stability of Logic Dynamical Systems with respect to Uncertain Switching", arXiv:2210.01015
   (v1), https://arxiv.org/abs/2210.01015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01015.LogicAlgebra
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Switched Logic Dynamical Systems, Reachability, STG, Ratio-One, and LRIS

This module formalizes Section 3.1 and Section 5.2 (Definition 10,
robustly invariant subsets and LRIS) of Yuqian Guo and Zhitao Li, "Robust Set Stability of Logic
Dynamical Systems with respect to Uncertain Switching" (`arXiv:2210.01015v1`):

- **Switched LDS**: `SwitchedLDS n m`, equivalence
  with functional form `SwitchedLDS.ofFunctions`, one-step transition `SwitchedLDS.step`, infinite
  trajectories `SwitchedLDS.traj`, finite-horizon trajectories `SwitchedLDS.trajPrefix`, and
  pigeonhole cycle lemmas (`SwitchedLDS.exists_repeat_of_le`,
  `SwitchedLDS.isReachable_iff_exists_le`, `SwitchedLDS.exists_selfReachable_of_lt`).
- **Robust and uniform robust set stability**:
  `SwitchedLDS.IsRobustlyStable` and `SwitchedLDS.IsUniformlyRobustlyStable`.
- **Reachability, $\boldsymbol\Gamma$, $\mathbf R$, and State Transition Graph (STG)**:
  `SwitchedLDS.IsKStepReachable`, `SwitchedLDS.IsReachable`, `SwitchedLDS.IsSelfReachable`,
  `SwitchedLDS.selfReachableSet` ($\mathcal C_0$), `SwitchedLDS.sumMat` ($\mathbf Q$),
  `SwitchedLDS.gammaMat` ($\boldsymbol\Gamma$), `SwitchedLDS.reachMat` ($\mathbf R$), and the
  directed graph `SwitchedLDS.stg` (`Digraph (LogicState n)`) with path predicate
  `SwitchedLDS.stgHasPath` bridged to `TauCeti.ArrowWalk` and `IsReachable`.
- **Reachable pattern ratio and ratio-one stabilities**: `SwitchedLDS.reachablePatterns`,
  `SwitchedLDS.reachableRatio`, `SwitchedLDS.reachablePatternsSet`,
  `SwitchedLDS.reachableRatioSet`, `SwitchedLDS.IsAsymptoticallyStableRatioOne`, and
  `SwitchedLDS.IsFiniteTimeStableRatioOne`.
- **Robustly invariant subsets and LRIS (Definition 10)**: `SwitchedLDS.IsRobustlyInvariant` and
  `SwitchedLDS.lris` ($I(\mathcal M)$).

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Sections 3.1 & 5.2):
  - `\label{LDS1}`, `\label{LDS-AlgebraicForm1}`: `SwitchedLDS`, `SwitchedLDS.ofFunctions`, `traj`.
  - `\label{Definition3}`, `\label{DefinitionURSS}`: `IsRobustlyStable`,
    `IsUniformlyRobustlyStable`.
  - Definition 5, $\boldsymbol\Gamma$, $\mathbf R$, STG: `IsKStepReachable`, `IsReachable`,
    `IsSelfReachable`, `gammaMat`, `reachMat`, `stg`, `stgHasPath`.
  - `\label{DefinitionRotio}`, `\label{DefinitionFTSRO}`:
    `reachablePatterns`, `reachableRatio`, `reachableRatioSet`, `IsAsymptoticallyStableRatioOne`,
    `IsFiniteTimeStableRatioOne`.
  - Definition 10 (LRIS): `IsRobustlyInvariant`, `lris`.

## Formalization Notes

None in Section 3.1 or Definition 10.
-/

@[expose] public section

open scoped BigOperators Matrix
open Filter TauCeti

namespace Papers.arxiv_2210_01015

/-! ### 1. Switched Logic Dynamical Systems and Trajectories -/

section SwitchedSystem

/-- A discrete-time switched logic dynamical system with `n` states
in `Δ_n` and `m` switching modes governed by structural matrices `L_j ∈ \mathscr L_{n × n}`. -/
@[ext]
structure SwitchedLDS (n m : ℕ) where
  /-- Structural logic matrices `L_j` for each subnetwork `j : Fin m`. -/
  L : Fin m → LogicMatrix n n

/-- Functional-form constructor: given `m` logic transition maps
`f_j : Δ_n → Δ_n`, constructs the corresponding `SwitchedLDS n m`. -/
noncomputable def SwitchedLDS.ofFunctions {n m : ℕ}
    (f : Fin m → LogicState n → LogicState n) : SwitchedLDS n m where
  L j := logicMatrixOfCols fun c ↦ idx (f j (deltaState n c))

/-- One-step state update `x ↦ L_j x` under subnetwork `j : Fin m`. -/
noncomputable def SwitchedLDS.step {n m : ℕ} (sys : SwitchedLDS n m)
    (j : Fin m) (x : LogicState n) : LogicState n :=
  (sys.L j).applyState x

@[simp, grind =]
theorem SwitchedLDS.step_val {n m : ℕ} (sys : SwitchedLDS n m)
    (j : Fin m) (x : LogicState n) :
    (sys.step j x).val = (sys.L j).val * x.val :=
  rfl

@[simp, grind =]
theorem SwitchedLDS.idx_step {n m : ℕ} (sys : SwitchedLDS n m)
    (j : Fin m) (x : LogicState n) :
    idx (sys.step j x) = (sys.L j).colIdx (idx x) :=
  (sys.L j).idx_applyState x

/-- `SwitchedLDS.ofFunctions f` realizes `f j x` at every mode `j` and state `x`. -/
@[simp]
theorem SwitchedLDS.ofFunctions_step {n m : ℕ}
    (f : Fin m → LogicState n → LogicState n) (j : Fin m) (x : LogicState n) :
    (SwitchedLDS.ofFunctions f).step j x = f j x := by
  apply idx_injective n
  simp [SwitchedLDS.step, SwitchedLDS.ofFunctions]

/-- Every algebraic `SwitchedLDS` arises from its functional transition maps. -/
theorem SwitchedLDS.eq_ofFunctions {n m : ℕ} (sys : SwitchedLDS n m) :
    sys = SwitchedLDS.ofFunctions fun j x ↦ sys.step j x := by
  ext j r c
  simp [SwitchedLDS.ofFunctions, SwitchedLDS.step]

/-- Trajectory `x(t; x₀, σ)` of `sys` starting from `x₀ : LogicState n` under switching signal
`σ : ℕ → Fin m`. -/
noncomputable def SwitchedLDS.traj {n m : ℕ} (sys : SwitchedLDS n m) :
    ℕ → LogicState n → (ℕ → Fin m) → LogicState n
  | 0, x₀, _ => x₀
  | t + 1, x₀, σ => sys.step (σ t) (sys.traj t x₀ σ)

@[simp, grind =]
theorem SwitchedLDS.traj_zero {n m : ℕ} (sys : SwitchedLDS n m)
    (x₀ : LogicState n) (σ : ℕ → Fin m) :
    sys.traj 0 x₀ σ = x₀ :=
  rfl

@[simp, grind =]
theorem SwitchedLDS.traj_succ {n m : ℕ} (sys : SwitchedLDS n m)
    (t : ℕ) (x₀ : LogicState n) (σ : ℕ → Fin m) :
    sys.traj (t + 1) x₀ σ = sys.step (σ t) (sys.traj t x₀ σ) :=
  rfl

/-- Semigroup property `x(t₁ + t₂; x₀, σ) = x(t₂; x(t₁; x₀, σ), σ(t₁ + ·))`. -/
theorem SwitchedLDS.traj_add {n m : ℕ} (sys : SwitchedLDS n m)
    (t₁ t₂ : ℕ) (x₀ : LogicState n) (σ : ℕ → Fin m) :
    sys.traj (t₁ + t₂) x₀ σ = sys.traj t₂ (sys.traj t₁ x₀ σ) (fun s ↦ σ (t₁ + s)) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih =>
      rw [← add_assoc, traj_succ, traj_succ, ih]

/-- Finite-prefix invariance: `x(t; x₀, σ)` depends only on `σ s` for `s < t`. -/
theorem SwitchedLDS.traj_congr {n m : ℕ} (sys : SwitchedLDS n m)
    {t : ℕ} {σ₁ σ₂ : ℕ → Fin m} (hσ : ∀ s < t, σ₁ s = σ₂ s) (x₀ : LogicState n) :
    sys.traj t x₀ σ₁ = sys.traj t x₀ σ₂ := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [traj_succ, traj_succ, hσ t (Nat.lt_succ_self t),
        ih (fun s hs ↦ hσ s (Nat.lt_succ_of_lt hs))]

/-- Finite-horizon trajectory `x(k; x₀, σ)` governed by a finite switching pattern
`σ : Fin k → Fin m` in `\mathcal S_{k-1}`. -/
noncomputable def SwitchedLDS.trajPrefix {n m : ℕ} (sys : SwitchedLDS n m) :
    (k : ℕ) → (Fin k → Fin m) → LogicState n → LogicState n
  | 0, _, x₀ => x₀
  | k + 1, σ, x₀ =>
      sys.step (σ (Fin.last k))
        (sys.trajPrefix k (fun s : Fin k ↦ σ s.castSucc) x₀)

@[simp, grind =]
theorem SwitchedLDS.trajPrefix_zero {n m : ℕ} (sys : SwitchedLDS n m)
    (σ : Fin 0 → Fin m) (x₀ : LogicState n) :
    sys.trajPrefix 0 σ x₀ = x₀ :=
  rfl

@[simp, grind =]
theorem SwitchedLDS.trajPrefix_succ {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (σ : Fin (k + 1) → Fin m) (x₀ : LogicState n) :
    sys.trajPrefix (k + 1) σ x₀ =
      sys.step (σ (Fin.last k))
        (sys.trajPrefix k (fun s : Fin k ↦ σ s.castSucc) x₀) :=
  rfl

theorem SwitchedLDS.trajPrefix_snoc {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (σ : Fin k → Fin m) (j : Fin m) (x₀ : LogicState n) :
    sys.trajPrefix (k + 1) (Fin.snoc σ j) x₀ = sys.step j (sys.trajPrefix k σ x₀) := by
  rw [trajPrefix_succ, Fin.snoc_last]
  have hinit : (fun s : Fin k ↦ (Fin.snoc σ j : Fin (k + 1) → Fin m) s.castSucc) = σ := by
    ext s
    simp [Fin.snoc_castSucc]
  rw [hinit]

/-- Restricting an infinite switching signal `σ : ℕ → Fin m` to `Fin k` agrees with
`trajPrefix`. -/
theorem SwitchedLDS.traj_eq_trajPrefix {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ : LogicState n) (σ : ℕ → Fin m) :
    sys.traj k x₀ σ = sys.trajPrefix k (fun s : Fin k ↦ σ s.1) x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [traj_succ, trajPrefix_succ, ih]
      rfl

/-- Extending a finite switching pattern `σ : Fin k → Fin m` to `ℕ → Fin m` (for `0 < m`)
reproduces `trajPrefix k σ x₀` at time `k`. -/
theorem SwitchedLDS.trajPrefix_eq_traj {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (k : ℕ) (σ : Fin k → Fin m) (x₀ : LogicState n) :
    sys.trajPrefix k σ x₀ =
      sys.traj k x₀ (fun t ↦ if h : t < k then σ ⟨t, h⟩ else ⟨0, hm⟩) := by
  rw [sys.traj_eq_trajPrefix]
  congr 1
  ext s
  simp [s.isLt]

/-- Equivalence `(Fin (k + 1) → Fin m) ≃ (Fin k → Fin m) × Fin m` splitting off the last
switching mode. -/
def patternSnocEquiv (k m : ℕ) : (Fin (k + 1) → Fin m) ≃ (Fin k → Fin m) × Fin m where
  toFun τ := (fun s : Fin k ↦ τ s.castSucc, τ (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv τ := by
    ext s
    refine Fin.lastCases ?_ (fun j ↦ ?_) s
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  right_inv p := by
    ext
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

/-- Pigeonhole principle on finite trajectories: if `n ≤ t`, any trajectory segment of length
`t` visits some state at two distinct times `a < b ≤ t`. -/
theorem SwitchedLDS.exists_repeat_of_le {n m : ℕ} (sys : SwitchedLDS n m)
    (x₀ : LogicState n) (σ : ℕ → Fin m) {t : ℕ} (ht : n ≤ t) :
    ∃ a b : ℕ, a < b ∧ b ≤ t ∧ sys.traj a x₀ σ = sys.traj b x₀ σ := by
  let f : Fin (t + 1) → LogicState n := fun s ↦ sys.traj s.1 x₀ σ
  have hcard : Fintype.card (LogicState n) < Fintype.card (Fin (t + 1)) := by
    simp only [card_logicState, Fintype.card_fin]
    omega
  obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  rcases Nat.lt_trichotomy s₁.1 s₂.1 with hlt | heqVal | hgt
  · exact ⟨s₁.1, s₂.1, hlt, Nat.lt_succ_iff.mp s₂.isLt, heq⟩
  · exact False.elim (hne (Fin.ext heqVal))
  · exact ⟨s₂.1, s₁.1, hgt, Nat.lt_succ_iff.mp s₁.isLt, heq.symm⟩

end SwitchedSystem

/-! ### 2. Robust Stability, Uniform Robust Stability, and Reachability -/

section StabilityAndReachability

/-- **Definition 3**: `sys` is robustly stable with respect to `M`
(robustly `M`-stable) if for every `x₀ ∈ Δ_n` and every `σ ∈ \mathcal S`, there exists `T ≥ 1`
such that `x(t; x₀, σ) ∈ M` for all `t > T`. -/
def SwitchedLDS.IsRobustlyStable {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) : Prop :=
  ∀ (x₀ : LogicState n) (σ : ℕ → Fin m),
    ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T < t → sys.traj t x₀ σ ∈ M

/-- **Definition 4**: `sys` is uniformly robustly stable with respect
to `M` (uniformly robustly `M`-stable) if there exists `T ≥ 1` such that for all `x₀ ∈ Δ_n`,
`σ ∈ \mathcal S`, and `t > T`, `x(t; x₀, σ) ∈ M`. -/
def SwitchedLDS.IsUniformlyRobustlyStable {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) : Prop :=
  ∃ T : ℕ, 0 < T ∧ ∀ (x₀ : LogicState n) (σ : ℕ → Fin m) (t : ℕ),
    T < t → sys.traj t x₀ σ ∈ M

/-- Remark 2: uniform robust `M`-stability implies robust `M`-stability. -/
theorem SwitchedLDS.IsUniformlyRobustlyStable.isRobustlyStable {n m : ℕ}
    {sys : SwitchedLDS n m} {M : Set (LogicState n)}
    (h : sys.IsUniformlyRobustlyStable M) : sys.IsRobustlyStable M := by
  obtain ⟨T, hT, hM⟩ := h
  exact fun x₀ σ ↦ ⟨T, hT, fun t ht ↦ hM x₀ σ t ht⟩

/-- **Definition 5**: `x₁` is `k`-step reachable from `x₀` (`k ≥ 1`) if there exists
`σ ∈ \mathcal S_{k-1}` such that `x(k; x₀, σ) = x₁`. -/
def SwitchedLDS.IsKStepReachable {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ x₁ : LogicState n) : Prop :=
  0 < k ∧ ∃ σ : Fin k → Fin m, sys.trajPrefix k σ x₀ = x₁

/-- **Definition 5**: `x₁` is reachable from `x₀` if `x₁` is `k`-step reachable from `x₀` for
some `k ≥ 1`. -/
def SwitchedLDS.IsReachable {n m : ℕ} (sys : SwitchedLDS n m)
    (x₀ x₁ : LogicState n) : Prop :=
  ∃ k : ℕ, sys.IsKStepReachable k x₀ x₁

/-- **Definition 5**: `x₀` is self-reachable if `x₀` is reachable from itself. -/
def SwitchedLDS.IsSelfReachable {n m : ℕ} (sys : SwitchedLDS n m)
    (x₀ : LogicState n) : Prop :=
  sys.IsReachable x₀ x₀

/-- The set `\mathcal C_0` of all self-reachable states of `sys`. -/
def SwitchedLDS.selfReachableSet {n m : ℕ} (sys : SwitchedLDS n m) :
    Set (LogicState n) :=
  {x | sys.IsSelfReachable x}

/-- Transitivity of reachability: if `x₁` is `k₁`-step reachable from `x₀` and `x₂` is
`k₂`-step reachable from `x₁`, then `x₂` is `(k₁ + k₂)`-step reachable from `x₀`. -/
theorem SwitchedLDS.IsKStepReachable.trans {n m : ℕ} {sys : SwitchedLDS n m}
    (hm : 0 < m) {k₁ k₂ : ℕ} {x₀ x₁ x₂ : LogicState n}
    (h₁ : sys.IsKStepReachable k₁ x₀ x₁) (h₂ : sys.IsKStepReachable k₂ x₁ x₂) :
    sys.IsKStepReachable (k₁ + k₂) x₀ x₂ := by
  obtain ⟨hk₁, σ₁, hσ₁⟩ := h₁
  obtain ⟨hk₂, σ₂, hσ₂⟩ := h₂
  let τ : ℕ → Fin m := fun t ↦
    if h1 : t < k₁ then σ₁ ⟨t, h1⟩
    else if h2 : t - k₁ < k₂ then σ₂ ⟨t - k₁, h2⟩
    else ⟨0, hm⟩
  refine ⟨Nat.add_pos_left hk₁ k₂, fun s : Fin (k₁ + k₂) ↦ τ s.1, ?_⟩
  rw [← sys.traj_eq_trajPrefix (k₁ + k₂) x₀ τ, sys.traj_add]
  have hp1 : sys.traj k₁ x₀ τ = x₁ := by
    rw [sys.traj_congr (σ₂ := fun t ↦ if h : t < k₁ then σ₁ ⟨t, h⟩ else ⟨0, hm⟩)
      (fun s hs ↦ by simp [τ, hs]) x₀, ← sys.trajPrefix_eq_traj hm k₁ σ₁ x₀, hσ₁]
  rw [hp1]
  have hp2 : sys.traj k₂ x₁ (fun s ↦ τ (k₁ + s)) = x₂ := by
    rw [sys.traj_congr (σ₂ := fun t ↦ if h : t < k₂ then σ₂ ⟨t, h⟩ else ⟨0, hm⟩)
      (fun s hs ↦ by
        have hnot : ¬ (k₁ + s < k₁) := by omega
        simp [τ, hnot, hs]) x₁, ← sys.trajPrefix_eq_traj hm k₂ σ₂ x₁, hσ₂]
  exact hp2

/-- Transitivity of `SwitchedLDS.IsReachable`. -/
theorem SwitchedLDS.IsReachable.trans {n m : ℕ} {sys : SwitchedLDS n m}
    (hm : 0 < m) {x₀ x₁ x₂ : LogicState n}
    (h₁ : sys.IsReachable x₀ x₁) (h₂ : sys.IsReachable x₁ x₂) :
    sys.IsReachable x₀ x₂ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, hk₁.trans hm hk₂⟩

/-- Every `k`-step reachable transition (`k ≥ 1`) has a witness of length `1 ≤ k' ≤ n`. -/
theorem SwitchedLDS.isReachable_iff_exists_le {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (x₀ x₁ : LogicState n) :
    sys.IsReachable x₀ x₁ ↔ ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ sys.IsKStepReachable k x₀ x₁ := by
  constructor
  · intro hreach
    classical
    let k := Nat.find hreach
    have hk : sys.IsKStepReachable k x₀ x₁ := Nat.find_spec hreach
    refine ⟨k, hk.1, ?_, hk⟩
    by_contra! hgt
    obtain ⟨hk_pos, σ, hσ⟩ := hk
    let τ : ℕ → Fin m := fun t ↦ if h : t < k then σ ⟨t, h⟩ else ⟨0, hm⟩
    have hτ : sys.traj k x₀ τ = x₁ := by
      rw [← sys.trajPrefix_eq_traj hm k σ x₀]
      exact hσ
    let f : Fin k → LogicState n := fun s ↦ sys.traj (s.1 + 1) x₀ τ
    have hcard : Fintype.card (LogicState n) < Fintype.card (Fin k) := by
      simp only [card_logicState, Fintype.card_fin]
      exact hgt
    obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hab : ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ k ∧ sys.traj a x₀ τ = sys.traj b x₀ τ := by
      rcases Nat.lt_trichotomy s₁.1 s₂.1 with hlt | heqVal | hgt'
      · exact ⟨s₁.1 + 1, s₂.1 + 1, Nat.succ_pos _, Nat.add_lt_add_right hlt 1, s₂.isLt, heq⟩
      · exact False.elim (hne (Fin.ext heqVal))
      · exact ⟨s₂.1 + 1, s₁.1 + 1, Nat.succ_pos _, Nat.add_lt_add_right hgt' 1, s₁.isLt, heq.symm⟩
    obtain ⟨a, b, ha1, hab_lt, hbk, hloop⟩ := hab
    let k' := k - (b - a)
    have hk'_pos : 0 < k' := by omega
    have hk'_lt : k' < k := by omega
    let τ' : ℕ → Fin m := fun t ↦ if t < a then τ t else τ (t + (b - a))
    have hsplit : k' = a + (k - b) := by omega
    have htraj' : sys.traj k' x₀ τ' = x₁ := by
      rw [hsplit, sys.traj_add]
      have hpart1 : sys.traj a x₀ τ' = sys.traj a x₀ τ :=
        sys.traj_congr (fun s hs ↦ by simp [τ', hs]) x₀
      rw [hpart1, hloop]
      have hpart2 : sys.traj (k - b) (sys.traj b x₀ τ) (fun s ↦ τ' (a + s)) =
          sys.traj (k - b) (sys.traj b x₀ τ) (fun s ↦ τ (b + s)) := by
        refine sys.traj_congr (fun s _ ↦ ?_) (sys.traj b x₀ τ)
        have hnot : ¬ (a + s < a) := by omega
        have hidx : a + s + (b - a) = b + s := by omega
        simp [τ', hnot, hidx]
      rw [hpart2, ← sys.traj_add, show b + (k - b) = k by omega, hτ]
    have hk' : sys.IsKStepReachable k' x₀ x₁ :=
      ⟨hk'_pos, fun s : Fin k' ↦ τ' s.1, by rw [← sys.traj_eq_trajPrefix]; exact htraj'⟩
    exact Nat.find_min hreach hk'_lt hk'
  · rintro ⟨k, _, _, hk⟩
    exact ⟨k, hk⟩

/-- On any trajectory segment of length `k > n`, there exists a self-reachable state visited at
some time `a < k` from which the terminal state at time `k` is reachable. -/
theorem SwitchedLDS.exists_selfReachable_of_lt {n m : ℕ} (sys : SwitchedLDS n m)
    (x₀ : LogicState n) (σ : ℕ → Fin m) {k : ℕ} (hk : n < k) :
    ∃ z : LogicState n, sys.IsSelfReachable z ∧ sys.IsReachable z (sys.traj k x₀ σ) := by
  obtain ⟨a, b, hab, hbk, heq⟩ := sys.exists_repeat_of_le x₀ σ (Nat.le_pred_of_lt hk)
  have hbk_lt : b < k := Nat.lt_of_le_of_lt hbk (Nat.pred_lt (Nat.ne_zero_of_lt hk))
  refine ⟨sys.traj a x₀ σ, ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩,
    ⟨k - b, Nat.sub_pos_of_lt hbk_lt, ?_⟩⟩
  · refine ⟨fun s : Fin (b - a) ↦ σ (a + s.1), ?_⟩
    rw [← sys.traj_eq_trajPrefix (b - a) (sys.traj a x₀ σ) (fun t ↦ σ (a + t))]
    have hsplit : b = a + (b - a) := by omega
    conv_rhs => rw [heq, hsplit, sys.traj_add]
  · refine ⟨fun s : Fin (k - b) ↦ σ (b + s.1), ?_⟩
    rw [← sys.traj_eq_trajPrefix (k - b) (sys.traj a x₀ σ) (fun t ↦ σ (b + t))]
    have hsplit : k = b + (k - b) := by omega
    conv_rhs => rw [hsplit, sys.traj_add, ← heq]

end StabilityAndReachability

/-! ### 3. Reachability Matrices, STG, and Reachable Pattern Ratios -/

section MatricesAndSTG

/-- Sum matrix `\mathbf Q = L_1 + L_2 + \cdots + L_m = m \boldsymbol\Gamma`. -/
noncomputable def SwitchedLDS.sumMat {n m : ℕ} (sys : SwitchedLDS n m) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin m, (sys.L j).val

theorem SwitchedLDS.sumMat_def {n m : ℕ} (sys : SwitchedLDS n m) :
    sys.sumMat = ∑ j : Fin m, (sys.L j).val :=
  rfl

@[simp, grind =]
theorem SwitchedLDS.sumMat_apply {n m : ℕ} (sys : SwitchedLDS n m) (i j : Fin n) :
    sys.sumMat i j = ∑ s : Fin m, (sys.L s).val i j := by
  simp only [SwitchedLDS.sumMat, Matrix.sum_apply]

/-- Average transition matrix `\boldsymbol\Gamma = \frac{1}{m}(L_1 + \cdots + L_m)`. -/
noncomputable def SwitchedLDS.gammaMat {n m : ℕ} (sys : SwitchedLDS n m) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / (m : ℝ)) • sys.sumMat

theorem SwitchedLDS.gammaMat_def {n m : ℕ} (sys : SwitchedLDS n m) :
    sys.gammaMat = (1 / (m : ℝ)) • sys.sumMat :=
  rfl

@[simp, grind =]
theorem SwitchedLDS.gammaMat_apply {n m : ℕ} (sys : SwitchedLDS n m) (i j : Fin n) :
    sys.gammaMat i j = (1 / (m : ℝ)) * sys.sumMat i j := by
  simp only [SwitchedLDS.gammaMat, Matrix.smul_apply, smul_eq_mul]

/-- Reachability matrix `\mathbf R = \boldsymbol\Gamma + \boldsymbol\Gamma^2 + \cdots +
\boldsymbol\Gamma^n`. -/
noncomputable def SwitchedLDS.reachMat {n m : ℕ} (sys : SwitchedLDS n m) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin n, sys.gammaMat ^ (k.1 + 1)

theorem SwitchedLDS.reachMat_def {n m : ℕ} (sys : SwitchedLDS n m) :
    sys.reachMat = ∑ k : Fin n, sys.gammaMat ^ (k.1 + 1) :=
  rfl

@[simp, grind =]
theorem SwitchedLDS.reachMat_apply {n m : ℕ} (sys : SwitchedLDS n m) (i j : Fin n) :
    sys.reachMat i j = ∑ k : Fin n, (sys.gammaMat ^ (k.1 + 1)) i j := by
  simp only [SwitchedLDS.reachMat, Matrix.sum_apply]

/-- Relation `\mathbf Q = m \boldsymbol\Gamma` when `0 < m`. -/
theorem SwitchedLDS.sumMat_eq_smul_gammaMat {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) :
    sys.sumMat = (m : ℝ) • sys.gammaMat := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [SwitchedLDS.gammaMat, smul_smul, mul_one_div_cancel hm0, one_smul]

/-- Entrywise nonnegativity of `\mathbf Q^k` for every `k : ℕ`. -/
theorem SwitchedLDS.sumMat_pow_nonneg {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (i j : Fin n) :
    0 ≤ (sys.sumMat ^ k) i j := by
  induction k generalizing i j with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ?_ (ih r j)
      simp only [SwitchedLDS.sumMat, Matrix.sum_apply, LogicMatrix.val_apply]
      exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> norm_num

/-- Power scaling formula `\boldsymbol\Gamma^k = \frac{1}{m^k} \mathbf Q^k`. -/
theorem SwitchedLDS.gammaMat_pow_eq_smul_sumMat_pow {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) :
    sys.gammaMat ^ k = (1 / (m : ℝ) ^ k) • (sys.sumMat ^ k) := by
  rw [SwitchedLDS.gammaMat, smul_pow, one_div, inv_pow, one_div]

theorem SwitchedLDS.gammaMat_pow_nonneg {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (i j : Fin n) :
    0 ≤ (sys.gammaMat ^ k) i j := by
  rw [sys.gammaMat_pow_eq_smul_sumMat_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (sys.sumMat_pow_nonneg k i j)

theorem SwitchedLDS.reachMat_nonneg {n m : ℕ} (sys : SwitchedLDS n m)
    (i j : Fin n) :
    0 ≤ sys.reachMat i j := by
  rw [SwitchedLDS.reachMat, Matrix.sum_apply]
  exact Finset.sum_nonneg fun k _ ↦ sys.gammaMat_pow_nonneg (k.1 + 1) i j

/-- **Definition 6**: the set `\mathcal S_{k-1}(x_0, x_1)` of
`k`-step reachable switching patterns from `x_0` to `x_1`. -/
noncomputable def SwitchedLDS.reachablePatterns {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ x₁ : LogicState n) : Finset (Fin k → Fin m) :=
  Finset.univ.filter fun σ ↦ sys.trajPrefix k σ x₀ = x₁

@[simp]
theorem SwitchedLDS.mem_reachablePatterns_iff {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ x₁ : LogicState n) (σ : Fin k → Fin m) :
    σ ∈ sys.reachablePatterns k x₀ x₁ ↔ sys.trajPrefix k σ x₀ = x₁ := by
  simp [SwitchedLDS.reachablePatterns]

/-- **Definition 6**: the `k`-step reachable pattern ratio
`\boldsymbol\gamma_k(x_0, x_1) = |\mathcal S_{k-1}(x_0, x_1)| / |\mathcal S_{k-1}|`. -/
noncomputable def SwitchedLDS.reachableRatio {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ x₁ : LogicState n) : ℝ :=
  ((sys.reachablePatterns k x₀ x₁).card : ℝ) / ((m ^ k : ℕ) : ℝ)

/-- **Definition 6**: the set `\mathcal S_{k-1}(x_0, \mathcal M)` of
`k`-step switching patterns steering `x_0` into `M`. -/
noncomputable def SwitchedLDS.reachablePatternsSet {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) : Finset (Fin k → Fin m) :=
  by
    classical
    exact Finset.univ.filter fun σ ↦ sys.trajPrefix k σ x₀ ∈ M

@[simp]
theorem SwitchedLDS.mem_reachablePatternsSet_iff {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) (σ : Fin k → Fin m) :
    σ ∈ sys.reachablePatternsSet k x₀ M ↔ sys.trajPrefix k σ x₀ ∈ M := by
  classical
  simp [SwitchedLDS.reachablePatternsSet]

/-- **Definition 6**: the `k`-step reachable pattern ratio
`\boldsymbol\gamma_k(x_0, \mathcal M)` (`|\mathcal S_{k-1}(x_0, \mathcal M)| /
|\mathcal S_{k-1}|`). -/
noncomputable def SwitchedLDS.reachableRatioSet {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) : ℝ :=
  ((sys.reachablePatternsSet k x₀ M).card : ℝ) / ((m ^ k : ℕ) : ℝ)

/-- Decomposition `\mathcal S_{k-1}(x_0, \mathcal M) = \bigcup_{x_1 \in \mathcal M}
\mathcal S_{k-1}(x_0, x_1)` (disjoint union) and the sum identity
`\boldsymbol\gamma_k(x_0, \mathcal M) = \sum_{x_1 \in \mathcal M} \boldsymbol\gamma_k(x_0, x_1)`. -/
theorem SwitchedLDS.reachableRatioSet_eq_sum {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) :
    sys.reachableRatioSet k x₀ M =
      ∑ x₁ ∈ by classical exact Finset.univ.filter (· ∈ M), sys.reachableRatio k x₀ x₁ := by
  classical
  have hpart : sys.reachablePatternsSet k x₀ M =
      (Finset.univ.filter (· ∈ M)).biUnion (fun x₁ ↦ sys.reachablePatterns k x₀ x₁) := by
    ext σ
    simp only [mem_reachablePatternsSet_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_reachablePatterns_iff]
    constructor
    · intro h
      exact ⟨sys.trajPrefix k σ x₀, h, rfl⟩
    · rintro ⟨x₁, hx₁, rfl⟩
      exact hx₁
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ M) : Set (LogicState n))
      (fun x₁ ↦ sys.reachablePatterns k x₀ x₁) := by
    intro x₁ _ x₂ _ hne
    exact Finset.disjoint_left.2 fun σ h1 h2 ↦
      hne ((mem_reachablePatterns_iff _ _ _ _ _).mp h1 |>.symm.trans
        ((mem_reachablePatterns_iff _ _ _ _ _).mp h2))
  rw [SwitchedLDS.reachableRatioSet, hpart, Finset.card_biUnion hdisj, Nat.cast_sum,
    Finset.sum_div]
  rfl

/-- Complement sum identity `\boldsymbol\gamma_k(x_0, \mathcal M) +
\boldsymbol\gamma_k(x_0, \mathcal M^c) = 1` for `0 < m`. -/
theorem SwitchedLDS.reachableRatioSet_add_compl {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) :
    sys.reachableRatioSet k x₀ M + sys.reachableRatioSet k x₀ Mᶜ = 1 := by
  classical
  have hunion : sys.reachablePatternsSet k x₀ M ∪ sys.reachablePatternsSet k x₀ Mᶜ =
      Finset.univ := by
    ext σ
    simp only [Finset.mem_union, mem_reachablePatternsSet_iff, Set.mem_compl_iff,
      Finset.mem_univ, iff_true]
    exact em _
  have hdisj : Disjoint (sys.reachablePatternsSet k x₀ M) (sys.reachablePatternsSet k x₀ Mᶜ) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [mem_reachablePatternsSet_iff] at h1 h2
    exact h2 h1
  have hcard : (sys.reachablePatternsSet k x₀ M).card +
      (sys.reachablePatternsSet k x₀ Mᶜ).card = m ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hden : ((m ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  rw [SwitchedLDS.reachableRatioSet, SwitchedLDS.reachableRatioSet, ← add_div, ← Nat.cast_add,
    hcard, div_self hden]

/-- Key counting identity: for all `k : ℕ` and `i j : Fin n`,
`[\mathbf Q^k]_{i,j} = |\mathcal S_{k-1}(\ddelta_n^j, \ddelta_n^i)|`. -/
theorem SwitchedLDS.sumMat_pow_apply {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (i j : Fin n) :
    (sys.sumMat ^ k) i j =
      ((sys.reachablePatterns k (deltaState n j) (deltaState n i)).card : ℝ) := by
  induction k generalizing i j with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have huniv : sys.reachablePatterns 0 (deltaState n i) (deltaState n i) = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun _ ↦ by simp
        rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          pow_zero]
        simp
      · have hempty : sys.reachablePatterns 0 (deltaState n j) (deltaState n i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro σ
          simp [(deltaState_injective n).ne (Ne.symm hij)]
        rw [hempty, Finset.card_empty]
        simp [hij]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih]
      have hcard : (sys.reachablePatterns (k + 1) (deltaState n j) (deltaState n i)).card =
          ∑ r : Fin n,
            (Finset.univ.filter fun s : Fin m ↦ (sys.L s).colIdx r = i).card *
              (sys.reachablePatterns k (deltaState n j) (deltaState n r)).card := by
        let S := sys.reachablePatterns (k + 1) (deltaState n j) (deltaState n i)
        let fiber : Fin n → Finset (Fin (k + 1) → Fin m) := fun r ↦
          S.filter fun τ ↦ idx (sys.trajPrefix k (fun s ↦ τ s.castSucc) (deltaState n j)) = r
        have hS : S = Finset.univ.biUnion fiber := by
          ext τ
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
          exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
        have hfiber (r : Fin n) : (fiber r).card =
            (Finset.univ.filter fun s : Fin m ↦ (sys.L s).colIdx r = i).card *
              (sys.reachablePatterns k (deltaState n j) (deltaState n r)).card := by
          let A := Finset.univ.filter fun s : Fin m ↦ (sys.L s).colIdx r = i
          let B := sys.reachablePatterns k (deltaState n j) (deltaState n r)
          change (fiber r).card = A.card * B.card
          rw [mul_comm, ← Finset.card_product]
          refine Finset.card_bij (s := fiber r) (t := B ×ˢ A)
            (fun τ _ ↦ (fun s : Fin k ↦ τ s.castSucc, τ (Fin.last k))) ?_ ?_ ?_
          · intro τ hτ
            simp only [fiber, Finset.mem_filter, S, mem_reachablePatterns_iff] at hτ
            obtain ⟨hstep, hmid⟩ := hτ
            have hmid' : sys.trajPrefix k (fun s ↦ τ s.castSucc) (deltaState n j) =
                deltaState n r := by
              rw [← hmid, deltaState_idx]
            rw [trajPrefix_succ, hmid', ← deltaState_idx (deltaState n i), ← idx_inj,
              sys.idx_step, idx_deltaState] at hstep
            exact Finset.mem_product.mpr ⟨by simpa [B] using hmid', by simpa [A] using hstep⟩
          · intro τ₁ _ τ₂ _ hpair
            exact (patternSnocEquiv k m).injective (Prod.ext (congrArg Prod.fst hpair)
              (congrArg Prod.snd hpair))
          · rintro ⟨σ, s⟩ hmem
            rw [Finset.mem_product] at hmem
            simp only [B, A, mem_reachablePatterns_iff, Finset.mem_filter, Finset.mem_univ,
              true_and] at hmem
            refine ⟨Fin.snoc σ s, ?_, ?_⟩
            · simp only [fiber, Finset.mem_filter, S, mem_reachablePatterns_iff,
                trajPrefix_snoc, hmem.1, Fin.snoc_castSucc, idx_deltaState, and_true]
              apply idx_injective n
              rw [sys.idx_step, idx_deltaState, hmem.2, idx_deltaState]
            · exact Prod.ext (funext fun t ↦ by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        rw [show sys.reachablePatterns (k + 1) (deltaState n j) (deltaState n i) = S from rfl,
          hS, Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.2 fun τ h1 h2 ↦ by
            simp only [fiber, Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2))]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hfiber r, mul_comm]
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_mul]
      congr 1
      simp only [SwitchedLDS.sumMat, Matrix.sum_apply, LogicMatrix.val_apply,
        Finset.sum_boole]
      simp only [eq_comm]

/-- Entrywise formula for `\boldsymbol\Gamma^k`:
`[\boldsymbol\Gamma^k]_{i,j} = \boldsymbol\gamma_k(\ddelta_n^j, \ddelta_n^i)`. -/
theorem SwitchedLDS.gammaMat_pow_apply {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (i j : Fin n) :
    (sys.gammaMat ^ k) i j = sys.reachableRatio k (deltaState n j) (deltaState n i) := by
  rw [sys.gammaMat_pow_eq_smul_sumMat_pow, Matrix.smul_apply, smul_eq_mul,
    sys.sumMat_pow_apply, SwitchedLDS.reachableRatio, Nat.cast_pow, one_div_mul_eq_div]

/-- Entrywise `k`-step reachability criterion (line 372): for `k ≥ 1` and `m ≥ 1`,
`\ddelta_n^i` is `k`-step reachable from `\ddelta_n^j` iff `[\boldsymbol\Gamma^k]_{i,j} > 0`. -/
theorem SwitchedLDS.isKStepReachable_iff_gammaMat_pow_pos {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) {k : ℕ} (hk : 0 < k) (i j : Fin n) :
    sys.IsKStepReachable k (deltaState n j) (deltaState n i) ↔
      0 < (sys.gammaMat ^ k) i j := by
  rw [sys.gammaMat_pow_apply, SwitchedLDS.reachableRatio]
  have hden : (0 : ℝ) < ((m ^ k : ℕ) : ℝ) := by positivity
  rw [div_pos_iff_of_pos_right hden, Nat.cast_pos, Finset.card_pos]
  simp only [SwitchedLDS.IsKStepReachable, hk, true_and, Finset.Nonempty,
    mem_reachablePatterns_iff]

/-- Entrywise reachability criterion (line 372): for `n ≥ 1` and `m ≥ 1`,
`\ddelta_n^i` is reachable from `\ddelta_n^j` iff `[\mathbf R]_{i,j} > 0`. -/
theorem SwitchedLDS.isReachable_iff_reachMat_pos {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (i j : Fin n) :
    sys.IsReachable (deltaState n j) (deltaState n i) ↔ 0 < sys.reachMat i j := by
  rw [SwitchedLDS.reachMat, Matrix.sum_apply,
    Finset.sum_pos_iff_of_nonneg (fun k _ ↦ sys.gammaMat_pow_nonneg (k.1 + 1) i j)]
  rw [sys.isReachable_iff_exists_le hm]
  constructor
  · rintro ⟨k, hk0, hkn, hk⟩
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hkeq : (⟨k - 1, by omega⟩ : Fin n).1 + 1 = k := Nat.sub_add_cancel hk0
    rw [hkeq]
    exact (sys.isKStepReachable_iff_gammaMat_pow_pos hm hk0 i j).mp hk
  · rintro ⟨k, _, hk⟩
    refine ⟨k.1 + 1, Nat.succ_pos _, k.isLt, ?_⟩
    exact (sys.isKStepReachable_iff_gammaMat_pow_pos hm (Nat.succ_pos _) i j).mpr hk

/-- State-indexed reachability criterion: `x₁` is reachable from `x₀` iff
`[\mathbf R]_{\idx(x_1), \idx(x_0)} > 0`. -/
theorem SwitchedLDS.isReachable_iff_reachMat_idx_pos {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (x₀ x₁ : LogicState n) :
    sys.IsReachable x₀ x₁ ↔ 0 < sys.reachMat (idx x₁) (idx x₀) := by
  have h := sys.isReachable_iff_reachMat_pos hm (idx x₁) (idx x₀)
  simpa only [deltaState_idx] using h

/-- Entrywise self-reachability criterion: `x₀` is self-reachable iff
`[\mathbf R]_{\idx(x_0), \idx(x_0)} > 0`. -/
theorem SwitchedLDS.isSelfReachable_iff_reachMat_diag_pos {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (x₀ : LogicState n) :
    sys.IsSelfReachable x₀ ↔ 0 < sys.reachMat (idx x₀) (idx x₀) :=
  sys.isReachable_iff_reachMat_idx_pos hm x₀ x₀

/-- **State Transition Graph (STG)** `(\mathcal V, \mathcal E)` of `sys` (`Digraph (LogicState n)`),
with directed edges
`\mathcal E = \{(x, y) \in \Delta_n \times \Delta_n \mid y^\top \boldsymbol\Gamma x > 0\}`
(line 374). -/
noncomputable def SwitchedLDS.stg {n m : ℕ} (sys : SwitchedLDS n m) :
    Digraph (LogicState n) where
  Adj x y := 0 < (y.valᵀ * sys.gammaMat * x.val) 0 0

/-- Quadratic form `y^\top A x` on standard basis states evaluates to `A (idx y) (idx x)`. -/
theorem transpose_mul_matrix_mul_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : LogicState n) :
    (y.valᵀ * A * x.val) 0 0 = A (idx y) (idx x) := by
  have hx : x.val = deltaCol n (idx x) := by rw [← deltaState_val, deltaState_idx]
  have hy : y.val = deltaCol n (idx y) := by rw [← deltaState_val, deltaState_idx]
  rw [hx, hy, Matrix.mul_assoc, mul_deltaCol_eq_colMat]
  simp [Matrix.mul_apply]

/-- Adjacency in `sys.stg` is positivity of `[\boldsymbol\Gamma]_{\idx(y), \idx(x)}`. -/
theorem SwitchedLDS.stg_adj_iff_gammaMat_pos {n m : ℕ} (sys : SwitchedLDS n m)
    (x y : LogicState n) :
    sys.stg.Adj x y ↔ 0 < sys.gammaMat (idx y) (idx x) := by
  simp only [SwitchedLDS.stg, transpose_mul_matrix_mul_eq]

/-- Adjacency in `sys.stg` is existence of a subnetwork `j : Fin m` stepping `x ↦ y`. -/
theorem SwitchedLDS.stg_adj_iff_exists_step {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (x y : LogicState n) :
    sys.stg.Adj x y ↔ ∃ j : Fin m, sys.step j x = y := by
  rw [sys.stg_adj_iff_gammaMat_pos]
  have h1 := sys.isKStepReachable_iff_gammaMat_pow_pos hm zero_lt_one (idx y) (idx x)
  simp only [pow_one, deltaState_idx] at h1
  rw [← h1]
  constructor
  · rintro ⟨_, σ, hσ⟩
    refine ⟨σ 0, ?_⟩
    simpa [trajPrefix] using hσ
  · rintro ⟨j, hj⟩
    exact ⟨zero_lt_one, ⟨fun _ ↦ j, by simpa [trajPrefix] using hj⟩⟩

/-- Nonempty directed paths `x_0 → x_1 → ⋯ → x_k` (`k ≥ 1`) in `sys.stg` (line 376). -/
def SwitchedLDS.stgHasPath {n m : ℕ} (sys : SwitchedLDS n m)
    (x y : LogicState n) : Prop :=
  Relation.TransGen sys.stg.Adj x y

/-- Equivalence between `sys.stgHasPath x y` and existence of a positive-length walk in
`TauCeti.ArrowWalk sys.stg.AdjHom x y`. -/
theorem SwitchedLDS.stgHasPath_iff_exists_arrowWalk {n m : ℕ} (sys : SwitchedLDS n m)
    (x y : LogicState n) :
    sys.stgHasPath x y ↔ ∃ p : TauCeti.ArrowWalk sys.stg.AdjHom x y, 0 < p.length := by
  constructor
  · intro h
    induction h with
    | single hxy =>
        exact ⟨TauCeti.ArrowWalk.cons (.nil x) ⟨hxy⟩, by simp⟩
    | tail _ hyz ih =>
        obtain ⟨p, _⟩ := ih
        exact ⟨p.cons ⟨hyz⟩, by simp⟩
  · rintro ⟨p, hp⟩
    induction p with
    | nil => simp at hp
    | @cons b c p e ih =>
        cases p with
        | nil => exact Relation.TransGen.single e.down
        | cons p' e' =>
            exact Relation.TransGen.tail (ih (by simp)) e.down

/-- Existence of a directed path in `sys.stg` from `x` to `y` is equivalent to reachability
`sys.IsReachable x y` (line 377). -/
theorem SwitchedLDS.stgHasPath_iff_isReachable {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (x y : LogicState n) :
    sys.stgHasPath x y ↔ sys.IsReachable x y := by
  constructor
  · intro h
    induction h with
    | single hxy =>
        obtain ⟨j, hj⟩ := (sys.stg_adj_iff_exists_step hm x _).mp hxy
        exact ⟨1, ⟨zero_lt_one, ⟨fun _ ↦ j, by simpa [trajPrefix] using hj⟩⟩⟩
    | tail _ hyz ih =>
        obtain ⟨j, hj⟩ := (sys.stg_adj_iff_exists_step hm _ _).mp hyz
        exact ih.trans hm ⟨1, ⟨zero_lt_one, ⟨fun _ ↦ j, by simpa [trajPrefix] using hj⟩⟩⟩
  · rintro ⟨k, hk, σ, hσ⟩
    induction k generalizing y with
    | zero => exact False.elim (Nat.lt_asymm hk hk)
    | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · have hadj : sys.stg.Adj x y := by
            rw [sys.stg_adj_iff_exists_step hm]
            exact ⟨σ 0, by simpa [trajPrefix] using hσ⟩
          exact Relation.TransGen.single hadj
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          let z := sys.trajPrefix k (fun s : Fin k ↦ σ s.castSucc) x
          have hxz : sys.stgHasPath x z :=
            ih z hkpos (fun s : Fin k ↦ σ s.castSucc) rfl
          have hzy : sys.stg.Adj z y := by
            rw [sys.stg_adj_iff_exists_step hm]
            exact ⟨σ (Fin.last k), hσ⟩
          exact Relation.TransGen.tail hxz hzy

/-- A state `x` is self-reachable iff `x` lies on a loop in `sys.stg` (line 377). -/
theorem SwitchedLDS.stgHasPath_self_iff_isSelfReachable {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (x : LogicState n) :
    sys.stgHasPath x x ↔ sys.IsSelfReachable x :=
  sys.stgHasPath_iff_isReachable hm x x

/-- **Definition 7**: `sys` is asymptotically `M`-stable with ratio
one if `\lim_{k → ∞} \boldsymbol\gamma_k(x_0, \mathcal M) = 1` for every `x_0 ∈ Δ_n`. -/
def SwitchedLDS.IsAsymptoticallyStableRatioOne {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) : Prop :=
  ∀ x₀ : LogicState n,
    Filter.Tendsto (fun k : ℕ ↦ sys.reachableRatioSet (k + 1) x₀ M) Filter.atTop (nhds 1)

theorem SwitchedLDS.isAsymptoticallyStableRatioOne_iff_tendsto {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔
      ∀ x₀ : LogicState n,
        Filter.Tendsto (fun k : ℕ ↦ sys.reachableRatioSet k x₀ M) Filter.atTop (nhds 1) := by
  refine forall_congr' fun x₀ ↦ ?_
  exact Filter.tendsto_add_atTop_iff_nat (f := fun k ↦ sys.reachableRatioSet k x₀ M) 1

/-- **Definition 8**: `sys` is finite-time `M`-stable with ratio
one if there exists `K ≥ 1` such that `\boldsymbol\gamma_k(x_0, \mathcal M) = 1` for all
`x_0 ∈ Δ_n` and `k ≥ K`. -/
def SwitchedLDS.IsFiniteTimeStableRatioOne {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (x₀ : LogicState n) (k : ℕ), K ≤ k → sys.reachableRatioSet k x₀ M = 1

/-- Remark 3: finite-time `M`-stability with ratio one is equivalent to uniform robust
`M`-stability directly from the definitions. -/
theorem SwitchedLDS.isFiniteTimeStableRatioOne_iff_isUniformlyRobustlyStable {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRatioOne M ↔ sys.IsUniformlyRobustlyStable M := by
  constructor
  · rintro ⟨K, hK, hratio⟩
    refine ⟨K, hK, fun x₀ σ t ht ↦ ?_⟩
    have hkt : K ≤ t := Nat.le_of_lt ht
    have hr := hratio x₀ t hkt
    rw [SwitchedLDS.reachableRatioSet] at hr
    have hden : ((m ^ t : ℕ) : ℝ) ≠ 0 := by positivity
    have hcard : (sys.reachablePatternsSet t x₀ M).card = m ^ t := by
      rw [div_eq_one_iff_eq hden] at hr
      exact Nat.cast_injective hr
    have huniv : sys.reachablePatternsSet t x₀ M = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa [Fintype.card_fun] using hcard
    have hmem : (fun s : Fin t ↦ σ s.1) ∈ sys.reachablePatternsSet t x₀ M :=
      huniv ▸ Finset.mem_univ _
    rw [mem_reachablePatternsSet_iff, ← sys.traj_eq_trajPrefix] at hmem
    exact hmem
  · rintro ⟨T, hT, hunif⟩
    refine ⟨T + 1, Nat.succ_pos T, fun x₀ k hk ↦ ?_⟩
    have huniv : sys.reachablePatternsSet k x₀ M = Finset.univ := by
      ext τ
      simp only [mem_reachablePatternsSet_iff, Finset.mem_univ, iff_true]
      rw [sys.trajPrefix_eq_traj hm]
      exact hunif x₀ _ k hk
    have hden : ((m ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [SwitchedLDS.reachableRatioSet, huniv, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, div_self hden]

end MatricesAndSTG

/-! ### 4. Robustly Invariant Subsets and LRIS (Definition 10) -/

section LRIS

/-- **Definition 10**: a subset `C ⊆ Δ_n` is a robustly invariant subset of `sys` if every
trajectory starting in `C` remains in `C` for all `t ≥ 0` under every switching signal. -/
def SwitchedLDS.IsRobustlyInvariant {n m : ℕ} (sys : SwitchedLDS n m)
    (C : Set (LogicState n)) : Prop :=
  ∀ x₀ ∈ C, ∀ (σ : ℕ → Fin m) (t : ℕ), sys.traj t x₀ σ ∈ C

/-- One-step characterization of `IsRobustlyInvariant`. -/
theorem SwitchedLDS.isRobustlyInvariant_iff_forall_step {n m : ℕ} (sys : SwitchedLDS n m)
    (C : Set (LogicState n)) :
    sys.IsRobustlyInvariant C ↔ ∀ x ∈ C, ∀ j : Fin m, sys.step j x ∈ C := by
  constructor
  · intro hC x hx j
    simpa using hC x hx (fun _ ↦ j) 1
  · intro hstep x₀ hx₀ σ t
    induction t with
    | zero => exact hx₀
    | succ t ih => exact hstep _ ih (σ t)

/-- The empty set is robustly invariant. -/
theorem SwitchedLDS.isRobustlyInvariant_empty {n m : ℕ} (sys : SwitchedLDS n m) :
    sys.IsRobustlyInvariant ∅ :=
  fun _ hx ↦ False.elim hx

/-- Arbitrary unions (`sUnion`) of robustly invariant subsets are robustly invariant. -/
theorem SwitchedLDS.isRobustlyInvariant_sUnion {n m : ℕ} (sys : SwitchedLDS n m)
    (S : Set (Set (LogicState n))) (hS : ∀ C ∈ S, sys.IsRobustlyInvariant C) :
    sys.IsRobustlyInvariant (⋃₀ S) := by
  rintro x₀ ⟨C, hCS, hx₀⟩ σ t
  exact ⟨C, hCS, hS C hCS x₀ hx₀ σ t⟩

/-- Binary unions of robustly invariant subsets are robustly invariant. -/
theorem SwitchedLDS.isRobustlyInvariant_union {n m : ℕ} (sys : SwitchedLDS n m)
    {C₁ C₂ : Set (LogicState n)}
    (h₁ : sys.IsRobustlyInvariant C₁) (h₂ : sys.IsRobustlyInvariant C₂) :
    sys.IsRobustlyInvariant (C₁ ∪ C₂) := by
  rintro x₀ (hx₀ | hx₀) σ t
  · exact Or.inl (h₁ x₀ hx₀ σ t)
  · exact Or.inr (h₂ x₀ hx₀ σ t)

/-- **Largest Robustly Invariant Subset (LRIS)** `I(\mathcal M)` of `sys` in `M`:
the union of all robustly invariant subsets of `M`. -/
def SwitchedLDS.lris {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) : Set (LogicState n) :=
  ⋃₀ {C : Set (LogicState n) | C ⊆ M ∧ sys.IsRobustlyInvariant C}

/-- The LRIS `I(\mathcal M)` is a subset of `M`. -/
theorem SwitchedLDS.lris_subset {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.lris M ⊆ M := by
  rintro x ⟨C, ⟨hCM, _⟩, hx⟩
  exact hCM hx

/-- The LRIS `I(\mathcal M)` is robustly invariant. -/
theorem SwitchedLDS.isRobustlyInvariant_lris {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.IsRobustlyInvariant (sys.lris M) :=
  sys.isRobustlyInvariant_sUnion _ fun _ hC ↦ hC.2

/-- Every robustly invariant subset `C ⊆ M` is contained in `I(\mathcal M)`. -/
theorem SwitchedLDS.subset_lris_of_isRobustlyInvariant {n m : ℕ} (sys : SwitchedLDS n m)
    {C M : Set (LogicState n)} (hCM : C ⊆ M) (hC : sys.IsRobustlyInvariant C) :
    C ⊆ sys.lris M :=
  Set.subset_sUnion_of_mem ⟨hCM, hC⟩

/-- If `C` is robustly invariant, then `I(C) = C`. -/
theorem SwitchedLDS.lris_eq_self_of_isRobustlyInvariant {n m : ℕ} (sys : SwitchedLDS n m)
    {C : Set (LogicState n)} (hC : sys.IsRobustlyInvariant C) :
    sys.lris C = C :=
  Set.Subset.antisymm (sys.lris_subset C) (sys.subset_lris_of_isRobustlyInvariant (fun _ h ↦ h) hC)

/-- A state `x` belongs to `I(\mathcal M)` iff `x ∈ M` and every state reachable from `x`
belongs to `M`. -/
theorem SwitchedLDS.mem_lris_iff {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (M : Set (LogicState n)) (x : LogicState n) :
    x ∈ sys.lris M ↔ x ∈ M ∧ ∀ y : LogicState n, sys.IsReachable x y → y ∈ M := by
  constructor
  · intro hx
    refine ⟨sys.lris_subset M hx, fun y ⟨k, hk, σ, hσ⟩ ↦ ?_⟩
    rw [← hσ, sys.trajPrefix_eq_traj hm]
    exact sys.lris_subset M (sys.isRobustlyInvariant_lris M x hx _ k)
  · rintro ⟨hxM, hreach⟩
    let R : Set (LogicState n) := {y | y = x ∨ sys.IsReachable x y}
    have hRM : R ⊆ M := by
      rintro y (rfl | hy)
      · exact hxM
      · exact hreach y hy
    have hRinv : sys.IsRobustlyInvariant R := by
      rw [sys.isRobustlyInvariant_iff_forall_step]
      rintro y (rfl | hy) j
      · exact Or.inr ⟨1, zero_lt_one, ⟨fun _ ↦ j, rfl⟩⟩
      · exact Or.inr (hy.trans hm ⟨1, zero_lt_one, ⟨fun _ ↦ j, rfl⟩⟩)
    exact sys.subset_lris_of_isRobustlyInvariant hRM hRinv (Or.inl rfl)

theorem SwitchedLDS.ofFunctions_def {n m : ℕ}
    (f : Fin m → LogicState n → LogicState n) :
    SwitchedLDS.ofFunctions f =
      ⟨fun j ↦ logicMatrixOfCols fun c ↦ idx (f j (deltaState n c))⟩ :=
  rfl

theorem SwitchedLDS.step_def {n m : ℕ} (sys : SwitchedLDS n m)
    (j : Fin m) (x : LogicState n) :
    sys.step j x = (sys.L j).applyState x :=
  rfl

theorem SwitchedLDS.isRobustlyStable_def {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.IsRobustlyStable M ↔
      ∀ (x₀ : LogicState n) (σ : ℕ → Fin m),
        ∃ T : ℕ, 0 < T ∧ ∀ t : ℕ, T < t → sys.traj t x₀ σ ∈ M :=
  Iff.rfl

theorem SwitchedLDS.isUniformlyRobustlyStable_def {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔
      ∃ T : ℕ, 0 < T ∧ ∀ (x₀ : LogicState n) (σ : ℕ → Fin m) (t : ℕ),
        T < t → sys.traj t x₀ σ ∈ M :=
  Iff.rfl

theorem SwitchedLDS.isKStepReachable_def {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ x₁ : LogicState n) :
    sys.IsKStepReachable k x₀ x₁ ↔
      0 < k ∧ ∃ σ : Fin k → Fin m, sys.trajPrefix k σ x₀ = x₁ :=
  Iff.rfl

theorem SwitchedLDS.isReachable_def {n m : ℕ} (sys : SwitchedLDS n m)
    (x₀ x₁ : LogicState n) :
    sys.IsReachable x₀ x₁ ↔ ∃ k : ℕ, sys.IsKStepReachable k x₀ x₁ :=
  Iff.rfl

theorem SwitchedLDS.isSelfReachable_def {n m : ℕ} (sys : SwitchedLDS n m)
    (x₀ : LogicState n) :
    sys.IsSelfReachable x₀ ↔ sys.IsReachable x₀ x₀ :=
  Iff.rfl

theorem SwitchedLDS.selfReachableSet_def {n m : ℕ} (sys : SwitchedLDS n m) :
    sys.selfReachableSet = {x | sys.IsSelfReachable x} :=
  rfl

@[simp]
theorem SwitchedLDS.mem_selfReachableSet_iff {n m : ℕ} (sys : SwitchedLDS n m)
    (x : LogicState n) :
    x ∈ sys.selfReachableSet ↔ sys.IsSelfReachable x :=
  Iff.rfl

theorem SwitchedLDS.reachablePatterns_def {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ x₁ : LogicState n) :
    sys.reachablePatterns k x₀ x₁ = Finset.univ.filter fun σ ↦ sys.trajPrefix k σ x₀ = x₁ :=
  rfl

theorem SwitchedLDS.reachableRatio_def {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ x₁ : LogicState n) :
    sys.reachableRatio k x₀ x₁ =
      ((sys.reachablePatterns k x₀ x₁).card : ℝ) / ((m ^ k : ℕ) : ℝ) :=
  rfl

theorem SwitchedLDS.reachablePatternsSet_def {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) :
    sys.reachablePatternsSet k x₀ M =
      by classical exact Finset.univ.filter fun σ ↦ sys.trajPrefix k σ x₀ ∈ M :=
  rfl

theorem SwitchedLDS.reachableRatioSet_def {n m : ℕ} (sys : SwitchedLDS n m)
    (k : ℕ) (x₀ : LogicState n) (M : Set (LogicState n)) :
    sys.reachableRatioSet k x₀ M =
      ((sys.reachablePatternsSet k x₀ M).card : ℝ) / ((m ^ k : ℕ) : ℝ) :=
  rfl

theorem SwitchedLDS.stgHasPath_def {n m : ℕ} (sys : SwitchedLDS n m)
    (x y : LogicState n) :
    sys.stgHasPath x y ↔ Relation.TransGen sys.stg.Adj x y :=
  Iff.rfl

theorem SwitchedLDS.isAsymptoticallyStableRatioOne_def {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔
      ∀ x₀ : LogicState n,
        Filter.Tendsto (fun k : ℕ ↦ sys.reachableRatioSet (k + 1) x₀ M) Filter.atTop (nhds 1) :=
  Iff.rfl

theorem SwitchedLDS.isFiniteTimeStableRatioOne_def {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRatioOne M ↔
      ∃ K : ℕ, 0 < K ∧ ∀ (x₀ : LogicState n) (k : ℕ), K ≤ k → sys.reachableRatioSet k x₀ M = 1 :=
  Iff.rfl

theorem SwitchedLDS.isRobustlyInvariant_def {n m : ℕ} (sys : SwitchedLDS n m)
    (C : Set (LogicState n)) :
    sys.IsRobustlyInvariant C ↔
      ∀ x₀ ∈ C, ∀ (σ : ℕ → Fin m) (t : ℕ), sys.traj t x₀ σ ∈ C :=
  Iff.rfl

theorem SwitchedLDS.lris_def {n m : ℕ} (sys : SwitchedLDS n m)
    (M : Set (LogicState n)) :
    sys.lris M = ⋃₀ {C : Set (LogicState n) | C ⊆ M ∧ sys.IsRobustlyInvariant C} :=
  rfl

end LRIS

end Papers.arxiv_2210_01015
