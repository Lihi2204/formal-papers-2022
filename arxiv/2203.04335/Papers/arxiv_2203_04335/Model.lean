module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oguzhan Alagoz, Sebastian A. Alvarez
   Avendaño, John Oruongo, Gabriel Zayas-Cabán, "Optimizing Patient Transitions to Skilled
   Nursing Facilities", arXiv:2203.04335, https://arxiv.org/abs/2203.04335. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FeasibleHistoryPolicy

/-!
# SNF Patient Transition MDP Formulation and Discounted Optimality

Formalizes Section 3.2, Proposition 3.1, and Appendix
A.1 of Alagoz, Alvarez Avendaño, Oruongo, and Zayas-Cabán, *Optimizing
Patient Transitions to Skilled Nursing Facilities* (`arXiv:2203.04335`):

1. **State space and transfer model**: Patient-type and SNF-availability state space
   `SnfState k ℓ = Fin (k + 1) × (Fin (ℓ + 1) → Fin 2)`, reduced reachable space
   `ReachableState k ℓ`, state-dependent feasible transfer sets `feasibleActions`, and product
   Markov transition kernel `transitionKernel`.
2. **Discounted-cost optimality equations (`prop:dcoe`)**: Bellman operator `bellmanOp`,
   fixed-point equation `bellmanOp_optValue` (`v_α = T v_α`), global optimality over all
   non-anticipating history-dependent policies (`discountedOptValue_le_historyDiscountedCost`),
   and existence of an optimal stationary deterministic rule (`prop_dcoe`).

## Main declarations

* `Papers.arxiv_2203_04335.SnfState`, `Papers.arxiv_2203_04335.ReachableState`,
  `Papers.arxiv_2203_04335.SnfTransferModel`,
  `Papers.arxiv_2203_04335.SnfTransferModel.feasibleActions`,
  `Papers.arxiv_2203_04335.SnfTransferModel.transitionKernel`,
  `Papers.arxiv_2203_04335.SnfTransferModel.bellmanOp`,
  `Papers.arxiv_2203_04335.SnfTransferModel.discountedOptValue`.
* `Papers.arxiv_2203_04335.SnfTransferModel.bellmanOp_optValue`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_dcoe`.

## Source correspondence

* `main.tex` (`arXiv:2203.04335`), Section 3.2, Proposition 3.1, and Appendix A.1. Informal
  modeling variants without proofs (`Remarks 3.3–3.4`,
  –) are outside the formalization scope.

## Formalization Notes

* None for `prop:dcoe` (see `AverageCost.lean` and `Counterexamples.lean` for `prop:acoe`).
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

namespace Papers.arxiv_2203_04335

/-! ### 1. State Space, Reachable Subspace, and Model Parameters -/

/-- State space `𝕏 = {0, ..., k} × {0, 1}^{ℓ + 1}` of discharged patient types `i` and binary
SNF availability indicators `(s₀, s₁, ..., s_ℓ)`. -/
abbrev SnfState (k ℓ : ℕ) : Type :=
  Fin (k + 1) × (Fin (ℓ + 1) → Fin 2)

/-- Reduced reachable state space `{0, ..., k} × {0, 1}^ℓ` fixing the dummy SNF availability
`s₀ = 1`. -/
abbrev ReachableState (k ℓ : ℕ) : Type :=
  Fin (k + 1) × (Fin ℓ → Fin 2)

/-- Cardinality `|𝕏| = (k + 1) * 2 ^ (ℓ + 1)` of the full patient-and-availability state space. -/
lemma card_snfState (k ℓ : ℕ) :
    Fintype.card (SnfState k ℓ) = (k + 1) * 2 ^ (ℓ + 1) := by
  simp [SnfState, Fintype.card_prod]

/-- Cardinality `|ReachableState k ℓ| = (k + 1) * 2 ^ ℓ`. -/
lemma card_reachableState (k ℓ : ℕ) :
    Fintype.card (ReachableState k ℓ) = (k + 1) * 2 ^ ℓ := by
  simp [ReachableState, Fintype.card_prod]

/-- Embed a reachable state `(i, s₁, ..., s_ℓ)` into `SnfState k ℓ` by setting `s₀ = 1`. -/
def toSnfState {k ℓ : ℕ} (x : ReachableState k ℓ) : SnfState k ℓ :=
  (x.1, Fin.cons 1 x.2)

/-- Project an arbitrary state `(i, s₀, s₁, ..., s_ℓ)` to `(i, s₁, ..., s_ℓ)`. -/
def ofSnfState {k ℓ : ℕ} (x : SnfState k ℓ) : ReachableState k ℓ :=
  (x.1, fun j ↦ x.2 j.succ)

/-- Definitional equality for `toSnfState`. -/
@[simp]
lemma toSnfState_fst {k ℓ : ℕ} (x : ReachableState k ℓ) : (toSnfState x).1 = x.1 :=
  rfl

/-- `toSnfState x` always has `s₀ = 1`. -/
@[simp]
lemma toSnfState_snd_zero {k ℓ : ℕ} (x : ReachableState k ℓ) : (toSnfState x).2 0 = 1 :=
  rfl

/-- `toSnfState x` agrees with `x.2` on real SNFs `j.succ`. -/
@[simp]
lemma toSnfState_snd_succ {k ℓ : ℕ} (x : ReachableState k ℓ) (j : Fin ℓ) :
    (toSnfState x).2 j.succ = x.2 j :=
  rfl

/-- `ofSnfState` is left-inverse to `toSnfState`. -/
@[simp]
lemma ofSnfState_toSnfState {k ℓ : ℕ} (x : ReachableState k ℓ) :
    ofSnfState (toSnfState x) = x := by
  ext <;> simp [ofSnfState]

/-- Any `x : SnfState k ℓ` with `x.2 0 = 1` lies in the image of `toSnfState`. -/
lemma toSnfState_ofSnfState {k ℓ : ℕ} {x : SnfState k ℓ} (hx : x.2 0 = 1) :
    toSnfState (ofSnfState x) = x := by
  rcases x with ⟨i, s⟩
  refine Prod.ext rfl (funext fun j₀ ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) j₀
  · simpa [toSnfState] using hx.symm
  · rfl

/-- Injectivity of `toSnfState`. -/
lemma toSnfState_injective {k ℓ : ℕ} : Function.Injective (toSnfState (k := k) (ℓ := ℓ)) :=
  fun _ _ h ↦ by simpa only [ofSnfState_toSnfState] using congrArg ofSnfState h

/-- MDP instance data for patient-to-SNF transitions with `k` patient types (`1..k`, plus `0` for
no discharge) and `ℓ` actual SNFs (`1..ℓ`, plus dummy loss SNF `0`). -/
structure SnfTransferModel (k ℓ : ℕ) where
  /-- Discharge probability `λ_i` for patient type `i ∈ {0, ..., k}`. -/
  dischargeProb : Fin (k + 1) → ℝ
  /-- Allowed SNF set `A(i) ⊆ {0, ..., ℓ}` for patient type `i`. -/
  allowedSnfs : Fin (k + 1) → Finset (Fin (ℓ + 1))
  /-- Readmission risk / loss cost `r^j_i` incurred when routing patient type `i` to SNF `j`. -/
  readmissionRate : Fin (k + 1) → Fin (ℓ + 1) → ℝ
  /-- Single-SNF availability kernel `p^{a,j}_{s, s'}` under transfer decision `a`. -/
  snfTransition : Fin (ℓ + 1) → Fin (ℓ + 1) → Fin 2 → Fin 2 → ℝ
  dischargeProb_nonneg : ∀ i : Fin (k + 1), 0 ≤ dischargeProb i
  dischargeProb_pos_of_ne_zero : ∀ i : Fin (k + 1), i ≠ 0 → 0 < dischargeProb i
  dischargeProb_lt_one_of_ne_zero : ∀ i : Fin (k + 1), i ≠ 0 → dischargeProb i < 1
  sum_dischargeProb : ∑ i : Fin (k + 1), dischargeProb i = 1
  zero_mem_allowedSnfs_zero : 0 ∈ allowedSnfs 0
  readmissionRate_zero_zero : readmissionRate 0 0 = 0
  snfTransition_nonneg : ∀ a j : Fin (ℓ + 1), ∀ s s' : Fin 2, 0 ≤ snfTransition a j s s'
  snfTransition_sum_eq_one :
    ∀ a j : Fin (ℓ + 1), ∀ s : Fin 2, ∑ s' : Fin 2, snfTransition a j s s' = 1
  snfTransition_zero_one : ∀ a : Fin (ℓ + 1), ∀ s : Fin 2, snfTransition a 0 s 1 = 1

namespace SnfTransferModel

variable {k ℓ : ℕ} (M : SnfTransferModel k ℓ)

/-- Dummy SNF `0` transitions to unavailable `0` with probability `0`. -/
@[simp]
lemma snfTransition_zero_zero (a : Fin (ℓ + 1)) (s : Fin 2) :
    M.snfTransition a 0 s 0 = 0 := by
  have hsum := M.snfTransition_sum_eq_one a 0 s
  rw [Fin.sum_univ_two, M.snfTransition_zero_one a s] at hsum
  linarith

/-- Every single-SNF transition probability is bounded above by `1`. -/
lemma snfTransition_le_one (a j : Fin (ℓ + 1)) (s s' : Fin 2) :
    M.snfTransition a j s s' ≤ 1 := by
  calc M.snfTransition a j s s'
      ≤ ∑ s'' : Fin 2, M.snfTransition a j s s'' :=
        Finset.single_le_sum (fun x _ ↦ M.snfTransition_nonneg a j s x) (Finset.mem_univ s')
    _ = 1 := M.snfTransition_sum_eq_one a j s

/-- Raw available allowed actions `{j ∈ A(i) | s_j = 1}` at state `x`. -/
def rawFeasible (x : SnfState k ℓ) : Finset (Fin (ℓ + 1)) :=
  (M.allowedSnfs x.1).filter (fun j ↦ x.2 j = 1)

/-- Membership characterization for `rawFeasible`. -/
@[simp]
lemma mem_rawFeasible {x : SnfState k ℓ} {j : Fin (ℓ + 1)} :
    j ∈ M.rawFeasible x ↔ j ∈ M.allowedSnfs x.1 ∧ x.2 j = 1 :=
  Finset.mem_filter

/-- Feasible action set `A(x)` at state `x`, falling back to dummy loss SNF `0` when no
allowed SNF is available (`rawFeasible x = ∅`). -/
def feasibleActions (x : SnfState k ℓ) : Finset (Fin (ℓ + 1)) :=
  if (M.rawFeasible x).Nonempty then M.rawFeasible x else {0}

/-- Definitional equality for `feasibleActions`. -/
lemma feasibleActions_def (x : SnfState k ℓ) :
    M.feasibleActions x = if (M.rawFeasible x).Nonempty then M.rawFeasible x else {0} :=
  rfl

/-- `feasibleActions x` is always nonempty. -/
lemma feasibleActions_nonempty (x : SnfState k ℓ) : (M.feasibleActions x).Nonempty := by
  dsimp only [feasibleActions]
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty 0

/-- When `0 ∈ M.allowedSnfs x.1` and `x.2 0 = 1`, `feasibleActions x` coincides identically with
`rawFeasible x = {j ∈ A(i) | s_j = 1}`. -/
lemma feasibleActions_eq_rawFeasible_of_zero_mem {x : SnfState k ℓ}
    (h0 : 0 ∈ M.allowedSnfs x.1) (hs0 : x.2 0 = 1) :
    M.feasibleActions x = M.rawFeasible x := by
  have hne : (M.rawFeasible x).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hs0⟩⟩
  simp [feasibleActions, hne]

/-- When `(M.rawFeasible x).Nonempty`, `feasibleActions x = rawFeasible x`. -/
lemma feasibleActions_eq_rawFeasible {x : SnfState k ℓ} (h : (M.rawFeasible x).Nonempty) :
    M.feasibleActions x = M.rawFeasible x := by
  simp [feasibleActions, h]

/-- When `M.rawFeasible x = ∅`, `feasibleActions x = {0}`. -/
lemma feasibleActions_eq_singleton_zero {x : SnfState k ℓ} (h : ¬ (M.rawFeasible x).Nonempty) :
    M.feasibleActions x = {0} := by
  simp [feasibleActions, h]

/-- One-step immediate cost `r^a_i` at state `x = (i, s)` and action `a`. -/
def cost (x : SnfState k ℓ) (a : Fin (ℓ + 1)) : ℝ :=
  M.readmissionRate x.1 a

/-- Definitional equality for `SnfTransferModel.cost`. -/
@[simp]
lemma cost_apply (x : SnfState k ℓ) (a : Fin (ℓ + 1)) :
    M.cost x a = M.readmissionRate x.1 a :=
  rfl

/-- Product MDP transition kernel `P(x' | x, a) = λ_{i'} ∏_{j=0}^ℓ p^{a,j}_{s_j, s'_j}`. -/
def transitionKernel (x : SnfState k ℓ) (a : Fin (ℓ + 1)) (x' : SnfState k ℓ) : ℝ :=
  M.dischargeProb x'.1 * ∏ j : Fin (ℓ + 1), M.snfTransition a j (x.2 j) (x'.2 j)

/-- Definitional equality for `SnfTransferModel.transitionKernel`. -/
lemma transitionKernel_apply (x : SnfState k ℓ) (a : Fin (ℓ + 1)) (x' : SnfState k ℓ) :
    M.transitionKernel x a x' =
      M.dischargeProb x'.1 * ∏ j : Fin (ℓ + 1), M.snfTransition a j (x.2 j) (x'.2 j) :=
  rfl

/-- Every transition into a state with `s'₀ = 0` has probability `0`. -/
@[simp]
lemma transitionKernel_of_snd_zero {x : SnfState k ℓ} {a : Fin (ℓ + 1)} {x' : SnfState k ℓ}
    (hx' : x'.2 0 = 0) : M.transitionKernel x a x' = 0 := by
  rw [transitionKernel_apply]
  have hprod : ∏ j : Fin (ℓ + 1), M.snfTransition a j (x.2 j) (x'.2 j) = 0 := by
    rw [Fin.prod_univ_succ, hx', M.snfTransition_zero_zero, zero_mul]
  rw [hprod, mul_zero]

/-- On next states with `s'₀ = 1`, `transitionKernel` simplifies to
`λ_{i'} ∏_{j=1}^ℓ p^{a,j}_{s_j, s'_j}`. -/
lemma transitionKernel_of_snd_one {x : SnfState k ℓ} {a : Fin (ℓ + 1)} {x' : SnfState k ℓ}
    (hx' : x'.2 0 = 1) :
    M.transitionKernel x a x' =
      M.dischargeProb x'.1 *
        ∏ j : Fin ℓ, M.snfTransition a j.succ (x.2 j.succ) (x'.2 j.succ) := by
  rw [transitionKernel_apply, Fin.prod_univ_succ, hx', M.snfTransition_zero_one, one_mul]

/-- `transitionKernel` is a global Markov transition kernel on `SnfState k ℓ`. -/
theorem isMDPTransitionKernel : IsMDPTransitionKernel M.transitionKernel := by
  intro a
  refine ⟨fun x x' ↦ mul_nonneg (M.dischargeProb_nonneg x'.1) ?_, fun x ↦ ?_⟩
  · exact Finset.prod_nonneg fun j _ ↦ M.snfTransition_nonneg a j (x.2 j) (x'.2 j)
  · simp_rw [Matrix.of_apply, transitionKernel_apply]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, M.sum_dischargeProb, one_mul,
      ← Fintype.prod_sum (fun j s' ↦ M.snfTransition a j (x.2 j) s')]
    exact Finset.prod_eq_one fun j _ ↦ M.snfTransition_sum_eq_one a j (x.2 j)

/-- `transitionKernel` is a feasible MDP transition kernel for `M.feasibleActions`. -/
theorem isFeasibleMDPKernel : IsFeasibleMDPKernel M.feasibleActions M.transitionKernel :=
  M.isMDPTransitionKernel.isFeasibleMDPKernel M.feasibleActions

/-- Total cardinality `M = ∑_{x ∈ 𝕏} |A(x)|` of the feasible state-action space. -/
def feasibleActionCount : ℕ :=
  ∑ x : SnfState k ℓ, (M.feasibleActions x).card

/-- Definitional equality for `feasibleActionCount`. -/
lemma feasibleActionCount_def :
    M.feasibleActionCount = ∑ x : SnfState k ℓ, (M.feasibleActions x).card :=
  rfl

/-- `|𝕏| ≤ feasibleActionCount M` since every state has at least one feasible action. -/
lemma card_snfState_le_feasibleActionCount :
    Fintype.card (SnfState k ℓ) ≤ M.feasibleActionCount := by
  calc Fintype.card (SnfState k ℓ) = ∑ _x : SnfState k ℓ, 1 := by simp
    _ ≤ ∑ x : SnfState k ℓ, (M.feasibleActions x).card := Finset.sum_le_sum fun x _ ↦
        Finset.card_pos.mpr (M.feasibleActions_nonempty x)

/-! ### 2. Discounted-Cost Optimality Equations (Proposition `prop:dcoe`) -/

/-- The discounted Bellman operator `T v(x) = min_{a ∈ A(x)} { r^a_i + α ∑_{x'} P(x'|x,a) v(x') }`
for the SNF transfer MDP. -/
noncomputable def bellmanOp (α : ℝ) (v : SnfState k ℓ → ℝ) (x : SnfState k ℓ) : ℝ :=
  feasibleBellmanOp M.transitionKernel M.cost M.feasibleActions M.feasibleActions_nonempty α v x

/-- Definitional equality for `bellmanOp`. -/
lemma bellmanOp_def (α : ℝ) (v : SnfState k ℓ → ℝ) (x : SnfState k ℓ) :
    M.bellmanOp α v x =
      feasibleBellmanOp M.transitionKernel M.cost M.feasibleActions M.feasibleActions_nonempty
        α v x :=
  rfl

/-- Explicit `Finset.inf'` evaluation of `bellmanOp`. -/
@[simp]
lemma bellmanOp_apply (α : ℝ) (v : SnfState k ℓ → ℝ) (x : SnfState k ℓ) :
    M.bellmanOp α v x = Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x)
      (fun a ↦ M.cost x a + α * ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * v x') :=
  feasibleBellmanOp_apply M.transitionKernel M.cost M.feasibleActions
    M.feasibleActions_nonempty α v x

/-- Explicit paper-form expansion of `bellmanOp` summed over next states with `s'₀ = 1`. -/
theorem bellmanOp_eq_reachable_sum (α : ℝ) (v : SnfState k ℓ → ℝ) (x : SnfState k ℓ) :
    M.bellmanOp α v x = Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x)
      (fun a ↦ M.readmissionRate x.1 a + α * ∑ x' : ReachableState k ℓ,
        M.dischargeProb x'.1 *
          (∏ j : Fin ℓ, M.snfTransition a j.succ (x.2 j.succ) (x'.2 j)) *
          v (toSnfState x')) := by
  rw [bellmanOp_apply]
  refine congrArg (Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x)) ?_
  funext a
  congr 2
  have hsplit : ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * v x' =
      ∑ x' ∈ Finset.univ.filter (fun y : SnfState k ℓ ↦ y.2 0 = 1),
        M.transitionKernel x a x' * v x' := by
    symm
    refine Finset.sum_filter_of_ne fun y _ hy ↦ ?_
    by_contra hy1
    have hy0 : y.2 0 = 0 := by
      have hv := (y.2 0).isLt
      have hne : (y.2 0).val ≠ 1 := fun h ↦ hy1 (Fin.ext h)
      apply Fin.ext
      change (y.2 0).val = 0
      omega
    exact hy (by rw [M.transitionKernel_of_snd_zero hy0, zero_mul])
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (x' : ReachableState k ℓ) _ ↦ toSnfState x') ?_ ?_ ?_ ?_
  · intro x' _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro x₁ _ x₂ _ h
    exact toSnfState_injective h
  · intro y hy
    have hy1 : y.2 0 = 1 := (Finset.mem_filter.mp hy).2
    exact ⟨ofSnfState y, Finset.mem_univ _, toSnfState_ofSnfState hy1⟩
  · intro x' _
    have hker := M.transitionKernel_of_snd_one (x := x) (a := a) (x' := toSnfState x')
      (toSnfState_snd_zero x')
    simp only [toSnfState_fst, toSnfState_snd_succ] at hker
    rw [hker]

/-- Optimal `α`-discounted expected cost `v_α(x)` over all feasible non-anticipating policies. -/
noncomputable def discountedOptValue (α : ℝ) (x : SnfState k ℓ) : ℝ :=
  feasibleOptValue M.transitionKernel M.cost M.feasibleActions M.feasibleActions_nonempty α x

/-- Definitional equality for `discountedOptValue`. -/
lemma discountedOptValue_def (α : ℝ) (x : SnfState k ℓ) :
    M.discountedOptValue α x =
      feasibleOptValue M.transitionKernel M.cost M.feasibleActions M.feasibleActions_nonempty
        α x :=
  rfl

/-- Bellman fixed-point equation `T v_α = v_α` for `0 ≤ α < 1`. -/
theorem bellmanOp_optValue {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    M.bellmanOp α (M.discountedOptValue α) = M.discountedOptValue α :=
  feasibleBellmanOp_feasibleOptValue M.cost M.feasibleActions_nonempty M.isFeasibleMDPKernel
    hα₀ hα₁

/-- Uniqueness of the discounted Bellman fixed point: any `v` satisfying `T v = v` for
`0 ≤ α < 1` coincides with `M.discountedOptValue α`. -/
theorem eq_discountedOptValue_of_fixedPt {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {v : SnfState k ℓ → ℝ} (hv : M.bellmanOp α v = v) :
    v = M.discountedOptValue α := by
  have hv' : feasibleBellmanOp M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty α v = v := hv
  rw [feasibleBellmanOp_eq_mdpBellmanValueOp] at hv'
  exact eq_mdpOptimalValue_of_fixedPt
    (isMDPTransitionKernel_feasibleKernel M.feasibleActions_nonempty M.isFeasibleMDPKernel)
    (feasibleCost M.feasibleActions M.feasibleActions_nonempty M.cost) hα₀ hα₁ hv'

/-- Every feasible history-dependent policy incurs at least `discountedOptValue α x`. -/
theorem discountedOptValue_le_historyDiscountedCost {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))}
    (hπ : IsFeasibleHistoryPolicy M.feasibleActions π) (x : SnfState k ℓ) :
    M.discountedOptValue α x ≤
      historyDiscountedCost M.transitionKernel M.cost α π x :=
  feasibleOptValue_le_historyDiscountedCost M.feasibleActions_nonempty M.isFeasibleMDPKernel
    M.cost hα₀ hα₁ hπ x

/-- `discountedOptValue α` equals the pointwise infimum of `historyDiscountedCost` over all
feasible non-anticipating policies. -/
theorem discountedOptValue_eq_sInf_historyDiscountedCost {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (x : SnfState k ℓ) :
    M.discountedOptValue α x = sInf
      ((fun π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1)) ↦
          historyDiscountedCost M.transitionKernel M.cost α π x) ''
        {π | IsFeasibleHistoryPolicy M.feasibleActions π}) :=
  feasibleOptValue_eq_sInf_historyDiscountedCost M.feasibleActions_nonempty M.isFeasibleMDPKernel
    M.cost hα₀ hα₁ x

/-- **Sufficiency for discounted Bellman optimality:** any feasible stationary deterministic
rule `f` attaining the minimum in `T v_α` at every state achieves `v_α` and minimizes
`α`-discounted cost over all non-anticipating feasible history-dependent policies. -/
theorem prop_dcoe_stationary_suff {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : IsFeasibleRule M.feasibleActions f)
    (hf_min : ∀ x : SnfState k ℓ,
      M.cost x (f x) + α * ∑ x' : SnfState k ℓ,
        M.transitionKernel x (f x) x' * M.discountedOptValue α x' =
        M.bellmanOp α (M.discountedOptValue α) x) :
    (∀ x : SnfState k ℓ,
        historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x =
          M.discountedOptValue α x) ∧
      ∀ π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1)),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
          historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x ≤
            historyDiscountedCost M.transitionKernel M.cost α π x := by
  have hfp : M.bellmanOp α (M.discountedOptValue α) = M.discountedOptValue α :=
    M.bellmanOp_optValue hα₀ hα₁
  have hf_eq : ∀ x : SnfState k ℓ,
      historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x =
        M.discountedOptValue α x := fun x ↦ by
    have hfp_f : mdpPolicyBellmanOp
        (feasibleKernel M.feasibleActions M.feasibleActions_nonempty M.transitionKernel)
        (feasibleCost M.feasibleActions M.feasibleActions_nonempty M.cost) α
        (deterministicPolicyMatrix f) (M.discountedOptValue α) =
        M.discountedOptValue α := by
      ext s
      rw [mdpPolicyBellmanOp_apply,
        congrFun (mdpPolicyCost_feasibleCost_deterministic M.feasibleActions
          M.feasibleActions_nonempty M.cost hf) s,
        mdpPolicyTransitionMatrix_feasibleKernel_deterministic M.feasibleActions
          M.feasibleActions_nonempty M.transitionKernel hf]
      simp only [Matrix.of_apply]
      exact (hf_min s).trans (congr_fun hfp s)
    have hV_eq := eq_mdpPolicyValue_of_fixedPt
      (isMDPTransitionKernel_feasibleKernel M.feasibleActions_nonempty M.isFeasibleMDPKernel)
      (feasibleCost M.feasibleActions M.feasibleActions_nonempty M.cost) hα₀ hα₁
      (isStochasticMatrix_deterministicPolicyMatrix f) hfp_f
    rw [← historyDiscountedCost_feasible_eq M.feasibleActions_nonempty M.transitionKernel
        M.cost α hf.isFeasibleHistoryPolicy x,
      MdpHistoryPolicy.ofRule_def, historyDiscountedCost_ofStochastic, ← hV_eq]
  refine ⟨hf_eq, fun π hπ x ↦ ?_⟩
  rw [hf_eq x]
  exact M.discountedOptValue_le_historyDiscountedCost hα₀ hα₁ hπ x

/-- Discounted-cost Bellman optimality: for `0 ≤ α < 1`, `v_α = T v_α`, and there exists a
stationary deterministic feasible policy `f_α` attaining the minimum in `T v_α` at every state
and minimizing `α`-discounted cost over all non-anticipating feasible policies. -/
theorem prop_dcoe {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    M.bellmanOp α (M.discountedOptValue α) = M.discountedOptValue α ∧
      ∃ f : SnfState k ℓ → Fin (ℓ + 1), IsFeasibleRule M.feasibleActions f ∧
        (∀ x : SnfState k ℓ,
          M.cost x (f x) + α * ∑ x' : SnfState k ℓ,
            M.transitionKernel x (f x) x' * M.discountedOptValue α x' =
            M.bellmanOp α (M.discountedOptValue α) x) ∧
        (∀ π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1)),
          IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
            historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x ≤
              historyDiscountedCost M.transitionKernel M.cost α π x) := by
  let f := feasibleGreedyRule M.transitionKernel M.cost M.feasibleActions
    M.feasibleActions_nonempty α (M.discountedOptValue α)
  have hf : IsFeasibleRule M.feasibleActions f :=
    isFeasibleRule_feasibleGreedyRule M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty α (M.discountedOptValue α)
  have hspec : ∀ x : SnfState k ℓ, M.cost x (f x) + α * ∑ x' : SnfState k ℓ,
      M.transitionKernel x (f x) x' * M.discountedOptValue α x' =
      M.bellmanOp α (M.discountedOptValue α) x :=
    feasibleGreedyRule_spec M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty α (M.discountedOptValue α)
  exact ⟨M.bellmanOp_optValue hα₀ hα₁, f, hf, hspec,
    (M.prop_dcoe_stationary_suff hα₀ hα₁ hf hspec).2⟩

end SnfTransferModel

end Papers.arxiv_2203_04335
