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

public import Papers.arxiv_2203_04335.Model

/-!
# Average-Cost Optimality Equations for the SNF Patient Transition MDP

Formalizes the average-cost optimality equations (ACOE, Proposition 3.2 and
Appendix A.1) of Alagoz, Alvarez Avendaño, Oruongo, and Zayas-Cabán,
*Optimizing Patient Transitions to Skilled Nursing Facilities* (`arXiv:2203.04335`):

1. **Active closed communicating class (`CoreState M`)**: patient-type support `SuppPatient M`
   (`0 < λ_i`), `CoreState M = SuppPatient M × (Fin ℓ → Fin 2)`, restricted feasible actions,
   costs, and kernel `coreKernel`, and unichainness on `CoreState M` under strict positivity
   `0 < p^{a,j}_{s,s'}` (`j ≥ 1`).
2. **Existence and uniqueness (`prop_acoe_exists`, `prop_acoe_unique`)**: under
   `0 < p^{a,j}_{s,s'} < 1` (`j ≥ 1`), existence of an ACOE solution `(g, h)` across all of
   `SnfState k ℓ` (via `liftCoreBias`) and global uniqueness of the optimal gain `g` and bias
   `h` up to an additive constant on all of `SnfState k ℓ`.
3. **Stationary optimality characterization**: global optimality over all non-anticipating
   history-dependent policies (`prop_acoe_avgGain_le_historyAvgCost`), global sufficiency
   (`prop_acoe_stationary_suff`), and sharp necessity-and-sufficiency on `CoreState M`
   (`prop_acoe_stationary_iff_on_core` and `prop_acoe_stationary_iff_of_pos`).

## Main declarations

* `Papers.arxiv_2203_04335.SnfTransferModel.SuppPatient`,
  `Papers.arxiv_2203_04335.SnfTransferModel.CoreState`,
  `Papers.arxiv_2203_04335.SnfTransferModel.coreToSnf`,
  `Papers.arxiv_2203_04335.SnfTransferModel.liftCoreBias`.
* `Papers.arxiv_2203_04335.SnfTransferModel.prop_acoe_exists`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_acoe_unique`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_acoe_part1`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_acoe_avgGain_le_historyAvgCost`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_acoe_stationary_suff`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_acoe_stationary_iff_on_core`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_acoe_stationary_iff_of_pos`.

## Source correspondence

* `main.tex` (`arXiv:2203.04335`), Section 3.2 Proposition 3.2 and Appendix A.1.

## Formalization notes

* In Proposition 3.2 Part (2), necessity ("only if") fails at transient states with `s₀ = 0` (and at
  `i = 0` when `λ₀ = 0`); `prop_acoe_stationary_iff_on_core` gives the sharp equivalence on the
  closed communicating class `CoreState M`.
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

namespace Papers.arxiv_2203_04335

namespace SnfTransferModel

variable {k ℓ : ℕ} (M : SnfTransferModel k ℓ)

/-! ### 1. Active Closed Communicating Class `CoreState M` -/

/-- Support of `dischargeProb`: patient indices `i` with `0 < λ_i`. -/
abbrev SuppPatient (M : SnfTransferModel k ℓ) : Type :=
  {i : Fin (k + 1) // 0 < M.dischargeProb i}

/-- Active closed communicating states `CoreState M = SuppPatient M × (Fin ℓ → Fin 2)` inside
`ReachableState k ℓ`. -/
abbrev CoreState (M : SnfTransferModel k ℓ) : Type :=
  M.SuppPatient × (Fin ℓ → Fin 2)

/-- `SuppPatient M` is always nonempty because `∑ i, λ_i = 1`. -/
lemma nonempty_suppPatient : Nonempty M.SuppPatient := by
  by_contra hnone
  have hzero : ∀ i : Fin (k + 1), M.dischargeProb i = 0 := fun i ↦ by
    have hnn := M.dischargeProb_nonneg i
    by_contra hne
    exact hnone ⟨⟨i, lt_of_le_of_ne hnn (Ne.symm hne)⟩⟩
  have hsum := M.sum_dischargeProb
  simp [hzero] at hsum

/-- `CoreState M` is always nonempty. -/
lemma nonempty_coreState : Nonempty M.CoreState := by
  have := M.nonempty_suppPatient
  exact ⟨(Classical.arbitrary _, fun _ ↦ 1)⟩

/-- Embed a `CoreState M` into `SnfState k ℓ`. -/
def coreToSnf (x : M.CoreState) : SnfState k ℓ :=
  (x.1.1, Fin.cons 1 x.2)

/-- Definitional equality for `coreToSnf`. -/
lemma coreToSnf_def (x : M.CoreState) : M.coreToSnf x = (x.1.1, Fin.cons 1 x.2) :=
  rfl

/-- First coordinate of `coreToSnf`. -/
@[simp]
lemma coreToSnf_fst (x : M.CoreState) : (M.coreToSnf x).1 = x.1.1 :=
  rfl

/-- `coreToSnf x` always has dummy SNF coordinate `s₀ = 1`. -/
@[simp]
lemma coreToSnf_snd_zero (x : M.CoreState) : (M.coreToSnf x).2 0 = 1 :=
  rfl

/-- `coreToSnf x` agrees with `x.2` on real SNFs `j.succ`. -/
@[simp]
lemma coreToSnf_snd_succ (x : M.CoreState) (j : Fin ℓ) :
    (M.coreToSnf x).2 j.succ = x.2 j :=
  rfl

/-- Embed a `CoreState M` into `ReachableState k ℓ`. -/
def coreToReachable (x : M.CoreState) : ReachableState k ℓ :=
  (x.1.1, x.2)

/-- Injectivity of `coreToSnf`. -/
lemma coreToSnf_injective : Function.Injective M.coreToSnf := by
  intro ⟨⟨i₁, _⟩, s₁⟩ ⟨⟨i₂, _⟩, s₂⟩ h
  have hi : i₁ = i₂ := congrArg Prod.fst h
  subst hi
  have hs : s₁ = s₂ := funext fun j ↦ by
    have hj := congrFun (congrArg Prod.snd h) j.succ
    simpa [coreToSnf] using hj
  subst hs
  rfl

/-- Feasible actions restricted to `CoreState M`. -/
def coreActions (x : M.CoreState) : Finset (Fin (ℓ + 1)) :=
  M.feasibleActions (M.coreToSnf x)

/-- Definitional equality for `coreActions`. -/
lemma coreActions_def (x : M.CoreState) :
    M.coreActions x = M.feasibleActions (M.coreToSnf x) :=
  rfl

/-- Nonemptiness of `coreActions`. -/
lemma coreActions_nonempty (x : M.CoreState) : (M.coreActions x).Nonempty :=
  M.feasibleActions_nonempty (M.coreToSnf x)

/-- Transition kernel restricted to `CoreState M`. -/
def coreKernel (x : M.CoreState) (a : Fin (ℓ + 1)) (x' : M.CoreState) : ℝ :=
  M.transitionKernel (M.coreToSnf x) a (M.coreToSnf x')

/-- Definitional equality for `coreKernel`. -/
lemma coreKernel_def (x : M.CoreState) (a : Fin (ℓ + 1)) (x' : M.CoreState) :
    M.coreKernel x a x' = M.transitionKernel (M.coreToSnf x) a (M.coreToSnf x') :=
  rfl

/-- Immediate cost restricted to `CoreState M`. -/
def coreCost (x : M.CoreState) (a : Fin (ℓ + 1)) : ℝ :=
  M.cost (M.coreToSnf x) a

/-- Definitional equality for `coreCost`. -/
lemma coreCost_def (x : M.CoreState) (a : Fin (ℓ + 1)) :
    M.coreCost x a = M.cost (M.coreToSnf x) a :=
  rfl

/-- Every transition from any state `x : SnfState k ℓ` to a state outside the image of `coreToSnf`
has probability `0`. -/
lemma transitionKernel_eq_zero_of_not_core (x : SnfState k ℓ) (a : Fin (ℓ + 1))
    {x' : SnfState k ℓ} (hx' : x'.2 0 = 0 ∨ M.dischargeProb x'.1 = 0) :
    M.transitionKernel x a x' = 0 := by
  rcases hx' with h0 | hp
  · exact M.transitionKernel_of_snd_zero h0
  · simp [transitionKernel_apply, hp]

/-- Transition expectation of any `v : SnfState k ℓ → ℝ` reduces to a sum over `CoreState M`. -/
lemma sum_transitionKernel_eq_core (x : SnfState k ℓ) (a : Fin (ℓ + 1))
    (v : SnfState k ℓ → ℝ) :
    ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * v x' =
      ∑ y : M.CoreState, M.transitionKernel x a (M.coreToSnf y) * v (M.coreToSnf y) := by
  let S : Finset (SnfState k ℓ) :=
    Finset.univ.filter (fun z : SnfState k ℓ ↦ z.2 0 = 1 ∧ 0 < M.dischargeProb z.1)
  have hsub : ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * v x' =
      ∑ x' ∈ S, M.transitionKernel x a x' * v x' := by
    symm
    refine Finset.sum_filter_of_ne fun z _ hz ↦ ?_
    by_contra hznot
    have hz' : z.2 0 = 0 ∨ M.dischargeProb z.1 = 0 := by
      by_cases h0 : z.2 0 = 1
      · right
        have hnn := M.dischargeProb_nonneg z.1
        by_contra hne
        exact hznot ⟨h0, lt_of_le_of_ne hnn (Ne.symm hne)⟩
      · left
        have hv := (z.2 0).isLt
        have hne : (z.2 0).val ≠ 1 := fun h ↦ h0 (Fin.ext h)
        apply Fin.ext
        change (z.2 0).val = 0
        omega
    exact hz (by rw [M.transitionKernel_eq_zero_of_not_core x a hz', zero_mul])
  rw [hsub]
  symm
  refine Finset.sum_bij (fun y _ ↦ M.coreToSnf y) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, y.1.2⟩
  · intro y₁ _ y₂ _ h
    exact M.coreToSnf_injective h
  · intro z hz
    obtain ⟨hz1, hzp⟩ := (Finset.mem_filter.mp hz).2
    refine ⟨(⟨z.1, hzp⟩, fun j ↦ z.2 j.succ), Finset.mem_univ _, ?_⟩
    rcases z with ⟨i, s⟩
    refine Prod.ext rfl (funext fun j₀ ↦ ?_)
    refine Fin.cases ?_ (fun j ↦ ?_) j₀
    · simpa [coreToSnf] using hz1.symm
    · rfl
  · intro _ _; rfl

/-- `coreKernel` is a feasible MDP kernel on `CoreState M`. -/
lemma isFeasibleMDPKernel_coreKernel :
    IsFeasibleMDPKernel M.coreActions M.coreKernel := by
  intro x a _
  refine ⟨fun x' ↦ M.isMDPTransitionKernel.nonneg (M.coreToSnf x) a (M.coreToSnf x'), ?_⟩
  have h := M.sum_transitionKernel_eq_core (M.coreToSnf x) a (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  dsimp only [coreKernel]
  rw [← h]
  exact M.isMDPTransitionKernel.sum_eq_one (M.coreToSnf x) a

/-- Strict positivity of real-SNF transitions implies strict positivity of transitions into
every `CoreState M`. -/
lemma transitionKernel_core_pos_of_pos
    (hpos : ∀ a : Fin (ℓ + 1), ∀ j : Fin ℓ, ∀ s s' : Fin 2,
      0 < M.snfTransition a j.succ s s')
    (x : SnfState k ℓ) (a : Fin (ℓ + 1)) (y : M.CoreState) :
    0 < M.transitionKernel x a (M.coreToSnf y) := by
  have hker := M.transitionKernel_of_snd_one (x := x) (a := a) (x' := M.coreToSnf y) rfl
  rw [hker]
  refine mul_pos y.1.2 (Finset.prod_pos fun j _ ↦ ?_)
  simpa [coreToSnf] using hpos a j (x.2 j.succ) (y.2 j)

/-- On `CoreState M`, strict positivity of real-SNF transitions makes `coreKernel` a strictly
positive feasible unichain MDP. -/
lemma isFeasibleUnichainMDP_core_of_pos
    (hpos : ∀ a : Fin (ℓ + 1), ∀ j : Fin ℓ, ∀ s s' : Fin 2,
      0 < M.snfTransition a j.succ s s') :
    IsFeasibleUnichainMDP M.coreKernel M.coreActions := by
  have := M.nonempty_coreState
  exact (isFeasibleUnichainMDP_of_pos M.coreActions_nonempty M.isFeasibleMDPKernel_coreKernel
    (fun x a _ y ↦ M.transitionKernel_core_pos_of_pos hpos (M.coreToSnf x) a y)).1

/-! ### 2. ACOE Existence and Uniqueness (`prop:acoe` Part 1) -/

/-- Lift a relative value function `h_core : M.CoreState → ℝ` to all of `SnfState k ℓ` so that
the ACOE holds identically at every state (including transient `s₀ = 0` or `λ_i = 0`). -/
noncomputable def liftCoreBias (g : ℝ) (h_core : M.CoreState → ℝ) (x : SnfState k ℓ) : ℝ :=
  if hx : x.2 0 = 1 ∧ 0 < M.dischargeProb x.1 then
    h_core (⟨x.1, hx.2⟩, fun j ↦ x.2 j.succ)
  else
    Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x)
      (fun a ↦ M.cost x a + ∑ y : M.CoreState,
        M.transitionKernel x a (M.coreToSnf y) * h_core y) - g

private lemma liftCoreBias_coreToSnf (g : ℝ) (h_core : M.CoreState → ℝ) (y : M.CoreState) :
    M.liftCoreBias g h_core (M.coreToSnf y) = h_core y := by
  dsimp only [liftCoreBias]
  split_ifs with h
  · rfl
  · exact (h ⟨rfl, y.1.2⟩).elim

/-- Existence of an ACOE solution: under `0 < p^{a,j}_{s,s'}` for all `a` and `j ≥ 1`, there
exists `(g, h)` on `SnfState k ℓ` satisfying the feasible average-cost optimality equation
`g + h x = min_{a ∈ A(x)} { r^a_i + ∑_{x'} P(x'|x,a) h x' }`. -/
theorem prop_acoe_exists
    (hpos : ∀ a : Fin (ℓ + 1), ∀ j : Fin ℓ, ∀ s s' : Fin 2,
      0 < M.snfTransition a j.succ s s') :
    ∃ (g : ℝ) (h : SnfState k ℓ → ℝ),
      IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
        M.feasibleActions_nonempty g h := by
  have hUni := M.isFeasibleUnichainMDP_core_of_pos hpos
  obtain ⟨g, h_core, hsol⟩ := exists_isFeasibleAvgBellmanSol M.coreActions_nonempty hUni M.coreCost
  refine ⟨g, M.liftCoreBias g h_core, fun x ↦ ?_⟩
  have hsum_eq (a : Fin (ℓ + 1)) :
      ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.liftCoreBias g h_core x' =
        ∑ y : M.CoreState, M.transitionKernel x a (M.coreToSnf y) * h_core y := by
    rw [M.sum_transitionKernel_eq_core]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [M.liftCoreBias_coreToSnf]
  simp_rw [hsum_eq]
  by_cases hx : x.2 0 = 1 ∧ 0 < M.dischargeProb x.1
  · let xc : M.CoreState := (⟨x.1, hx.2⟩, fun j ↦ x.2 j.succ)
    have hxc : M.coreToSnf xc = x := by
      rcases x with ⟨i, s⟩
      refine Prod.ext rfl (funext fun j₀ ↦ ?_)
      refine Fin.cases ?_ (fun j ↦ ?_) j₀
      · simpa [coreToSnf, xc] using hx.1.symm
      · rfl
    have hxc_sol := hsol xc
    simpa [liftCoreBias, hx, coreCost, coreKernel, coreActions, hxc] using hxc_sol
  · simp [liftCoreBias, hx]

/-- Uniqueness of ACOE solutions: under `0 < p^{a,j}_{s,s'}` for `j ≥ 1`, any two solutions
`(g₁, h₁)` and `(g₂, h₂)` of the feasible ACOE on `SnfState k ℓ` have identical optimal gain
`g₁ = g₂` and relative value functions differing by a global constant across all states of
`SnfState k ℓ` (including `s₀ = 0`). -/
theorem prop_acoe_unique
    (hpos : ∀ a : Fin (ℓ + 1), ∀ j : Fin ℓ, ∀ s s' : Fin 2,
      0 < M.snfTransition a j.succ s s')
    {g₁ g₂ : ℝ} {h₁ h₂ : SnfState k ℓ → ℝ}
    (hsol₁ : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g₁ h₁)
    (hsol₂ : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g₂ h₂) :
    g₁ = g₂ ∧ ∃ C : ℝ, ∀ x : SnfState k ℓ, h₁ x - h₂ x = C := by
  have := M.nonempty_coreState
  have hrc (h : SnfState k ℓ → ℝ) {g : ℝ}
      (hsol : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
        M.feasibleActions_nonempty g h) :
      IsFeasibleAvgBellmanSol M.coreKernel M.coreCost M.coreActions M.coreActions_nonempty g
        (fun y ↦ h (M.coreToSnf y)) := fun y ↦ by
    have hs := hsol (M.coreToSnf y)
    dsimp only [coreActions, coreCost, coreKernel]
    simp_rw [M.sum_transitionKernel_eq_core] at hs
    exact hs
  obtain ⟨hg, C, hC⟩ := eq_const_add_of_isFeasibleAvgBellmanSol_of_pos M.coreActions_nonempty
    M.isFeasibleMDPKernel_coreKernel
    (fun x a _ y ↦ M.transitionKernel_core_pos_of_pos hpos (M.coreToSnf x) a y)
    (hrc h₁ hsol₁) (hrc h₂ hsol₂)
  refine ⟨hg, C, fun x ↦ ?_⟩
  have h1x := hsol₁ x
  have h2x := hsol₂ x
  simp_rw [M.sum_transitionKernel_eq_core] at h1x h2x
  have hsum_eq (a : Fin (ℓ + 1)) :
      ∑ y : M.CoreState, M.transitionKernel x a (M.coreToSnf y) * h₁ (M.coreToSnf y) =
        (∑ y : M.CoreState, M.transitionKernel x a (M.coreToSnf y) * h₂ (M.coreToSnf y)) + C := by
    have hpt : ∀ y : M.CoreState,
        M.transitionKernel x a (M.coreToSnf y) * h₁ (M.coreToSnf y) =
          M.transitionKernel x a (M.coreToSnf y) * (h₂ (M.coreToSnf y) + C) := fun y ↦ by
      congr 1; linarith [hC y]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsum1 : ∑ y : M.CoreState, M.transitionKernel x a (M.coreToSnf y) = 1 := by
      have h := M.sum_transitionKernel_eq_core x a (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h
      rw [← h]
      exact M.isMDPTransitionKernel.sum_eq_one x a
    rw [hsum1, one_mul]
  have hinf_eq :
      Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x)
          (fun a ↦ M.cost x a + ∑ y : M.CoreState,
            M.transitionKernel x a (M.coreToSnf y) * h₁ (M.coreToSnf y)) =
        Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x)
          (fun a ↦ M.cost x a + ∑ y : M.CoreState,
            M.transitionKernel x a (M.coreToSnf y) * h₂ (M.coreToSnf y)) + C := by
    let f1 : Fin (ℓ + 1) → ℝ := fun a ↦ M.cost x a + ∑ y : M.CoreState,
      M.transitionKernel x a (M.coreToSnf y) * h₁ (M.coreToSnf y)
    let f2 : Fin (ℓ + 1) → ℝ := fun a ↦ M.cost x a + ∑ y : M.CoreState,
      M.transitionKernel x a (M.coreToSnf y) * h₂ (M.coreToSnf y)
    have hpt : ∀ a, f1 a = f2 a + C := fun a ↦ by
      dsimp only [f1, f2]; rw [hsum_eq a]; ring
    change Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x) f1 =
      Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x) f2 + C
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) f2
      have hle := Finset.inf'_le f1 ha
      linarith [hpt a]
    · refine Finset.le_inf' _ _ fun a ha ↦ ?_
      have hle := Finset.inf'_le f2 ha
      linarith [hpt a]
  linarith

/-! ### 3. Stationary Optimality Characterization (`prop:acoe` Part 2) -/

/-- Optimal average cost `g` bounds `historyAvgCostInf` and `historyAvgCostSup` below for ALL
feasible non-anticipating history-dependent policies on `SnfState k ℓ`. -/
theorem prop_acoe_avgGain_le_historyAvgCost {g : ℝ} {h : SnfState k ℓ → ℝ}
    (hsol : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g h)
    {π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))}
    (hπ : IsFeasibleHistoryPolicy M.feasibleActions π) (x : SnfState k ℓ) :
    g ≤ historyAvgCostInf M.transitionKernel M.cost π x ∧
      g ≤ historyAvgCostSup M.transitionKernel M.cost π x :=
  ⟨avgGain_le_historyAvgCostInf M.isFeasibleMDPKernel hsol hπ x,
   avgGain_le_historyAvgCostSup M.isFeasibleMDPKernel hsol hπ x⟩

/-- Any stationary deterministic rule `f` solving the Poisson equation
`g + h x = c(x, f x) + ∑ P(x'|x, f x) h x'` across all `x : SnfState k ℓ` has long-run average
cost `g` (in both `liminf` and `limsup` senses) from every initial state. -/
theorem stationaryAvgCost_eq_of_poisson {g : ℝ} {h : SnfState k ℓ → ℝ}
    {f : SnfState k ℓ → Fin (ℓ + 1)}
    (hf_min : ∀ x : SnfState k ℓ,
      g + h x = M.cost x (f x) + ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * h x') :
    ∀ x : SnfState k ℓ,
      historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g ∧
      historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g := by
  let Pmat : Matrix (SnfState k ℓ) (SnfState k ℓ) ℝ :=
    Matrix.of fun y y' ↦ M.transitionKernel y (f y) y'
  have hbound : ∀ (N : ℕ) (x : SnfState k ℓ),
      ∑ t ∈ Finset.range N,
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x =
        (N : ℝ) * g + h x - ∑ x' : SnfState k ℓ, (Pmat ^ N) x x' * h x' := by
    intro N
    induction N with
    | zero =>
      intro x
      simp [Matrix.one_apply]
    | succ N ih =>
      intro x
      have hlhs : ∑ t ∈ Finset.range (N + 1),
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x =
          M.cost x (f x) + ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
            ∑ t ∈ Finset.range N,
              historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x₁ := by
        rw [Finset.sum_range_succ', historyStageCost_ofRule_zero, add_comm]
        congr 1
        calc ∑ t ∈ Finset.range N,
              historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) (t + 1) x
            = ∑ t ∈ Finset.range N, ∑ x₁ : SnfState k ℓ,
                M.transitionKernel x (f x) x₁ *
                  historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x₁ :=
              Finset.sum_congr rfl fun t _ ↦
                historyStageCost_ofRule_succ M.transitionKernel M.cost f t x
          _ = ∑ x₁ : SnfState k ℓ, ∑ t ∈ Finset.range N,
                M.transitionKernel x (f x) x₁ *
                  historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x₁ :=
              Finset.sum_comm
          _ = ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
                ∑ t ∈ Finset.range N,
                  historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x₁ :=
              Finset.sum_congr rfl fun x₁ _ ↦ by rw [Finset.mul_sum]
      rw [hlhs]
      have hsub1 : ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
            ∑ t ∈ Finset.range N,
              historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x₁ =
          ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
            ((N : ℝ) * g + h x₁ - ∑ x' : SnfState k ℓ, (Pmat ^ N) x₁ x' * h x') :=
        Finset.sum_congr rfl fun x₁ _ ↦ by rw [ih x₁]
      have hsub2 : ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
            ((N : ℝ) * g + h x₁ - ∑ x' : SnfState k ℓ, (Pmat ^ N) x₁ x' * h x') =
          (∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ * ((N : ℝ) * g)) +
            (∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ * h x₁) -
            (∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
              ∑ x' : SnfState k ℓ, (Pmat ^ N) x₁ x' * h x') := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hconst : ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ * ((N : ℝ) * g) =
          (N : ℝ) * g := by
        rw [← Finset.sum_mul, M.isMDPTransitionKernel.sum_eq_one x (f x), one_mul]
      have hpow : ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
            ∑ x' : SnfState k ℓ, (Pmat ^ N) x₁ x' * h x' =
          ∑ x' : SnfState k ℓ, (Pmat ^ (N + 1)) x x' * h x' := by
        have hmul_eq (x₁ x' : SnfState k ℓ) :
            M.transitionKernel x (f x) x₁ * ((Pmat ^ N) x₁ x' * h x') =
              (Pmat x x₁ * (Pmat ^ N) x₁ x') * h x' := by
          change M.transitionKernel x (f x) x₁ * ((Pmat ^ N) x₁ x' * h x') =
            ((Matrix.of fun y y' ↦ M.transitionKernel y (f y) y') x x₁ *
              (Pmat ^ N) x₁ x') * h x'
          rw [Matrix.of_apply]
          ring
        calc ∑ x₁ : SnfState k ℓ, M.transitionKernel x (f x) x₁ *
                ∑ x' : SnfState k ℓ, (Pmat ^ N) x₁ x' * h x'
            = ∑ x₁ : SnfState k ℓ, ∑ x' : SnfState k ℓ,
                M.transitionKernel x (f x) x₁ * ((Pmat ^ N) x₁ x' * h x') :=
              Finset.sum_congr rfl fun x₁ _ ↦ by rw [Finset.mul_sum]
          _ = ∑ x' : SnfState k ℓ, ∑ x₁ : SnfState k ℓ,
                M.transitionKernel x (f x) x₁ * ((Pmat ^ N) x₁ x' * h x') :=
              Finset.sum_comm
          _ = ∑ x' : SnfState k ℓ, (∑ x₁ : SnfState k ℓ, Pmat x x₁ * (Pmat ^ N) x₁ x') * h x' :=
              Finset.sum_congr rfl fun x' _ ↦ by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun x₁ _ ↦ hmul_eq x₁ x'
          _ = ∑ x' : SnfState k ℓ, (Pmat ^ (N + 1)) x x' * h x' := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [pow_succ', Matrix.mul_apply]
      rw [hsub1, hsub2, hconst, hpow]
      push_cast
      linarith [hf_min x]
  intro x
  have hStoch : IsStochasticMatrix Pmat := by
    refine ⟨fun y y' ↦ M.isMDPTransitionKernel.nonneg y (f y) y', fun y ↦ ?_⟩
    simpa [Pmat] using M.isMDPTransitionKernel.sum_eq_one y (f y)
  have hpow_stoch (N : ℕ) : IsStochasticMatrix (Pmat ^ N) := hStoch.pow N
  have hcesaro : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N,
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x)
      atTop (𝓝 g) := by
    have heq (N : ℕ) (hN : 1 ≤ N) :
        (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x =
          g + (h x - ∑ x' : SnfState k ℓ, (Pmat ^ N) x x' * h x') / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [hbound N x]
      field_simp [hNpos.ne']
      ring
    have hrem : Tendsto (fun N : ℕ ↦ (h x - ∑ x' : SnfState k ℓ,
        (Pmat ^ N) x x' * h x') / (N : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖h‖))
      by_cases hN : N = 0
      · subst hN; simp
      · have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hNpos]
        refine div_le_div_of_nonneg_right ?_ hNpos
        have hb1 : |h x| ≤ ‖h‖ := Real.norm_eq_abs (h x) ▸ norm_le_pi_norm h x
        have hb2 : |∑ x' : SnfState k ℓ, (Pmat ^ N) x x' * h x'| ≤ ‖h‖ := by
          calc |∑ x' : SnfState k ℓ, _ * h x'|
              ≤ ∑ x' : SnfState k ℓ, |_ * h x'| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x' : SnfState k ℓ, (Pmat ^ N) x x' * |h x'| :=
              Finset.sum_congr rfl fun x' _ ↦ by
                rw [abs_mul, abs_of_nonneg ((hpow_stoch N).nonneg x x')]
            _ ≤ ∑ x' : SnfState k ℓ, (Pmat ^ N) x x' * ‖h‖ :=
              Finset.sum_le_sum fun x' _ ↦
                mul_le_mul_of_nonneg_left (Real.norm_eq_abs (h x') ▸ norm_le_pi_norm h x')
                  ((hpow_stoch N).nonneg x x')
            _ = ‖h‖ := by rw [← Finset.sum_mul, (hpow_stoch N).row_sum x, one_mul]
        calc |h x - ∑ x' : SnfState k ℓ, _| ≤ |h x| + |∑ x' : SnfState k ℓ, _| :=
              abs_sub _ _
          _ ≤ ‖h‖ + ‖h‖ := add_le_add hb1 hb2
          _ = 2 * ‖h‖ := by ring
    refine Tendsto.congr' ?_ (by simpa only [add_zero] using tendsto_const_nhds.add hrem)
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (heq N hN).symm
  exact ⟨hcesaro.liminf_eq, hcesaro.limsup_eq⟩

/-- Stationary sufficiency for average-cost optimality: every stationary deterministic feasible
rule `f` attaining the ACOE minimum at every state of `SnfState k ℓ` achieves the optimal average
cost `g` (in both `liminf` and `limsup` Cesàro senses) from every initial state `x : SnfState k ℓ`.
-/
theorem prop_acoe_stationary_suff {g : ℝ} {h : SnfState k ℓ → ℝ}
    (_hsol : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g h)
    {f : SnfState k ℓ → Fin (ℓ + 1)} (_hf : IsFeasibleRule M.feasibleActions f)
    (hf_min : ∀ x : SnfState k ℓ,
      g + h x = M.cost x (f x) + ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * h x') :
    ∀ x : SnfState k ℓ,
      historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g ∧
      historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g :=
  M.stationaryAvgCost_eq_of_poisson hf_min

/-- Under strictly positive real-SNF transitions `0 < p^{a,j}_{s,s'}` (`j ≥ 1`), there exists an
ACOE solution `(g, h)` on `SnfState k ℓ` such that `g` is the minimum `liminf` and `limsup`
long-run average cost over all feasible non-anticipating history-dependent policies (attained by
a stationary deterministic rule from every initial state), `g` is unique, and `h` is unique up to
a global additive constant. -/
theorem prop_acoe_part1
    (hpos : ∀ a : Fin (ℓ + 1), ∀ j : Fin ℓ, ∀ s s' : Fin 2,
      0 < M.snfTransition a j.succ s s') :
    ∃ (g : ℝ) (h : SnfState k ℓ → ℝ),
      IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
        M.feasibleActions_nonempty g h ∧
      (∃ f : SnfState k ℓ → Fin (ℓ + 1), IsFeasibleRule M.feasibleActions f ∧
        ∀ x : SnfState k ℓ,
          historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g ∧
          historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g) ∧
      (∀ (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
          g ≤ historyAvgCostInf M.transitionKernel M.cost π x ∧
          g ≤ historyAvgCostSup M.transitionKernel M.cost π x) ∧
      (∀ {g' : ℝ} {h' : SnfState k ℓ → ℝ},
        IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
          M.feasibleActions_nonempty g' h' →
          g' = g ∧ ∃ C : ℝ, ∀ x : SnfState k ℓ, h' x - h x = C) := by
  obtain ⟨g, h, hsol⟩ := M.prop_acoe_exists hpos
  let f := feasibleGreedyRule M.transitionKernel M.cost M.feasibleActions
    M.feasibleActions_nonempty 1 h
  have hf : IsFeasibleRule M.feasibleActions f :=
    isFeasibleRule_feasibleGreedyRule M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty 1 h
  have hf_min : ∀ x : SnfState k ℓ,
      g + h x = M.cost x (f x) + ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * h x' := by
    intro x
    have hspec := feasibleGreedyRule_spec M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty 1 h x
    rw [one_mul, feasibleBellmanOp_apply] at hspec
    simp_rw [one_mul] at hspec
    exact (hsol x).trans hspec.symm
  exact ⟨g, h, hsol, ⟨f, hf, M.prop_acoe_stationary_suff hsol hf hf_min⟩,
    fun _ hπ x ↦ M.prop_acoe_avgGain_le_historyAvgCost hsol hπ x,
    fun hsol' ↦ M.prop_acoe_unique hpos hsol' hsol⟩

private lemma cesaro_shift_tendsto_of_core
    {f f_rep : SnfState k ℓ → Fin (ℓ + 1)}
    (hf_rep : IsFeasibleRule M.feasibleActions f_rep)
    {g : ℝ}
    (hrep_opt : ∀ x : SnfState k ℓ,
      historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) x = g ∧
      historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) x = g)
    (hstage_core_eq : ∀ t (y : M.CoreState),
      historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t (M.coreToSnf y) =
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
          (M.coreToSnf y))
    (x : SnfState k ℓ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N,
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x)
      atTop (𝓝 g) := by
  have hdiff (t : ℕ) :
      historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) (t + 1) x =
        ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
            (M.coreToSnf y) := by
    rw [historyStageCost_ofRule_succ, M.sum_transitionKernel_eq_core]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hstage_core_eq t y]
  let c0 : ℝ := historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) 0 x
  have hterm (y : M.CoreState) : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N,
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
          (M.coreToSnf y))
      atTop (𝓝 g) := by
    have hBdd := isBoundedUnder_cesaro_historyStageCost M.isFeasibleMDPKernel M.cost
      hf_rep.isFeasibleHistoryPolicy (M.coreToSnf y)
    exact tendsto_of_liminf_eq_limsup (hrep_opt (M.coreToSnf y)).1
      (hrep_opt (M.coreToSnf y)).2 hBdd.1 hBdd.2
  have hmix : Tendsto (fun N : ℕ ↦ ∑ y : M.CoreState,
      M.transitionKernel x (f x) (M.coreToSnf y) * ((1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N,
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
            (M.coreToSnf y)))
      atTop (𝓝 g) := by
    classical
    have hgen : ∀ S : Finset M.CoreState, Tendsto (fun N : ℕ ↦ ∑ y ∈ S,
        M.transitionKernel x (f x) (M.coreToSnf y) * ((1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N,
            historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
              (M.coreToSnf y)))
        atTop (𝓝 (∑ y ∈ S, M.transitionKernel x (f x) (M.coreToSnf y) * g)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert y s hy ihs =>
        simp only [Finset.sum_insert hy]
        exact (tendsto_const_nhds.mul (hterm y)).add ihs
    have hsum1 : ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) * g = g := by
      rw [← Finset.sum_mul]
      have h1 := M.sum_transitionKernel_eq_core x (f x) (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at h1
      rw [← h1, M.isMDPTransitionKernel.sum_eq_one x (f x), one_mul]
    simpa only [hsum1] using hgen Finset.univ
  have hc0 : Tendsto (fun N : ℕ ↦ (c0 - ∑ y : M.CoreState,
      M.transitionKernel x (f x) (M.coreToSnf y) *
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) N
          (M.coreToSnf y)) / (N + 1 : ℝ))
      atTop (𝓝 0) := by
    obtain ⟨B, -, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s a, |M.cost s a| ≤ B := by
      exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun sa : SnfState k ℓ × Fin (ℓ + 1) ↦
        |M.cost sa.1 sa.2|), le_trans (abs_nonneg _) (Finset.le_sup'
          (fun sa : SnfState k ℓ × Fin (ℓ + 1) ↦ |M.cost sa.1 sa.2|)
          (Finset.mem_univ (x, (0 : Fin (ℓ + 1))))),
        fun s a ↦ Finset.le_sup'
          (fun sa : SnfState k ℓ × Fin (ℓ + 1) ↦ |M.cost sa.1 sa.2|)
          (Finset.mem_univ (s, a))⟩
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * B)).comp (tendsto_add_atTop_nat 1))
    have hNpos : (0 : ℝ) ≤ (N + 1 : ℝ) := by positivity
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos
    have hc0_le : |c0| ≤ B := by
      simp only [c0, historyStageCost_ofRule_zero]
      exact hB x (f x)
    have hstage_le (m : ℕ) (y : M.CoreState) :
        |historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) m
          (M.coreToSnf y)| ≤ B := by
      induction m generalizing y with
      | zero =>
        rw [historyStageCost_ofRule_zero]
        exact hB _ _
      | succ m ihm =>
        rw [historyStageCost_ofRule_succ, M.sum_transitionKernel_eq_core]
        calc |∑ y' : M.CoreState, _|
            ≤ ∑ y' : M.CoreState, |_ * _| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y' : M.CoreState,
              M.transitionKernel (M.coreToSnf y) (f_rep (M.coreToSnf y)) (M.coreToSnf y') *
                |historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) m
                  (M.coreToSnf y')| :=
            Finset.sum_congr rfl fun y' _ ↦ by
              rw [abs_mul, abs_of_nonneg (M.isMDPTransitionKernel.nonneg _ _ _)]
          _ ≤ ∑ y' : M.CoreState,
              M.transitionKernel (M.coreToSnf y) (f_rep (M.coreToSnf y)) (M.coreToSnf y') *
                B :=
            Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (ihm y')
              (M.isMDPTransitionKernel.nonneg _ _ _)
          _ = B := by
            rw [← Finset.sum_mul]
            have h1 := M.sum_transitionKernel_eq_core (M.coreToSnf y)
              (f_rep (M.coreToSnf y)) (fun _ ↦ (1 : ℝ))
            simp only [mul_one] at h1
            rw [← h1, M.isMDPTransitionKernel.sum_eq_one, one_mul]
    have hmix_le :
        |∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) N
            (M.coreToSnf y)| ≤ B := by
      calc |∑ y : M.CoreState, _| ≤ ∑ y : M.CoreState, |_ * _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
            |historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) N
              (M.coreToSnf y)| := Finset.sum_congr rfl fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (M.isMDPTransitionKernel.nonneg _ _ _)]
        _ ≤ ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) * B :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hstage_le N y)
              (M.isMDPTransitionKernel.nonneg _ _ _)
        _ = B := by
            rw [← Finset.sum_mul]
            have h1 := M.sum_transitionKernel_eq_core x (f x) (fun _ ↦ (1 : ℝ))
            simp only [mul_one] at h1
            rw [← h1, M.isMDPTransitionKernel.sum_eq_one, one_mul]
    calc |c0 - ∑ y : M.CoreState, _| ≤ |c0| + |∑ y : M.CoreState, _| := abs_sub _ _
      _ ≤ B + B := add_le_add hc0_le hmix_le
      _ = 2 * B := by ring
  have hshift_eq : ∀ N : ℕ, (1 / ((N + 1 : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range (N + 1),
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x =
      (c0 - ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) N
          (M.coreToSnf y)) / (N + 1 : ℝ) +
      ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
        ((1 / ((N + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (N + 1),
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
            (M.coreToSnf y)) := fun N ↦ by
    rw [Finset.sum_range_succ']
    have hsum_t : ∑ t ∈ Finset.range N,
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) (t + 1) x =
      (∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
        ∑ t ∈ Finset.range (N + 1),
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
            (M.coreToSnf y)) -
      ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) N
          (M.coreToSnf y) := by
      simp_rw [hdiff, Finset.sum_comm (s := Finset.range N), ← Finset.mul_sum,
        Finset.sum_range_succ, mul_add, Finset.sum_add_distrib]
      ring
    have hsum_div :
        ∑ y : M.CoreState, M.transitionKernel x (f x) (M.coreToSnf y) *
          ((1 / ((N + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (N + 1),
            historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
              (M.coreToSnf y)) =
        (1 / ((N + 1 : ℕ) : ℝ)) * ∑ y : M.CoreState,
          M.transitionKernel x (f x) (M.coreToSnf y) * ∑ t ∈ Finset.range (N + 1),
            historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
              (M.coreToSnf y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsum_t, hsum_div]
    have hc0_eq : historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) 0 x =
        c0 := rfl
    rw [hc0_eq]
    push_cast
    ring
  rw [← tendsto_add_atTop_iff_nat 1]
  refine Tendsto.congr (fun N ↦ (hshift_eq N).symm) ?_
  have hmix_shift : Tendsto (fun N : ℕ ↦ ∑ y : M.CoreState,
      M.transitionKernel x (f x) (M.coreToSnf y) *
        ((1 / ((N + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (N + 1),
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
            (M.coreToSnf y)))
      atTop (𝓝 g) :=
    hmix.comp (tendsto_add_atTop_nat 1)
  simpa only [zero_add] using hc0.add hmix_shift

/-- Necessary and sufficient ACOE characterization on the closed communicating class
`CoreState M`: when `0 < p^{a,j}_{s,s'}` for `j ≥ 1`, a feasible stationary deterministic rule
`f` has long-run average cost `g` from every initial state if and only if `f` attains the ACOE
minimum at every state in `CoreState M` (in particular, at every state `(i, 1, s₁, ..., s_ℓ)`
when `0 < λ_i` for all `i`). -/
theorem prop_acoe_stationary_iff_on_core
    (hpos : ∀ a : Fin (ℓ + 1), ∀ j : Fin ℓ, ∀ s s' : Fin 2,
      0 < M.snfTransition a j.succ s s')
    {g : ℝ} {h : SnfState k ℓ → ℝ}
    (hsol : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g h)
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : IsFeasibleRule M.feasibleActions f) :
    (∀ x : SnfState k ℓ,
        historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g ∧
        historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g) ↔
      ∀ y : M.CoreState,
        g + h (M.coreToSnf y) = M.cost (M.coreToSnf y) (f (M.coreToSnf y)) +
          ∑ x' : SnfState k ℓ,
            M.transitionKernel (M.coreToSnf y) (f (M.coreToSnf y)) x' * h x' := by
  have := M.nonempty_coreState
  let fc : M.CoreState → Fin (ℓ + 1) := fun y ↦ f (M.coreToSnf y)
  have hfc : IsFeasibleRule M.coreActions fc := fun y ↦ hf (M.coreToSnf y)
  have hUni := M.isFeasibleUnichainMDP_core_of_pos hpos
  have hPfc : (mdpPolicyTransitionMatrix
      (feasibleKernel M.coreActions M.coreActions_nonempty M.coreKernel)
      (deterministicPolicyMatrix fc)).IsUnichain :=
    (isFeasibleUnichainMDP_iff_isUnichainMDP M.coreKernel M.coreActions M.coreActions_nonempty).mp
      hUni |>.2 fc
  have hsolc : IsFeasibleAvgBellmanSol M.coreKernel M.coreCost M.coreActions
      M.coreActions_nonempty g (fun y ↦ h (M.coreToSnf y)) := fun y ↦ by
    have hs := hsol (M.coreToSnf y)
    dsimp only [coreActions, coreCost, coreKernel]
    simp_rw [M.sum_transitionKernel_eq_core] at hs
    exact hs
  have hstage_core (t : ℕ) (y : M.CoreState) :
      historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t (M.coreToSnf y) =
        historyStageCost M.coreKernel M.coreCost (MdpHistoryPolicy.ofRule fc) t y := by
    induction t generalizing y with
    | zero =>
      rw [historyStageCost_ofRule_zero, historyStageCost_ofRule_zero]
      rfl
    | succ t ih =>
      rw [historyStageCost_ofRule_succ, historyStageCost_ofRule_succ,
        M.sum_transitionKernel_eq_core]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [ih y']; rfl
  constructor
  · intro hAll y
    have hinf := (hAll (M.coreToSnf y)).1
    have hcore_eq :
        historyAvgCostInf M.coreKernel M.coreCost (MdpHistoryPolicy.ofRule fc) y =
          historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f)
            (M.coreToSnf y) := by
      simp only [historyAvgCostInf_def, hstage_core]
    have havg : policyAverageCost (feasibleCost M.coreActions M.coreActions_nonempty M.coreCost)
        hPfc = g := by
      rw [← historyAvgCostInf_ofRule_of_unichain _ _ hPfc y, historyAvgCostInf_def]
      have hfeas_eq : ∀ t,
          historyStageCost (feasibleKernel M.coreActions M.coreActions_nonempty M.coreKernel)
            (feasibleCost M.coreActions M.coreActions_nonempty M.coreCost)
            (MdpHistoryPolicy.ofRule fc) t y =
          historyStageCost M.coreKernel M.coreCost (MdpHistoryPolicy.ofRule fc) t y :=
        fun t ↦ historyStageCost_feasible_eq M.coreActions_nonempty M.coreKernel M.coreCost
          hfc.isFeasibleHistoryPolicy t y
      simp_rw [hfeas_eq, ← historyAvgCostInf_def]
      rw [hcore_eq, hinf]
    have hiff := (policyAverageCost_feasible_eq_optimal_iff_of_pos M.coreActions_nonempty
      (fun x a _ y' ↦ M.transitionKernel_core_pos_of_pos hpos (M.coreToSnf x) a y')
      hsolc hfc hPfc).mp havg y
    rw [M.sum_transitionKernel_eq_core]
    exact hiff
  · intro hmin
    let f_rep : SnfState k ℓ → Fin (ℓ + 1) := fun x ↦
      if _hx : x.2 0 = 1 ∧ 0 < M.dischargeProb x.1 then f x else
        (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x)
          (fun a ↦ M.cost x a + ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * h x')).choose
    have hf_rep : IsFeasibleRule M.feasibleActions f_rep := fun x ↦ by
      dsimp only [f_rep]
      split_ifs with hx
      · exact hf x
      · exact (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x)
          (fun a ↦ M.cost x a +
            ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * h x')).choose_spec.1
    have hf_rep_eq : ∀ y : M.CoreState, f_rep (M.coreToSnf y) = f (M.coreToSnf y) := fun y ↦ by
      dsimp only [f_rep]
      split_ifs with hcond
      · rfl
      · exact (hcond ⟨rfl, y.1.2⟩).elim
    have hf_rep_min : ∀ x : SnfState k ℓ,
        g + h x = M.cost x (f_rep x) +
          ∑ x' : SnfState k ℓ, M.transitionKernel x (f_rep x) x' * h x' := fun x ↦ by
      dsimp only [f_rep]
      split_ifs with hx
      · let y : M.CoreState := (⟨x.1, hx.2⟩, fun j ↦ x.2 j.succ)
        have hy : M.coreToSnf y = x := by
          rcases x with ⟨i, s⟩
          refine Prod.ext rfl (funext fun j₀ ↦ ?_)
          refine Fin.cases ?_ (fun j ↦ ?_) j₀
          · simpa [coreToSnf, y] using hx.1.symm
          · rfl
        simpa [hy] using hmin y
      · exact (hsol x).trans (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x)
          (fun a ↦ M.cost x a +
            ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * h x')).choose_spec.2
    have hrep_opt := M.prop_acoe_stationary_suff hsol hf_rep hf_rep_min
    have hstage_core_eq : ∀ t (y : M.CoreState),
        historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t (M.coreToSnf y) =
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f_rep) t
            (M.coreToSnf y) := by
      intro t
      induction t with
      | zero =>
        intro y
        rw [historyStageCost_ofRule_zero, historyStageCost_ofRule_zero, hf_rep_eq y]
      | succ t ih =>
        intro y
        rw [historyStageCost_ofRule_succ, historyStageCost_ofRule_succ,
          M.sum_transitionKernel_eq_core, M.sum_transitionKernel_eq_core, hf_rep_eq y]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [ih y']
    intro x
    have hlim := M.cesaro_shift_tendsto_of_core hf_rep hrep_opt hstage_core_eq x
    exact ⟨hlim.liminf_eq, hlim.limsup_eq⟩

/-- When `0 < λ_i` for all `i ∈ {0, ..., k}`, `CoreState M` coincides with all reachable states
`x.2 0 = 1`, so `prop_acoe_stationary_iff_on_core` characterizes optimality directly on
`ReachableState k ℓ`. -/
theorem prop_acoe_stationary_iff_of_pos
    (hlam : ∀ i : Fin (k + 1), 0 < M.dischargeProb i)
    (hpos : ∀ a : Fin (ℓ + 1), ∀ j : Fin ℓ, ∀ s s' : Fin 2,
      0 < M.snfTransition a j.succ s s')
    {g : ℝ} {h : SnfState k ℓ → ℝ}
    (hsol : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g h)
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : IsFeasibleRule M.feasibleActions f) :
    (∀ x : SnfState k ℓ,
        historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g ∧
        historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x = g) ↔
      ∀ x : ReachableState k ℓ,
        g + h (toSnfState x) = M.cost (toSnfState x) (f (toSnfState x)) +
          ∑ x' : SnfState k ℓ,
            M.transitionKernel (toSnfState x) (f (toSnfState x)) x' * h x' := by
  rw [M.prop_acoe_stationary_iff_on_core hpos hsol hf]
  exact ⟨fun H x ↦ H (⟨x.1, hlam x.1⟩, x.2), fun H y ↦ H (y.1.1, y.2)⟩

end SnfTransferModel

end Papers.arxiv_2203_04335
