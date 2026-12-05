module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matilde Gargiani, Dominic Liao-McPherson, Andrea Zanelli, and John Lygeros, "Inexact GMRES Policy
Iteration for Large-Scale Markov Decision Processes", arXiv:2211.04299 (v1),
https://arxiv.org/abs/2211.04299v1. Original paper copyright (c) 2022 Matilde Gargiani, Dominic
Liao-McPherson, Andrea Zanelli, and John Lygeros, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2211_04299.Defs

/-!
# Bellman Operators, Greedy Policies, Contraction, and Optimal Cost

Minimization Bellman operators, greedy policy characterization and extraction, monotonicity,
constant-shift equivariance, Banach contraction, Bellman fixed-point equations, Howard policy
improvement, and existence of deterministic stationary optimal policies for finite-state
infinite-horizon discounted Markov decision processes (`arXiv:2211.04299v1`, Section 2).

## Main declarations

- `Papers.arxiv_2211_04299.optCost`, `Papers.arxiv_2211_04299.actionBellmanVal`,
  `Papers.arxiv_2211_04299.policyBellmanOp`, `Papers.arxiv_2211_04299.bellmanOp`: optimal
  cost $V^*$, state-action Bellman evaluation, and minimization Bellman operators $T^\pi$ and $T$.
- `Papers.arxiv_2211_04299.IsGreedyPolicy`, `Papers.arxiv_2211_04299.greedyPolicy`: greedy
  policy characterization and measurable selection.
- `Papers.arxiv_2211_04299.contractingWith_policyBellmanOp`,
  `Papers.arxiv_2211_04299.contractingWith_bellmanOp`,
  `Papers.arxiv_2211_04299.policyBellmanOp_policyCost`,
  `Papers.arxiv_2211_04299.bellmanOp_optCost`,
  `Papers.arxiv_2211_04299.exists_optimal_policy`,
  `Papers.arxiv_2211_04299.isLeast_policyCost_optCost`: contraction, fixed-point uniqueness,
  Howard improvement, and attainment of $V^*$.

## Source correspondence

Corresponds to `ifacconf.tex` (`\label{sec:problem_setting}`,
lines 80–121):
- `\label{eq: optimal cost}`, `\label{eq: Bellman_eq_star}`
  (lines 80–121): `optCost`, `actionBellmanVal`, `policyBellmanOp`, `bellmanOp`, `IsGreedyPolicy`,
  `greedyPolicy`, `contractingWith_policyBellmanOp`, `contractingWith_bellmanOp`,
  `policyBellmanOp_policyCost`, `policyCost_unique`, `bellmanOp_optCost`, `optCost_unique`,
  `isLeast_policyCost_optCost`, `exists_optimal_policy`. (In lines 89, 93, and 97–100, the
  background prose writes $p_{ss'}(a)$ and $V : \mathcal{S} \to \mathbb{R}^n$ as shorthand for
  $p_{ss'}(\pi(s))$ and $V : \mathcal{S} \to \mathbb{R}$, matching
  $T^\pi V = g^\pi + \gamma P^\pi V$ and $T V = \min_{\pi \in \Pi} \{g^\pi + \gamma P^\pi V\}$ on
  line 104.)

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_04299

open scoped BigOperators NNReal Matrix

/-! ### 1. Bellman Equations, Bellman Operators, and Greedy Policies -/

section BellmanDefs
variable {S A : Type*} [Fintype S]

/-- Optimal infinite-horizon discounted cost vector $V^* \in \mathbb{R}^S$ defined coordinatewise by
$V^*(s) = \inf_{\pi \in \Pi} V^\pi(s)$. -/
def optCost (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ) : S → ℝ :=
  fun s ↦ sInf ((fun π ↦ policyCost P g γ π s) '' policySet adm)

/-- Definitional unfolding of `optCost`. -/
lemma optCost_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ) :
    optCost P g adm γ = fun s ↦ sInf ((fun π ↦ policyCost P g γ π s) '' policySet adm) := (rfl)

lemma optCost_apply (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ) (s : S) :
    optCost P g adm γ s = sInf ((fun π ↦ policyCost P g γ π s) '' policySet adm) := (rfl)

/-- Every admissible policy $\pi \in \Pi$ has discounted cost bounded below by `optCost`. -/
theorem optCost_le_policyCost (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    {π : S → A} (hπ : π ∈ policySet adm) :
    optCost P g adm γ ≤ policyCost P g γ π :=
  fun s ↦ csInf_le ((finite_policySet adm).image (fun d ↦ policyCost P g γ d s)).bddBelow
    ⟨π, hπ, rfl⟩

/-- Lower-bound characterization of `optCost` when every state admits an allowed action. -/
theorem le_optCost_iff (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) {W : S → ℝ} :
    W ≤ optCost P g adm γ ↔ ∀ π ∈ policySet adm, W ≤ policyCost P g γ π :=
  ⟨fun h π hπ ↦ h.trans (optCost_le_policyCost P g adm γ hπ), fun h s ↦
    le_csInf ((nonempty_policySet hadm).image _) (by rintro _ ⟨π, hπ, rfl⟩; exact h π hπ s)⟩

/-- State-action Bellman evaluation $g(s, a) + \gamma \sum_{s' \in S} p_{ss'}(a)\,V(s')$. -/
def actionBellmanVal (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (V : S → ℝ) (s : S) (a : A) :
    ℝ :=
  g s a + γ * ∑ s' : S, (P s a s').toReal * V s'

/-- Definitional unfolding of `actionBellmanVal`. -/
lemma actionBellmanVal_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (V : S → ℝ) (s : S)
    (a : A) :
    actionBellmanVal P g γ V s a = g s a + γ * ∑ s' : S, (P s a s').toReal * V s' := (rfl)

/-- Bridge identifying `actionBellmanVal` with `ProbabilityTheory.bellmanActionVal`. -/
theorem actionBellmanVal_eq_paperLib (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (V : S → ℝ)
    (s : S) (a : A) :
    actionBellmanVal P g γ V s a = ProbabilityTheory.bellmanActionVal P g γ V s a := by
  rw [actionBellmanVal_def, ProbabilityTheory.bellmanActionVal_def]

/-- Policy Bellman operator $T^\pi : \mathbb{R}^S \to \mathbb{R}^S$ evaluating `actionBellmanVal`
along a policy $\pi : S \to A$. -/
def policyBellmanOp (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ) :
    S → ℝ :=
  fun s ↦ actionBellmanVal P g γ V s (π s)

/-- Definitional unfolding of `policyBellmanOp`. -/
lemma policyBellmanOp_def (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ) :
    policyBellmanOp P g γ π V = fun s ↦ actionBellmanVal P g γ V s (π s) := (rfl)

@[simp, grind =]
lemma policyBellmanOp_apply (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A) (V : S → ℝ)
    (s : S) :
    policyBellmanOp P g γ π V s = actionBellmanVal P g γ V s (π s) := (rfl)

/-- Matrix-vector form $T^\pi V = g^\pi + \gamma P^\pi V$ of `policyBellmanOp`. -/
theorem policyBellmanOp_eq_add_smul_mulVec (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ)
    (π : S → A) (V : S → ℝ) :
    policyBellmanOp P g γ π V = policyCostVec g π + γ • (policyMatrix P π *ᵥ V) := by
  ext s
  simp [actionBellmanVal_def, Matrix.mulVec, dotProduct]

/-- Bridge identifying `policyBellmanOp` with `ProbabilityTheory.policyBellmanOp`. -/
theorem policyBellmanOp_eq_paperLib (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A)
    (V : S → ℝ) :
    policyBellmanOp P g γ π V = ProbabilityTheory.policyBellmanOp P g γ π V := by
  ext s
  rw [policyBellmanOp_apply, ProbabilityTheory.policyBellmanOp_apply,
    actionBellmanVal_eq_paperLib]

/-- Optimal (minimization) Bellman operator $T : \mathbb{R}^S \to \mathbb{R}^S$ taking the infimum
of `actionBellmanVal` over allowed actions $a \in \mathcal{A}(s)$ at each state $s \in S$. -/
def bellmanOp (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ) (V : S → ℝ) :
    S → ℝ :=
  fun s ↦ sInf ((fun a ↦ actionBellmanVal P g γ V s a) '' (adm s : Set A))

/-- Definitional unfolding of `bellmanOp`. -/
lemma bellmanOp_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) :
    bellmanOp P g adm γ V =
      fun s ↦ sInf ((fun a ↦ actionBellmanVal P g γ V s a) '' (adm s : Set A)) := (rfl)

lemma bellmanOp_apply (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) (s : S) :
    bellmanOp P g adm γ V s = sInf ((fun a ↦ actionBellmanVal P g γ V s a) '' (adm s : Set A)) :=
  (rfl)

/-- When every state has a nonempty allowed action set, `bellmanOp` coincides with `Finset.inf'`. -/
theorem bellmanOp_apply_eq_inf' (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) (s : S) :
    bellmanOp P g adm γ V s =
      (adm s).inf' (hadm s) (fun a ↦ actionBellmanVal P g γ V s a) := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨a, ha, heq⟩ :=
      Finset.exists_mem_eq_inf' (hadm s) (fun a ↦ actionBellmanVal P g γ V s a)
    exact ⟨a, ha, heq.symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Finset.inf'_le (fun b ↦ actionBellmanVal P g γ V s b) ha

/-- At any allowed action $a \in \mathcal{A}(s)$, `bellmanOp` is at most `actionBellmanVal`. -/
theorem bellmanOp_le_actionBellmanVal (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (γ : ℝ) (V : S → ℝ) {s : S} {a : A} (ha : a ∈ adm s) :
    bellmanOp P g adm γ V s ≤ actionBellmanVal P g γ V s a :=
  csInf_le ((adm s).finite_toSet.image _).bddBelow ⟨a, ha, rfl⟩

/-- Pointwise lower-bound characterization of `bellmanOp` at a state with nonempty allowed set. -/
theorem le_bellmanOp_apply_iff (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A} {s : S}
    (hs : (adm s).Nonempty) (γ : ℝ) {c : ℝ} {V : S → ℝ} :
    c ≤ bellmanOp P g adm γ V s ↔ ∀ a ∈ adm s, c ≤ actionBellmanVal P g γ V s a :=
  ⟨fun h a ha ↦ h.trans (bellmanOp_le_actionBellmanVal P g adm γ V (a := a) ha),
    fun h ↦ le_csInf ((Finset.coe_nonempty.mpr hs).image _)
      (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)⟩

/-- Vector lower-bound characterization of `bellmanOp` when all allowed action sets are nonempty. -/
theorem le_bellmanOp_iff (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) {W V : S → ℝ} :
    W ≤ bellmanOp P g adm γ V ↔ ∀ s, ∀ a ∈ adm s, W s ≤ actionBellmanVal P g γ V s a :=
  ⟨fun h s a ha ↦ (h s).trans (bellmanOp_le_actionBellmanVal P g adm γ V (a := a) ha),
    fun h s ↦ (le_bellmanOp_apply_iff P g (hadm s) γ).mpr (h s)⟩

/-- For every admissible policy $\pi \in \Pi$, $T V \le T^\pi V$. -/
theorem bellmanOp_le_policyBellmanOp (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (γ : ℝ) {π : S → A} (hπ : π ∈ policySet adm) (V : S → ℝ) :
    bellmanOp P g adm γ V ≤ policyBellmanOp P g γ π V :=
  fun s ↦ bellmanOp_le_actionBellmanVal P g adm γ V (mem_policySet_iff.mp hπ s)

/-- Duality bridge to `ProbabilityTheory.optBellmanOp`: when all actions in a finite nonempty type
$A$ are admissible, minimizing cost $(g, V)$ equals negating the maximization Bellman operator at
$(-g, -V)$. -/
theorem bellmanOp_univ_eq_neg_optBellmanOp [Fintype A] [Nonempty A] (P : S → A → PMF S)
    (g : S → A → ℝ) (γ : ℝ) (V : S → ℝ) :
    bellmanOp P g (fun _ ↦ Finset.univ) γ V = -ProbabilityTheory.optBellmanOp P (-g) γ (-V) := by
  have hneg : ∀ s a, ProbabilityTheory.bellmanActionVal P (-g) γ (-V) s a =
      -actionBellmanVal P g γ V s a := fun s a ↦ by
    simp only [ProbabilityTheory.bellmanActionVal_def, actionBellmanVal_def, Pi.neg_apply,
      mul_neg, Finset.sum_neg_distrib]
    ring
  ext s
  rw [bellmanOp_apply_eq_inf' P g (fun _ ↦ Finset.univ_nonempty) γ V s, Pi.neg_apply,
    ProbabilityTheory.optBellmanOp_apply]
  apply le_antisymm
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ ProbabilityTheory.bellmanActionVal P (-g) γ (-V) s a)
    rw [ha, hneg, neg_neg]
    exact Finset.inf'_le (fun b ↦ actionBellmanVal P g γ V s b) (Finset.mem_univ a)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
    have hle := Finset.le_sup' (fun b ↦ ProbabilityTheory.bellmanActionVal P (-g) γ (-V) s b)
      (Finset.mem_univ a)
    rw [hneg] at hle
    linarith

/-! #### Greedy Policies -/

/-- Predicate characterizing an admissible policy $\pi \in \Pi$ that is greedy with respect to a
cost vector $V : S \to \mathbb{R}$, i.e., $\pi(s)$ minimizes `actionBellmanVal P g γ V s` over
$\mathcal{A}(s)$ at every state $s \in S$. -/
def IsGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) (π : S → A) : Prop :=
  π ∈ policySet adm ∧
    ∀ s, ∀ a ∈ adm s, actionBellmanVal P g γ V s (π s) ≤ actionBellmanVal P g γ V s a

/-- Definitional unfolding of `IsGreedyPolicy`. -/
lemma isGreedyPolicy_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A) (γ : ℝ)
    (V : S → ℝ) (π : S → A) :
    IsGreedyPolicy P g adm γ V π =
      (π ∈ policySet adm ∧
        ∀ s, ∀ a ∈ adm s, actionBellmanVal P g γ V s (π s) ≤ actionBellmanVal P g γ V s a) := (rfl)

@[simp, grind =]
lemma isGreedyPolicy_iff {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A} {γ : ℝ}
    {V : S → ℝ} {π : S → A} :
    IsGreedyPolicy P g adm γ V π ↔
      π ∈ policySet adm ∧
        ∀ s, ∀ a ∈ adm s, actionBellmanVal P g γ V s (π s) ≤ actionBellmanVal P g γ V s a :=
  Iff.rfl

/-- Every greedy policy belongs to `policySet adm`. -/
lemma IsGreedyPolicy.mem_policySet {P : S → A → PMF S} {g : S → A → ℝ} {adm : S → Finset A}
    {γ : ℝ} {V : S → ℝ} {π : S → A} (hπ : IsGreedyPolicy P g adm γ V π) :
    π ∈ policySet adm := hπ.1

/-- An admissible policy $\pi$ is greedy with respect to $V$ if and only if $T^\pi V = T V$. -/
theorem isGreedyPolicy_iff_policyBellmanOp_eq {P : S → A → PMF S} {g : S → A → ℝ}
    {adm : S → Finset A} {γ : ℝ} {V : S → ℝ} {π : S → A} :
    IsGreedyPolicy P g adm γ V π ↔
      π ∈ policySet adm ∧ policyBellmanOp P g γ π V = bellmanOp P g adm γ V := by
  refine ⟨fun ⟨hπ, hmin⟩ ↦ ⟨hπ, funext fun s ↦ le_antisymm ?_
    (bellmanOp_le_policyBellmanOp P g adm γ hπ V s)⟩, fun ⟨hπ, heq⟩ ↦ ⟨hπ, fun s a ha ↦ ?_⟩⟩
  · exact (le_bellmanOp_apply_iff P g ⟨π s, mem_policySet_iff.mp hπ s⟩ γ).mpr (hmin s)
  · rw [← policyBellmanOp_apply, heq]
    exact bellmanOp_le_actionBellmanVal P g adm γ V ha

/-- Operator $\mathrm{GreedyPolicy}(V)$ selecting at each state $s \in S$ an allowed action in
$\mathcal{A}(s)$ achieving the minimum Bellman value with respect to $V$. -/
def greedyPolicy (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) : S → A :=
  fun s ↦ (Finset.exists_mem_eq_inf' (hadm s) (fun a ↦ actionBellmanVal P g γ V s a)).choose

/-- Definitional unfolding of `greedyPolicy`. -/
lemma greedyPolicy_def (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    greedyPolicy P g adm hadm γ V =
      fun s ↦ (Finset.exists_mem_eq_inf' (hadm s) (fun a ↦ actionBellmanVal P g γ V s a)).choose :=
  (rfl)

@[simp]
lemma greedyPolicy_mem_adm (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) (s : S) :
    greedyPolicy P g adm hadm γ V s ∈ adm s :=
  (Finset.exists_mem_eq_inf' (hadm s) (fun a ↦ actionBellmanVal P g γ V s a)).choose_spec.1

@[simp, grind =]
lemma actionBellmanVal_greedyPolicy (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) (s : S) :
    actionBellmanVal P g γ V s (greedyPolicy P g adm hadm γ V s) = bellmanOp P g adm γ V s := by
  rw [bellmanOp_apply_eq_inf' P g hadm γ V s]
  exact (Finset.exists_mem_eq_inf' (hadm s)
    (fun a ↦ actionBellmanVal P g γ V s a)).choose_spec.2.symm

/-- `greedyPolicy` always produces an admissible policy in `policySet adm`. -/
theorem greedyPolicy_mem_policySet (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    greedyPolicy P g adm hadm γ V ∈ policySet adm :=
  mem_policySet_iff.mpr (greedyPolicy_mem_adm P g adm hadm γ V)

/-- Evaluating `policyBellmanOp` at `greedyPolicy` recovers `bellmanOp`. -/
@[simp, grind =]
theorem policyBellmanOp_greedyPolicy_eq (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    policyBellmanOp P g γ (greedyPolicy P g adm hadm γ V) V = bellmanOp P g adm γ V :=
  funext (actionBellmanVal_greedyPolicy P g adm hadm γ V)

/-- `greedyPolicy` satisfies `IsGreedyPolicy` for every cost vector $V$. -/
theorem isGreedyPolicy_greedyPolicy (P : S → A → PMF S) (g : S → A → ℝ) (adm : S → Finset A)
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) :
    IsGreedyPolicy P g adm γ V (greedyPolicy P g adm hadm γ V) :=
  isGreedyPolicy_iff_policyBellmanOp_eq.mpr
    ⟨greedyPolicy_mem_policySet P g adm hadm γ V,
      policyBellmanOp_greedyPolicy_eq P g adm hadm γ V⟩

/-- Policy-minimization representation $TV = \min_{\pi \in \Pi} \{g^\pi + \gamma P^\pi V\}$: at
each state $s \in S$, `bellmanOp P g adm γ V s` is the least element of
`{policyBellmanOp P g γ π V s | π ∈ policySet adm}`. -/
theorem isLeast_policySet_bellmanOp (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) (s : S) :
    IsLeast ((fun π ↦ policyBellmanOp P g γ π V s) '' policySet adm) (bellmanOp P g adm γ V s) :=
  ⟨⟨greedyPolicy P g adm hadm γ V, greedyPolicy_mem_policySet P g adm hadm γ V,
    congr_fun (policyBellmanOp_greedyPolicy_eq P g adm hadm γ V) s⟩,
    by rintro _ ⟨π, hπ, rfl⟩; exact bellmanOp_le_policyBellmanOp P g adm γ hπ V s⟩

end BellmanDefs

/-! ### 2. Contraction, Monotonicity, Shift Equivariance, and Bellman Fixed Points -/

section BellmanOperatorProperties
variable {S A : Type*} [Fintype S]

/-- For $\gamma \ge 0$, `policyBellmanOp P g γ π` is monotone on `S → ℝ`. -/
theorem policyBellmanOp_mono (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : S → A) : Monotone (policyBellmanOp P g γ π) := by
  have heq : policyBellmanOp P g γ π = ProbabilityTheory.policyBellmanOp P g γ π :=
    funext (policyBellmanOp_eq_paperLib P g γ π)
  rw [heq]
  exact ProbabilityTheory.policyBellmanOp_mono P g hγ₀ π

/-- For $\gamma \ge 0$ and nonempty allowed action sets, `bellmanOp P g adm γ` is monotone. -/
theorem bellmanOp_mono (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (bellmanOp P g adm γ) := fun V W hVW ↦
  (le_bellmanOp_iff P g hadm γ).mpr fun s a ha ↦ by
    refine (bellmanOp_le_actionBellmanVal P g adm γ V ha).trans ?_
    rw [actionBellmanVal_eq_paperLib, actionBellmanVal_eq_paperLib]
    exact ProbabilityTheory.bellmanActionVal_mono P g hγ₀ hVW s a

/-- Constant-shift equivariance $T^\pi(V + c\mathbf{1}) = T^\pi V + \gamma c\mathbf{1}$. -/
theorem policyBellmanOp_add_const (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A)
    (V : S → ℝ) (c : ℝ) :
    policyBellmanOp P g γ π (V + Function.const S c) =
      policyBellmanOp P g γ π V + Function.const S (γ * c) := by
  rw [policyBellmanOp_eq_paperLib, policyBellmanOp_eq_paperLib]
  exact ProbabilityTheory.policyBellmanOp_add_const P g γ π V c

/-- Constant-shift equivariance $T(V + c\mathbf{1}) = T V + \gamma c\mathbf{1}$. -/
theorem bellmanOp_add_const (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) (γ : ℝ) (V : S → ℝ) (c : ℝ) :
    bellmanOp P g adm γ (V + Function.const S c) =
      bellmanOp P g adm γ V + Function.const S (γ * c) := by
  apply le_antisymm
  · let π := greedyPolicy P g adm hadm γ V
    calc
      bellmanOp P g adm γ (V + Function.const S c)
        ≤ policyBellmanOp P g γ π (V + Function.const S c) :=
          bellmanOp_le_policyBellmanOp P g adm γ (greedyPolicy_mem_policySet P g adm hadm γ V) _
      _ = bellmanOp P g adm γ V + Function.const S (γ * c) := by
          rw [policyBellmanOp_add_const, policyBellmanOp_greedyPolicy_eq]
  · refine (le_bellmanOp_iff P g hadm γ).mpr fun s a ha ↦ ?_
    rw [Pi.add_apply, Function.const_apply, actionBellmanVal_eq_paperLib,
      ProbabilityTheory.bellmanActionVal_add_const, ← actionBellmanVal_eq_paperLib]
    linarith [bellmanOp_le_actionBellmanVal P g adm γ V ha]

/-- General affine Lipschitz bound
$\|T^\pi V - T^\pi W\|_\infty \le \|\gamma\| \|V - W\|_\infty$. -/
theorem norm_policyBellmanOp_sub_le_norm (P : S → A → PMF S) (g : S → A → ℝ) (γ : ℝ) (π : S → A)
    (V W : S → ℝ) :
    ‖policyBellmanOp P g γ π V - policyBellmanOp P g γ π W‖ ≤ ‖γ‖ * ‖V - W‖ := by
  have hsub : policyBellmanOp P g γ π V - policyBellmanOp P g γ π W =
      γ • (policyMatrix P π *ᵥ (V - W)) := by
    rw [policyBellmanOp_eq_add_smul_mulVec, policyBellmanOp_eq_add_smul_mulVec,
      add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.mulVec_sub]
  rw [hsub, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_policyMatrix_mulVec_le P π (V - W)) (norm_nonneg γ)

/-- Supremum-norm Lipschitz bound $\|T^\pi V - T^\pi W\|_\infty \le \gamma \|V - W\|_\infty$ for
$\gamma \ge 0$. -/
theorem norm_policyBellmanOp_sub_le (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : S → A) (V W : S → ℝ) :
    ‖policyBellmanOp P g γ π V - policyBellmanOp P g γ π W‖ ≤ γ * ‖V - W‖ := by
  simpa only [Real.norm_of_nonneg hγ₀] using
    norm_policyBellmanOp_sub_le_norm P g γ π V W

/-- For $\gamma \in [0, 1)$, `policyBellmanOp P g γ π` is a $\gamma$-contraction on `S → ℝ`. -/
theorem contractingWith_policyBellmanOp (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (policyBellmanOp P g γ π) := by
  have heq : policyBellmanOp P g γ π = ProbabilityTheory.policyBellmanOp P g γ π :=
    funext (policyBellmanOp_eq_paperLib P g γ π)
  rw [heq]
  exact ProbabilityTheory.contractingWith_policyBellmanOp P g hγ₀ hγ₁ π

/-- Supremum-norm Lipschitz bound $\|T V - T W\|_\infty \le \gamma \|V - W\|_\infty$ for
$\gamma \ge 0$ and nonempty allowed action sets. -/
theorem norm_bellmanOp_sub_le (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (V W : S → ℝ) :
    ‖bellmanOp P g adm γ V - bellmanOp P g adm γ W‖ ≤ γ * ‖V - W‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (V - W)))).mpr fun s ↦ ?_
  have hVW : V ≤ W + Function.const S ‖V - W‖ := fun s' ↦ by
    have hn := norm_le_pi_norm (V - W) s'
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (V s' - W s')]
  have hWV : W ≤ V + Function.const S ‖V - W‖ := fun s' ↦ by
    have hn := norm_le_pi_norm (V - W) s'
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (W s' - V s')]
  have hup := bellmanOp_mono P g hadm hγ₀ hVW s
  have hlo := bellmanOp_mono P g hadm hγ₀ hWV s
  rw [bellmanOp_add_const P g hadm, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For $\gamma \in [0, 1)$ and nonempty allowed action sets, `bellmanOp P g adm γ` is a
$\gamma$-contraction on `S → ℝ`. -/
theorem contractingWith_bellmanOp (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (bellmanOp P g adm γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (bellmanOp P g adm γ V) (bellmanOp P g adm γ W) ≤ γ * dist V W
  simpa only [dist_eq_norm] using norm_bellmanOp_sub_le P g hadm hγ₀ V W

/-- Policy Bellman fixed-point equation $T^\pi V^\pi = V^\pi$ when $\|\gamma\| < 1$. -/
theorem policyBellmanOp_policyCost (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ : ‖γ‖ < 1)
    (π : S → A) :
    policyBellmanOp P g γ π (policyCost P g γ π) = policyCost P g γ π := by
  let M : (S → ℝ) →L[ℝ] (S → ℝ) :=
    γ • (Matrix.mulVecLin (policyMatrix P π)).toContinuousLinearMap
  have hsum := summable_policyCost_vec P g hγ π
  have hmul : γ • (policyMatrix P π *ᵥ policyCost P g γ π) =
      ∑' t : ℕ, γ ^ (t + 1) • (fun V ↦ policyMatrix P π *ᵥ V)^[t + 1] (policyCostVec g π) := by
    change M (policyCost P g γ π) = _
    rw [policyCost_eq_tsum P g hγ π, M.map_tsum hsum]
    refine tsum_congr fun t ↦ ?_
    change γ • (policyMatrix P π *ᵥ
      (γ ^ t • (fun V ↦ policyMatrix P π *ᵥ V)^[t] (policyCostVec g π))) = _
    rw [Matrix.mulVec_smul, smul_smul, ← pow_succ', Function.iterate_succ_apply']
  rw [policyBellmanOp_eq_add_smul_mulVec, hmul]
  conv_rhs => rw [policyCost_eq_tsum P g hγ π, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, Function.iterate_zero_apply]

/-- Uniqueness of the solution to the policy Bellman equation: if $\|\gamma\| < 1$ and
$T^\pi V = V$, then $V = V^\pi$. -/
theorem policyCost_unique (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ} (hγ : ‖γ‖ < 1) (π : S → A)
    {V : S → ℝ} (hV : policyBellmanOp P g γ π V = V) :
    V = policyCost P g γ π := by
  have hnorm : ‖V - policyCost P g γ π‖ ≤ ‖γ‖ * ‖V - policyCost P g γ π‖ := by
    calc
      ‖V - policyCost P g γ π‖
        = ‖policyBellmanOp P g γ π V - policyBellmanOp P g γ π (policyCost P g γ π)‖ := by
          rw [hV, policyBellmanOp_policyCost P g hγ π]
      _ ≤ ‖γ‖ * ‖V - policyCost P g γ π‖ :=
          norm_policyBellmanOp_sub_le_norm P g γ π V (policyCost P g γ π)
  have hzero : ‖V - policyCost P g γ π‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖V - policyCost P g γ π‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    linarith [mul_lt_of_lt_one_left hpos hγ]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma policyCost_eq_policyValue (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) :
    policyCost P g γ π = ProbabilityTheory.policyValue P g hγ₀ hγ₁ π := by
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  have hfix := policyBellmanOp_policyCost P g hγ π
  rw [policyBellmanOp_eq_paperLib] at hfix
  exact ProbabilityTheory.policyValue_unique P g hγ₀ hγ₁ π hfix

/-- Superharmonic comparison for $T^\pi$: for $\gamma \in [0, 1)$, $T^\pi V \le V$ implies
$V^\pi \le V$. -/
theorem policyCost_le_of_policyBellmanOp_le (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) {V : S → ℝ} (hV : policyBellmanOp P g γ π V ≤ V) :
    policyCost P g γ π ≤ V := by
  rw [policyCost_eq_policyValue P g hγ₀ hγ₁ π]
  rw [policyBellmanOp_eq_paperLib] at hV
  exact ProbabilityTheory.policyValue_le_of_policyBellmanOp_le P g hγ₀ hγ₁ π hV

/-- Subharmonic comparison for $T^\pi$: for $\gamma \in [0, 1)$, $V \le T^\pi V$ implies
$V \le V^\pi$. -/
theorem le_policyCost_of_le_policyBellmanOp (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → A) {V : S → ℝ} (hV : V ≤ policyBellmanOp P g γ π V) :
    V ≤ policyCost P g γ π := by
  rw [policyCost_eq_policyValue P g hγ₀ hγ₁ π]
  rw [policyBellmanOp_eq_paperLib] at hV
  exact ProbabilityTheory.le_policyValue_of_le_policyBellmanOp P g hγ₀ hγ₁ π hV

/-- Howard's policy improvement for discounted costs: if $T^{\pi'} V^\pi \le V^\pi$ and
$\gamma \in [0, 1)$, then $V^{\pi'} \le V^\pi$. -/
theorem policyCost_le_of_policyBellmanOp_le_self (P : S → A → PMF S) (g : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π π' : S → A}
    (himp : policyBellmanOp P g γ π' (policyCost P g γ π) ≤ policyCost P g γ π) :
    policyCost P g γ π' ≤ policyCost P g γ π :=
  policyCost_le_of_policyBellmanOp_le P g hγ₀ hγ₁ π' himp

private lemma optCost_eq_fixedPoint (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    optCost P g adm γ =
      (contractingWith_bellmanOp P g hadm hγ₀ hγ₁).fixedPoint (bellmanOp P g adm γ) := by
  let hc := contractingWith_bellmanOp P g hadm hγ₀ hγ₁
  let Vstar := hc.fixedPoint (bellmanOp P g adm γ)
  have hfix : bellmanOp P g adm γ Vstar = Vstar := hc.fixedPoint_isFixedPt
  let πstar := greedyPolicy P g adm hadm γ Vstar
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  have hπstar : Vstar = policyCost P g γ πstar := by
    refine policyCost_unique P g hγ πstar ?_
    rw [policyBellmanOp_greedyPolicy_eq, hfix]
  have hle : ∀ π ∈ policySet adm, Vstar ≤ policyCost P g γ π := fun π hπ ↦
    le_policyCost_of_le_policyBellmanOp P g hγ₀ hγ₁ π
      (hfix.symm.trans_le (bellmanOp_le_policyBellmanOp P g adm γ hπ Vstar))
  ext s
  refine IsLeast.csInf_eq ⟨⟨πstar, greedyPolicy_mem_policySet P g adm hadm γ Vstar,
    congr_fun hπstar.symm s⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact hle π hπ s

/-- Optimal Bellman fixed-point equation $T V^* = V^*$. -/
theorem bellmanOp_optCost (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOp P g adm γ (optCost P g adm γ) = optCost P g adm γ := by
  rw [optCost_eq_fixedPoint P g hadm hγ₀ hγ₁]
  exact (contractingWith_bellmanOp P g hadm hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Uniqueness of the solution to the optimal Bellman equation: if $T V = V$ for
$\gamma \in [0, 1)$, then $V = V^*$. -/
theorem optCost_unique (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {V : S → ℝ}
    (hV : bellmanOp P g adm γ V = V) :
    V = optCost P g adm γ := by
  rw [optCost_eq_fixedPoint P g hadm hγ₀ hγ₁]
  exact (contractingWith_bellmanOp P g hadm hγ₀ hγ₁).fixedPoint_unique hV

/-- Any policy greedy with respect to $V^*$ achieves the optimal cost $V^\pi = V^*$. -/
theorem policyCost_eq_optCost_of_isGreedyPolicy (P : S → A → PMF S) (g : S → A → ℝ)
    {adm : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A}
    (hπ : IsGreedyPolicy P g adm γ (optCost P g adm γ) π) :
    policyCost P g γ π = optCost P g adm γ := by
  have hadm : ∀ s, (adm s).Nonempty := fun s ↦ ⟨π s, mem_policySet_iff.mp hπ.1 s⟩
  have hγ : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  symm
  apply policyCost_unique P g hγ π
  rw [(isGreedyPolicy_iff_policyBellmanOp_eq.mp hπ).2, bellmanOp_optCost P g hadm hγ₀ hγ₁]

/-- Existence of an admissible deterministic stationary optimal policy attaining $V^*$. -/
theorem exists_optimal_policy (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ π ∈ policySet adm, policyCost P g γ π = optCost P g adm γ :=
  ⟨greedyPolicy P g adm hadm γ (optCost P g adm γ),
    greedyPolicy_mem_policySet P g adm hadm γ (optCost P g adm γ),
    policyCost_eq_optCost_of_isGreedyPolicy P g hγ₀ hγ₁
      (isGreedyPolicy_greedyPolicy P g adm hadm γ (optCost P g adm γ))⟩

/-- Attainment of the optimal discounted cost across admissible policies: at every state
$s \in S$, `optCost P g adm γ s` is the least element of
`{policyCost P g γ π s | π ∈ policySet adm}`. -/
theorem isLeast_policyCost_optCost (P : S → A → PMF S) (g : S → A → ℝ) {adm : S → Finset A}
    (hadm : ∀ s, (adm s).Nonempty) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    IsLeast ((fun π ↦ policyCost P g γ π s) '' policySet adm) (optCost P g adm γ s) := by
  obtain ⟨π, hπ, heq⟩ := exists_optimal_policy P g hadm hγ₀ hγ₁
  refine ⟨⟨π, hπ, congr_fun heq s⟩, ?_⟩
  rintro _ ⟨π', hπ', rfl⟩
  exact optCost_le_policyCost P g adm γ hπ' s

end BellmanOperatorProperties

end Papers.arxiv_2211_04299

end
end
