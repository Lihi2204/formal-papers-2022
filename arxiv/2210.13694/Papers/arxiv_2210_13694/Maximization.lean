module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yuan, Shaojie Tang, "Worst-Case
   Adaptive Submodular Cover", arXiv:2210.13694, https://arxiv.org/abs/2210.13694. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13694.Cover
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Worst-Case Adaptive Submodular Maximization (Section 4)

This module formalizes Section 4 of Jing Yuan and Shaojie Tang, *Worst-Case Adaptive Submodular
Cover* (`arXiv:2210.13694`, `main.tex:401-514`):

* **Algorithm 2 (`alg:LPP4`, `main.tex:407-439`)**: the budgeted density-greedy policy
  `budgetGreedyPolicy` (`π^g`), its relaxed counterpart `relaxedBudgetGreedyPolicy` (`π^{g+}`),
  the best singleton item `bestSingletonItem` (`e''`) and policy `bestSingletonPolicy`, and the
  combined policy `budgetMaxPolicy` (`π^a`), together with tie-breaking-agnostic specifications
  `IsRelaxedBudgetGreedyPolicy` and `IsBudgetGreedyPair`.
* **Theorem 3 (`thm:2-1`, `main.tex:441-448`)**:
  * Sharp repaired statement `relaxedBudgetGreedy_levelTruncation_lower_bound`: for every
    `L ≤ max B (c(E(π^{g+}, ϕ')))` (in particular every `L ≤ B`),
    `h(π^{g+}_L | ϕ') ≥ (1 - exp(-L / B)) * f_{wc}(π*)`.
  * Counterexample `relaxedBudgetGreedy_unrestricted_levelTruncation_counterexample` proving that
    the literal unrestricted quantifier `∀ L ∈ ℤ⁺` in `main.tex:443` fails once
    `L > c(E(π^{g+}, ϕ'))` (constructed via `Cslib.Algorithms.Lean.Submodular.weightedCoverage`).
* **Corollary 1 (`cor:2`, `main.tex:467-474`)**: `relaxedBudgetGreedy_worstCaseUtility_ge`,
  proving `f_{wc}(π^{g+}) ≥ (1 - exp(-1)) * f_{wc}(π*)`.
* **Theorem 4 (`thm:22`, `main.tex:477-480`)**: Equation (27) (`Eq:wangsheng3`,
  `budgetGreedy_add_bestSingleton_ge_relaxed`), `budgetMaxPolicy_worstCaseUtility_ge`, and
  `budgetMaxPolicy_worstCaseUtility_ge_optimal`, proving
  `f_{wc}(π^a) ≥ ((1 - exp(-1)) / 2) * f_{wc}(π*)` and budget feasibility `c_{wc}(π^a) ≤ B`.
-/

public section

namespace Papers.arxiv_2210_13694

/-! ## Algorithm 2 (`alg:LPP4`): Budgeted Greedy, Relaxed Greedy, and `π^a` -/

section BudgetedPolicies

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- **Algorithm 2 (`alg:LPP4`, `main.tex:407-429`)**: budgeted worst-case density-greedy policy
`π^g`. Repeatedly selects an unselected item `e` maximizing `Δ_{wc}(e | ψ) / c(e)` as long as
adding `e` does not exceed the budget `B`. -/
noncomputable def budgetGreedyPolicy (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) : Policy E O :=
  ⟨fun ψ ↦
    match greedyChoice p f c ψ with
    | none => none
    | some e => if ∑ x ∈ ψ.dom, c x + c e ≤ B then some e else none⟩

/-- **Relaxed greedy policy `π^{g+}` (`alg:LPP4`, Line 9 comment, `main.tex:422, 438`)**:
identical to `π^g` except that it retains the first greedy item violating budget `B` and then
terminates (stopping once `c(dom(ψ)) > B` or `dom(ψ) = E`). -/
noncomputable def relaxedBudgetGreedyPolicy (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) : Policy E O :=
  ⟨fun ψ ↦ if ∑ x ∈ ψ.dom, c x ≤ B then greedyChoice p f c ψ else none⟩

/-- Tie-breaking-agnostic specification of the relaxed greedy policy `π^{g+}` (`alg:LPP4`). -/
def IsRelaxedBudgetGreedyPolicy (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) (π : Policy E O) : Prop :=
  ∀ ψ : PartialRealization E O, Realizable p ψ →
    (∑ x ∈ ψ.dom, c x ≤ B ∧ (Finset.univ \ ψ.dom).Nonempty →
      ∃ e : E, e ∉ ψ.dom ∧ π.next ψ = some e ∧
        ∀ e' : E, e' ∉ ψ.dom →
          worstCaseMarginal p f e' ψ / (c e' : ℝ) ≤ worstCaseMarginal p f e ψ / (c e : ℝ)) ∧
    (¬ (∑ x ∈ ψ.dom, c x ≤ B ∧ (Finset.univ \ ψ.dom).Nonempty) → π.next ψ = none)

/-- Characterization of `IsRelaxedBudgetGreedyPolicy`. -/
theorem isRelaxedBudgetGreedyPolicy_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {π : Policy E O} :
    IsRelaxedBudgetGreedyPolicy p f c B π ↔
      ∀ ψ : PartialRealization E O, Realizable p ψ →
        (∑ x ∈ ψ.dom, c x ≤ B ∧ (Finset.univ \ ψ.dom).Nonempty →
          ∃ e : E, e ∉ ψ.dom ∧ π.next ψ = some e ∧
            ∀ e' : E, e' ∉ ψ.dom →
              worstCaseMarginal p f e' ψ / (c e' : ℝ) ≤ worstCaseMarginal p f e ψ / (c e : ℝ)) ∧
        (¬ (∑ x ∈ ψ.dom, c x ≤ B ∧ (Finset.univ \ ψ.dom).Nonempty) → π.next ψ = none) :=
  Iff.rfl

/-- Coupled specification of the greedy policy `π^g` and its relaxed counterpart `π^{g+}` sharing
the same density-greedy tie-breaking (`alg:LPP4`, `main.tex:407-439`). -/
def IsBudgetGreedyPair (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) (πg πgPlus : Policy E O) : Prop :=
  IsRelaxedBudgetGreedyPolicy p f c B πgPlus ∧
    ∀ ψ : PartialRealization E O, Realizable p ψ →
      πg.next ψ =
        match πgPlus.next ψ with
        | none => none
        | some e => if ∑ x ∈ ψ.dom, c x + c e ≤ B then some e else none

/-- Characterization of `IsBudgetGreedyPair`. -/
theorem isBudgetGreedyPair_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {πg πgPlus : Policy E O} :
    IsBudgetGreedyPair p f c B πg πgPlus ↔
      IsRelaxedBudgetGreedyPolicy p f c B πgPlus ∧
        ∀ ψ : PartialRealization E O, Realizable p ψ →
          πg.next ψ =
            match πgPlus.next ψ with
            | none => none
            | some e => if ∑ x ∈ ψ.dom, c x + c e ≤ B then some e else none :=
  Iff.rfl

/-- `relaxedBudgetGreedyPolicy` satisfies `IsRelaxedBudgetGreedyPolicy`. -/
theorem relaxedBudgetGreedyPolicy_isRelaxed (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) :
    IsRelaxedBudgetGreedyPolicy p f c B (relaxedBudgetGreedyPolicy p f c B) := by
  rw [isRelaxedBudgetGreedyPolicy_iff]
  intro ψ _
  constructor
  · rintro ⟨hcost, hne⟩
    obtain ⟨e, hchoice, he, hmax⟩ := greedyChoice_spec p f c hne
    refine ⟨e, he, ?_, hmax⟩
    unfold relaxedBudgetGreedyPolicy
    simp only [hcost, ↓reduceIte, hchoice]
  · intro hnot
    unfold relaxedBudgetGreedyPolicy
    dsimp only
    split_ifs with hcost
    · have hne : ¬ (Finset.univ \ ψ.dom).Nonempty := fun h ↦ hnot ⟨hcost, h⟩
      exact greedyChoice_eq_none p f c hne
    · rfl

/-- `(budgetGreedyPolicy, relaxedBudgetGreedyPolicy)` satisfies `IsBudgetGreedyPair`. -/
theorem budgetGreedyPolicy_isPair (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) :
    IsBudgetGreedyPair p f c B (budgetGreedyPolicy p f c B)
      (relaxedBudgetGreedyPolicy p f c B) := by
  rw [isBudgetGreedyPair_iff]
  refine ⟨relaxedBudgetGreedyPolicy_isRelaxed p f c B, fun ψ _ ↦ ?_⟩
  unfold budgetGreedyPolicy relaxedBudgetGreedyPolicy
  dsimp only
  split_ifs with hcost
  · rfl
  · cases hch : greedyChoice p f c ψ with
    | none => rfl
    | some e =>
      have hgt : ¬ (∑ x ∈ ψ.dom, c x + c e ≤ B) := by omega
      simp only [hgt, ↓reduceIte]

/-- A best singleton item `e'' ∈ argmax_{e ∈ E} Δ_{wc}(e | ∅)` (`main.tex:431`). -/
noncomputable def bestSingletonItem [Nonempty E] (p : PMF (E → O))
    (f : Finset E → (E → O) → ℝ) : E :=
  (Finset.exists_max_image (Finset.univ : Finset E) (fun e ↦ worstCaseMarginal p f e ⊥)
    Finset.univ_nonempty).choose

/-- `bestSingletonItem` maximizes `Δ_{wc}(e | ∅)` over all `e ∈ E`. -/
theorem worstCaseMarginal_le_bestSingleton [Nonempty E] (p : PMF (E → O))
    (f : Finset E → (E → O) → ℝ) (e : E) :
    worstCaseMarginal p f e ⊥ ≤ worstCaseMarginal p f (bestSingletonItem p f) ⊥ :=
  (Finset.exists_max_image (Finset.univ : Finset E) (fun x ↦ worstCaseMarginal p f x ⊥)
    Finset.univ_nonempty).choose_spec.2 e (Finset.mem_univ e)

/-- The singleton candidate policy selecting `bestSingletonItem p f` (`main.tex:431`). -/
noncomputable def bestSingletonPolicy [Nonempty E] (p : PMF (E → O))
    (f : Finset E → (E → O) → ℝ) : Policy E O :=
  Policy.singleton (bestSingletonItem p f)

/-- Executing `bestSingletonPolicy p f` on any realization selects `{bestSingletonItem p f}`. -/
theorem selectedSet_bestSingletonPolicy [Nonempty E] (p : PMF (E → O))
    (f : Finset E → (E → O) → ℝ) (ϕ : E → O) :
    (bestSingletonPolicy p f).selectedSet ϕ = {bestSingletonItem p f} :=
  Policy.selectedSet_singleton (bestSingletonItem p f) ϕ

/-- The combined algorithm `π^a` (`main.tex:431`): chooses the better of `budgetGreedyPolicy`
and `bestSingletonPolicy` in worst-case utility. -/
noncomputable def budgetMaxPolicy [Nonempty E] (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) : Policy E O := by
  classical
  exact if worstCaseUtility p f (bestSingletonPolicy p f) ≤
      worstCaseUtility p f (budgetGreedyPolicy p f c B)
    then budgetGreedyPolicy p f c B
    else bestSingletonPolicy p f

/-- `worstCaseUtility p f (budgetMaxPolicy p f c B)` equals
`max (f_{wc}(π^g)) (f_{wc}({e''}))`. -/
theorem worstCaseUtility_budgetMaxPolicy [Nonempty E] (p : PMF (E → O))
    (f : Finset E → (E → O) → ℝ) (c : E → ℕ) (B : ℕ) :
    worstCaseUtility p f (budgetMaxPolicy p f c B) =
      max (worstCaseUtility p f (budgetGreedyPolicy p f c B))
        (worstCaseUtility p f (bestSingletonPolicy p f)) := by
  classical
  unfold budgetMaxPolicy
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

/-- Every step of a relaxed budget-greedy policy `πgPlus` maximizes `Δ_{wc}(e | ψ_k) / c(e)` over
unselected items. -/
theorem isRelaxedBudgetGreedy_step_spec {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {πgPlus : Policy E O}
    (hgPlus : IsRelaxedBudgetGreedyPolicy p f c B πgPlus)
    {ϕ : E → O} (hϕ : ϕ ∈ p.support) {k : ℕ} (hk : k < (πgPlus.selectedList ϕ).length) :
    ∑ x ∈ (πgPlus.prefixPartial ϕ k).dom, c x ≤ B ∧
      ∀ e' : E, e' ∉ (πgPlus.prefixPartial ϕ k).dom →
        worstCaseMarginal p f e' (πgPlus.prefixPartial ϕ k) / (c e' : ℝ) ≤
          worstCaseMarginal p f ((πgPlus.selectedList ϕ)[k]'hk) (πgPlus.prefixPartial ϕ k) /
            (c ((πgPlus.selectedList ϕ)[k]'hk) : ℝ) := by
  have hreal : Realizable p (πgPlus.prefixPartial ϕ k) :=
    realizable_of_consistent hϕ (πgPlus.prefixPartial_consistent ϕ k)
  have hnext := πgPlus.next_prefixPartial ϕ hk
  obtain ⟨hcont, hstop⟩ :=
    (isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) (πgPlus.prefixPartial ϕ k) hreal
  have hcond : ∑ x ∈ (πgPlus.prefixPartial ϕ k).dom, c x ≤ B ∧
      (Finset.univ \ (πgPlus.prefixPartial ϕ k).dom).Nonempty := by
    by_contra hnot
    have hnone := hstop hnot
    rw [hnext] at hnone
    cases hnone
  obtain ⟨e, _, he_next, hmax⟩ := hcont hcond
  have hEq : e = (πgPlus.selectedList ϕ)[k]'hk := Option.some.inj (he_next.symm.trans hnext)
  subst hEq
  exact ⟨hcond.1, hmax⟩

/-- If a relaxed budget-greedy policy terminates with total cost at most `B` under `ϕ ∈ U⁺`, then
it has selected every item in `E`. -/
theorem isRelaxedBudgetGreedy_eq_univ_of_cost_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {πgPlus : Policy E O}
    (hgPlus : IsRelaxedBudgetGreedyPolicy p f c B πgPlus)
    {ϕ : E → O} (hϕ : ϕ ∈ p.support) (hcost : ∑ e ∈ πgPlus.selectedSet ϕ, c e ≤ B) :
    πgPlus.selectedSet ϕ = Finset.univ := by
  set ψ_end := PartialRealization.restrict ϕ (πgPlus.selectedSet ϕ)
  have hreal : Realizable p ψ_end := realizable_restrict hϕ (πgPlus.selectedSet ϕ)
  have hcost' : ∑ x ∈ ψ_end.dom, c x ≤ B := by
    rwa [PartialRealization.dom_restrict]
  by_contra hne_univ
  have hne : (Finset.univ \ ψ_end.dom).Nonempty := by
    rw [PartialRealization.dom_restrict]
    exact Finset.sdiff_nonempty.mpr fun hsub ↦
      hne_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  obtain ⟨e, he_not, hnext, _⟩ := ((isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) ψ_end hreal).1
    ⟨hcost', hne⟩
  have hend := πgPlus.next_final_eq_none_or_mem ϕ
  rw [hnext] at hend
  have hmem : e ∈ ψ_end.dom := by rwa [PartialRealization.dom_restrict]
  exact he_not hmem

/-- Execution trace relation between `πg` and `πgPlus` for any coupled budget-greedy pair. -/
private theorem budgetGreedyPair_runList_rel {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {πg πgPlus : Policy E O}
    (hpair : IsBudgetGreedyPair p f c B πg πgPlus) :
    ∀ (fuel : ℕ) (ψ : PartialRealization E O) (ϕ : E → O),
      Fintype.card E - ψ.dom.card ≤ fuel →
      ϕ ∈ p.support →
      ψ.Consistent ϕ →
      ∑ x ∈ ψ.dom, c x ≤ B →
      ∑ x ∈ ψ.dom ∪ (πg.runListAux ϕ fuel ψ).toFinset, c x ≤ B ∧
      ((πg.runListAux ϕ fuel ψ = πgPlus.runListAux ϕ fuel ψ ∧
          ψ.dom ∪ (πg.runListAux ϕ fuel ψ).toFinset = Finset.univ) ∨
        ∃ e_last : E, e_last ∉ ψ.dom ∪ (πg.runListAux ϕ fuel ψ).toFinset ∧
          ∀ ϕ_star ∈ p.support,
            (∀ x ∈ ψ.dom ∪ (πg.runListAux ϕ fuel ψ).toFinset, ϕ_star x = ϕ x) →
            πgPlus.runListAux ϕ_star fuel ψ = πg.runListAux ϕ fuel ψ ++ [e_last])
  | 0, ψ, ϕ, hfuel, _, _, hcost => by
    have hcard : ψ.dom.card = Fintype.card E := by
      have hle := Finset.card_le_univ ψ.dom
      omega
    have huniv : ψ.dom = Finset.univ := Finset.eq_univ_of_card ψ.dom hcard
    refine ⟨?_, Or.inl ⟨by simp only [Policy.runListAux_zero], ?_⟩⟩
    · simpa only [Policy.runListAux_zero, List.toFinset_nil, Finset.union_empty] using hcost
    · simp only [Policy.runListAux_zero, List.toFinset_nil, Finset.union_empty, huniv]
  | fuel + 1, ψ, ϕ, hfuel, hϕ, hcons, hcost => by
    have hreal : Realizable p ψ := realizable_of_consistent hϕ hcons
    obtain ⟨hgPlus, hcouple⟩ := isBudgetGreedyPair_iff.mp hpair
    by_cases hne : (Finset.univ \ ψ.dom).Nonempty
    · obtain ⟨e, he_not, hnext_plus, _⟩ :=
        ((isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) ψ hreal).1 ⟨hcost, hne⟩
      have hnext_g := hcouple ψ hreal
      rw [hnext_plus] at hnext_g
      dsimp only at hnext_g
      by_cases hfit : ∑ x ∈ ψ.dom, c x + c e ≤ B
      · simp only [hfit, ↓reduceIte] at hnext_g
        have hstep_g : πg.runListAux ϕ (fuel + 1) ψ =
            e :: πg.runListAux ϕ fuel (ψ.insert e (ϕ e)) :=
          πg.runListAux_succ_some_notMem ϕ fuel hnext_g he_not
        have hstep_plus : πgPlus.runListAux ϕ (fuel + 1) ψ =
            e :: πgPlus.runListAux ϕ fuel (ψ.insert e (ϕ e)) :=
          πgPlus.runListAux_succ_some_notMem ϕ fuel hnext_plus he_not
        have hfuel' : Fintype.card E - (ψ.insert e (ϕ e)).dom.card ≤ fuel := by
          rw [PartialRealization.dom_insert, Finset.card_insert_of_notMem he_not]
          omega
        have hcons' : (ψ.insert e (ϕ e)).Consistent ϕ :=
          (PartialRealization.consistent_insert_of_notMem_dom he_not).mpr ⟨hcons, rfl⟩
        have hcost' : ∑ x ∈ (ψ.insert e (ϕ e)).dom, c x ≤ B := by
          rw [PartialRealization.dom_insert, Finset.sum_insert he_not]
          omega
        obtain ⟨ih_cost, ih_rel⟩ :=
          budgetGreedyPair_runList_rel hpair fuel (ψ.insert e (ϕ e)) ϕ hfuel' hϕ hcons' hcost'
        have hset_eq : ψ.dom ∪ (πg.runListAux ϕ (fuel + 1) ψ).toFinset =
            (ψ.insert e (ϕ e)).dom ∪ (πg.runListAux ϕ fuel (ψ.insert e (ϕ e))).toFinset := by
          rw [hstep_g, List.toFinset_cons, PartialRealization.dom_insert]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        refine ⟨hset_eq ▸ ih_cost, ?_⟩
        rcases ih_rel with ⟨heq, huniv⟩ | ⟨e_last, hnot_last, htrace⟩
        · left
          exact ⟨by rw [hstep_g, hstep_plus, heq], hset_eq.trans huniv⟩
        · right
          refine ⟨e_last, hset_eq ▸ hnot_last, fun ϕ_star hsupp_star hagree ↦ ?_⟩
          have hagree' : ∀ x ∈ (ψ.insert e (ϕ e)).dom ∪
              (πg.runListAux ϕ fuel (ψ.insert e (ϕ e))).toFinset, ϕ_star x = ϕ x :=
            fun x hx ↦ hagree x (hset_eq.symm ▸ hx)
          have hϕe : ϕ_star e = ϕ e :=
            hagree' e (Finset.mem_union_left _ (by
              rw [PartialRealization.dom_insert]; exact Finset.mem_insert_self _ _))
          rw [πgPlus.runListAux_succ_some_notMem ϕ_star fuel hnext_plus he_not, hϕe,
            htrace ϕ_star hsupp_star hagree', hstep_g, List.cons_append]
      · simp only [hfit, ↓reduceIte] at hnext_g
        have hnil_g : πg.runListAux ϕ (fuel + 1) ψ = [] :=
          πg.runListAux_succ_none ϕ fuel hnext_g
        refine ⟨?_, Or.inr ⟨e, ?_, fun ϕ_star hsupp_star hagree ↦ ?_⟩⟩
        · simpa only [hnil_g, List.toFinset_nil, Finset.union_empty] using hcost
        · simpa only [hnil_g, List.toFinset_nil, Finset.union_empty] using he_not
        · rw [hnil_g, List.nil_append,
            πgPlus.runListAux_succ_some_notMem ϕ_star fuel hnext_plus he_not]
          congr 1
          cases fuel with
          | zero => exact Policy.runListAux_zero _ _ _
          | succ fuel' =>
            have hcons_star : ψ.Consistent ϕ_star := by
              rw [PartialRealization.consistent_iff]
              intro x ox hx
              have hx_dom : x ∈ ψ.dom := PartialRealization.mem_dom_iff_exists.mpr ⟨ox, hx⟩
              rw [hagree x (Finset.mem_union_left _ hx_dom)]
              exact hcons.apply hx
            have hcons_next : (ψ.insert e (ϕ_star e)).Consistent ϕ_star :=
              (PartialRealization.consistent_insert_of_notMem_dom he_not).mpr ⟨hcons_star, rfl⟩
            have hreal_next : Realizable p (ψ.insert e (ϕ_star e)) :=
              realizable_of_consistent hsupp_star hcons_next
            have hcost_over : ¬ (∑ x ∈ (ψ.insert e (ϕ_star e)).dom, c x ≤ B) := by
              rw [PartialRealization.dom_insert, Finset.sum_insert he_not]
              omega
            have hnone_next : πgPlus.next (ψ.insert e (ϕ_star e)) = none :=
              ((isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) (ψ.insert e (ϕ_star e)) hreal_next).2
                (fun h ↦ hcost_over h.1)
            exact πgPlus.runListAux_succ_none ϕ_star fuel' hnone_next
    · have huniv : ψ.dom = Finset.univ := by
        have hsub : Finset.univ ⊆ ψ.dom :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
        exact Finset.Subset.antisymm (Finset.subset_univ _) hsub
      have hnone_plus : πgPlus.next ψ = none :=
        ((isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) ψ hreal).2 (fun h ↦ hne h.2)
      have hnone_g : πg.next ψ = none := by
        rw [hcouple ψ hreal, hnone_plus]
      have hnil_g : πg.runListAux ϕ (fuel + 1) ψ = [] :=
        πg.runListAux_succ_none ϕ fuel hnone_g
      have hnil_plus : πgPlus.runListAux ϕ (fuel + 1) ψ = [] :=
        πgPlus.runListAux_succ_none ϕ fuel hnone_plus
      refine ⟨?_, Or.inl ⟨by rw [hnil_g, hnil_plus], ?_⟩⟩
      · simpa only [hnil_g, List.toFinset_nil, Finset.union_empty] using hcost
      · simp only [hnil_g, List.toFinset_nil, Finset.union_empty, huniv]

/-- Every budgeted greedy policy in an `IsBudgetGreedyPair` respects the budget constraint `B`. -/
theorem budgetGreedy_cost_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {πg πgPlus : Policy E O}
    (hpair : IsBudgetGreedyPair p f c B πg πgPlus) :
    worstCaseCost p c πg ≤ B := by
  rw [worstCaseCost_le_iff]
  intro ϕ hϕ
  have h := (budgetGreedyPair_runList_rel hpair (Fintype.card E) ⊥ ϕ
    (by simp) hϕ (PartialRealization.consistent_bot ϕ) (by simp)).1
  rw [PartialRealization.dom_bot, Finset.empty_union, ← πg.selectedList_eq_runListAux,
    ← πg.selectedSet_eq_toFinset] at h
  exact h

/-- Under the standing feasibility condition `∀ e, c e ≤ B`, the combined policy
`budgetMaxPolicy p f c B` respects the budget constraint `B`. -/
theorem budgetMaxPolicy_cost_le [Nonempty E] {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} (hB_le : ∀ e : E, c e ≤ B) :
    worstCaseCost p c (budgetMaxPolicy p f c B) ≤ B := by
  classical
  unfold budgetMaxPolicy
  split_ifs
  · exact budgetGreedy_cost_le (budgetGreedyPolicy_isPair p f c B)
  · unfold bestSingletonPolicy
    rw [worstCaseCost_singleton]
    exact hB_le _

/-- Dichotomy relating `πg.selectedSet ϕ` and `πgPlus.selectedSet ϕ*` for any coupled
budget-greedy pair. -/
theorem budgetGreedyPair_selectedSet_cases {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {πg πgPlus : Policy E O}
    (hpair : IsBudgetGreedyPair p f c B πg πgPlus) {ϕ : E → O} (hϕ : ϕ ∈ p.support) :
    (πg.selectedSet ϕ = Finset.univ ∧ πgPlus.selectedSet ϕ = Finset.univ) ∨
      ∃ e_last : E, e_last ∉ πg.selectedSet ϕ ∧
        ∀ ϕ_star ∈ p.support, (∀ x ∈ πg.selectedSet ϕ, ϕ_star x = ϕ x) →
          πgPlus.selectedSet ϕ_star = Insert.insert e_last (πg.selectedSet ϕ) := by
  have hrel := (budgetGreedyPair_runList_rel hpair (Fintype.card E) ⊥ ϕ
    (by simp) hϕ (PartialRealization.consistent_bot ϕ) (by simp)).2
  rw [PartialRealization.dom_bot, Finset.empty_union] at hrel
  rcases hrel with ⟨heq, huniv⟩ | ⟨e_last, hnot, htrace⟩
  · left
    rw [πg.selectedSet_eq_toFinset, πgPlus.selectedSet_eq_toFinset,
      πg.selectedList_eq_runListAux, πgPlus.selectedList_eq_runListAux, ← heq]
    exact ⟨huniv, huniv⟩
  · right
    rw [← πg.selectedList_eq_runListAux, ← πg.selectedSet_eq_toFinset] at hnot
    refine ⟨e_last, hnot, fun ϕ_star hsupp_star hagree ↦ ?_⟩
    have hagree' : ∀ x ∈ (πg.runListAux ϕ (Fintype.card E) ⊥).toFinset, ϕ_star x = ϕ x := by
      simpa only [← πg.selectedList_eq_runListAux, ← πg.selectedSet_eq_toFinset] using hagree
    have hlist := htrace ϕ_star hsupp_star hagree'
    rw [πgPlus.selectedSet_eq_toFinset, πgPlus.selectedList_eq_runListAux, hlist,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      ← πg.selectedList_eq_runListAux, ← πg.selectedSet_eq_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty]
    tauto

end BudgetedPolicies

/-! ## Theorem 3 (`thm:2-1`), Corollary 1 (`cor:2`), and Theorem 4 (`thm:22`) -/

section MaximizationTheorems

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- **Theorem 3 (`thm:2-1`, `main.tex:441-448`, sharp repaired bound)**: if
`f : 2^E × O^E → ℝ_{\ge 0}` is worst-case monotone, worst-case submodular, and minimal dependent
with respect to `p`, `B > 0`, `πgPlus` is a relaxed budget-greedy policy, and `π_opt` is any
budget-feasible policy (`c_{wc}(π_opt) ≤ B`), then for every `ϕ' ∈ U⁺` and every
`L ≤ max B (c(E(πgPlus, ϕ')))` (in particular every `L ≤ B`),
`h(πgPlus_L | ϕ') ≥ (1 - exp(-L / B)) * f_{wc}(π_opt)`. -/
theorem relaxedBudgetGreedy_levelTruncation_lower_bound {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} {c : E → ℕ} {B : ℕ} {πgPlus π_opt : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hB_pos : 0 < B)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hgPlus : IsRelaxedBudgetGreedyPolicy p f c B πgPlus)
    (hopt_feas : worstCaseCost p c π_opt ≤ B)
    {ϕ' : E → O} (hϕ' : ϕ' ∈ p.support)
    {L : ℕ} (hL : L ≤ max B (∑ e ∈ πgPlus.selectedSet ϕ', c e)) :
    (1 - Real.exp (-(L : ℝ) / (B : ℝ))) * worstCaseUtility p f π_opt ≤
      levelTruncationUtility p f c πgPlus L ϕ' := by
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
  have hB_pos_real : (0 : ℝ) < (B : ℝ) := by linarith
  have hV_nonneg : 0 ≤ worstCaseUtility p f π_opt := worstCaseUtility_nonneg hf_nonneg π_opt
  refine exp_bound_of_step_ineq (h := fun l ↦ levelTruncationUtility p f c πgPlus l ϕ')
    ?_ hV_nonneg hB_ge1 ?_
  · rw [levelTruncationUtility_zero]
    exact condExpectedUtility_nonneg hf_nonneg ⊥
  · intro l hl_L
    by_cases hact : l + 1 ≤ ∑ e ∈ πgPlus.selectedSet ϕ', c e
    · have hsub_eq := levelTruncationUtility_sub_pred (p := p) (f := f) hc πgPlus ϕ' (l := l + 1)
        (Nat.succ_pos l) hact
      dsimp only at hsub_eq
      rw [Nat.add_sub_cancel] at hsub_eq
      set k := levelTruncationSlotCount c πgPlus ϕ' (l + 1)
      obtain ⟨hk1, hk2, _, _⟩ :=
        levelTruncationSlotCount_bounds hc πgPlus ϕ' (l := l + 1) (Nat.succ_pos l) hact
      have hk_pred : k - 1 < (πgPlus.selectedList ϕ').length := by omega
      have hreal : Realizable p (πgPlus.prefixPartial ϕ' (k - 1)) :=
        realizable_of_consistent hϕ' (πgPlus.prefixPartial_consistent ϕ' (k - 1))
      obtain ⟨_, hmax⟩ := isRelaxedBudgetGreedy_step_spec hgPlus hϕ' hk_pred
      have hdens := greedy_density_mul_cost_ge hc hmono hsub hmd hreal hmax π_opt
      set e_k := (πgPlus.selectedList ϕ')[k - 1]'hk_pred
      have hρ_nonneg : 0 ≤ worstCaseMarginal p f e_k (πgPlus.prefixPartial ϕ' (k - 1)) /
          (c e_k : ℝ) :=
        div_nonneg (worstCaseMarginal_nonneg_of_monotone hmono hreal e_k) (Nat.cast_nonneg _)
      have hcost_le_B : (worstCaseCost p c π_opt : ℝ) ≤ (B : ℝ) := by exact_mod_cast hopt_feas
      have hdens_B : worstCaseUtility p f π_opt -
          condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1)) ≤
          (B : ℝ) * (worstCaseMarginal p f e_k (πgPlus.prefixPartial ϕ' (k - 1)) / (c e_k : ℝ)) :=
        hdens.trans (mul_le_mul_of_nonneg_right hcost_le_B hρ_nonneg)
      have ho_mem : ϕ' e_k ∈ possibleStates p e_k (πgPlus.prefixPartial ϕ' (k - 1)) :=
        mem_possibleStates_iff.mpr ⟨ϕ', hϕ', πgPlus.prefixPartial_consistent ϕ' (k - 1), rfl⟩
      have hmarg_le : worstCaseMarginal p f e_k (πgPlus.prefixPartial ϕ' (k - 1)) ≤
          condExpectedUtility p f (πgPlus.prefixPartial ϕ' k) -
            condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1)) := by
        have hsuc := πgPlus.prefixPartial_succ ϕ' hk_pred
        rw [Nat.sub_add_cancel hk1] at hsuc
        rw [hsuc]
        exact worstCaseMarginal_le ho_mem
      have hdiv_le : worstCaseMarginal p f e_k (πgPlus.prefixPartial ϕ' (k - 1)) / (c e_k : ℝ) ≤
          (1 / (c e_k : ℝ)) *
            (condExpectedUtility p f (πgPlus.prefixPartial ϕ' k) -
              condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1))) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hmarg_le (Nat.cast_nonneg _)
      have hstep_div :
          (worstCaseUtility p f π_opt -
              condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1))) / (B : ℝ) ≤
            (1 / (c e_k : ℝ)) *
              (condExpectedUtility p f (πgPlus.prefixPartial ϕ' k) -
                condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1))) := by
        rw [div_le_iff₀ hB_pos_real]
        calc worstCaseUtility p f π_opt -
              condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1))
            ≤ (B : ℝ) * (worstCaseMarginal p f e_k (πgPlus.prefixPartial ϕ' (k - 1)) /
                (c e_k : ℝ)) := hdens_B
          _ ≤ (B : ℝ) * ((1 / (c e_k : ℝ)) *
                (condExpectedUtility p f (πgPlus.prefixPartial ϕ' k) -
                  condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1)))) :=
              mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hB_pos_real)
          _ = _ := by ring
      have hpref_le := condExpectedUtility_prefix_le_levelTruncationUtility_pred hmono hc πgPlus hϕ'
        (l := l + 1) (Nat.succ_pos l) hact
      rw [Nat.add_sub_cancel] at hpref_le
      have hnum_le :
          (worstCaseUtility p f π_opt - levelTruncationUtility p f c πgPlus l ϕ') / (B : ℝ) ≤
            (worstCaseUtility p f π_opt -
              condExpectedUtility p f (πgPlus.prefixPartial ϕ' (k - 1))) / (B : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hB_pos_real)
      rw [hsub_eq]
      exact hnum_le.trans hstep_div
    · have hcost_lt_B : ∑ e ∈ πgPlus.selectedSet ϕ', c e ≤ B := by
        have h1 : ∑ e ∈ πgPlus.selectedSet ϕ', c e < l + 1 := by omega
        have h2 : l + 1 ≤ max B (∑ e ∈ πgPlus.selectedSet ϕ', c e) := by omega
        omega
      have huniv : πgPlus.selectedSet ϕ' = Finset.univ :=
        isRelaxedBudgetGreedy_eq_univ_of_cost_le hgPlus hϕ' hcost_lt_B
      have hge1 : ∑ e ∈ πgPlus.selectedSet ϕ', c e ≤ l := by omega
      have hge2 : ∑ e ∈ πgPlus.selectedSet ϕ', c e ≤ l + 1 := by omega
      rw [levelTruncationUtility_of_ge_cost hc πgPlus ϕ' hge1,
        levelTruncationUtility_of_ge_cost hc πgPlus ϕ' hge2, sub_self]
      have hval :
          condExpectedUtility p f (PartialRealization.restrict ϕ' (πgPlus.selectedSet ϕ')) =
            f Finset.univ ϕ' := by
        have h1 := hmd.apply (realizable_restrict hϕ' (πgPlus.selectedSet ϕ')) hϕ'
          (PartialRealization.consistent_restrict ϕ' (πgPlus.selectedSet ϕ'))
        rw [PartialRealization.dom_restrict, huniv] at h1
        rwa [huniv]
      have hopt_le : worstCaseUtility p f π_opt ≤ f Finset.univ ϕ' :=
        (worstCaseUtility_le hϕ').trans
          (le_of_subset_of_minimalDependent hmono hmd (Finset.subset_univ _) hϕ')
      rw [hval]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hB_pos_real)

/-- **Corollary 1 (`cor:2`, `main.tex:467-474`)**: if `f : 2^E × O^E → ℝ_{\ge 0}` is worst-case
monotone, worst-case submodular, and minimal dependent with respect to `p`, and `B > 0`, then any
relaxed budget-greedy policy `πgPlus` satisfies
`f_{wc}(πgPlus) ≥ (1 - exp(-1)) * f_{wc}(π_opt)` for every budget-feasible policy `π_opt`. -/
theorem relaxedBudgetGreedy_worstCaseUtility_ge {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} {c : E → ℕ} {B : ℕ} {πgPlus π_opt : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hB_pos : 0 < B)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hgPlus : IsRelaxedBudgetGreedyPolicy p f c B πgPlus)
    (hopt_feas : worstCaseCost p c π_opt ≤ B) :
    (1 - Real.exp (-1)) * worstCaseUtility p f π_opt ≤ worstCaseUtility p f πgPlus := by
  obtain ⟨ϕ', hϕ', hwc_eq⟩ := exists_worstCaseRealization p f πgPlus
  have hthm := relaxedBudgetGreedy_levelTruncation_lower_bound hf_nonneg hc hB_pos hmono hsub hmd
    hgPlus hopt_feas hϕ' (L := B) (le_max_left B _)
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB_pos)
  have hdiv : -(B : ℝ) / (B : ℝ) = -1 := by
    rw [neg_div, div_self hB_ne]
  rw [hdiv] at hthm
  set M := max B (∑ e ∈ πgPlus.selectedSet ϕ', c e)
  have hmono_l := levelTruncationUtility_mono hmono hc πgPlus hϕ' (le_max_left B
    (∑ e ∈ πgPlus.selectedSet ϕ', c e))
  have hge := levelTruncationUtility_of_ge_cost (p := p) (f := f) hc πgPlus ϕ'
    (le_max_right B (∑ e ∈ πgPlus.selectedSet ϕ', c e))
  have hmd_end :
      condExpectedUtility p f (PartialRealization.restrict ϕ' (πgPlus.selectedSet ϕ')) =
        f (πgPlus.selectedSet ϕ') ϕ' := by
    have h1 := hmd.apply (realizable_restrict hϕ' (πgPlus.selectedSet ϕ')) hϕ'
      (PartialRealization.consistent_restrict ϕ' (πgPlus.selectedSet ϕ'))
    rwa [PartialRealization.dom_restrict] at h1
  rw [hwc_eq, ← hmd_end, ← hge]
  exact hthm.trans hmono_l

/-- **Equation (27) (`Eq:wangsheng3`, `main.tex:508`)**: for any coupled budget-greedy pair
`(πg, πgPlus)` under worst-case monotonicity, worst-case submodularity, and minimal dependency,
`f_{wc}(πg) + Δ_{wc}(e'' | ∅) ≥ f_{wc}(πgPlus)` where `e'' = bestSingletonItem p f`. -/
theorem budgetGreedy_add_bestSingleton_ge_relaxed [Nonempty E] {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} {c : E → ℕ} {B : ℕ} {πg πgPlus : Policy E O}
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hpair : IsBudgetGreedyPair p f c B πg πgPlus) :
    worstCaseUtility p f πgPlus ≤
      worstCaseUtility p f πg + worstCaseMarginal p f (bestSingletonItem p f) ⊥ := by
  obtain ⟨ϕ'', hϕ'', hwc_g⟩ := exists_worstCaseRealization p f πg
  rcases budgetGreedyPair_selectedSet_cases hpair hϕ'' with ⟨hg_univ, hplus_univ⟩ |
      ⟨e_last, he_not, htrace⟩
  · have hwc_plus : worstCaseUtility p f πgPlus ≤ f (πgPlus.selectedSet ϕ'') ϕ'' :=
      worstCaseUtility_le hϕ''
    have hmarg_nonneg : 0 ≤ worstCaseMarginal p f (bestSingletonItem p f) ⊥ :=
      worstCaseMarginal_nonneg_of_monotone hmono (realizable_bot p) _
    rw [hplus_univ, ← hg_univ, ← hwc_g] at hwc_plus
    linarith
  · set ψ'' := PartialRealization.restrict ϕ'' (πg.selectedSet ϕ'')
    have hreal'' : Realizable p ψ'' := realizable_restrict hϕ'' (πg.selectedSet ϕ'')
    obtain ⟨o_star, ho_star, hmarg_eq⟩ := exists_eq_worstCaseMarginal (f := f) (e := e_last) hreal''
    obtain ⟨ϕ_star, hsupp_star, hcons_star, hϕ_star_e⟩ := mem_possibleStates_iff.mp ho_star
    have hagree : ∀ x ∈ πg.selectedSet ϕ'', ϕ_star x = ϕ'' x := by
      intro x hx
      have hto : ψ''.toFun x = some (ϕ'' x) := by
        simp only [ψ'', PartialRealization.restrict_toFun, hx, ↓reduceIte]
      exact hcons_star.apply hto
    have hsel_star : πgPlus.selectedSet ϕ_star = Insert.insert e_last (πg.selectedSet ϕ'') :=
      htrace ϕ_star hsupp_star hagree
    have hwc_plus : worstCaseUtility p f πgPlus ≤ f (πgPlus.selectedSet ϕ_star) ϕ_star :=
      worstCaseUtility_le hsupp_star
    have he_not_dom : e_last ∉ ψ''.dom := by
      rwa [PartialRealization.dom_restrict]
    have hcons_ins : (ψ''.insert e_last o_star).Consistent ϕ_star :=
      (PartialRealization.consistent_insert_of_notMem_dom he_not_dom).mpr ⟨hcons_star, hϕ_star_e⟩
    have hreal_ins : Realizable p (ψ''.insert e_last o_star) :=
      realizable_of_consistent hsupp_star hcons_ins
    have hf_ins : condExpectedUtility p f (ψ''.insert e_last o_star) =
        f (πgPlus.selectedSet ϕ_star) ϕ_star := by
      have h1 := hmd.apply hreal_ins hsupp_star hcons_ins
      rwa [PartialRealization.dom_insert, PartialRealization.dom_restrict, ← hsel_star] at h1
    have hf_g : condExpectedUtility p f ψ'' = worstCaseUtility p f πg := by
      have h1 := hmd.apply hreal'' hϕ'' (PartialRealization.consistent_restrict ϕ'' _)
      rwa [PartialRealization.dom_restrict, ← hwc_g] at h1
    have hsub_le : worstCaseMarginal p f e_last ψ'' ≤ worstCaseMarginal p f e_last ⊥ :=
      hsub.apply bot_le hreal'' he_not_dom
    have hbest_le : worstCaseMarginal p f e_last ⊥ ≤
        worstCaseMarginal p f (bestSingletonItem p f) ⊥ :=
      worstCaseMarginal_le_bestSingleton p f e_last
    linarith

/-- Tie-breaking-agnostic **Theorem 4 (`thm:22`, `main.tex:477-480`)**: for any coupled
budget-greedy pair `(πg, πgPlus)` under budget `B > 0`,
`max (f_{wc}(πg)) (f_{wc}({e''})) ≥ ((1 - exp(-1)) / 2) * f_{wc}(π_opt)`. -/
theorem budgetGreedyPair_max_worstCaseUtility_ge [Nonempty E] {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} {c : E → ℕ} {B : ℕ} {πg πgPlus π_opt : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hB_pos : 0 < B)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hpair : IsBudgetGreedyPair p f c B πg πgPlus)
    (hopt_feas : worstCaseCost p c π_opt ≤ B) :
    ((1 - Real.exp (-1)) / 2) * worstCaseUtility p f π_opt ≤
      max (worstCaseUtility p f πg) (worstCaseUtility p f (bestSingletonPolicy p f)) := by
  have hcor := relaxedBudgetGreedy_worstCaseUtility_ge hf_nonneg hc hB_pos hmono hsub hmd
    (isBudgetGreedyPair_iff.mp hpair).1 hopt_feas
  have hsum := budgetGreedy_add_bestSingleton_ge_relaxed hmono hsub hmd hpair
  have hsing : worstCaseMarginal p f (bestSingletonItem p f) ⊥ ≤
      worstCaseUtility p f (bestSingletonPolicy p f) := by
    unfold bestSingletonPolicy
    rw [worstCaseUtility_singleton_eq hmd]
    linarith [condExpectedUtility_nonneg hf_nonneg ⊥]
  have hle1 : worstCaseUtility p f πg ≤
      max (worstCaseUtility p f πg) (worstCaseUtility p f (bestSingletonPolicy p f)) :=
    le_max_left _ _
  have hle2 : worstCaseUtility p f (bestSingletonPolicy p f) ≤
      max (worstCaseUtility p f πg) (worstCaseUtility p f (bestSingletonPolicy p f)) :=
    le_max_right _ _
  linarith

/-- **Theorem 4 (`thm:22`, `main.tex:477-480`)**: under worst-case monotonicity, worst-case
submodularity, minimal dependency, `B > 0`, and item feasibility `∀ e, c e ≤ B`, the combined
policy `π^a = budgetMaxPolicy p f c B` is budget-feasible (`c_{wc}(π^a) ≤ B`) and achieves
`f_{wc}(π^a) ≥ ((1 - exp(-1)) / 2) * f_{wc}(π_opt)` for every budget-feasible policy `π_opt`. -/
theorem budgetMaxPolicy_worstCaseUtility_ge [Nonempty E] {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} {c : E → ℕ} {B : ℕ} {π_opt : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hB_pos : 0 < B)
    (hB_le : ∀ e : E, c e ≤ B)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hopt_feas : worstCaseCost p c π_opt ≤ B) :
    worstCaseCost p c (budgetMaxPolicy p f c B) ≤ B ∧
      ((1 - Real.exp (-1)) / 2) * worstCaseUtility p f π_opt ≤
        worstCaseUtility p f (budgetMaxPolicy p f c B) := by
  refine ⟨budgetMaxPolicy_cost_le hB_le, ?_⟩
  rw [worstCaseUtility_budgetMaxPolicy]
  exact budgetGreedyPair_max_worstCaseUtility_ge hf_nonneg hc hB_pos hmono hsub hmd
    (budgetGreedyPolicy_isPair p f c B) hopt_feas

/-- Specialization of **Theorem 4 (`thm:22`)** comparing `budgetMaxPolicy` against the exact
optimal worst-case budget utility `optimalBudgetUtility p f c B`. -/
theorem budgetMaxPolicy_worstCaseUtility_ge_optimal [Nonempty E] {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} {c : E → ℕ} {B : ℕ}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hB_pos : 0 < B)
    (hB_le : ∀ e : E, c e ≤ B)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f) :
    worstCaseCost p c (budgetMaxPolicy p f c B) ≤ B ∧
      ((1 - Real.exp (-1)) / 2) * optimalBudgetUtility p f c B ≤
        worstCaseUtility p f (budgetMaxPolicy p f c B) := by
  obtain ⟨π_opt, hopt_feas, hopt_eq⟩ := exists_optimalBudgetPolicy p f c B
  rw [← hopt_eq]
  exact budgetMaxPolicy_worstCaseUtility_ge hf_nonneg hc hB_pos hB_le hmono hsub hmd hopt_feas

end MaximizationTheorems

/-! ## Counterexample to Unrestricted `L ∈ ℤ⁺` in Theorem 3 (`thm:2-1`, `main.tex:441-448`) -/

section Theorem3Counterexample

/-- Ground-set coverage assignment on 4 items covering subsets of `Fin 5`:
`e₀ ↦ {0, 2}`, `e₁ ↦ {1, 4}`, `e₂ ↦ {0, 1}`, `e₃ ↦ {2, 3}`. -/
def thm3CexCover : Fin 4 → Finset (Fin 5)
  | 0 => {0, 2}
  | 1 => {1, 4}
  | 2 => {0, 1}
  | 3 => {2, 3}

/-- Element weights `(10, 9, 10, 9, 4)` on `Fin 5`. -/
def thm3CexWeight : Fin 5 → ℝ := ![10, 9, 10, 9, 4]

/-- Item costs `(3, 4, 3, 3)`, all positive and `≤ B = 6`. -/
def thm3CexCost : Fin 4 → ℕ := ![3, 4, 3, 3]

/-- Weighted coverage utility (reusing `Cslib.Algorithms.Lean.Submodular.weightedCoverage`),
independent of the stochastic state `ϕ : Fin 4 → Bool`. -/
def thm3CexUtility (S : Finset (Fin 4)) (_ : Fin 4 → Bool) : ℝ :=
  Cslib.Algorithms.Lean.Submodular.weightedCoverage thm3CexCover thm3CexWeight S

/-- Non-degenerate uniform prior over the two constant realizations `fun _ ↦ true` and
`fun _ ↦ false`. -/
noncomputable def thm3CexPMF : PMF (Fin 4 → Bool) :=
  ⟨fun ϕ ↦ if ϕ = (fun _ ↦ true) then (1 / 2 : ENNReal)
    else if ϕ = (fun _ ↦ false) then (1 / 2 : ENNReal) else 0, by
    have hne : (fun _ : Fin 4 ↦ true) ≠ (fun _ : Fin 4 ↦ false) := by
      intro h
      have h0 := congrFun h 0
      simp at h0
    have hsum : HasSum (fun ϕ : Fin 4 → Bool ↦
        (if ϕ = (fun _ ↦ true) then (1 / 2 : ENNReal) else 0) +
        (if ϕ = (fun _ ↦ false) then (1 / 2 : ENNReal) else 0)) 1 := by
      have h := (hasSum_ite_eq (fun _ : Fin 4 ↦ true) (1 / 2 : ENNReal)).add
        (hasSum_ite_eq (fun _ : Fin 4 ↦ false) (1 / 2 : ENNReal))
      rwa [ENNReal.add_halves] at h
    refine hsum.congr_fun fun ϕ ↦ ?_
    by_cases h1 : ϕ = (fun _ ↦ true)
    · subst h1; simp only [↓reduceIte, hne, add_zero]
    · by_cases h2 : ϕ = (fun _ ↦ false)
      · subst h2; simp only [h1, ↓reduceIte, zero_add]
      · simp only [h1, h2, ↓reduceIte, add_zero]⟩

/-- Optimal policy for the Theorem 3 counterexample: selects `{2, 3}` (cost `6 ≤ 6`, value `38`). -/
def thm3CexOptPolicy : Policy (Fin 4) Bool :=
  ⟨fun ψ ↦ if (2 : Fin 4) ∉ ψ.dom then some 2 else if (3 : Fin 4) ∉ ψ.dom then some 3 else none⟩

private theorem thm3CexWeight_nonneg (u : Fin 5) : 0 ≤ thm3CexWeight u := by
  fin_cases u <;> norm_num [thm3CexWeight]

private theorem thm3CexUtility_condExpected {ψ : PartialRealization (Fin 4) Bool}
    (hreal : Realizable thm3CexPMF ψ) :
    condExpectedUtility thm3CexPMF thm3CexUtility ψ =
      Cslib.Algorithms.Lean.Submodular.weightedCoverage thm3CexCover thm3CexWeight ψ.dom :=
  condExpectedUtility_eq_const hreal fun _ _ _ ↦ rfl

private theorem thm3CexUtility_marginal {ψ : PartialRealization (Fin 4) Bool}
    (hreal : Realizable thm3CexPMF ψ) (e : Fin 4) :
    worstCaseMarginal thm3CexPMF thm3CexUtility e ψ =
      Cslib.Algorithms.Lean.Submodular.marginalGain
        (Cslib.Algorithms.Lean.Submodular.weightedCoverage thm3CexCover thm3CexWeight) ψ.dom e := by
  obtain ⟨o, ho, hEq⟩ := exists_eq_worstCaseMarginal (f := thm3CexUtility) (e := e) hreal
  have hreal_ins := realizable_insert_of_mem_possibleStates ho
  rw [hEq, thm3CexUtility_condExpected hreal_ins, thm3CexUtility_condExpected hreal,
    PartialRealization.dom_insert]
  rfl

private theorem thm3CexCov_val (S : Finset (Fin 4)) :
    Cslib.Algorithms.Lean.Submodular.weightedCoverage thm3CexCover thm3CexWeight S =
      ((∑ u ∈ S.biUnion thm3CexCover,
        (![10, 9, 10, 9, 4] : Fin 5 → ℕ) u : ℕ) : ℝ) := by
  unfold Cslib.Algorithms.Lean.Submodular.weightedCoverage
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  fin_cases u <;> norm_num [thm3CexWeight]

/-- **Counterexample to the literal unrestricted `∀ L ∈ ℤ⁺` statement of Theorem 3 (`thm:2-1`,
`main.tex:441-448`)**: on a nonnegative, worst-case monotone, worst-case submodular, minimal
dependent instance with `B = 6`, all item costs in `{3, 4} ⊆ [1, B]`, `f(∅, ϕ) = 0`, and constant
`f(E, ϕ) = 42`, the optimal budget-feasible policy achieves `f_{wc}(π*) = 38`, whereas every
relaxed budget-greedy policy `π^{g+}` terminates after selecting `{e₀, e₁}` (total cost `7`,
utility `33`). Consequently, at `L = 18 > 0`,
`h(π^{g+}_{18} | ϕ') = 33 < (1 - exp(-18 / 6)) * 38 = (1 - exp(-3)) * f_{wc}(π*)`. -/
theorem relaxedBudgetGreedy_unrestricted_levelTruncation_counterexample :
    (∀ S, ∀ ϕ ∈ thm3CexPMF.support, 0 ≤ thm3CexUtility S ϕ) ∧
    (∀ e : Fin 4, 0 < thm3CexCost e ∧ thm3CexCost e ≤ 6) ∧
    WorstCaseMonotone thm3CexPMF thm3CexUtility ∧
    WorstCaseSubmodular thm3CexPMF thm3CexUtility ∧
    MinimalDependent thm3CexPMF thm3CexUtility ∧
    (∀ ϕ ∈ thm3CexPMF.support, thm3CexUtility ∅ ϕ = 0 ∧ thm3CexUtility Finset.univ ϕ = 42) ∧
    optimalBudgetUtility thm3CexPMF thm3CexUtility thm3CexCost 6 = 38 ∧
    ∀ πgPlus : Policy (Fin 4) Bool,
      IsRelaxedBudgetGreedyPolicy thm3CexPMF thm3CexUtility thm3CexCost 6 πgPlus →
        ∀ ϕ' ∈ thm3CexPMF.support,
          levelTruncationUtility thm3CexPMF thm3CexUtility thm3CexCost πgPlus 18 ϕ' <
            (1 - Real.exp (-(18 : ℝ) / (6 : ℝ))) *
              optimalBudgetUtility thm3CexPMF thm3CexUtility thm3CexCost 6 := by
  have hnonneg : ∀ S, ∀ ϕ ∈ thm3CexPMF.support, 0 ≤ thm3CexUtility S ϕ := fun S _ _ ↦
    Finset.sum_nonneg fun u _ ↦ thm3CexWeight_nonneg u
  have hcost_bounds : ∀ e : Fin 4, 0 < thm3CexCost e ∧ thm3CexCost e ≤ 6 := by
    intro e
    fin_cases e <;> simp [thm3CexCost]
  have hmon_cov := Cslib.Algorithms.Lean.Submodular.monotone_weightedCoverage thm3CexCover
    thm3CexWeight_nonneg
  have hsub_cov := Cslib.Algorithms.Lean.Submodular.isSubmodular_weightedCoverage thm3CexCover
    thm3CexWeight_nonneg
  have hmono : WorstCaseMonotone thm3CexPMF thm3CexUtility := by
    rw [worstCaseMonotone_iff]
    intro ψ hreal e _
    rw [thm3CexUtility_marginal hreal e]
    exact Cslib.Algorithms.Lean.Submodular.marginalGain_nonneg_of_monotone hmon_cov ψ.dom e
  have hsub : WorstCaseSubmodular thm3CexPMF thm3CexUtility := by
    rw [worstCaseSubmodular_iff]
    intro ψ ψ' hle hreal' e he'
    rw [thm3CexUtility_marginal hreal' e, thm3CexUtility_marginal (hreal'.mono hle) e]
    exact hsub_cov.marginalGain_le e (PartialRealization.dom_mono hle) he'
  have hmd : MinimalDependent thm3CexPMF thm3CexUtility := by
    rw [minimalDependent_iff]
    intro ψ hreal ϕ _ _
    exact thm3CexUtility_condExpected hreal
  have hbdry : ∀ ϕ ∈ thm3CexPMF.support,
      thm3CexUtility ∅ ϕ = 0 ∧ thm3CexUtility Finset.univ ϕ = 42 := by
    intro ϕ _
    constructor
    · exact Cslib.Algorithms.Lean.Submodular.weightedCoverage_empty _ _
    · change Cslib.Algorithms.Lean.Submodular.weightedCoverage thm3CexCover thm3CexWeight
        Finset.univ = 42
      rw [thm3CexCov_val]
      norm_cast
  have hopt_eq : optimalBudgetUtility thm3CexPMF thm3CexUtility thm3CexCost 6 = 38 := by
    have hopt_sel : ∀ ϕ : Fin 4 → Bool, thm3CexOptPolicy.selectedSet ϕ = {2, 3} := by
      intro ϕ
      have hlist : thm3CexOptPolicy.selectedList ϕ = [2, 3] := by
        rw [Policy.selectedList_eq_runListAux]
        change thm3CexOptPolicy.runListAux ϕ 4 ⊥ = [2, 3]
        have h0 : thm3CexOptPolicy.next ⊥ = some 2 := by
          simp [thm3CexOptPolicy, PartialRealization.dom_bot]
        have h1 : thm3CexOptPolicy.next ((⊥ : PartialRealization (Fin 4) Bool).insert 2 (ϕ 2)) =
            some 3 := by
          simp [thm3CexOptPolicy, PartialRealization.dom_insert, PartialRealization.dom_bot]
        have h2 : thm3CexOptPolicy.next
            (((⊥ : PartialRealization (Fin 4) Bool).insert 2 (ϕ 2)).insert 3 (ϕ 3)) = none := by
          simp [thm3CexOptPolicy, PartialRealization.dom_insert, PartialRealization.dom_bot]
        rw [thm3CexOptPolicy.runListAux_succ_some_notMem ϕ 3 h0 (by simp),
          thm3CexOptPolicy.runListAux_succ_some_notMem ϕ 2 h1 (by simp),
          thm3CexOptPolicy.runListAux_succ_none ϕ 1 h2]
      rw [Policy.selectedSet_eq_toFinset, hlist]
      decide
    have hopt_feas : worstCaseCost thm3CexPMF thm3CexCost thm3CexOptPolicy ≤ 6 := by
      rw [worstCaseCost_le_iff]
      intro ϕ _
      rw [hopt_sel ϕ]
      decide
    have hopt_val : worstCaseUtility thm3CexPMF thm3CexUtility thm3CexOptPolicy = 38 := by
      obtain ⟨ϕ, _, hEq⟩ := exists_worstCaseRealization thm3CexPMF thm3CexUtility thm3CexOptPolicy
      rw [hEq, hopt_sel ϕ]
      change Cslib.Algorithms.Lean.Submodular.weightedCoverage thm3CexCover thm3CexWeight
        ({2, 3} : Finset (Fin 4)) = 38
      rw [thm3CexCov_val]
      norm_cast
    apply le_antisymm
    · obtain ⟨π, hπ_feas, hπ_eq⟩ :=
        exists_optimalBudgetPolicy thm3CexPMF thm3CexUtility thm3CexCost 6
      rw [← hπ_eq]
      obtain ⟨ϕ, hϕ, hwc_eq⟩ := exists_worstCaseRealization thm3CexPMF thm3CexUtility π
      rw [hwc_eq]
      have hcost_π : ∑ e ∈ π.selectedSet ϕ, thm3CexCost e ≤ 6 :=
        (worstCaseCost_le_iff.mp hπ_feas) ϕ hϕ
      change Cslib.Algorithms.Lean.Submodular.weightedCoverage thm3CexCover thm3CexWeight
        (π.selectedSet ϕ) ≤ 38
      rw [thm3CexCov_val]
      have hnat_le : ∀ S : Finset (Fin 4), ∑ e ∈ S, thm3CexCost e ≤ 6 →
          ∑ u ∈ S.biUnion thm3CexCover, (![10, 9, 10, 9, 4] : Fin 5 → ℕ) u ≤ 38 := by
        decide
      exact_mod_cast hnat_le (π.selectedSet ϕ) hcost_π
    · rw [← hopt_val]
      exact le_optimalBudgetUtility hopt_feas
  refine ⟨hnonneg, hcost_bounds, hmono, hsub, hmd, hbdry, hopt_eq, fun πgPlus hgPlus ϕ' hϕ' ↦ ?_⟩
  have hnext0 : πgPlus.next ⊥ = some 0 := by
    have hne : (Finset.univ \ (⊥ : PartialRealization (Fin 4) Bool).dom).Nonempty := ⟨0, by simp⟩
    obtain ⟨e, _, hnext, hmax⟩ :=
      ((isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) ⊥ (realizable_bot thm3CexPMF)).1
        ⟨by simp, hne⟩
    have he0 : e = 0 := by
      have h0_le := hmax 0 (by simp)
      rw [thm3CexUtility_marginal (realizable_bot thm3CexPMF) 0,
        thm3CexUtility_marginal (realizable_bot thm3CexPMF) e, PartialRealization.dom_bot] at h0_le
      unfold Cslib.Algorithms.Lean.Submodular.marginalGain at h0_le
      rw [thm3CexCov_val, thm3CexCov_val, thm3CexCov_val] at h0_le
      fin_cases e
      · rfl
      · norm_num [thm3CexCost, thm3CexCover] at h0_le
      · norm_num [thm3CexCost, thm3CexCover] at h0_le
      · norm_num [thm3CexCost, thm3CexCover] at h0_le
    rwa [he0] at hnext
  set ψ₁ : PartialRealization (Fin 4) Bool := (⊥ : PartialRealization (Fin 4) Bool).insert 0 (ϕ' 0)
  have hcons₁ : ψ₁.Consistent ϕ' :=
    (PartialRealization.consistent_insert_iff (Or.inl (PartialRealization.bot_toFun 0))).mpr
      ⟨PartialRealization.consistent_bot _, rfl⟩
  have hreal₁ : Realizable thm3CexPMF ψ₁ := realizable_of_consistent hϕ' hcons₁
  have hdom₁ : ψ₁.dom = {0} := by
    simp [ψ₁, PartialRealization.dom_insert, PartialRealization.dom_bot]
  have hnext1 : πgPlus.next ψ₁ = some 1 := by
    have hcost₁ : ∑ x ∈ ψ₁.dom, thm3CexCost x ≤ 6 := by
      rw [hdom₁]; decide
    have hne₁ : (Finset.univ \ ψ₁.dom).Nonempty := ⟨1, by rw [hdom₁]; decide⟩
    obtain ⟨e, he_not, hnext, hmax⟩ :=
      ((isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) ψ₁ hreal₁).1 ⟨hcost₁, hne₁⟩
    have he1 : e = 1 := by
      have h1_le := hmax 1 (by rw [hdom₁]; decide)
      rw [thm3CexUtility_marginal hreal₁ 1, thm3CexUtility_marginal hreal₁ e, hdom₁] at h1_le
      unfold Cslib.Algorithms.Lean.Submodular.marginalGain at h1_le
      rw [thm3CexCov_val, thm3CexCov_val, thm3CexCov_val] at h1_le
      rw [hdom₁] at he_not
      fin_cases e
      · exact absurd (by decide) he_not
      · rfl
      · norm_num [thm3CexCost, thm3CexCover] at h1_le
      · norm_num [thm3CexCost, thm3CexCover] at h1_le
    rwa [he1] at hnext
  set ψ₂ : PartialRealization (Fin 4) Bool := ψ₁.insert 1 (ϕ' 1)
  have h1_not₁ : (1 : Fin 4) ∉ ψ₁.dom := by rw [hdom₁]; decide
  have hcons₂ : ψ₂.Consistent ϕ' :=
    (PartialRealization.consistent_insert_of_notMem_dom h1_not₁).mpr ⟨hcons₁, rfl⟩
  have hreal₂ : Realizable thm3CexPMF ψ₂ := realizable_of_consistent hϕ' hcons₂
  have hdom₂ : ψ₂.dom = {0, 1} := by
    rw [PartialRealization.dom_insert, hdom₁]
    decide
  have hnext2 : πgPlus.next ψ₂ = none := by
    refine ((isRelaxedBudgetGreedyPolicy_iff.mp hgPlus) ψ₂ hreal₂).2 fun h ↦ ?_
    have hcost2 := h.1
    rw [hdom₂] at hcost2
    have h7 : ∑ x ∈ ({0, 1} : Finset (Fin 4)), thm3CexCost x = 7 := by decide
    omega
  have hsel_list : πgPlus.selectedList ϕ' = [0, 1] := by
    rw [Policy.selectedList_eq_runListAux]
    change πgPlus.runListAux ϕ' 4 ⊥ = [0, 1]
    rw [πgPlus.runListAux_succ_some_notMem ϕ' 3 hnext0 (by simp),
      πgPlus.runListAux_succ_some_notMem ϕ' 2 hnext1 h1_not₁,
      πgPlus.runListAux_succ_none ϕ' 1 hnext2]
  have hsel_set : πgPlus.selectedSet ϕ' = {0, 1} := by
    rw [Policy.selectedSet_eq_toFinset, hsel_list]
    decide
  have hcost_le18 : ∑ e ∈ πgPlus.selectedSet ϕ', thm3CexCost e ≤ 18 := by
    rw [hsel_set]; decide
  rw [levelTruncationUtility_of_ge_cost (fun e ↦ (hcost_bounds e).1) πgPlus ϕ' hcost_le18,
    thm3CexUtility_condExpected (realizable_restrict hϕ' _), PartialRealization.dom_restrict,
    hsel_set, thm3CexCov_val, hopt_eq]
  have hval33 : ((∑ u ∈ ({0, 1} : Finset (Fin 4)).biUnion thm3CexCover,
      (![10, 9, 10, 9, 4] : Fin 5 → ℕ) u : ℕ) : ℝ) = 33 := by norm_cast
  rw [hval33]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1 3
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hexp_neg3 : Real.exp (-3) ≤ (1 / 8 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp3
  have hfrac : -(18 : ℝ) / (6 : ℝ) = -3 := by norm_num
  rw [hfrac]
  linarith

end Theorem3Counterexample

end Papers.arxiv_2210_13694
