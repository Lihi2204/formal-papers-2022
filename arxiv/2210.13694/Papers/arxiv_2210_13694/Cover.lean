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

public import Papers.arxiv_2210_13694.Truncation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Worst-Case Adaptive Submodular Cover (Section 3)

This module formalizes Section 3 of Jing Yuan and Shaojie Tang, *Worst-Case Adaptive Submodular
Cover* (`arXiv:2210.13694`, `main.tex:220-399`):

* **Algorithm 1 (`alg:LPP3`, `main.tex:222-238`)**: the Worst-Case Density-Greedy Policy
  `coverGreedyPolicy` and its tie-breaking-agnostic specification `IsCoverGreedyPolicy`.
* **Theorem 1 (`thm:2`, `main.tex:300-307`)**: `coverGreedy_levelTruncation_lower_bound`, proving
  `h(π^g_L | ϕ') ≥ (1 - exp(-L / c*)) * Q` for every `L : ℕ` and every `ϕ' ∈ U⁺`.
* **Theorem 2 (`thm:21`, `main.tex:348-352`)**: `coverGreedy_worstCaseCost_le` and
  `coverGreedy_worstCaseCost_le_optimal`, proving `c_{wc}(π^g) ≤ (ln(Q / η) + 1) * c*`, together
  with the per-item cost bound `coverGreedy_selected_cost_le` (`main.tex:380`) and existence of
  the exact largest gap `exists_largest_goalGap`.
* **Section 3.1 (`sec:doesnot`, `main.tex:389-399`)**: `pointwiseSubmodular_unbounded_ratio` and
  `pointwiseSubmodular_arbitrarily_large_ratio`, demonstrating that pointwise submodularity is
  insufficient for the guarantee of Theorem 2, together with
  `pointwiseSubmodular_literal_valuation_fails_cover` recording the orientation swap in the
  source valuation formula (`main.tex:395-397`).
-/

public section

namespace Papers.arxiv_2210_13694

/-! ## Greedy Density Selection and Algorithm 1 (`alg:LPP3`) -/

section GreedySelection

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- Select an unselected item `e ∈ E \ dom(ψ)` maximizing the worst-case benefit-to-cost ratio
`Δ_{wc}(e | ψ) / c(e)`, or `none` when `dom(ψ) = E`. -/
noncomputable def greedyChoice (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (ψ : PartialRealization E O) : Option E :=
  if h : (Finset.univ \ ψ.dom).Nonempty then
    some (Finset.exists_max_image (Finset.univ \ ψ.dom)
      (fun e ↦ worstCaseMarginal p f e ψ / (c e : ℝ)) h).choose
  else
    none

/-- When unselected items remain, `greedyChoice` returns an item outside `ψ.dom` maximizing
`Δ_{wc}(e | ψ) / c(e)` over `E \ dom(ψ)`. -/
theorem greedyChoice_spec (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) {ψ : PartialRealization E O} (h : (Finset.univ \ ψ.dom).Nonempty) :
    ∃ e : E, greedyChoice p f c ψ = some e ∧ e ∉ ψ.dom ∧
      ∀ e' : E, e' ∉ ψ.dom →
        worstCaseMarginal p f e' ψ / (c e' : ℝ) ≤ worstCaseMarginal p f e ψ / (c e : ℝ) := by
  have hex := Finset.exists_max_image (Finset.univ \ ψ.dom)
    (fun e ↦ worstCaseMarginal p f e ψ / (c e : ℝ)) h
  refine ⟨hex.choose, ?_, (Finset.mem_sdiff.mp hex.choose_spec.1).2, fun e' he' ↦ ?_⟩
  · unfold greedyChoice
    simp only [h, ↓reduceDIte]
  · exact hex.choose_spec.2 e' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e', he'⟩)

/-- When all items are observed (`Finset.univ \ ψ.dom = ∅`), `greedyChoice` returns `none`. -/
theorem greedyChoice_eq_none (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) {ψ : PartialRealization E O} (h : ¬ (Finset.univ \ ψ.dom).Nonempty) :
    greedyChoice p f c ψ = none := by
  unfold greedyChoice
  simp only [h, ↓reduceDIte]

/-- **Algorithm 1 (`alg:LPP3`, `main.tex:222-238`)**: the Worst-Case Density-Greedy Policy `π^g`
for worst-case adaptive submodular cover. Stops once `f(ψ) ≥ Q` (or all items are observed),
otherwise selects an unselected item maximizing `Δ_{wc}(e | ψ) / c(e)`. -/
noncomputable def coverGreedyPolicy (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (Q : ℝ) : Policy E O := by
  classical
  exact ⟨fun ψ ↦ if condExpectedUtility p f ψ < Q then greedyChoice p f c ψ else none⟩

/-- Tie-breaking-agnostic specification of **Algorithm 1 (`alg:LPP3`)**: on every realizable `ψ`,
if `f(ψ) < Q` and unselected items remain, `π` selects an unselected item maximizing
`Δ_{wc}(e | ψ) / c(e)`; otherwise `π` terminates (`none`). -/
def IsCoverGreedyPolicy (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (Q : ℝ) (π : Policy E O) : Prop :=
  ∀ ψ : PartialRealization E O, Realizable p ψ →
    (condExpectedUtility p f ψ < Q ∧ (Finset.univ \ ψ.dom).Nonempty →
      ∃ e : E, e ∉ ψ.dom ∧ π.next ψ = some e ∧
        ∀ e' : E, e' ∉ ψ.dom →
          worstCaseMarginal p f e' ψ / (c e' : ℝ) ≤ worstCaseMarginal p f e ψ / (c e : ℝ)) ∧
    (¬ (condExpectedUtility p f ψ < Q ∧ (Finset.univ \ ψ.dom).Nonempty) → π.next ψ = none)

/-- Characterization of `IsCoverGreedyPolicy`. -/
theorem isCoverGreedyPolicy_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {π : Policy E O} :
    IsCoverGreedyPolicy p f c Q π ↔
      ∀ ψ : PartialRealization E O, Realizable p ψ →
        (condExpectedUtility p f ψ < Q ∧ (Finset.univ \ ψ.dom).Nonempty →
          ∃ e : E, e ∉ ψ.dom ∧ π.next ψ = some e ∧
            ∀ e' : E, e' ∉ ψ.dom →
              worstCaseMarginal p f e' ψ / (c e' : ℝ) ≤ worstCaseMarginal p f e ψ / (c e : ℝ)) ∧
        (¬ (condExpectedUtility p f ψ < Q ∧ (Finset.univ \ ψ.dom).Nonempty) → π.next ψ = none) :=
  Iff.rfl

/-- `coverGreedyPolicy` satisfies `IsCoverGreedyPolicy`. -/
theorem coverGreedyPolicy_isCoverGreedy (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (Q : ℝ) :
    IsCoverGreedyPolicy p f c Q (coverGreedyPolicy p f c Q) := by
  classical
  rw [isCoverGreedyPolicy_iff]
  intro ψ _
  constructor
  · rintro ⟨hlt, hne⟩
    obtain ⟨e, hchoice, he, hmax⟩ := greedyChoice_spec p f c hne
    refine ⟨e, he, ?_, hmax⟩
    unfold coverGreedyPolicy
    simp only [hlt, ↓reduceIte, hchoice]
  · intro hnot
    unfold coverGreedyPolicy
    dsimp only
    split_ifs with hlt
    · have hne : ¬ (Finset.univ \ ψ.dom).Nonempty := fun h ↦ hnot ⟨hlt, h⟩
      exact greedyChoice_eq_none p f c hne
    · rfl

/-- At every step `k` before termination of a cover-greedy policy `πg` under `ϕ ∈ U⁺`, the current
utility is strictly below `Q`, and the selected item `e_k` maximizes `Δ_{wc}(e | ψ_k) / c(e)`
over `E \ dom(ψ_k)`. -/
theorem isCoverGreedy_step_spec {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {πg : Policy E O} (hg : IsCoverGreedyPolicy p f c Q πg)
    {ϕ : E → O} (hϕ : ϕ ∈ p.support) {k : ℕ} (hk : k < (πg.selectedList ϕ).length) :
    condExpectedUtility p f (πg.prefixPartial ϕ k) < Q ∧
      ∀ e' : E, e' ∉ (πg.prefixPartial ϕ k).dom →
        worstCaseMarginal p f e' (πg.prefixPartial ϕ k) / (c e' : ℝ) ≤
          worstCaseMarginal p f ((πg.selectedList ϕ)[k]'hk) (πg.prefixPartial ϕ k) /
            (c ((πg.selectedList ϕ)[k]'hk) : ℝ) := by
  have hreal : Realizable p (πg.prefixPartial ϕ k) :=
    realizable_of_consistent hϕ (πg.prefixPartial_consistent ϕ k)
  have hnext := πg.next_prefixPartial ϕ hk
  obtain ⟨hcont, hstop⟩ := (isCoverGreedyPolicy_iff.mp hg) (πg.prefixPartial ϕ k) hreal
  have hcond : condExpectedUtility p f (πg.prefixPartial ϕ k) < Q ∧
      (Finset.univ \ (πg.prefixPartial ϕ k).dom).Nonempty := by
    by_contra hnot
    have hnone := hstop hnot
    rw [hnext] at hnone
    cases hnone
  obtain ⟨e, _, he_next, hmax⟩ := hcont hcond
  have hEq : e = (πg.selectedList ϕ)[k]'hk := Option.some.inj (he_next.symm.trans hnext)
  subst hEq
  exact ⟨hcond.1, hmax⟩

/-- Every cover-greedy policy achieves utility at least `Q` on every `ϕ ∈ U⁺` (and exactly `Q`
when `f` is worst-case monotone and `f(E, ϕ) = Q`). -/
theorem isCoverGreedy_achieves_goal {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {πg : Policy E O} (hg : IsCoverGreedyPolicy p f c Q πg)
    (hmd : MinimalDependent p f) (hgoal : ∀ ϕ ∈ p.support, Q ≤ f Finset.univ ϕ) :
    Q ≤ worstCaseUtility p f πg := by
  rw [le_worstCaseUtility_iff]
  intro ϕ hϕ
  set ψ_end := PartialRealization.restrict ϕ (πg.selectedSet ϕ)
  have hreal : Realizable p ψ_end := realizable_restrict hϕ (πg.selectedSet ϕ)
  have hf_end : condExpectedUtility p f ψ_end = f (πg.selectedSet ϕ) ϕ := by
    have h := hmd.apply hreal hϕ (PartialRealization.consistent_restrict ϕ (πg.selectedSet ϕ))
    rwa [PartialRealization.dom_restrict] at h
  by_contra hlt
  push Not at hlt
  have hlt_u : condExpectedUtility p f ψ_end < Q := by rwa [hf_end]
  by_cases hne : (Finset.univ \ ψ_end.dom).Nonempty
  · obtain ⟨e, he_not, hnext, _⟩ := ((isCoverGreedyPolicy_iff.mp hg) ψ_end hreal).1 ⟨hlt_u, hne⟩
    have hend := πg.next_final_eq_none_or_mem ϕ
    rw [hnext] at hend
    have hmem : e ∈ ψ_end.dom := by
      rwa [PartialRealization.dom_restrict]
    exact he_not hmem
  · have huniv : πg.selectedSet ϕ = Finset.univ := by
      have hsub : Finset.univ ⊆ ψ_end.dom :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [PartialRealization.dom_restrict] at hsub
      exact Finset.Subset.antisymm (Finset.subset_univ _) hsub
    rw [huniv] at hlt
    exact not_lt_of_ge (hgoal ϕ hϕ) hlt

/-- Under worst-case monotonicity, minimal dependency, and `f(E, ϕ) = Q`, every cover-greedy policy
achieves utility identically equal to `Q` on every `ϕ ∈ U⁺`. -/
theorem isCoverGreedy_utility_eq_goal {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {πg : Policy E O} (hg : IsCoverGreedyPolicy p f c Q πg)
    (hmono : WorstCaseMonotone p f) (hmd : MinimalDependent p f)
    (hgoal : ∀ ϕ ∈ p.support, f Finset.univ ϕ = Q) {ϕ : E → O} (hϕ : ϕ ∈ p.support) :
    f (πg.selectedSet ϕ) ϕ = Q := by
  apply le_antisymm
  · exact (le_of_subset_of_minimalDependent hmono hmd (Finset.subset_univ _) hϕ).trans
      (le_of_eq (hgoal ϕ hϕ))
  · have hcov := isCoverGreedy_achieves_goal hg hmd (fun ϕ' hϕ' ↦ le_of_eq (hgoal ϕ' hϕ').symm)
    exact (le_worstCaseUtility_iff.mp hcov) ϕ hϕ

end GreedySelection

/-! ## Theorems 1 and 2 (`thm:2` and `thm:21`) -/

section CoverTheorems

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- Per-round benefit-to-cost inequality (`eq:ian`, `main.tex:377`): at every round `k` of a
cover-greedy policy `πg` under `ϕ ∈ U⁺`,
`Q - f(ψ_k) ≤ c_{wc}(π_opt) * ((f(ψ_{k+1}) - f(ψ_k)) / c(e_k))`. -/
theorem coverGreedy_step_density_ge {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {πg π_opt : Policy E O}
    (hc : ∀ e : E, 0 < c e)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hg : IsCoverGreedyPolicy p f c Q πg)
    (hopt_feas : Q ≤ worstCaseUtility p f π_opt)
    {ϕ : E → O} (hϕ : ϕ ∈ p.support) {k : ℕ} (hk : k < (πg.selectedList ϕ).length) :
    Q - condExpectedUtility p f (πg.prefixPartial ϕ k) ≤
      (worstCaseCost p c π_opt : ℝ) *
        ((condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
            condExpectedUtility p f (πg.prefixPartial ϕ k)) /
          (c ((πg.selectedList ϕ)[k]'hk) : ℝ)) := by
  have hreal : Realizable p (πg.prefixPartial ϕ k) :=
    realizable_of_consistent hϕ (πg.prefixPartial_consistent ϕ k)
  obtain ⟨_, hmax⟩ := isCoverGreedy_step_spec hg hϕ hk
  have hdens := greedy_density_mul_cost_ge hc hmono hsub hmd hreal hmax π_opt
  set e_k := (πg.selectedList ϕ)[k]'hk
  have ho_mem : ϕ e_k ∈ possibleStates p e_k (πg.prefixPartial ϕ k) :=
    mem_possibleStates_iff.mpr ⟨ϕ, hϕ, πg.prefixPartial_consistent ϕ k, rfl⟩
  have hmarg_le : worstCaseMarginal p f e_k (πg.prefixPartial ϕ k) ≤
      condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
        condExpectedUtility p f (πg.prefixPartial ϕ k) := by
    rw [πg.prefixPartial_succ ϕ hk]
    exact worstCaseMarginal_le ho_mem
  have hdiv_le : worstCaseMarginal p f e_k (πg.prefixPartial ϕ k) / (c e_k : ℝ) ≤
      (condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
        condExpectedUtility p f (πg.prefixPartial ϕ k)) / (c e_k : ℝ) :=
    div_le_div_of_nonneg_right hmarg_le (Nat.cast_nonneg _)
  have hmul_le :
      (worstCaseCost p c π_opt : ℝ) *
          (worstCaseMarginal p f e_k (πg.prefixPartial ϕ k) / (c e_k : ℝ)) ≤
        (worstCaseCost p c π_opt : ℝ) *
          ((condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
            condExpectedUtility p f (πg.prefixPartial ϕ k)) / (c e_k : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
  linarith

/-- Every item selected by a cover-greedy policy has cost at most `c_{wc}(π_opt)`
(`main.tex:380`). -/
theorem coverGreedy_selected_cost_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {πg π_opt : Policy E O}
    (hc : ∀ e : E, 0 < c e)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hgoal : ∀ ϕ ∈ p.support, f Finset.univ ϕ = Q)
    (hg : IsCoverGreedyPolicy p f c Q πg)
    (hopt_feas : Q ≤ worstCaseUtility p f π_opt)
    {ϕ : E → O} (hϕ : ϕ ∈ p.support) {k : ℕ} (hk : k < (πg.selectedList ϕ).length) :
    c ((πg.selectedList ϕ)[k]'hk) ≤ worstCaseCost p c π_opt := by
  have hstep := coverGreedy_step_density_ge hc hmono hsub hmd hg hopt_feas hϕ hk
  obtain ⟨hlt_Q, _⟩ := isCoverGreedy_step_spec hg hϕ hk
  have hr_pos : 0 < Q - condExpectedUtility p f (πg.prefixPartial ϕ k) := by linarith
  have hnext_le_Q : condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) ≤ Q := by
    have hreal1 : Realizable p (πg.prefixPartial ϕ (k + 1)) :=
      realizable_of_consistent hϕ (πg.prefixPartial_consistent ϕ (k + 1))
    rw [hmd.apply hreal1 hϕ (πg.prefixPartial_consistent ϕ (k + 1))]
    exact (le_of_subset_of_minimalDependent hmono hmd (Finset.subset_univ _) hϕ).trans
      (le_of_eq (hgoal ϕ hϕ))
  have hgain_le : condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
      condExpectedUtility p f (πg.prefixPartial ϕ k) ≤
      Q - condExpectedUtility p f (πg.prefixPartial ϕ k) := by linarith
  set ce : ℝ := (c ((πg.selectedList ϕ)[k]'hk) : ℝ)
  have hce_pos : 0 < ce := Nat.cast_pos.mpr (hc _)
  have hmul : (Q - condExpectedUtility p f (πg.prefixPartial ϕ k)) * ce ≤
      (worstCaseCost p c π_opt : ℝ) *
        (condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
          condExpectedUtility p f (πg.prefixPartial ϕ k)) := by
    have h1 : (worstCaseCost p c π_opt : ℝ) *
        ((condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
          condExpectedUtility p f (πg.prefixPartial ϕ k)) / ce) =
        ((worstCaseCost p c π_opt : ℝ) *
          (condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
            condExpectedUtility p f (πg.prefixPartial ϕ k))) / ce := by ring
    rw [h1] at hstep
    exact (le_div_iff₀ hce_pos).mp hstep
  have hbound : (Q - condExpectedUtility p f (πg.prefixPartial ϕ k)) * ce ≤
      (worstCaseCost p c π_opt : ℝ) * (Q - condExpectedUtility p f (πg.prefixPartial ϕ k)) :=
    hmul.trans (mul_le_mul_of_nonneg_left hgain_le (Nat.cast_nonneg _))
  have hce_le : (c ((πg.selectedList ϕ)[k]'hk) : ℝ) ≤ (worstCaseCost p c π_opt : ℝ) := by
    dsimp only [ce] at hbound
    nlinarith
  exact_mod_cast hce_le

/-- **Theorem 1 (`thm:2`, `main.tex:300-307`)**: if `f : 2^E × O^E → ℝ_{\ge 0}` is worst-case
monotone, worst-case submodular, and minimal dependent with respect to `p`, with goal value
`f(E, ϕ) = Q` for all `ϕ ∈ U⁺`, then for any cover-greedy policy `πg`, any valid covering policy
`π_opt` with positive worst-case cost `c* = c_{wc}(π_opt) > 0`, any `L : ℕ`, and any realization
`ϕ' ∈ U⁺` (in particular, the worst-case realization of `πg`),
`h(πg_L | ϕ') ≥ (1 - exp(-L / c*)) * Q`. -/
theorem coverGreedy_levelTruncation_lower_bound {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {πg π_opt : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hgoal : ∀ ϕ ∈ p.support, f Finset.univ ϕ = Q)
    (hg : IsCoverGreedyPolicy p f c Q πg)
    (hopt_feas : Q ≤ worstCaseUtility p f π_opt)
    (hopt_pos : 0 < worstCaseCost p c π_opt)
    (L : ℕ) {ϕ' : E → O} (hϕ' : ϕ' ∈ p.support) :
    (1 - Real.exp (-(L : ℝ) / (worstCaseCost p c π_opt : ℝ))) * Q ≤
      levelTruncationUtility p f c πg L ϕ' := by
  have hQ_nonneg : 0 ≤ Q := by
    rw [← hgoal ϕ' hϕ']
    exact hf_nonneg Finset.univ ϕ' hϕ'
  have hC_ge1 : (1 : ℝ) ≤ (worstCaseCost p c π_opt : ℝ) := by exact_mod_cast hopt_pos
  have hC_pos : (0 : ℝ) < (worstCaseCost p c π_opt : ℝ) := by linarith
  refine exp_bound_of_step_ineq (h := fun l ↦ levelTruncationUtility p f c πg l ϕ')
    ?_ hQ_nonneg hC_ge1 ?_
  · rw [levelTruncationUtility_zero]
    exact condExpectedUtility_nonneg hf_nonneg ⊥
  · intro l _
    by_cases hact : l + 1 ≤ ∑ e ∈ πg.selectedSet ϕ', c e
    · have hsub_eq := levelTruncationUtility_sub_pred (p := p) (f := f) hc πg ϕ' (l := l + 1)
        (Nat.succ_pos l) hact
      dsimp only at hsub_eq
      rw [Nat.add_sub_cancel] at hsub_eq
      set k := levelTruncationSlotCount c πg ϕ' (l + 1)
      obtain ⟨hk1, hk2, _, _⟩ :=
        levelTruncationSlotCount_bounds hc πg ϕ' (l := l + 1) (Nat.succ_pos l) hact
      have hk_pred : k - 1 < (πg.selectedList ϕ').length := by omega
      have hstep := coverGreedy_step_density_ge hc hmono hsub hmd hg hopt_feas hϕ' hk_pred
      rw [Nat.sub_add_cancel hk1] at hstep
      have hdiv : (Q - condExpectedUtility p f (πg.prefixPartial ϕ' (k - 1))) /
          (worstCaseCost p c π_opt : ℝ) ≤
          (1 / (c ((πg.selectedList ϕ')[k - 1]'hk_pred) : ℝ)) *
            (condExpectedUtility p f (πg.prefixPartial ϕ' k) -
              condExpectedUtility p f (πg.prefixPartial ϕ' (k - 1))) := by
        rw [div_le_iff₀ hC_pos]
        have heq : (1 / (c ((πg.selectedList ϕ')[k - 1]'hk_pred) : ℝ)) *
            (condExpectedUtility p f (πg.prefixPartial ϕ' k) -
              condExpectedUtility p f (πg.prefixPartial ϕ' (k - 1))) *
              (worstCaseCost p c π_opt : ℝ) =
            (worstCaseCost p c π_opt : ℝ) *
              ((condExpectedUtility p f (πg.prefixPartial ϕ' k) -
                condExpectedUtility p f (πg.prefixPartial ϕ' (k - 1))) /
                (c ((πg.selectedList ϕ')[k - 1]'hk_pred) : ℝ)) := by ring
        rw [heq]
        exact hstep
      have hpref_le := condExpectedUtility_prefix_le_levelTruncationUtility_pred hmono hc πg hϕ'
        (l := l + 1) (Nat.succ_pos l) hact
      rw [Nat.add_sub_cancel] at hpref_le
      have hnum_le : (Q - levelTruncationUtility p f c πg l ϕ') / (worstCaseCost p c π_opt : ℝ) ≤
          (Q - condExpectedUtility p f (πg.prefixPartial ϕ' (k - 1))) /
            (worstCaseCost p c π_opt : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hC_pos)
      rw [hsub_eq]
      exact hnum_le.trans hdiv
    · have hge1 : ∑ e ∈ πg.selectedSet ϕ', c e ≤ l := by omega
      have hge2 : ∑ e ∈ πg.selectedSet ϕ', c e ≤ l + 1 := by omega
      rw [levelTruncationUtility_of_ge_cost hc πg ϕ' hge1,
        levelTruncationUtility_of_ge_cost hc πg ϕ' hge2, sub_self]
      have hval : condExpectedUtility p f (PartialRealization.restrict ϕ' (πg.selectedSet ϕ')) =
          Q := by
        have h1 := hmd.apply (realizable_restrict hϕ' (πg.selectedSet ϕ')) hϕ'
          (PartialRealization.consistent_restrict ϕ' (πg.selectedSet ϕ'))
        rw [PartialRealization.dom_restrict] at h1
        exact h1.trans (isCoverGreedy_utility_eq_goal hg hmono hmd hgoal hϕ')
      rw [hval, sub_self, zero_div]

/-- Specialization of **Theorem 1 (`thm:2`)** using the exact optimal cover cost
`c* = optimalCoverCost p f c Q`. -/
theorem coverGreedy_levelTruncation_lower_bound_optimal {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} {c : E → ℕ} {Q : ℝ} {πg : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hgoal : ∀ ϕ ∈ p.support, f Finset.univ ϕ = Q)
    (hg : IsCoverGreedyPolicy p f c Q πg)
    (hopt_pos : 0 < optimalCoverCost p f c Q)
    (L : ℕ) {ϕ' : E → O} (hϕ' : ϕ' ∈ p.support) :
    (1 - Real.exp (-(L : ℝ) / (optimalCoverCost p f c Q : ℝ))) * Q ≤
      levelTruncationUtility p f c πg L ϕ' := by
  obtain ⟨π_opt, hopt_feas, hopt_cost⟩ :=
    exists_optimalCoverPolicy (c := c) (fun ϕ hϕ ↦ le_of_eq (hgoal ϕ hϕ).symm)
  rw [← hopt_cost] at hopt_pos ⊢
  exact coverGreedy_levelTruncation_lower_bound hf_nonneg hc hmono hsub hmd hgoal hg hopt_feas
    hopt_pos L hϕ'

/-- Elementary inequality `1 - u ≤ -log u` for all `u > 0`, i.e., `1 - a / b ≤ log (b / a)`. -/
private theorem one_sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - a / b ≤ Real.log (b / a) := by
  have hpos : 0 < a / b := div_pos ha hb
  have h1 : a / b - 1 ≥ Real.log (a / b) := by
    have hexp := Real.add_one_le_exp (Real.log (a / b))
    rw [Real.exp_log hpos] at hexp
    linarith
  have h2 : Real.log (b / a) = -Real.log (a / b) := by
    rw [← Real.log_inv, inv_div]
  linarith

/-- **Theorem 2 (`thm:21`, `main.tex:348-352`)**: if `f : 2^E × O^E → ℝ_{\ge 0}` is worst-case
monotone, worst-case submodular, and minimal dependent with respect to `p`, with `f(E, ϕ) = Q` for
all `ϕ ∈ U⁺`, and `0 < η ≤ Q` satisfies `f(S, ϕ) > Q - η → f(S, ϕ) = Q` for all `S` and `ϕ ∈ U⁺`,
then every cover-greedy policy `πg` satisfies `c_{wc}(πg) ≤ (ln(Q / η) + 1) * c_{wc}(π_opt)` for
every valid covering policy `π_opt`. -/
theorem coverGreedy_worstCaseCost_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q η : ℝ} {πg π_opt : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hgoal : ∀ ϕ ∈ p.support, f Finset.univ ϕ = Q)
    (hη_pos : 0 < η) (hη_le : η ≤ Q)
    (hη_gap : ∀ S, ∀ ϕ ∈ p.support, Q - η < f S ϕ → f S ϕ = Q)
    (hg : IsCoverGreedyPolicy p f c Q πg)
    (hopt_feas : Q ≤ worstCaseUtility p f π_opt) :
    (worstCaseCost p c πg : ℝ) ≤ (Real.log (Q / η) + 1) * (worstCaseCost p c π_opt : ℝ) := by
  obtain ⟨ϕ, hϕ, hcost_eq⟩ := exists_worstCaseCost_realization p c πg
  rw [hcost_eq]
  set m := (πg.selectedList ϕ).length
  have hQ_pos : 0 < Q := lt_of_lt_of_le hη_pos hη_le
  have hlog_nonneg : 0 ≤ Real.log (Q / η) :=
    Real.log_nonneg ((one_le_div hη_pos).mpr hη_le)
  by_cases hm0 : m = 0
  · have hzero : ∑ e ∈ πg.selectedSet ϕ, c e = 0 := by
      rw [← πg.prefixCost_length]
      change πg.prefixCost c ϕ m = 0
      rw [hm0, Policy.prefixCost_zero]
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    set r : ℕ → ℝ := fun k ↦ Q - condExpectedUtility p f (πg.prefixPartial ϕ k)
    have hr_ge_η : ∀ k < m, η ≤ r k := by
      intro k hk
      obtain ⟨hlt, _⟩ := isCoverGreedy_step_spec hg hϕ hk
      have hreal : Realizable p (πg.prefixPartial ϕ k) :=
        realizable_of_consistent hϕ (πg.prefixPartial_consistent ϕ k)
      have hval := hmd.apply hreal hϕ (πg.prefixPartial_consistent ϕ k)
      have hnot : ¬ (Q - η < f (πg.prefixPartial ϕ k).dom ϕ) := fun hgt ↦ by
        have hEq := hη_gap (πg.prefixPartial ϕ k).dom ϕ hϕ hgt
        rw [hEq] at hval
        linarith
      linarith
    have hstep_cost : ∀ k (hk : k < m - 1),
        (c ((πg.selectedList ϕ)[k]'(by omega)) : ℝ) ≤
          (worstCaseCost p c π_opt : ℝ) * (Real.log (r k) - Real.log (r (k + 1))) := by
      intro k hk
      have hk_m : k < m := by omega
      have hstep := coverGreedy_step_density_ge hc hmono hsub hmd hg hopt_feas hϕ hk_m
      have hrk_pos : 0 < r k := lt_of_lt_of_le hη_pos (hr_ge_η k hk_m)
      have hrk1_pos : 0 < r (k + 1) := lt_of_lt_of_le hη_pos (hr_ge_η (k + 1) (by omega))
      have hce_pos : (0 : ℝ) < (c ((πg.selectedList ϕ)[k]'hk_m) : ℝ) := Nat.cast_pos.mpr (hc _)
      have hgain_eq : condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
          condExpectedUtility p f (πg.prefixPartial ϕ k) = r k - r (k + 1) := by
        dsimp only [r]; ring
      have h1 : r k * (c ((πg.selectedList ϕ)[k]'hk_m) : ℝ) ≤
          (worstCaseCost p c π_opt : ℝ) * (r k - r (k + 1)) := by
        have hrw : (worstCaseCost p c π_opt : ℝ) *
            ((condExpectedUtility p f (πg.prefixPartial ϕ (k + 1)) -
              condExpectedUtility p f (πg.prefixPartial ϕ k)) /
              (c ((πg.selectedList ϕ)[k]'hk_m) : ℝ)) =
            ((worstCaseCost p c π_opt : ℝ) * (r k - r (k + 1))) /
              (c ((πg.selectedList ϕ)[k]'hk_m) : ℝ) := by
          rw [hgain_eq]; ring
        rw [hrw] at hstep
        exact (le_div_iff₀ hce_pos).mp hstep
      have h2 : (c ((πg.selectedList ϕ)[k]'hk_m) : ℝ) ≤
          (worstCaseCost p c π_opt : ℝ) * (1 - r (k + 1) / r k) := by
        have hdiv_eq : (worstCaseCost p c π_opt : ℝ) * (1 - r (k + 1) / r k) =
            ((worstCaseCost p c π_opt : ℝ) * (r k - r (k + 1))) / r k := by
          field_simp [ne_of_gt hrk_pos]
        rw [hdiv_eq, le_div_iff₀ hrk_pos, mul_comm]
        exact h1
      have hlog : 1 - r (k + 1) / r k ≤ Real.log (r k) - Real.log (r (k + 1)) := by
        rw [← Real.log_div (ne_of_gt hrk_pos) (ne_of_gt hrk1_pos)]
        exact one_sub_div_le_log_div hrk1_pos hrk_pos
      exact h2.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    have htele : ∀ j ≤ m - 1,
        (πg.prefixCost c ϕ j : ℝ) ≤
          (worstCaseCost p c π_opt : ℝ) * (Real.log (r 0) - Real.log (r j)) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [Policy.prefixCost_zero, Nat.cast_zero, sub_self, mul_zero, le_refl]
      | succ t ih =>
        intro ht
        have ht_lt : t < m - 1 := by omega
        have ht_m : t < m := by omega
        rw [πg.prefixCost_succ c ϕ ht_m, Nat.cast_add]
        have h1 := ih (by omega)
        have h2 := hstep_cost t ht_lt
        linarith
    have hpref_bound : (πg.prefixCost c ϕ (m - 1) : ℝ) ≤
        (worstCaseCost p c π_opt : ℝ) * Real.log (Q / η) := by
      have h1 := htele (m - 1) le_rfl
      have hr0_le : r 0 ≤ Q := by
        dsimp only [r]
        rw [Policy.prefixPartial_zero]
        linarith [condExpectedUtility_nonneg hf_nonneg ⊥]
      have hr0_pos : 0 < r 0 := lt_of_lt_of_le hη_pos (hr_ge_η 0 (by omega))
      have hrm_ge : η ≤ r (m - 1) := hr_ge_η (m - 1) (by omega)
      have hrm_pos : 0 < r (m - 1) := lt_of_lt_of_le hη_pos hrm_ge
      have hlog_le : Real.log (r 0) - Real.log (r (m - 1)) ≤ Real.log (Q / η) := by
        rw [← Real.log_div (ne_of_gt hr0_pos) (ne_of_gt hrm_pos)]
        refine Real.log_le_log (div_pos hr0_pos hrm_pos) ?_
        exact div_le_div₀ (le_of_lt hQ_pos) hr0_le hη_pos hrm_ge
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))
    have hlast_bound : (c ((πg.selectedList ϕ)[m - 1]'(by omega)) : ℝ) ≤
        (worstCaseCost p c π_opt : ℝ) := by
      exact_mod_cast coverGreedy_selected_cost_le hc hmono hsub hmd hgoal hg hopt_feas hϕ (by omega)
    have htotal : ∑ e ∈ πg.selectedSet ϕ, c e =
        πg.prefixCost c ϕ (m - 1) + c ((πg.selectedList ϕ)[m - 1]'(by omega)) := by
      rw [← πg.prefixCost_length]
      have h := πg.prefixCost_succ c ϕ (k := m - 1) (by omega)
      rwa [Nat.sub_add_cancel hm_pos] at h
    rw [htotal, Nat.cast_add]
    linarith

/-- Specialization of **Theorem 2 (`thm:21`)** using `c* = optimalCoverCost p f c Q`. -/
theorem coverGreedy_worstCaseCost_le_optimal {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q η : ℝ} {πg : Policy E O}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hc : ∀ e : E, 0 < c e)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    (hgoal : ∀ ϕ ∈ p.support, f Finset.univ ϕ = Q)
    (hη_pos : 0 < η) (hη_le : η ≤ Q)
    (hη_gap : ∀ S, ∀ ϕ ∈ p.support, Q - η < f S ϕ → f S ϕ = Q)
    (hg : IsCoverGreedyPolicy p f c Q πg) :
    (worstCaseCost p c πg : ℝ) ≤
      (Real.log (Q / η) + 1) * (optimalCoverCost p f c Q : ℝ) := by
  obtain ⟨π_opt, hopt_feas, hopt_cost⟩ :=
    exists_optimalCoverPolicy (c := c) (fun ϕ hϕ ↦ le_of_eq (hgoal ϕ hϕ).symm)
  rw [← hopt_cost]
  exact coverGreedy_worstCaseCost_le hf_nonneg hc hmono hsub hmd hgoal hη_pos hη_le hη_gap hg
    hopt_feas

/-- Whenever at least one attainable utility value is strictly below `Q`, the exact largest gap
`η = min { Q - f(S, ϕ) | S ⊆ E, ϕ ∈ U⁺, f(S, ϕ) < Q }` exists, satisfies `0 < η ≤ Q`, and is
the maximum value with `f(S, ϕ) > Q - η → f(S, ϕ) = Q`. -/
theorem exists_largest_goalGap {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ} {Q : ℝ}
    (hf_nonneg : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ)
    (hmono : WorstCaseMonotone p f) (hmd : MinimalDependent p f)
    (hgoal : ∀ ϕ ∈ p.support, f Finset.univ ϕ = Q)
    (hnontriv : ∃ S : Finset E, ∃ ϕ ∈ p.support, f S ϕ < Q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ Q ∧
      (∀ S, ∀ ϕ ∈ p.support, Q - η < f S ϕ → f S ϕ = Q) ∧
      ∀ η' : ℝ, (∀ S, ∀ ϕ ∈ p.support, Q - η' < f S ϕ → f S ϕ = Q) → η' ≤ η := by
  classical
  let pairs : Finset (Finset E × (E → O)) :=
    ((Finset.univ : Finset (Finset E)) ×ˢ positiveRealizations p).filter
      fun pair ↦ f pair.1 pair.2 < Q
  have hne : pairs.Nonempty := by
    obtain ⟨S, ϕ, hϕ, hlt⟩ := hnontriv
    exact ⟨(S, ϕ), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ S, mem_positiveRealizations_iff.mpr hϕ⟩, hlt⟩⟩
  let gaps : Finset ℝ := pairs.image fun pair ↦ Q - f pair.1 pair.2
  have hne_gaps : gaps.Nonempty := hne.image _
  let η : ℝ := gaps.min' hne_gaps
  obtain ⟨pair₀, hpair₀, hη_eq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne_gaps)
  obtain ⟨hprod₀, hlt₀⟩ := Finset.mem_filter.mp hpair₀
  have hϕ₀ : pair₀.2 ∈ p.support :=
    mem_positiveRealizations_iff.mp (Finset.mem_product.mp hprod₀).2
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · linarith
  · have h0 : 0 ≤ f pair₀.1 pair₀.2 := hf_nonneg pair₀.1 pair₀.2 hϕ₀
    linarith
  · intro S ϕ hϕ hgt
    have hle_Q : f S ϕ ≤ Q :=
      (le_of_subset_of_minimalDependent hmono hmd (Finset.subset_univ S) hϕ).trans
        (le_of_eq (hgoal ϕ hϕ))
    by_contra hne_Q
    have hlt_Q : f S ϕ < Q := lt_of_le_of_ne hle_Q hne_Q
    have hmem : Q - f S ϕ ∈ gaps := Finset.mem_image.mpr
      ⟨(S, ϕ), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ S, mem_positiveRealizations_iff.mpr hϕ⟩, hlt_Q⟩,
        rfl⟩
    have hle_gap : η ≤ Q - f S ϕ := Finset.min'_le gaps _ hmem
    linarith
  · intro η' hgap'
    by_contra hgt
    push Not at hgt
    have hEq := hgap' pair₀.1 pair₀.2 hϕ₀ (by linarith)
    linarith

end CoverTheorems

/-! ## Section 3.1 (`sec:doesnot`): Pointwise Submodularity Is Not Sufficient -/

section PointwiseNotSufficient

/-- Realization `ϕ₁ = ((e₁, o₁), (e₂, o₁), (e₃, o₂))` from Section 3.1 (`main.tex:395`),
encoding `o₁ = true`, `o₂ = false`. -/
def pointwiseExPhi1 : Fin 3 → Bool := ![true, true, false]

/-- Realization `ϕ₂ = ((e₁, o₁), (e₂, o₂), (e₃, o₁))` from Section 3.1 (`main.tex:395`). -/
def pointwiseExPhi2 : Fin 3 → Bool := ![true, false, true]

/-- Uniform prior supported on `{ϕ₁, ϕ₂}` from Section 3.1 (`main.tex:394-395`). -/
noncomputable def pointwiseExPMF : PMF (Fin 3 → Bool) :=
  ⟨fun ϕ ↦ if ϕ = pointwiseExPhi1 then (1 / 2 : ENNReal)
    else if ϕ = pointwiseExPhi2 then (1 / 2 : ENNReal) else 0, by
    have hne : pointwiseExPhi1 ≠ pointwiseExPhi2 := by
      intro h
      have h1 : pointwiseExPhi1 1 = pointwiseExPhi2 1 := congrFun h 1
      simp [pointwiseExPhi1, pointwiseExPhi2] at h1
    have hsum : HasSum (fun ϕ : Fin 3 → Bool ↦
        (if ϕ = pointwiseExPhi1 then (1 / 2 : ENNReal) else 0) +
        (if ϕ = pointwiseExPhi2 then (1 / 2 : ENNReal) else 0)) 1 := by
      have h := (hasSum_ite_eq pointwiseExPhi1 (1 / 2 : ENNReal)).add
        (hasSum_ite_eq pointwiseExPhi2 (1 / 2 : ENNReal))
      rwa [ENNReal.add_halves] at h
    refine hsum.congr_fun fun ϕ ↦ ?_
    by_cases h1 : ϕ = pointwiseExPhi1
    · subst h1; simp only [↓reduceIte, hne, add_zero]
    · by_cases h2 : ϕ = pointwiseExPhi2
      · subst h2; simp only [h1, ↓reduceIte, zero_add]
      · simp only [h1, h2, ↓reduceIte, add_zero]⟩

private theorem mem_support_pointwiseExPMF {ϕ : Fin 3 → Bool} :
    ϕ ∈ pointwiseExPMF.support ↔ ϕ = pointwiseExPhi1 ∨ ϕ = pointwiseExPhi2 := by
  have hhalf : (1 / 2 : ENNReal) ≠ 0 := by norm_num
  rw [PMF.mem_support_iff]
  change (if ϕ = pointwiseExPhi1 then (1 / 2 : ENNReal)
    else if ϕ = pointwiseExPhi2 then (1 / 2 : ENNReal) else 0) ≠ 0 ↔ _
  by_cases h1 : ϕ = pointwiseExPhi1
  · simp [h1]
  · by_cases h2 : ϕ = pointwiseExPhi2
    · simp [h2]
    · simp [h1, h2]

/-- Literal modular utility from `main.tex:397`, where `v(e₂, o₁) = v(e₃, o₂) = Q` and
`v(e₂, o₂) = v(e₃, o₁) = 0`. -/
def pointwiseExLiteralVal (Q : ℝ) : Fin 3 → Bool → ℝ
  | 0, _ => Q
  | 1, true => Q
  | 1, false => 0
  | 2, true => 0
  | 2, false => Q

/-- Literal additive utility `f(S, ϕ) = ∑_{e ∈ S} v(e, ϕ(e))` from `main.tex:397`. -/
def pointwiseExLiteralUtility (Q : ℝ) (S : Finset (Fin 3)) (ϕ : Fin 3 → Bool) : ℝ :=
  ∑ e ∈ S, pointwiseExLiteralVal Q e (ϕ e)

/-- **Source note witness (`main.tex:395-398`)**: under the literal state assignment in
`main.tex:395` (`ϕ₂(e₂) = o₂`, `ϕ₂(e₃) = o₁`) and literal valuation in `main.tex:397`
(`v(e₂, o₂) = 0`, `v(e₃, o₁) = 0`), the pair `{e₂, e₃}` achieves utility `0` (not `Q`) under
`ϕ₂`, and therefore fails to cover `ϕ₂` whenever `Q > 0`. -/
theorem pointwiseSubmodular_literal_valuation_fails_cover {Q : ℝ} (hQ : 0 < Q) :
    pointwiseExLiteralUtility Q ({1, 2} : Finset (Fin 3)) pointwiseExPhi2 = 0 ∧
      pointwiseExLiteralUtility Q ({1, 2} : Finset (Fin 3)) pointwiseExPhi2 < Q := by
  have hval : pointwiseExLiteralUtility Q ({1, 2} : Finset (Fin 3)) pointwiseExPhi2 = 0 := by
    unfold pointwiseExLiteralUtility
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp [pointwiseExLiteralVal, pointwiseExPhi2]
  exact ⟨hval, by linarith⟩

/-- Repaired per-item valuation for Section 3.1: `e₁` has deterministic value `Q`, while both
`e₂` and `e₃` have value `Q` in state `o₁` (`true`) and `0` in state `o₂` (`false`). -/
def pointwiseExVal (Q : ℝ) : Fin 3 → Bool → ℝ
  | 0, _ => Q
  | 1, true => Q
  | 1, false => 0
  | 2, true => Q
  | 2, false => 0

/-- Repaired capped utility `f(S, ϕ) = min(Q, ∑_{e ∈ S} v(e, ϕ(e)))` for Section 3.1: preserves
pointwise submodularity (via `Cslib.Algorithms.Lean.Submodular.IsSubmodular.min_const`),
worst-case monotonicity, minimal dependency, `f(E, ϕ) = Q`, and `η = Q` (`Q / η = 1`). -/
def pointwiseExUtility (Q : ℝ) (S : Finset (Fin 3)) (ϕ : Fin 3 → Bool) : ℝ :=
  min Q (Cslib.Algorithms.Lean.Submodular.modularSum (fun e ↦ pointwiseExVal Q e (ϕ e)) S)

/-- Cost vector `c(e₁) = ε_a`, `c(e₂) = c(e₃) = ε_b` (`main.tex:393`). -/
def pointwiseExCost (ε_a ε_b : ℕ) : Fin 3 → ℕ := ![ε_a, ε_b, ε_b]

/-- Policy that selects `e₂` and `e₃` to cover both `ϕ₁` and `ϕ₂` at worst-case cost `2 * ε_b`. -/
def pointwiseExOptPolicy : Policy (Fin 3) Bool :=
  ⟨fun ψ ↦ if (1 : Fin 3) ∉ ψ.dom then some 1 else if (2 : Fin 3) ∉ ψ.dom then some 2 else none⟩

private theorem pointwiseExVal_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (e : Fin 3) (o : Bool) :
    0 ≤ pointwiseExVal Q e o := by
  fin_cases e <;> cases o <;> simp [pointwiseExVal, hQ]

private theorem pointwiseExUtility_eval_phi1 {Q : ℝ} (hQ : 0 ≤ Q) (S : Finset (Fin 3)) :
    pointwiseExUtility Q S pointwiseExPhi1 =
      if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then Q else 0 := by
  unfold pointwiseExUtility Cslib.Algorithms.Lean.Submodular.modularSum
  have hsum_ge : ∀ x ∈ S, (x = 0 ∨ x = 1) →
      Q ≤ ∑ e ∈ S, pointwiseExVal Q e (pointwiseExPhi1 e) := by
    intro x hx hx01
    have hle := Finset.single_le_sum (f := fun e ↦ pointwiseExVal Q e (pointwiseExPhi1 e))
      (fun e _ ↦ pointwiseExVal_nonneg hQ e _) hx
    rcases hx01 with rfl | rfl <;> simpa [pointwiseExVal, pointwiseExPhi1] using hle
  split_ifs with h
  · rcases h with h0 | h1
    · exact min_eq_left (hsum_ge 0 h0 (Or.inl rfl))
    · exact min_eq_left (hsum_ge 1 h1 (Or.inr rfl))
  · push Not at h
    have hzero : ∑ e ∈ S, pointwiseExVal Q e (pointwiseExPhi1 e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      fin_cases e
      · exact absurd he h.1
      · exact absurd he h.2
      · simp [pointwiseExVal, pointwiseExPhi1]
    rw [hzero, min_eq_right hQ]

private theorem pointwiseExUtility_eval_phi2 {Q : ℝ} (hQ : 0 ≤ Q) (S : Finset (Fin 3)) :
    pointwiseExUtility Q S pointwiseExPhi2 =
      if (0 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S then Q else 0 := by
  unfold pointwiseExUtility Cslib.Algorithms.Lean.Submodular.modularSum
  have hsum_ge : ∀ x ∈ S, (x = 0 ∨ x = 2) →
      Q ≤ ∑ e ∈ S, pointwiseExVal Q e (pointwiseExPhi2 e) := by
    intro x hx hx02
    have hle := Finset.single_le_sum (f := fun e ↦ pointwiseExVal Q e (pointwiseExPhi2 e))
      (fun e _ ↦ pointwiseExVal_nonneg hQ e _) hx
    rcases hx02 with rfl | rfl <;> simpa [pointwiseExVal, pointwiseExPhi2] using hle
  split_ifs with h
  · rcases h with h0 | h2
    · exact min_eq_left (hsum_ge 0 h0 (Or.inl rfl))
    · exact min_eq_left (hsum_ge 2 h2 (Or.inr rfl))
  · push Not at h
    have hzero : ∑ e ∈ S, pointwiseExVal Q e (pointwiseExPhi2 e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      fin_cases e
      · exact absurd he h.1
      · simp [pointwiseExVal, pointwiseExPhi2]
      · exact absurd he h.2
    rw [hzero, min_eq_right hQ]

/-- **Section 3.1 (`sec:doesnot`, `main.tex:389-399`)**: for any `Q > 0` and positive integer costs
`ε_a, ε_b` with `2 * ε_b ≤ ε_a`, the repaired 3-item instance is nonnegative, pointwise submodular,
worst-case monotone, minimal dependent, satisfies `f(E, ϕ) = Q` and gap `η = Q` (`Q / η = 1`),
is NOT worst-case submodular, has `optimalCoverCost = 2 * ε_b`, and forces every cover-greedy
policy `πg` to incur worst-case cost `ε_a = (ε_a / (2 * ε_b)) * c*`. -/
theorem pointwiseSubmodular_unbounded_ratio {Q : ℝ} (hQ : 0 < Q)
    {ε_a ε_b : ℕ} (hεb : 0 < ε_b) (hεab : 2 * ε_b ≤ ε_a) :
    (∀ S, ∀ ϕ ∈ pointwiseExPMF.support, 0 ≤ pointwiseExUtility Q S ϕ) ∧
    PointwiseSubmodular pointwiseExPMF (pointwiseExUtility Q) ∧
    WorstCaseMonotone pointwiseExPMF (pointwiseExUtility Q) ∧
    MinimalDependent pointwiseExPMF (pointwiseExUtility Q) ∧
    ¬ WorstCaseSubmodular pointwiseExPMF (pointwiseExUtility Q) ∧
    (∀ ϕ ∈ pointwiseExPMF.support, pointwiseExUtility Q Finset.univ ϕ = Q) ∧
    (∀ S, ∀ ϕ ∈ pointwiseExPMF.support, Q - Q < pointwiseExUtility Q S ϕ →
      pointwiseExUtility Q S ϕ = Q) ∧
    optimalCoverCost pointwiseExPMF (pointwiseExUtility Q) (pointwiseExCost ε_a ε_b) Q =
      2 * ε_b ∧
    ∀ πg : Policy (Fin 3) Bool,
      IsCoverGreedyPolicy pointwiseExPMF (pointwiseExUtility Q) (pointwiseExCost ε_a ε_b) Q πg →
        worstCaseCost pointwiseExPMF (pointwiseExCost ε_a ε_b) πg = ε_a := by
  have hQ0 : 0 ≤ Q := le_of_lt hQ
  have hϕ1 : pointwiseExPhi1 ∈ pointwiseExPMF.support :=
    mem_support_pointwiseExPMF.mpr (Or.inl rfl)
  have hϕ2 : pointwiseExPhi2 ∈ pointwiseExPMF.support :=
    mem_support_pointwiseExPMF.mpr (Or.inr rfl)
  have hnonneg : ∀ S, ∀ ϕ ∈ pointwiseExPMF.support, 0 ≤ pointwiseExUtility Q S ϕ := by
    intro S ϕ _
    exact le_min hQ0 (Finset.sum_nonneg fun e _ ↦ pointwiseExVal_nonneg hQ0 e _)
  have hpw : PointwiseSubmodular pointwiseExPMF (pointwiseExUtility Q) := by
    rw [pointwiseSubmodular_iff]
    intro ϕ _
    have hsub := Cslib.Algorithms.Lean.Submodular.isSubmodular_modularSum
      (fun e : Fin 3 ↦ pointwiseExVal Q e (ϕ e))
    have hmon := Cslib.Algorithms.Lean.Submodular.monotone_modularSum
      (fun e : Fin 3 ↦ pointwiseExVal_nonneg hQ0 e (ϕ e))
    have hmin := hsub.min_const hmon Q
    simpa only [pointwiseExUtility, min_comm] using hmin
  have hmd : MinimalDependent pointwiseExPMF (pointwiseExUtility Q) := by
    rw [minimalDependent_iff_eq_on_agree]
    intro S ϕ₁ _ ϕ₂ _ hagree
    unfold pointwiseExUtility Cslib.Algorithms.Lean.Submodular.modularSum
    congr 1
    exact Finset.sum_congr rfl fun e he ↦ by
      dsimp only
      rw [hagree e he]
  have hmono : WorstCaseMonotone pointwiseExPMF (pointwiseExUtility Q) := by
    rw [worstCaseMonotone_iff]
    intro ψ hreal e _
    rw [le_worstCaseMarginal_iff hreal]
    intro o ho
    obtain ⟨ϕ, hsupp, hcons, hϕe⟩ := mem_possibleStates_iff.mp ho
    have hreal_ins : Realizable pointwiseExPMF (ψ.insert e o) :=
      realizable_insert_of_mem_possibleStates ho
    have hcons_ins : (ψ.insert e o).Consistent ϕ := by
      cases hψe : ψ.toFun e with
      | none => exact (PartialRealization.consistent_insert_iff (Or.inl hψe)).mpr ⟨hcons, hϕe⟩
      | some o' =>
        have hEq : o' = o := (hcons.apply hψe).symm.trans hϕe
        subst hEq
        exact (PartialRealization.consistent_insert_iff (Or.inr hψe)).mpr ⟨hcons, hϕe⟩
    rw [hmd.apply hreal_ins hsupp hcons_ins, hmd.apply hreal hsupp hcons,
      PartialRealization.dom_insert]
    have hmon := Cslib.Algorithms.Lean.Submodular.monotone_modularSum
      (fun x : Fin 3 ↦ pointwiseExVal_nonneg hQ0 x (ϕ x))
    exact sub_nonneg.mpr (min_le_min_left Q (hmon (Finset.subset_insert e ψ.dom)))
  have hgoal : ∀ ϕ ∈ pointwiseExPMF.support, pointwiseExUtility Q Finset.univ ϕ = Q := by
    intro ϕ hϕ
    rcases mem_support_pointwiseExPMF.mp hϕ with rfl | rfl
    · simp [pointwiseExUtility_eval_phi1 hQ0]
    · simp [pointwiseExUtility_eval_phi2 hQ0]
  have hgap : ∀ S, ∀ ϕ ∈ pointwiseExPMF.support, Q - Q < pointwiseExUtility Q S ϕ →
      pointwiseExUtility Q S ϕ = Q := by
    intro S ϕ hϕ hgt
    rw [sub_self] at hgt
    rcases mem_support_pointwiseExPMF.mp hϕ with rfl | rfl
    · rw [pointwiseExUtility_eval_phi1 hQ0] at hgt ⊢
      split_ifs at hgt ⊢ <;> linarith
    · rw [pointwiseExUtility_eval_phi2 hQ0] at hgt ⊢
      split_ifs at hgt ⊢ <;> linarith
  have hf_bot : condExpectedUtility pointwiseExPMF (pointwiseExUtility Q) ⊥ = 0 := by
    have h := hmd.apply (realizable_bot pointwiseExPMF) hϕ1 (PartialRealization.consistent_bot _)
    rw [PartialRealization.dom_bot, pointwiseExUtility_eval_phi1 hQ0] at h
    simpa using h
  have hmarg0 : worstCaseMarginal pointwiseExPMF (pointwiseExUtility Q) 0 ⊥ = Q := by
    have hbot := realizable_bot pointwiseExPMF
    apply le_antisymm
    · have ho : pointwiseExPhi1 0 ∈ possibleStates pointwiseExPMF 0 ⊥ :=
        mem_possibleStates_iff.mpr ⟨pointwiseExPhi1, hϕ1, PartialRealization.consistent_bot _, rfl⟩
      have hle := worstCaseMarginal_le (f := pointwiseExUtility Q) ho
      have hreal1 :
          Realizable pointwiseExPMF ((⊥ : PartialRealization (Fin 3) Bool).insert 0 true) :=
        realizable_insert_of_mem_possibleStates ho
      have hcons1 :
          ((⊥ : PartialRealization (Fin 3) Bool).insert 0 true).Consistent pointwiseExPhi1 :=
        (PartialRealization.consistent_insert_iff (Or.inl (PartialRealization.bot_toFun 0))).mpr
          ⟨PartialRealization.consistent_bot _, rfl⟩
      have hv1 := hmd.apply hreal1 hϕ1 hcons1
      rw [PartialRealization.dom_insert, PartialRealization.dom_bot,
        pointwiseExUtility_eval_phi1 hQ0] at hv1
      simp only [Finset.mem_insert, true_or, ↓reduceIte] at hv1
      change worstCaseMarginal pointwiseExPMF (pointwiseExUtility Q) 0 ⊥ ≤
        condExpectedUtility pointwiseExPMF (pointwiseExUtility Q)
          ((⊥ : PartialRealization (Fin 3) Bool).insert 0 true) -
          condExpectedUtility pointwiseExPMF (pointwiseExUtility Q) ⊥ at hle
      linarith
    · rw [le_worstCaseMarginal_iff hbot]
      intro o ho
      obtain ⟨ϕ, hsupp, _, hϕ0⟩ := mem_possibleStates_iff.mp ho
      have hreal1 := realizable_insert_of_mem_possibleStates ho
      have hcons1 : ((⊥ : PartialRealization (Fin 3) Bool).insert 0 o).Consistent ϕ :=
        (PartialRealization.consistent_insert_iff (Or.inl (PartialRealization.bot_toFun 0))).mpr
          ⟨PartialRealization.consistent_bot _, hϕ0⟩
      have hv1 := hmd.apply hreal1 hsupp hcons1
      rw [PartialRealization.dom_insert, PartialRealization.dom_bot] at hv1
      rcases mem_support_pointwiseExPMF.mp hsupp with rfl | rfl
      · rw [pointwiseExUtility_eval_phi1 hQ0] at hv1
        simp only [Finset.mem_insert, true_or, ↓reduceIte] at hv1
        linarith
      · rw [pointwiseExUtility_eval_phi2 hQ0] at hv1
        simp only [Finset.mem_insert, true_or, ↓reduceIte] at hv1
        linarith
  have hmarg1 : worstCaseMarginal pointwiseExPMF (pointwiseExUtility Q) 1 ⊥ = 0 := by
    apply le_antisymm
    · have ho : pointwiseExPhi2 1 ∈ possibleStates pointwiseExPMF 1 ⊥ :=
        mem_possibleStates_iff.mpr ⟨pointwiseExPhi2, hϕ2, PartialRealization.consistent_bot _, rfl⟩
      have hle := worstCaseMarginal_le (f := pointwiseExUtility Q) ho
      have hreal1 := realizable_insert_of_mem_possibleStates ho
      have hcons1 : ((⊥ : PartialRealization (Fin 3) Bool).insert 1 false).Consistent
          pointwiseExPhi2 :=
        (PartialRealization.consistent_insert_iff (Or.inl (PartialRealization.bot_toFun 1))).mpr
          ⟨PartialRealization.consistent_bot _, rfl⟩
      have hv1 := hmd.apply hreal1 hϕ2 hcons1
      rw [PartialRealization.dom_insert, PartialRealization.dom_bot,
        pointwiseExUtility_eval_phi2 hQ0] at hv1
      have hnot02 : ¬ ((0 : Fin 3) ∈ Insert.insert (1 : Fin 3) (∅ : Finset (Fin 3)) ∨
          (2 : Fin 3) ∈ Insert.insert (1 : Fin 3) (∅ : Finset (Fin 3))) := by decide
      simp only [hnot02, ↓reduceIte] at hv1
      linarith
    · exact worstCaseMarginal_nonneg_of_monotone hmono (realizable_bot pointwiseExPMF) 1
  have hmarg2 : worstCaseMarginal pointwiseExPMF (pointwiseExUtility Q) 2 ⊥ = 0 := by
    apply le_antisymm
    · have ho : pointwiseExPhi1 2 ∈ possibleStates pointwiseExPMF 2 ⊥ :=
        mem_possibleStates_iff.mpr ⟨pointwiseExPhi1, hϕ1, PartialRealization.consistent_bot _, rfl⟩
      have hle := worstCaseMarginal_le (f := pointwiseExUtility Q) ho
      have hreal1 := realizable_insert_of_mem_possibleStates ho
      have hcons1 : ((⊥ : PartialRealization (Fin 3) Bool).insert 2 false).Consistent
          pointwiseExPhi1 :=
        (PartialRealization.consistent_insert_iff (Or.inl (PartialRealization.bot_toFun 2))).mpr
          ⟨PartialRealization.consistent_bot _, rfl⟩
      have hv1 := hmd.apply hreal1 hϕ1 hcons1
      rw [PartialRealization.dom_insert, PartialRealization.dom_bot,
        pointwiseExUtility_eval_phi1 hQ0] at hv1
      have hnot01 : ¬ ((0 : Fin 3) ∈ Insert.insert (2 : Fin 3) (∅ : Finset (Fin 3)) ∨
          (1 : Fin 3) ∈ Insert.insert (2 : Fin 3) (∅ : Finset (Fin 3))) := by decide
      simp only [hnot01, ↓reduceIte] at hv1
      linarith
    · exact worstCaseMarginal_nonneg_of_monotone hmono (realizable_bot pointwiseExPMF) 2
  have hnot_sub : ¬ WorstCaseSubmodular pointwiseExPMF (pointwiseExUtility Q) := by
    intro hsub
    set ψ' : PartialRealization (Fin 3) Bool := (⊥ : PartialRealization (Fin 3) Bool).insert 1 false
    have hcons' : ψ'.Consistent pointwiseExPhi2 :=
      (PartialRealization.consistent_insert_iff (Or.inl (PartialRealization.bot_toFun 1))).mpr
        ⟨PartialRealization.consistent_bot _, rfl⟩
    have hreal' : Realizable pointwiseExPMF ψ' := realizable_of_consistent hϕ2 hcons'
    have h2_not : (2 : Fin 3) ∉ ψ'.dom := by
      simp [ψ', PartialRealization.dom_insert, PartialRealization.dom_bot]
    have hle_sub := hsub.apply (bot_le : ⊥ ≤ ψ') hreal' h2_not
    have hψ'_val : condExpectedUtility pointwiseExPMF (pointwiseExUtility Q) ψ' = 0 := by
      have hv := hmd.apply hreal' hϕ2 hcons'
      rw [PartialRealization.dom_insert, PartialRealization.dom_bot,
        pointwiseExUtility_eval_phi2 hQ0] at hv
      have hnot02 : ¬ ((0 : Fin 3) ∈ Insert.insert (1 : Fin 3) (∅ : Finset (Fin 3)) ∨
          (2 : Fin 3) ∈ Insert.insert (1 : Fin 3) (∅ : Finset (Fin 3))) := by decide
      simpa only [hnot02, ↓reduceIte] using hv
    have hmarg2' : Q ≤ worstCaseMarginal pointwiseExPMF (pointwiseExUtility Q) 2 ψ' := by
      rw [le_worstCaseMarginal_iff hreal']
      intro o ho
      obtain ⟨ϕ, hsupp, hconsϕ, hϕ2_eq⟩ := mem_possibleStates_iff.mp ho
      have hϕ_eq : ϕ = pointwiseExPhi2 := by
        rcases mem_support_pointwiseExPMF.mp hsupp with rfl | rfl
        · have hfalse := hconsϕ.apply (PartialRealization.insert_toFun_self ⊥ 1 false)
          simp [pointwiseExPhi1] at hfalse
        · rfl
      subst hϕ_eq
      have hreal2 := realizable_insert_of_mem_possibleStates ho
      have hcons2 : (ψ'.insert 2 o).Consistent pointwiseExPhi2 :=
        (PartialRealization.consistent_insert_of_notMem_dom h2_not).mpr ⟨hconsϕ, hϕ2_eq⟩
      have hv2 := hmd.apply hreal2 hϕ2 hcons2
      rw [PartialRealization.dom_insert, pointwiseExUtility_eval_phi2 hQ0] at hv2
      simp only [Finset.mem_insert, true_or, or_true, ↓reduceIte] at hv2
      linarith
    linarith
  have hopt_eq :
      optimalCoverCost pointwiseExPMF (pointwiseExUtility Q) (pointwiseExCost ε_a ε_b) Q =
        2 * ε_b := by
    have hopt_feas : Q ≤ worstCaseUtility pointwiseExPMF (pointwiseExUtility Q)
        pointwiseExOptPolicy := by
      rw [le_worstCaseUtility_iff]
      intro ϕ hϕ
      have hsel : pointwiseExOptPolicy.selectedSet ϕ = {1, 2} := by
        have hlist : pointwiseExOptPolicy.selectedList ϕ = [1, 2] := by
          rw [Policy.selectedList_eq_runListAux]
          change pointwiseExOptPolicy.runListAux ϕ 3 ⊥ = [1, 2]
          have h0 : pointwiseExOptPolicy.next ⊥ = some 1 := by
            simp [pointwiseExOptPolicy, PartialRealization.dom_bot]
          have h1 :
              pointwiseExOptPolicy.next ((⊥ : PartialRealization (Fin 3) Bool).insert 1 (ϕ 1)) =
                some 2 := by
            simp [pointwiseExOptPolicy, PartialRealization.dom_insert, PartialRealization.dom_bot]
          have h2 : pointwiseExOptPolicy.next
              (((⊥ : PartialRealization (Fin 3) Bool).insert 1 (ϕ 1)).insert 2 (ϕ 2)) = none := by
            simp [pointwiseExOptPolicy, PartialRealization.dom_insert, PartialRealization.dom_bot]
          rw [pointwiseExOptPolicy.runListAux_succ_some_notMem ϕ 2 h0 (by simp),
            pointwiseExOptPolicy.runListAux_succ_some_notMem ϕ 1 h1 (by simp),
            pointwiseExOptPolicy.runListAux_succ_none ϕ 0 h2]
        rw [Policy.selectedSet_eq_toFinset, hlist]
        decide
      rw [hsel]
      rcases mem_support_pointwiseExPMF.mp hϕ with rfl | rfl
      · simp [pointwiseExUtility_eval_phi1 hQ0]
      · simp [pointwiseExUtility_eval_phi2 hQ0]
    have hopt_cost : worstCaseCost pointwiseExPMF (pointwiseExCost ε_a ε_b)
        pointwiseExOptPolicy ≤ 2 * ε_b := by
      rw [worstCaseCost_le_iff]
      intro ϕ _
      have hsel : pointwiseExOptPolicy.selectedSet ϕ = {1, 2} := by
        have hlist : pointwiseExOptPolicy.selectedList ϕ = [1, 2] := by
          rw [Policy.selectedList_eq_runListAux]
          change pointwiseExOptPolicy.runListAux ϕ 3 ⊥ = [1, 2]
          have h0 : pointwiseExOptPolicy.next ⊥ = some 1 := by
            simp [pointwiseExOptPolicy, PartialRealization.dom_bot]
          have h1 :
              pointwiseExOptPolicy.next ((⊥ : PartialRealization (Fin 3) Bool).insert 1 (ϕ 1)) =
                some 2 := by
            simp [pointwiseExOptPolicy, PartialRealization.dom_insert, PartialRealization.dom_bot]
          have h2 : pointwiseExOptPolicy.next
              (((⊥ : PartialRealization (Fin 3) Bool).insert 1 (ϕ 1)).insert 2 (ϕ 2)) = none := by
            simp [pointwiseExOptPolicy, PartialRealization.dom_insert, PartialRealization.dom_bot]
          rw [pointwiseExOptPolicy.runListAux_succ_some_notMem ϕ 2 h0 (by simp),
            pointwiseExOptPolicy.runListAux_succ_some_notMem ϕ 1 h1 (by simp),
            pointwiseExOptPolicy.runListAux_succ_none ϕ 0 h2]
        rw [Policy.selectedSet_eq_toFinset, hlist]
        decide
      rw [hsel, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp [pointwiseExCost]
      omega
    apply le_antisymm
    · exact (optimalCoverCost_le hopt_feas).trans hopt_cost
    · obtain ⟨π, hπ_feas, hπ_cost⟩ :=
        exists_optimalCoverPolicy (c := pointwiseExCost ε_a ε_b)
          (fun ϕ hϕ ↦ le_of_eq (hgoal ϕ hϕ).symm)
      rw [← hπ_cost]
      have hc0 : pointwiseExCost ε_a ε_b 0 = ε_a := rfl
      by_cases h0_in1 : (0 : Fin 3) ∈ π.selectedSet pointwiseExPhi1
      · have hle1 := sum_cost_le_worstCaseCost (p := pointwiseExPMF)
          (c := pointwiseExCost ε_a ε_b) (π := π) hϕ1
        have hsing := Finset.single_le_sum (f := pointwiseExCost ε_a ε_b)
          (fun _ _ ↦ Nat.zero_le _) h0_in1
        rw [hc0] at hsing
        omega
      · by_cases h0_in2 : (0 : Fin 3) ∈ π.selectedSet pointwiseExPhi2
        · have hle2 := sum_cost_le_worstCaseCost (p := pointwiseExPMF)
            (c := pointwiseExCost ε_a ε_b) (π := π) hϕ2
          have hsing := Finset.single_le_sum (f := pointwiseExCost ε_a ε_b)
            (fun _ _ ↦ Nat.zero_le _) h0_in2
          rw [hc0] at hsing
          omega
        · have h1_in1 : (1 : Fin 3) ∈ π.selectedSet pointwiseExPhi1 := by
            have hcov1 := (le_worstCaseUtility_iff.mp hπ_feas) pointwiseExPhi1 hϕ1
            rw [pointwiseExUtility_eval_phi1 hQ0] at hcov1
            by_contra h1_not
            simp only [h0_in1, h1_not, or_self, ↓reduceIte] at hcov1
            linarith
          have h2_in2 : (2 : Fin 3) ∈ π.selectedSet pointwiseExPhi2 := by
            have hcov2 := (le_worstCaseUtility_iff.mp hπ_feas) pointwiseExPhi2 hϕ2
            rw [pointwiseExUtility_eval_phi2 hQ0] at hcov2
            by_contra h2_not
            simp only [h0_in2, h2_not, or_self, ↓reduceIte] at hcov2
            linarith
          cases hfirst : π.next ⊥ with
          | none =>
            have hnil : π.selectedList pointwiseExPhi1 = [] := by
              rw [Policy.selectedList_eq_runListAux]
              exact π.runListAux_succ_none pointwiseExPhi1 2 hfirst
            rw [Policy.selectedSet_eq_toFinset, hnil] at h1_in1
            simp at h1_in1
          | some e₀ =>
            have he₀_in1 : e₀ ∈ π.selectedSet pointwiseExPhi1 := by
              rw [Policy.selectedSet_eq_toFinset, Policy.selectedList_eq_runListAux]
              change e₀ ∈ (π.runListAux pointwiseExPhi1 3 ⊥).toFinset
              rw [π.runListAux_succ_some_notMem pointwiseExPhi1 2 hfirst (by simp)]
              simp
            have he₀_in2 : e₀ ∈ π.selectedSet pointwiseExPhi2 := by
              rw [Policy.selectedSet_eq_toFinset, Policy.selectedList_eq_runListAux]
              change e₀ ∈ (π.runListAux pointwiseExPhi2 3 ⊥).toFinset
              rw [π.runListAux_succ_some_notMem pointwiseExPhi2 2 hfirst (by simp)]
              simp
            fin_cases e₀
            · exact absurd he₀_in1 h0_in1
            · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ π.selectedSet pointwiseExPhi2 := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact he₀_in2
                · exact h2_in2
              have hle2 := sum_cost_le_worstCaseCost (p := pointwiseExPMF)
                (c := pointwiseExCost ε_a ε_b) (π := π) hϕ2
              have hsum := Finset.sum_le_sum_of_subset hsub (f := pointwiseExCost ε_a ε_b)
              rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hsum
              have hc1 : pointwiseExCost ε_a ε_b 1 = ε_b := rfl
              have hc2 : pointwiseExCost ε_a ε_b 2 = ε_b := rfl
              rw [hc1, hc2] at hsum
              omega
            · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ π.selectedSet pointwiseExPhi1 := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact h1_in1
                · exact he₀_in1
              have hle1 := sum_cost_le_worstCaseCost (p := pointwiseExPMF)
                (c := pointwiseExCost ε_a ε_b) (π := π) hϕ1
              have hsum := Finset.sum_le_sum_of_subset hsub (f := pointwiseExCost ε_a ε_b)
              rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hsum
              have hc1 : pointwiseExCost ε_a ε_b 1 = ε_b := rfl
              have hc2 : pointwiseExCost ε_a ε_b 2 = ε_b := rfl
              rw [hc1, hc2] at hsum
              omega
  have hgreedy_cost : ∀ πg : Policy (Fin 3) Bool,
      IsCoverGreedyPolicy pointwiseExPMF (pointwiseExUtility Q) (pointwiseExCost ε_a ε_b) Q πg →
        worstCaseCost pointwiseExPMF (pointwiseExCost ε_a ε_b) πg = ε_a := by
    intro πg hg
    have hεa_pos : (0 : ℝ) < (ε_a : ℝ) := by
      have : 0 < ε_a := by omega
      exact_mod_cast this
    have hfirst : πg.next ⊥ = some 0 := by
      have hne : (Finset.univ \ (⊥ : PartialRealization (Fin 3) Bool).dom).Nonempty :=
        ⟨0, by simp⟩
      obtain ⟨e, _, hnext, hmax⟩ :=
        ((isCoverGreedyPolicy_iff.mp hg) ⊥ (realizable_bot pointwiseExPMF)).1 ⟨by linarith, hne⟩
      have he0 : e = 0 := by
        have h0_le := hmax 0 (by simp)
        rw [hmarg0] at h0_le
        have hpos_lhs : 0 < Q / (pointwiseExCost ε_a ε_b 0 : ℝ) := by
          simpa [pointwiseExCost] using div_pos hQ hεa_pos
        fin_cases e
        · rfl
        · change Q / (pointwiseExCost ε_a ε_b 0 : ℝ) ≤
            worstCaseMarginal pointwiseExPMF (pointwiseExUtility Q) 1 ⊥ /
              (pointwiseExCost ε_a ε_b 1 : ℝ) at h0_le
          rw [hmarg1, zero_div] at h0_le; linarith
        · change Q / (pointwiseExCost ε_a ε_b 0 : ℝ) ≤
            worstCaseMarginal pointwiseExPMF (pointwiseExUtility Q) 2 ⊥ /
              (pointwiseExCost ε_a ε_b 2 : ℝ) at h0_le
          rw [hmarg2, zero_div] at h0_le; linarith
      rwa [he0] at hnext
    have hsel_eq : ∀ ϕ ∈ pointwiseExPMF.support, πg.selectedSet ϕ = {0} := by
      intro ϕ hϕ
      have hlist : πg.selectedList ϕ = [0] := by
        rw [Policy.selectedList_eq_runListAux]
        change πg.runListAux ϕ 3 ⊥ = [0]
        rw [πg.runListAux_succ_some_notMem ϕ 2 hfirst (by simp)]
        set ψ₁ := (⊥ : PartialRealization (Fin 3) Bool).insert 0 (ϕ 0)
        have hcons₁ : ψ₁.Consistent ϕ :=
          (PartialRealization.consistent_insert_iff (Or.inl (PartialRealization.bot_toFun 0))).mpr
            ⟨PartialRealization.consistent_bot _, rfl⟩
        have hreal₁ : Realizable pointwiseExPMF ψ₁ := realizable_of_consistent hϕ hcons₁
        have hf₁ : condExpectedUtility pointwiseExPMF (pointwiseExUtility Q) ψ₁ = Q := by
          have hv := hmd.apply hreal₁ hϕ hcons₁
          rw [PartialRealization.dom_insert, PartialRealization.dom_bot] at hv
          rcases mem_support_pointwiseExPMF.mp hϕ with rfl | rfl
          · rw [pointwiseExUtility_eval_phi1 hQ0] at hv
            simpa using hv
          · rw [pointwiseExUtility_eval_phi2 hQ0] at hv
            simpa using hv
        have hnext₁ : πg.next ψ₁ = none :=
          ((isCoverGreedyPolicy_iff.mp hg) ψ₁ hreal₁).2 (fun h ↦ by linarith [h.1])
        rw [πg.runListAux_succ_none ϕ 1 hnext₁]
      rw [Policy.selectedSet_eq_toFinset, hlist]
      decide
    obtain ⟨ϕ, hϕ, hEq⟩ := exists_worstCaseCost_realization pointwiseExPMF
      (pointwiseExCost ε_a ε_b) πg
    rw [hEq, hsel_eq ϕ hϕ, Finset.sum_singleton]
    simp [pointwiseExCost]
  exact ⟨hnonneg, hpw, hmono, hmd, hnot_sub, hgoal, hgap, hopt_eq, hgreedy_cost⟩

/-- **Section 3.1 (`sec:doesnot`, `main.tex:391, 398`)**: for every ratio bound `M : ℝ`, there is a
pointwise submodular, worst-case monotone, minimal dependent instance with `Q / η = 1` where every
cover-greedy policy incurs worst-case cost strictly greater than `M * c*`. -/
theorem pointwiseSubmodular_arbitrarily_large_ratio (M : ℝ) :
    ∃ (c : Fin 3 → ℕ), (∀ e, 0 < c e) ∧
      PointwiseSubmodular pointwiseExPMF (pointwiseExUtility 1) ∧
      WorstCaseMonotone pointwiseExPMF (pointwiseExUtility 1) ∧
      MinimalDependent pointwiseExPMF (pointwiseExUtility 1) ∧
      (∀ ϕ ∈ pointwiseExPMF.support, pointwiseExUtility 1 Finset.univ ϕ = 1) ∧
      (∀ S, ∀ ϕ ∈ pointwiseExPMF.support, (1 : ℝ) - 1 < pointwiseExUtility 1 S ϕ →
        pointwiseExUtility 1 S ϕ = 1) ∧
      ∀ πg : Policy (Fin 3) Bool,
        IsCoverGreedyPolicy pointwiseExPMF (pointwiseExUtility 1) c 1 πg →
          M * (optimalCoverCost pointwiseExPMF (pointwiseExUtility 1) c 1 : ℝ) <
            (worstCaseCost pointwiseExPMF c πg : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * M) 2)
  have hk_ge2 : 2 ≤ k := by
    have h1 : (2 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have : 2 < k := by exact_mod_cast h1
    omega
  refine ⟨pointwiseExCost k 1, ?_, ?_⟩
  · intro e
    fin_cases e
    · change 0 < k; omega
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
  · obtain ⟨_, hpw, hmono, hmd, _, hgoal, hgap, hopt, hgr⟩ :=
      pointwiseSubmodular_unbounded_ratio (Q := 1) zero_lt_one (ε_a := k) (ε_b := 1)
        Nat.zero_lt_one (by omega)
    refine ⟨hpw, hmono, hmd, hgoal, hgap, fun πg hg ↦ ?_⟩
    rw [hopt, hgr πg hg]
    have h1 : 2 * M < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    simp only [mul_one, Nat.cast_ofNat]
    linarith

end PointwiseNotSufficient

end Papers.arxiv_2210_13694
