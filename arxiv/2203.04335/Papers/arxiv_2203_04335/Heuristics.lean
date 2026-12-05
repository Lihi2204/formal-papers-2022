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

public import Papers.arxiv_2203_04335.Myopic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Transfer Heuristics, Algorithmic Complexity, and Transition Dependency Scenarios

Formalizes Section 4.3 (Table 5 ), Sections 5.3–5.5 (Table 6
), Section 5.7.3, Section 5.8,
and Appendices A.4 & A.5.1 of Alagoz, Alvarez Avendaño, Oruongo, and Zayas-Cabán, *Optimizing
Patient Transitions to Skilled Nursing Facilities* (`arXiv:2203.04335`):

1. **One-step and two-step transfer heuristics**: `myopicMinCost`, `rPlusPrScore` with
   reachable-sum and factorized forms (`rPlusPrScore_eq_reachable_sum`,
   `rPlusPrScore_eq_factorized`), `IsRPlusPrRule` and `rPlusPrRule`, agreement with myopic under
   action-independent transitions (`isRPlusPrRule_iff_isMyopicRule_of_indep`), and the two-step
   weighted extension `rPlusWprW2p2rScore` (Appendix A.5.1).
2. **Algorithmic complexity (`prop:complexity` & Appendix A.4)**: operation counts
   `myopicEvalOps`, `rPlusPrDPOps`, and `rPlusPrNaiveOps`, `Asymptotics.IsBigO` bounds
   `prop_complexity_myopic` (`O(M)`), `prop_complexity_rPlusPr_DP` (`O(M · 2^ℓ)`), and
   `prop_complexity_naive_appendix` (`O(M^2 · ℓ)`), plus the separation family
   `complexity_naive_not_isBigO_main`.
3. **Empirical study inputs and Scenarios 1–3**: Table 5 readmission rates
   (`table5ReadmissionRate`), uniform discharge probabilities (`uniformDischargeProb`),
   Section 5.8 baseline transition matrices (`exOptBaseline`), and Scenarios 1–3
   (`scenario1Transition`, `scenario2Transition`, `scenario3PaperTransition`,
   `scenario3CorrectedTransition`), proving stochasticity, myopic optimality at `β₁ = 1`
   (`studyModel_scenario1_one_myopic_optimal`), and verifying the Scenario 2 neighbor-index typo
   (`scenario2_paper_typo_witness`) and Scenario 3 `δ₃` monotonicity sign error
   (`scenario3_delta_strictMono`, `scenario3_delta_table6_witness`).

## Main declarations

* `Papers.arxiv_2203_04335.SnfTransferModel.myopicMinCost`,
  `Papers.arxiv_2203_04335.SnfTransferModel.rPlusPrScore`,
  `Papers.arxiv_2203_04335.SnfTransferModel.IsRPlusPrRule`,
  `Papers.arxiv_2203_04335.SnfTransferModel.rPlusWprW2p2rScore`.
* `Papers.arxiv_2203_04335.SnfTransferModel.prop_complexity_myopic`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_complexity_rPlusPr_DP`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_complexity_naive_appendix`,
  `Papers.arxiv_2203_04335.SnfTransferModel.complexity_naive_not_isBigO_main`.
* `Papers.arxiv_2203_04335.table5ReadmissionRate`,
  `Papers.arxiv_2203_04335.exOptBaseline`,
  `Papers.arxiv_2203_04335.scenario1Transition`,
  `Papers.arxiv_2203_04335.scenario2Transition`,
  `Papers.arxiv_2203_04335.scenario3PaperTransition`,
  `Papers.arxiv_2203_04335.scenario3CorrectedTransition`,
  `Papers.arxiv_2203_04335.scenario3_delta_table6_witness`,
  `Papers.arxiv_2203_04335.studyModel_scenario1_one_myopic_optimal`.

## Source correspondence

* `main.tex` (`arXiv:2203.04335`), Sections 4.3 (Table 5),
  5.3–5.5 (Table 6), 5.7.3, 5.8, Appendix A.4 (`prop:complexity`),
  and Appendix A.5.1.
-/

@[expose] public section

open Asymptotics Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

namespace Papers.arxiv_2203_04335

namespace SnfTransferModel

variable {k ℓ : ℕ} (M : SnfTransferModel k ℓ)

/-! ### 1. Heuristics `r + pr` and `r + wpr + w^2 p^2 r` -/

/-- Minimum immediate readmission cost `min_{a ∈ A(x)} r^a_i` at state `x`. -/
noncomputable def myopicMinCost (x : SnfState k ℓ) : ℝ :=
  Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x) (M.cost x)

/-- Definitional equality for `SnfTransferModel.myopicMinCost`. -/
lemma myopicMinCost_def (x : SnfState k ℓ) :
    M.myopicMinCost x =
      Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x) (M.cost x) :=
  rfl

/-- `myopicMinCost x` bounds `M.cost x a` below for every feasible action `a ∈ A(x)`. -/
lemma myopicMinCost_le {x : SnfState k ℓ} {a : Fin (ℓ + 1)} (ha : a ∈ M.feasibleActions x) :
    M.myopicMinCost x ≤ M.cost x a :=
  Finset.inf'_le (M.cost x) ha

/-- Every myopic rule attains `myopicMinCost x`. -/
lemma cost_eq_myopicMinCost_of_isMyopicRule {f : SnfState k ℓ → Fin (ℓ + 1)}
    (hf : M.IsMyopicRule f) (x : SnfState k ℓ) : M.cost x (f x) = M.myopicMinCost x :=
  hf.cost_eq_inf' x

/-- Score of action `a` at state `x` under the `r + pr` one-step lookahead heuristic: immediate cost
`r^a_i` plus the one-step expected myopic readmission cost. -/
noncomputable def rPlusPrScore (x : SnfState k ℓ) (a : Fin (ℓ + 1)) : ℝ :=
  M.cost x a + ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x'

/-- Definitional equality for `SnfTransferModel.rPlusPrScore`. -/
lemma rPlusPrScore_def (x : SnfState k ℓ) (a : Fin (ℓ + 1)) :
    M.rPlusPrScore x a =
      M.cost x a + ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x' :=
  rfl

/-- Reachable-state sum form of `rPlusPrScore` restricted to next states with `s'₀ = 1`. -/
theorem rPlusPrScore_eq_reachable_sum (x : SnfState k ℓ) (a : Fin (ℓ + 1)) :
    M.rPlusPrScore x a = M.readmissionRate x.1 a + ∑ x' : ReachableState k ℓ,
      M.dischargeProb x'.1 * (∏ j : Fin ℓ, M.snfTransition a j.succ (x.2 j.succ) (x'.2 j)) *
        M.myopicMinCost (toSnfState x') := by
  rw [rPlusPrScore_def, cost_apply]
  congr 1
  have hsplit : ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x' =
      ∑ x' ∈ Finset.univ.filter (fun y : SnfState k ℓ ↦ y.2 0 = 1),
        M.transitionKernel x a x' * M.myopicMinCost x' := by
    symm
    refine Finset.sum_filter_of_ne fun y _ hy ↦ ?_
    by_contra hy1
    have hy0 : y.2 0 = 0 := by
      have hlt := (y.2 0).isLt
      have hne : (y.2 0).val ≠ 1 := fun h ↦ hy1 (Fin.ext h)
      exact Fin.ext (by change (y.2 0).val = 0; omega)
    exact hy (by rw [M.transitionKernel_of_snd_zero hy0, zero_mul])
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (x' : ReachableState k ℓ) _ ↦ toSnfState x')
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ toSnfState_injective h)
    (fun y hy ↦ ⟨ofSnfState y, Finset.mem_univ _,
      toSnfState_ofSnfState (Finset.mem_filter.mp hy).2⟩)
    (fun x' _ ↦ ?_)
  have hk := M.transitionKernel_of_snd_one (x := x) (a := a) (x' := toSnfState x')
    (toSnfState_snd_zero x')
  simp only [toSnfState_fst, toSnfState_snd_succ] at hk
  rw [hk]

/-- Precomputed expected next-period myopic cost conditioned on real-SNF availability `s'`,
enabling factorized `O(M · 2^ℓ)` evaluation of `rPlusPrScore`. -/
noncomputable def expectedMyopicAtAvail (s' : Fin ℓ → Fin 2) : ℝ :=
  ∑ i' : Fin (k + 1), M.dischargeProb i' * M.myopicMinCost (toSnfState (i', s'))

/-- Factorized evaluation of `rPlusPrScore` summing only over the `2^ℓ` availability vectors `s'`.
-/
theorem rPlusPrScore_eq_factorized (x : SnfState k ℓ) (a : Fin (ℓ + 1)) :
    M.rPlusPrScore x a = M.readmissionRate x.1 a + ∑ s' : Fin ℓ → Fin 2,
      (∏ j : Fin ℓ, M.snfTransition a j.succ (x.2 j.succ) (s' j)) *
        M.expectedMyopicAtAvail s' := by
  rw [M.rPlusPrScore_eq_reachable_sum x a]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  dsimp only [expectedMyopicAtAvail]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ by ring

/-- A stationary deterministic rule `f` is an **`r + pr` heuristic rule** if it is feasible and
minimizes `rPlusPrScore x` over `M.feasibleActions x` at every state `x`. -/
def IsRPlusPrRule (f : SnfState k ℓ → Fin (ℓ + 1)) : Prop :=
  IsFeasibleRule M.feasibleActions f ∧
    ∀ (x : SnfState k ℓ) (a : Fin (ℓ + 1)),
      a ∈ M.feasibleActions x → M.rPlusPrScore x (f x) ≤ M.rPlusPrScore x a

/-- Definitional equality for `SnfTransferModel.IsRPlusPrRule`. -/
lemma isRPlusPrRule_def (f : SnfState k ℓ → Fin (ℓ + 1)) :
    M.IsRPlusPrRule f =
      (IsFeasibleRule M.feasibleActions f ∧
        ∀ (x : SnfState k ℓ) (a : Fin (ℓ + 1)),
          a ∈ M.feasibleActions x → M.rPlusPrScore x (f x) ≤ M.rPlusPrScore x a) :=
  rfl

/-- Characterization of `SnfTransferModel.IsRPlusPrRule`. -/
@[simp, grind =]
lemma isRPlusPrRule_iff (f : SnfState k ℓ → Fin (ℓ + 1)) :
    M.IsRPlusPrRule f ↔
      IsFeasibleRule M.feasibleActions f ∧
        ∀ (x : SnfState k ℓ) (a : Fin (ℓ + 1)),
          a ∈ M.feasibleActions x → M.rPlusPrScore x (f x) ≤ M.rPlusPrScore x a :=
  Iff.rfl

/-- Feasibility accessor for `IsRPlusPrRule`. -/
lemma IsRPlusPrRule.feasible {M : SnfTransferModel k ℓ} {f : SnfState k ℓ → Fin (ℓ + 1)}
    (hf : M.IsRPlusPrRule f) : IsFeasibleRule M.feasibleActions f :=
  hf.1

/-- Score-minimality accessor for `IsRPlusPrRule`. -/
lemma IsRPlusPrRule.score_le {M : SnfTransferModel k ℓ} {f : SnfState k ℓ → Fin (ℓ + 1)}
    (hf : M.IsRPlusPrRule f) {x : SnfState k ℓ} {a : Fin (ℓ + 1)}
    (ha : a ∈ M.feasibleActions x) : M.rPlusPrScore x (f x) ≤ M.rPlusPrScore x a :=
  hf.2 x a ha

/-- Canonical `r + pr` stationary deterministic heuristic rule. -/
noncomputable def rPlusPrRule (x : SnfState k ℓ) : Fin (ℓ + 1) :=
  (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) (M.rPlusPrScore x)).choose

/-- Definitional equality for `SnfTransferModel.rPlusPrRule`. -/
lemma rPlusPrRule_def :
    M.rPlusPrRule = fun x ↦
      (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) (M.rPlusPrScore x)).choose :=
  rfl

/-- `M.rPlusPrRule` satisfies `M.IsRPlusPrRule`. -/
theorem isRPlusPrRule_rPlusPrRule : M.IsRPlusPrRule M.rPlusPrRule := by
  refine ⟨fun x ↦ ?_, fun x a ha ↦ ?_⟩
  · exact (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x)
      (M.rPlusPrScore x)).choose_spec.1
  · have hspec :=
      (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) (M.rPlusPrScore x)).choose_spec
    calc M.rPlusPrScore x (M.rPlusPrRule x)
        = Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x) (M.rPlusPrScore x) :=
          hspec.2.symm
      _ ≤ M.rPlusPrScore x a := Finset.inf'_le (M.rPlusPrScore x) ha

/-- Existence of an `r + pr` heuristic rule. -/
theorem exists_isRPlusPrRule : ∃ f : SnfState k ℓ → Fin (ℓ + 1), M.IsRPlusPrRule f :=
  ⟨M.rPlusPrRule, M.isRPlusPrRule_rPlusPrRule⟩

/-- When transition probabilities do not depend on the feasible action, `IsRPlusPrRule` coincides
identically with `IsMyopicRule`. -/
theorem isRPlusPrRule_iff_isMyopicRule_of_indep (Q : SnfState k ℓ → SnfState k ℓ → ℝ)
    (hPQ : ∀ x : SnfState k ℓ, ∀ a ∈ M.feasibleActions x, ∀ x' : SnfState k ℓ,
      M.transitionKernel x a x' = Q x x')
    (f : SnfState k ℓ → Fin (ℓ + 1)) :
    M.IsRPlusPrRule f ↔ M.IsMyopicRule f := by
  constructor
  · rintro ⟨hf_feas, hf_min⟩
    refine ⟨hf_feas, fun x a ha ↦ ?_⟩
    have hsc := hf_min x a ha
    have hsum : ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * M.myopicMinCost x' =
        ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x' :=
      Finset.sum_congr rfl fun x' _ ↦ by rw [hPQ x (f x) (hf_feas x) x', hPQ x a ha x']
    rw [rPlusPrScore_def, rPlusPrScore_def, hsum] at hsc
    linarith
  · rintro ⟨hf_feas, hf_min⟩
    refine ⟨hf_feas, fun x a ha ↦ ?_⟩
    have hc := hf_min x a ha
    have hsum : ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * M.myopicMinCost x' =
        ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x' :=
      Finset.sum_congr rfl fun x' _ ↦ by rw [hPQ x (f x) (hf_feas x) x', hPQ x a ha x']
    rw [rPlusPrScore_def, rPlusPrScore_def, hsum]
    linarith

/-- Two-step lookahead extension score `r + w p r + w^2 p^2 r` using weight `w` and myopic
continuation `f_myo` for one and two steps into the future. -/
noncomputable def rPlusWprW2p2rScore (w : ℝ) (f_myo : SnfState k ℓ → Fin (ℓ + 1))
    (x : SnfState k ℓ) (a : Fin (ℓ + 1)) : ℝ :=
  M.cost x a + w * ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * (M.myopicMinCost x' +
    w * ∑ x'' : SnfState k ℓ, M.transitionKernel x' (f_myo x') x'' * M.myopicMinCost x'')

/-- Definitional equality for `SnfTransferModel.rPlusWprW2p2rScore`. -/
lemma rPlusWprW2p2rScore_def (w : ℝ) (f_myo : SnfState k ℓ → Fin (ℓ + 1))
    (x : SnfState k ℓ) (a : Fin (ℓ + 1)) :
    M.rPlusWprW2p2rScore w f_myo x a =
      M.cost x a + w * ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * (M.myopicMinCost x' +
        w * ∑ x'' : SnfState k ℓ, M.transitionKernel x' (f_myo x') x'' * M.myopicMinCost x'') :=
  rfl

/-- At `w = 0`, `rPlusWprW2p2rScore` collapses to immediate myopic cost `M.cost x a`. -/
@[simp]
lemma rPlusWprW2p2rScore_zero (f_myo : SnfState k ℓ → Fin (ℓ + 1))
    (x : SnfState k ℓ) (a : Fin (ℓ + 1)) :
    M.rPlusWprW2p2rScore 0 f_myo x a = M.cost x a := by
  simp [rPlusWprW2p2rScore_def]

/-- Additive expansion `r + w E[min r'] + w^2 E[E[min r'']]` of `rPlusWprW2p2rScore`. -/
theorem rPlusWprW2p2rScore_eq_expand (w : ℝ) (f_myo : SnfState k ℓ → Fin (ℓ + 1))
    (x : SnfState k ℓ) (a : Fin (ℓ + 1)) :
    M.rPlusWprW2p2rScore w f_myo x a =
      M.cost x a + w * ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x' +
        w ^ 2 * ∑ x' : SnfState k ℓ, M.transitionKernel x a x' *
          ∑ x'' : SnfState k ℓ, M.transitionKernel x' (f_myo x') x'' * M.myopicMinCost x'' := by
  rw [rPlusWprW2p2rScore_def]
  have h1 : ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * (M.myopicMinCost x' +
        w * ∑ x'' : SnfState k ℓ, M.transitionKernel x' (f_myo x') x'' * M.myopicMinCost x'') =
      (∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x') +
        w * ∑ x' : SnfState k ℓ, M.transitionKernel x a x' *
          ∑ x'' : SnfState k ℓ, M.transitionKernel x' (f_myo x') x'' * M.myopicMinCost x'' := by
    calc ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * (M.myopicMinCost x' +
            w * ∑ x'' : SnfState k ℓ,
              M.transitionKernel x' (f_myo x') x'' * M.myopicMinCost x'')
        = (∑ x' : SnfState k ℓ, M.transitionKernel x a x' * M.myopicMinCost x') +
          ∑ x' : SnfState k ℓ, M.transitionKernel x a x' *
            (w * ∑ x'' : SnfState k ℓ,
              M.transitionKernel x' (f_myo x') x'' * M.myopicMinCost x'') := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = _ := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ ↦ by ring
  rw [h1]
  ring

/-- A stationary deterministic rule `f` is an `r + wpr + w^2 p^2 r` rule if it minimizes
`rPlusWprW2p2rScore w f_myo x` over `M.feasibleActions x` at every state `x`. -/
def IsRPlusWprW2p2rRule (w : ℝ) (f_myo f : SnfState k ℓ → Fin (ℓ + 1)) : Prop :=
  IsFeasibleRule M.feasibleActions f ∧
    ∀ (x : SnfState k ℓ) (a : Fin (ℓ + 1)),
      a ∈ M.feasibleActions x →
        M.rPlusWprW2p2rScore w f_myo x (f x) ≤ M.rPlusWprW2p2rScore w f_myo x a

/-- Existence of a feasible minimizer for `rPlusWprW2p2rScore w f_myo`. -/
theorem exists_isRPlusWprW2p2rRule (w : ℝ) (f_myo : SnfState k ℓ → Fin (ℓ + 1)) :
    ∃ f : SnfState k ℓ → Fin (ℓ + 1), M.IsRPlusWprW2p2rRule w f_myo f := by
  refine ⟨fun x ↦ (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x)
    (M.rPlusWprW2p2rScore w f_myo x)).choose, fun x ↦ ?_, fun x a ha ↦ ?_⟩
  · exact (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x)
      (M.rPlusWprW2p2rScore w f_myo x)).choose_spec.1
  · have hspec := (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x)
      (M.rPlusWprW2p2rScore w f_myo x)).choose_spec
    calc M.rPlusWprW2p2rScore w f_myo x _ = Finset.inf' (M.feasibleActions x)
          (M.feasibleActions_nonempty x) (M.rPlusWprW2p2rScore w f_myo x) := hspec.2.symm
      _ ≤ M.rPlusWprW2p2rScore w f_myo x a := Finset.inf'_le (M.rPlusWprW2p2rScore w f_myo x) ha

/-! ### 2. Algorithmic Complexity (Proposition `prop:complexity` and Appendix A.4) -/

/-- Exact action-comparison count for the myopic policy `r` across all states `x ∈ 𝕏`. -/
def myopicEvalOps : ℕ :=
  ∑ x : SnfState k ℓ, (M.feasibleActions x).card

/-- `myopicEvalOps` equals `M.feasibleActionCount` (`M = ∑_{x ∈ 𝕏} |A(x)|`). -/
lemma myopicEvalOps_eq_feasibleActionCount : M.myopicEvalOps = M.feasibleActionCount :=
  rfl

/-- Exact arithmetic-step count for evaluating `r + pr` using precomputed `expectedMyopicAtAvail`
(`M` steps for `myopicMinCost`, `|ReachableState| = (k+1)·2^ℓ` steps for `expectedMyopicAtAvail`,
and `M · 2^ℓ` availability-sum steps across all feasible `(x, a)`). -/
def rPlusPrDPOps : ℕ :=
  M.feasibleActionCount + Fintype.card (ReachableState k ℓ) + M.feasibleActionCount * 2 ^ ℓ

/-- Upper bound `rPlusPrDPOps ≤ 3 * (M · 2^ℓ)` for factorized `r + pr`. -/
lemma rPlusPrDPOps_le : M.rPlusPrDPOps ≤ 3 * (M.feasibleActionCount * 2 ^ ℓ) := by
  have hpow : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h1 : M.feasibleActionCount ≤ M.feasibleActionCount * 2 ^ ℓ :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
  have hreach_card : Fintype.card (ReachableState k ℓ) ≤ Fintype.card (SnfState k ℓ) := by
    rw [card_reachableState, card_snfState, pow_succ]
    exact Nat.mul_le_mul_left (k + 1) (Nat.le_mul_of_pos_right _ (by decide))
  have h2 : Fintype.card (ReachableState k ℓ) ≤ M.feasibleActionCount * 2 ^ ℓ :=
    hreach_card.trans (M.card_snfState_le_feasibleActionCount.trans h1)
  dsimp only [rPlusPrDPOps]
  omega

/-- Nested-loop step count for direct evaluation of `r + pr` (scanning every next state `x' ∈ 𝕏`,
every action `a' ∈ A(x')`, and `ℓ` product factors inside every `(x, a)`). -/
def rPlusPrNaiveOps : ℕ :=
  ∑ _x : SnfState k ℓ, ∑ _a ∈ M.feasibleActions _x,
    ∑ x' : SnfState k ℓ, ((M.feasibleActions x').card + ℓ)

/-- Closed-form expression `M * (M + |𝕏| * ℓ)` for `rPlusPrNaiveOps`. -/
lemma rPlusPrNaiveOps_eq :
    M.rPlusPrNaiveOps = M.feasibleActionCount *
      (M.feasibleActionCount + Fintype.card (SnfState k ℓ) * ℓ) := by
  dsimp only [rPlusPrNaiveOps]
  simp_rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [← M.feasibleActionCount_def, ← Finset.sum_mul, ← M.feasibleActionCount_def]

/-- Quadratic upper bound `rPlusPrNaiveOps ≤ 2 * (M^2 * ℓ)` whenever `1 ≤ ℓ`. -/
lemma rPlusPrNaiveOps_le (hℓ : 1 ≤ ℓ) :
    M.rPlusPrNaiveOps ≤ 2 * (M.feasibleActionCount ^ 2 * ℓ) := by
  rw [M.rPlusPrNaiveOps_eq]
  have hX : Fintype.card (SnfState k ℓ) ≤ M.feasibleActionCount :=
    M.card_snfState_le_feasibleActionCount
  calc M.feasibleActionCount * (M.feasibleActionCount + Fintype.card (SnfState k ℓ) * ℓ)
      ≤ M.feasibleActionCount * (M.feasibleActionCount * ℓ + M.feasibleActionCount * ℓ) := by
        gcongr
        exact Nat.le_mul_of_pos_right _ hℓ
    _ = 2 * (M.feasibleActionCount ^ 2 * ℓ) := by ring

/-- Asymptotic operation count of the myopic policy `r`: `O(M)`. -/
theorem prop_complexity_myopic {ks ℓs : ℕ → ℕ}
    (Ms : ∀ n : ℕ, SnfTransferModel (ks n) (ℓs n)) :
    (fun n ↦ ((Ms n).myopicEvalOps : ℝ)) =O[atTop]
      (fun n ↦ ((Ms n).feasibleActionCount : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_natCast, Real.norm_natCast, myopicEvalOps_eq_feasibleActionCount, one_mul]

/-- Asymptotic operation count of factorized `r + pr` via `expectedMyopicAtAvail`: `O(M · 2^ℓ)`. -/
theorem prop_complexity_rPlusPr_DP {ks ℓs : ℕ → ℕ}
    (Ms : ∀ n : ℕ, SnfTransferModel (ks n) (ℓs n)) :
    (fun n ↦ ((Ms n).rPlusPrDPOps : ℝ)) =O[atTop]
      (fun n ↦ ((Ms n).feasibleActionCount : ℝ) * (2 : ℝ) ^ (ℓs n)) := by
  rw [isBigO_iff]
  refine ⟨3, Eventually.of_forall fun n ↦ ?_⟩
  have hnn : (0 : ℝ) ≤ ((Ms n).feasibleActionCount : ℝ) * (2 : ℝ) ^ (ℓs n) := by positivity
  rw [Real.norm_natCast, Real.norm_of_nonneg hnn]
  exact_mod_cast (Ms n).rPlusPrDPOps_le

/-- Asymptotic operation count of the naive nested-loop implementation of `r + pr` (recomputing
`min_{a' ∈ A(x')}` and `∏_{j=1}^ℓ` inside the outer `(x, a)` loop): `O(M^2 · ℓ)`. -/
theorem prop_complexity_naive_appendix {ks ℓs : ℕ → ℕ}
    (Ms : ∀ n : ℕ, SnfTransferModel (ks n) (ℓs n))
    (hℓ : ∀ᶠ n in atTop, 1 ≤ ℓs n) :
    (fun n ↦ ((Ms n).rPlusPrNaiveOps : ℝ)) =O[atTop]
      (fun n ↦ ((Ms n).feasibleActionCount : ℝ) ^ 2 * (ℓs n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [hℓ] with n hn
  have hnn : (0 : ℝ) ≤ ((Ms n).feasibleActionCount : ℝ) ^ 2 * (ℓs n : ℝ) := by positivity
  rw [Real.norm_natCast, Real.norm_of_nonneg hnn]
  exact_mod_cast (Ms n).rPlusPrNaiveOps_le hn

private noncomputable def naiveSepModel (n : ℕ) : SnfTransferModel (n + 1) 1 where
  dischargeProb := fun _ ↦ 1 / ((n : ℝ) + 2)
  allowedSnfs := fun i ↦ if i = 0 then {0} else {1}
  readmissionRate := fun _ _ ↦ 0
  snfTransition := fun _ j _ s' ↦
    if j = 0 then (if s' = 1 then 1 else 0) else 1 / 2
  dischargeProb_nonneg := fun _ ↦ by positivity
  dischargeProb_pos_of_ne_zero := fun _ _ ↦ by positivity
  dischargeProb_lt_one_of_ne_zero := fun _ _ ↦ by
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    exact (div_lt_one (by positivity)).mpr h1
  sum_dischargeProb := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  zero_mem_allowedSnfs_zero := by simp
  readmissionRate_zero_zero := rfl
  snfTransition_nonneg := fun _ j _ s' ↦ by split_ifs <;> positivity
  snfTransition_sum_eq_one := fun _ j _ ↦ by
    rw [Fin.sum_univ_two]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]; norm_num
  snfTransition_zero_one := fun _ _ ↦ by simp

/-- Asymptotic separation between factorized and naive `r + pr` evaluation: for fixed `ℓ = 1` and
growing patient-type count `k n = n + 1`, the naive nested-loop cost `rPlusPrNaiveOps` grows as
`Ω(M^2)` and is strictly NOT `O(M · 2^ℓ)`. -/
theorem complexity_naive_not_isBigO_main :
    ∃ (ks ℓs : ℕ → ℕ) (Ms : ∀ n : ℕ, SnfTransferModel (ks n) (ℓs n)),
      ¬ ((fun n ↦ ((Ms n).rPlusPrNaiveOps : ℝ)) =O[atTop]
        (fun n ↦ ((Ms n).feasibleActionCount : ℝ) * (2 : ℝ) ^ (ℓs n))) := by
  refine ⟨fun n ↦ n + 1, fun _ ↦ 1, naiveSepModel, fun hO ↦ ?_⟩
  rw [isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let n : ℕ := max N₀ (Nat.ceil (2 * max C 0) + 1)
  have hn_ge : N₀ ≤ n := le_max_left _ _
  have hbound := hN₀ n hn_ge
  have hM_ge : 4 * (n + 2) ≤ (naiveSepModel n).feasibleActionCount := by
    have hcard := (naiveSepModel n).card_snfState_le_feasibleActionCount
    rw [card_snfState] at hcard
    simpa [mul_comm] using hcard
  have hnaive_ge :
      (naiveSepModel n).feasibleActionCount ^ 2 ≤ (naiveSepModel n).rPlusPrNaiveOps := by
    rw [(naiveSepModel n).rPlusPrNaiveOps_eq, sq]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hnn : (0 : ℝ) ≤ ((naiveSepModel n).feasibleActionCount : ℝ) * (2 : ℝ) ^ (1 : ℕ) := by
    positivity
  rw [Real.norm_natCast, Real.norm_of_nonneg hnn, pow_one] at hbound
  have hM_pos : (0 : ℝ) < ((naiveSepModel n).feasibleActionCount : ℝ) := by
    have : 4 * (n + 2) > 0 := by positivity
    exact_mod_cast lt_of_lt_of_le this hM_ge
  have hM_gt : 2 * C < ((naiveSepModel n).feasibleActionCount : ℝ) := by
    have hceil : 2 * max C 0 ≤ (Nat.ceil (2 * max C 0) : ℝ) := Nat.le_ceil _
    have hn_big : (Nat.ceil (2 * max C 0) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right N₀ (Nat.ceil (2 * max C 0) + 1)
    have h4 : (4 * (n + 2) : ℝ) ≤ ((naiveSepModel n).feasibleActionCount : ℝ) := by
      exact_mod_cast hM_ge
    linarith [le_max_left C 0, hceil, hn_big, h4]
  have hquad : ((naiveSepModel n).feasibleActionCount : ℝ) ^ 2 ≤
      ((naiveSepModel n).rPlusPrNaiveOps : ℝ) := by
    exact_mod_cast hnaive_ge
  have hcontr : ((naiveSepModel n).feasibleActionCount : ℝ) ^ 2 ≤
      C * (((naiveSepModel n).feasibleActionCount : ℝ) * 2) := hquad.trans hbound
  have hcontr' : ((naiveSepModel n).feasibleActionCount : ℝ) *
      ((naiveSepModel n).feasibleActionCount : ℝ) ≤
      ((naiveSepModel n).feasibleActionCount : ℝ) * (2 * C) := by
    linarith [hcontr]
  have hle := le_of_mul_le_mul_left hcontr' hM_pos
  linarith

end SnfTransferModel

/-! ### 3. Empirical Study Parameters (Table 5, Table 6, Section 5.8) and Scenarios 1–3 -/

/-- Estimated SNF readmission probabilities (in `[0, 1]`) for patient types
`0 = No discharge, 1 = UM, 2 = CM, 3 = CS, 4 = JS` and SNFs `0 = loss, 1 = A, ..., 5 = E`, with
loss penalty `lossCost` on `(i ≥ 1, 0)`. -/
noncomputable def table5ReadmissionRate (lossCost : ℝ) : Fin 5 → Fin 6 → ℝ
  | 0, _ => 0
  | _, 0 => lossCost
  | 1, 1 => 143 / 1000
  | 1, 2 => 164 / 1000
  | 1, 3 => 156 / 1000
  | 1, 4 => 91 / 1000
  | 1, 5 => 206 / 1000
  | 2, 1 => 191 / 1000
  | 2, 2 => 201 / 1000
  | 2, 3 => 206 / 1000
  | 2, 4 => 112 / 1000
  | 2, 5 => 190 / 1000
  | 3, 1 => 192 / 1000
  | 3, 2 => 204 / 1000
  | 3, 3 => 202 / 1000
  | 3, 4 => 196 / 1000
  | 3, 5 => 134 / 1000
  | 4, 1 => 95 / 1000
  | 4, 2 => 128 / 1000
  | 4, 3 => 124 / 1000
  | 4, 4 => 87 / 1000
  | 4, 5 => 58 / 1000
  | _, _ => 0

/-- Baseline uniform discharge probabilities `λ_i = 0.2` across `{0, UM, CM, CS, JS}`. -/
noncomputable def uniformDischargeProb : Fin 5 → ℝ := fun _ ↦ 1 / 5

/-- Uniform discharge probabilities sum to `1`. -/
lemma sum_uniformDischargeProb : ∑ i : Fin 5, uniformDischargeProb i = 1 := by
  norm_num [uniformDischargeProb, Fin.sum_univ_five]

/-- Baseline 5-SNF transition probability matrices `P̂^A, ..., P̂^E`. -/
noncomputable def exOptBaseline : Fin 5 → Fin 2 → Fin 2 → ℝ
  | 0, 0, s' => if s' = 0 then 56 / 100 else 44 / 100
  | 0, 1, s' => if s' = 0 then 94 / 100 else 6 / 100
  | 1, 0, s' => if s' = 0 then 91 / 100 else 9 / 100
  | 1, 1, s' => if s' = 0 then 78 / 100 else 22 / 100
  | 2, 0, s' => if s' = 0 then 36 / 100 else 64 / 100
  | 2, 1, s' => if s' = 0 then 68 / 100 else 32 / 100
  | 3, 0, s' => if s' = 0 then 97 / 100 else 3 / 100
  | 3, 1, s' => if s' = 0 then 2 / 100 else 98 / 100
  | 4, 0, s' => if s' = 0 then 88 / 100 else 12 / 100
  | 4, 1, s' => if s' = 0 then 1 / 100 else 99 / 100

/-- Every entry of `exOptBaseline` is strictly positive. -/
lemma exOptBaseline_pos (j : Fin 5) (s s' : Fin 2) : 0 < exOptBaseline j s s' := by
  fin_cases j <;> fin_cases s <;> fin_cases s' <;> norm_num [exOptBaseline]

/-- Every row of `exOptBaseline` sums to `1`. -/
lemma exOptBaseline_sum_eq_one (j : Fin 5) (s : Fin 2) :
    ∑ s' : Fin 2, exOptBaseline j s s' = 1 := by
  fin_cases j <;> fin_cases s <;> norm_num [Fin.sum_univ_two, exOptBaseline]

/-- Adjacency predicate for neighboring SNFs along the linear sequence `A - B - C - D - E`. -/
def isNeighbor5 (j₁ j₂ : Fin 5) : Prop :=
  j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val

/-- Definitional equality for `isNeighbor5`. -/
lemma isNeighbor5_def (j₁ j₂ : Fin 5) :
    isNeighbor5 j₁ j₂ = (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val) :=
  rfl

/-- Symmetry of `isNeighbor5`. -/
lemma isNeighbor5_symm {j₁ j₂ : Fin 5} (h : isNeighbor5 j₁ j₂) : isNeighbor5 j₂ j₁ :=
  h.symm

private lemma fin2_bernoulli_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s' : Fin 2) :
    0 ≤ if s' = 1 then p else 1 - p := by
  fin_cases s'
  · exact sub_nonneg.mpr hp₁
  · exact hp₀

private lemma fin2_bernoulli_sum (p : ℝ) :
    ∑ s' : Fin 2, (if s' = 1 then p else 1 - p) = 1 := by
  norm_num [Fin.sum_univ_two]

/-- Scenario 1 SNF transition probabilities: transferring to `a` scales only `p^{a,a}_{1,1}` by
`β₁ ∈ [0, 1]` and leaves all other SNFs at baseline `Phat j`. -/
noncomputable def scenario1Transition (Phat : Fin 5 → Fin 2 → Fin 2 → ℝ) (β₁ : ℝ)
    (a j : Fin 6) (s s' : Fin 2) : ℝ :=
  if h : j = 0 then (if s' = 1 then 1 else 0)
  else
    let j₀ : Fin 5 := ⟨j.val - 1, by omega⟩
    if a = j ∧ s = 1 then
      if s' = 1 then β₁ * Phat j₀ 1 1 else 1 - β₁ * Phat j₀ 1 1
    else Phat j₀ s s'

/-- Under stochastic baseline matrices `Phat` and `β₁ ∈ [0, 1]`, `scenario1Transition` is a valid
Markov transition family (`snfTransition_nonneg` and `snfTransition_sum_eq_one`). -/
theorem scenario1Transition_stochastic {Phat : Fin 5 → Fin 2 → Fin 2 → ℝ}
    (hnn : ∀ j s s', 0 ≤ Phat j s s') (hsum : ∀ j s, ∑ s' : Fin 2, Phat j s s' = 1)
    {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ ≤ 1) (a j : Fin 6) (s : Fin 2) :
    (∀ s' : Fin 2, 0 ≤ scenario1Transition Phat β₁ a j s s') ∧
      ∑ s' : Fin 2, scenario1Transition Phat β₁ a j s s' = 1 := by
  by_cases hj : j = 0
  · refine ⟨fun s' ↦ ?_, ?_⟩
    · simp only [scenario1Transition, hj, ↓reduceDIte]
      fin_cases s' <;> norm_num
    · simp only [scenario1Transition, hj, ↓reduceDIte]
      norm_num [Fin.sum_univ_two]
  · by_cases hs : a = j ∧ s = 1
    · have hP1 : Phat ⟨j.val - 1, by omega⟩ 1 1 ≤ 1 := by
        calc Phat ⟨j.val - 1, by omega⟩ 1 1
            ≤ ∑ s' : Fin 2, Phat ⟨j.val - 1, by omega⟩ 1 s' :=
              Finset.single_le_sum (fun s' _ ↦ hnn _ _ s') (Finset.mem_univ 1)
          _ = 1 := hsum _ 1
      have hprod_nn : 0 ≤ β₁ * Phat ⟨j.val - 1, by omega⟩ 1 1 := mul_nonneg hβ₀ (hnn _ 1 1)
      have hprod_le : β₁ * Phat ⟨j.val - 1, by omega⟩ 1 1 ≤ 1 :=
        (mul_le_mul hβ₁ hP1 (hnn _ 1 1) zero_le_one).trans_eq (one_mul 1)
      refine ⟨fun s' ↦ ?_, ?_⟩
      · simp only [scenario1Transition, hj, hs, and_self, ↓reduceDIte, ↓reduceIte]
        exact fin2_bernoulli_nonneg hprod_nn hprod_le s'
      · simp only [scenario1Transition, hj, hs, and_self, ↓reduceDIte, ↓reduceIte]
        exact fin2_bernoulli_sum _
    · refine ⟨fun s' ↦ ?_, ?_⟩
      · simp only [scenario1Transition, hj, hs, ↓reduceDIte, ↓reduceIte]
        exact hnn _ s s'
      · simp only [scenario1Transition, hj, hs, ↓reduceDIte, ↓reduceIte]
        exact hsum _ s

/-- At `β₁ = 1`, `scenario1Transition` recovers the baseline matrices independently of action `a`.
-/
theorem scenario1Transition_eq_baseline_at_one {Phat : Fin 5 → Fin 2 → Fin 2 → ℝ}
    (hsum : ∀ j s, ∑ s' : Fin 2, Phat j s s' = 1) (a : Fin 6) (j : Fin 5) (s s' : Fin 2) :
    scenario1Transition Phat 1 a j.succ s s' = Phat j s s' := by
  have hjne : (j.succ : Fin 6) ≠ 0 := Fin.succ_ne_zero j
  have hj₀ : (⟨(j.succ : Fin 6).val - 1, by omega⟩ : Fin 5) = j := Fin.ext rfl
  simp only [scenario1Transition, hjne, ↓reduceDIte, hj₀]
  by_cases ha : a = j.succ ∧ s = 1
  · simp only [ha, and_self, ↓reduceIte, one_mul]
    by_cases hs' : s' = 1
    · simp only [hs', ↓reduceIte]
    · have hs0 : s' = 0 := by
        have hlt := s'.isLt
        have hne : s'.val ≠ 1 := fun h ↦ hs' (Fin.ext h)
        exact Fin.ext (by change s'.val = 0; omega)
      have hs1 := hsum j 1
      rw [Fin.sum_univ_two] at hs1
      simp only [hs', ↓reduceIte]
      rw [hs0]
      linarith
  · simp only [ha, ↓reduceIte]

/-- Repaired Scenario 2 transition probabilities: scaling `p^{a,a}_{1,1}` by `β₂ / γ₂` and
neighboring SNFs `isNeighbor5 a j` via `p^{a,j}_{1,1} = β₂ * Phat j 1 1`. -/
noncomputable def scenario2Transition (Phat : Fin 5 → Fin 2 → Fin 2 → ℝ) (β₂ γ₂ : ℝ)
    (a j : Fin 6) (s s' : Fin 2) : ℝ := by
  classical
  exact if h : j = 0 then (if s' = 1 then 1 else 0)
  else
    let j₀ : Fin 5 := ⟨j.val - 1, by omega⟩
    if s = 1 ∧ a ≠ 0 then
      let a₀ : Fin 5 := ⟨a.val - 1, by omega⟩
      let factor : ℝ := if a₀ = j₀ then β₂ / γ₂
        else if isNeighbor5 a₀ j₀ then β₂ else 1
      if s' = 1 then factor * Phat j₀ 1 1 else 1 - factor * Phat j₀ 1 1
    else Phat j₀ s s'

/-- Under `0 ≤ β₂ ≤ 1` and `1 ≤ γ₂`, `scenario2Transition` is row-stochastic. -/
theorem scenario2Transition_stochastic {Phat : Fin 5 → Fin 2 → Fin 2 → ℝ}
    (hnn : ∀ j s s', 0 ≤ Phat j s s') (hsum : ∀ j s, ∑ s' : Fin 2, Phat j s s' = 1)
    {β₂ γ₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (hγ : 1 ≤ γ₂) (a j : Fin 6) (s : Fin 2) :
    (∀ s' : Fin 2, 0 ≤ scenario2Transition Phat β₂ γ₂ a j s s') ∧
      ∑ s' : Fin 2, scenario2Transition Phat β₂ γ₂ a j s s' = 1 := by
  classical
  by_cases hj : j = 0
  · refine ⟨fun s' ↦ ?_, ?_⟩
    · simp only [scenario2Transition, hj, ↓reduceDIte]
      fin_cases s' <;> norm_num
    · simp only [scenario2Transition, hj, ↓reduceDIte]
      norm_num [Fin.sum_univ_two]
  · by_cases hs : s = 1 ∧ a ≠ 0
    · let a₀ : Fin 5 := ⟨a.val - 1, by omega⟩
      let j₀ : Fin 5 := ⟨j.val - 1, by omega⟩
      let fac : ℝ := if a₀ = j₀ then β₂ / γ₂ else if isNeighbor5 a₀ j₀ then β₂ else 1
      have hP1 : Phat j₀ 1 1 ≤ 1 := by
        calc Phat j₀ 1 1 ≤ ∑ s' : Fin 2, Phat j₀ 1 s' :=
              Finset.single_le_sum (fun s' _ ↦ hnn j₀ 1 s') (Finset.mem_univ 1)
          _ = 1 := hsum j₀ 1
      have hfac_nn : 0 ≤ fac := by dsimp only [fac]; split_ifs <;> positivity
      have hfac_le : fac ≤ 1 := by
        dsimp only [fac]
        split_ifs
        · exact (div_le_one (by linarith)).mpr (hβ₁.trans hγ)
        · exact hβ₁
        · exact le_rfl
      have hprod_nn : 0 ≤ fac * Phat j₀ 1 1 := mul_nonneg hfac_nn (hnn j₀ 1 1)
      have hprod_le : fac * Phat j₀ 1 1 ≤ 1 :=
        (mul_le_mul hfac_le hP1 (hnn j₀ 1 1) zero_le_one).trans_eq (one_mul 1)
      refine ⟨fun s' ↦ ?_, ?_⟩
      · simp only [scenario2Transition, hj, hs, ne_eq, not_false_eq_true, and_self,
          ↓reduceDIte, ↓reduceIte]
        exact fin2_bernoulli_nonneg hprod_nn hprod_le s'
      · simp only [scenario2Transition, hj, hs, ne_eq, not_false_eq_true, and_self,
          ↓reduceDIte, ↓reduceIte]
        exact fin2_bernoulli_sum _
    · refine ⟨fun s' ↦ ?_, ?_⟩
      · simp only [scenario2Transition, hj, hs, ↓reduceDIte, ↓reduceIte]
        exact hnn _ s s'
      · simp only [scenario2Transition, hj, hs, ↓reduceDIte, ↓reduceIte]
        exact hsum _ s

/-- Ordering of staying-available probabilities under `scenario2Transition` when `0 ≤ β₂ ≤ 1`
and `1 ≤ γ₂`: receiving SNF `≤` neighboring SNF `≤` non-neighboring SNF (per unit baseline). -/
lemma scenario2_factor_order {β₂ γ₂ : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (hγ : 1 ≤ γ₂) :
    β₂ / γ₂ ≤ β₂ ∧ β₂ ≤ (1 : ℝ) :=
  ⟨div_le_self hβ₀ hγ, hβ₁⟩

/-- Neighbor-indexing ambiguity witness on `exOptBaseline`: `β₂ * Phat j' 1 1` (with `j'` a
neighbor of `j`) disagrees with `exOptBaseline 0 1 1` even at `β₂ = 1` and takes two distinct
values at interior SNF `B` (`j = 1`) depending on neighbor `A` (`0`) versus `C` (`2`). -/
theorem scenario2_paper_typo_witness :
    isNeighbor5 0 1 ∧ isNeighbor5 2 1 ∧
      (1 : ℝ) * exOptBaseline 1 1 1 ≠ exOptBaseline 0 1 1 ∧
      (1 : ℝ) * exOptBaseline 0 1 1 ≠ (1 : ℝ) * exOptBaseline 2 1 1 := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_, ?_⟩ <;> norm_num [exOptBaseline]

/-- Uncorrected Scenario 3 transition probabilities scaling `p^{a,a}_{1,1}` by `β₃ / (γ₃ / δ₃)`
and all other `j ≠ a` by `β₃`. -/
noncomputable def scenario3PaperTransition (Phat : Fin 5 → Fin 2 → Fin 2 → ℝ) (β₃ γ₃ δ₃ : ℝ)
    (a j : Fin 6) (s s' : Fin 2) : ℝ :=
  if h : j = 0 then (if s' = 1 then 1 else 0)
  else
    let j₀ : Fin 5 := ⟨j.val - 1, by omega⟩
    if s = 1 ∧ a ≠ 0 then
      let a₀ : Fin 5 := ⟨a.val - 1, by omega⟩
      let factor : ℝ := if a₀ = j₀ then β₃ / (γ₃ / δ₃) else β₃
      if s' = 1 then factor * Phat j₀ 1 1 else 1 - factor * Phat j₀ 1 1
    else Phat j₀ s s'

/-- Repaired Scenario 3 transition probabilities replacing `γ₃ / δ₃` with `γ₃ * δ₃` so that
increasing `δ₃` decreases the receiving SNF's probability of staying available. -/
noncomputable def scenario3CorrectedTransition (Phat : Fin 5 → Fin 2 → Fin 2 → ℝ) (β₃ γ₃ δ₃ : ℝ)
    (a j : Fin 6) (s s' : Fin 2) : ℝ :=
  if h : j = 0 then (if s' = 1 then 1 else 0)
  else
    let j₀ : Fin 5 := ⟨j.val - 1, by omega⟩
    if s = 1 ∧ a ≠ 0 then
      let a₀ : Fin 5 := ⟨a.val - 1, by omega⟩
      let factor : ℝ := if a₀ = j₀ then β₃ / (γ₃ * δ₃) else β₃
      if s' = 1 then factor * Phat j₀ 1 1 else 1 - factor * Phat j₀ 1 1
    else Phat j₀ s s'

/-- Both `scenario3PaperTransition` and `scenario3CorrectedTransition` are row-stochastic for
`0 ≤ β₃ ≤ 1`, `1 ≤ γ₃`, and `1 ≤ δ₃ ≤ γ₃`. -/
theorem scenario3_stochastic {Phat : Fin 5 → Fin 2 → Fin 2 → ℝ}
    (hnn : ∀ j s s', 0 ≤ Phat j s s') (hsum : ∀ j s, ∑ s' : Fin 2, Phat j s s' = 1)
    {β₃ γ₃ δ₃ : ℝ} (hβ₀ : 0 ≤ β₃) (hβ₁ : β₃ ≤ 1) (hγ : 1 ≤ γ₃) (hδ₁ : 1 ≤ δ₃) (hδγ : δ₃ ≤ γ₃)
    (a j : Fin 6) (s : Fin 2) :
    ((∀ s' : Fin 2, 0 ≤ scenario3PaperTransition Phat β₃ γ₃ δ₃ a j s s') ∧
      ∑ s' : Fin 2, scenario3PaperTransition Phat β₃ γ₃ δ₃ a j s s' = 1) ∧
    ((∀ s' : Fin 2, 0 ≤ scenario3CorrectedTransition Phat β₃ γ₃ δ₃ a j s s') ∧
      ∑ s' : Fin 2, scenario3CorrectedTransition Phat β₃ γ₃ δ₃ a j s s' = 1) := by
  have hγpos : 0 < γ₃ := by linarith
  have hδpos : 0 < δ₃ := by linarith
  have hfac1_le : β₃ / (γ₃ / δ₃) ≤ 1 := by
    rw [div_div_eq_mul_div, div_le_one hγpos]
    calc β₃ * δ₃ ≤ 1 * γ₃ := mul_le_mul hβ₁ hδγ (by positivity) zero_le_one
      _ = γ₃ := one_mul γ₃
  have hfac2_le : β₃ / (γ₃ * δ₃) ≤ 1 :=
    (div_le_one (mul_pos hγpos hδpos)).mpr
      (hβ₁.trans (one_le_mul_of_one_le_of_one_le hγ hδ₁))
  constructor
  · by_cases hj : j = 0
    · refine ⟨fun s' ↦ ?_, ?_⟩
      · simp only [scenario3PaperTransition, hj, ↓reduceDIte]
        fin_cases s' <;> norm_num
      · simp only [scenario3PaperTransition, hj, ↓reduceDIte]
        norm_num [Fin.sum_univ_two]
    · by_cases hs : s = 1 ∧ a ≠ 0
      · let a₀ : Fin 5 := ⟨a.val - 1, by omega⟩
        let j₀ : Fin 5 := ⟨j.val - 1, by omega⟩
        let fac : ℝ := if a₀ = j₀ then β₃ / (γ₃ / δ₃) else β₃
        have hP1 : Phat j₀ 1 1 ≤ 1 := by
          calc Phat j₀ 1 1 ≤ ∑ s' : Fin 2, Phat j₀ 1 s' :=
                Finset.single_le_sum (fun s' _ ↦ hnn j₀ 1 s') (Finset.mem_univ 1)
            _ = 1 := hsum j₀ 1
        have hfac_nn : 0 ≤ fac := by dsimp only [fac]; split_ifs <;> positivity
        have hfac_le : fac ≤ 1 := by dsimp only [fac]; split_ifs <;> assumption
        have hprod_nn : 0 ≤ fac * Phat j₀ 1 1 := mul_nonneg hfac_nn (hnn j₀ 1 1)
        have hprod_le : fac * Phat j₀ 1 1 ≤ 1 :=
          (mul_le_mul hfac_le hP1 (hnn j₀ 1 1) zero_le_one).trans_eq (one_mul 1)
        refine ⟨fun s' ↦ ?_, ?_⟩
        · simp only [scenario3PaperTransition, hj, hs, ne_eq, not_false_eq_true, and_self,
            ↓reduceDIte, ↓reduceIte]
          exact fin2_bernoulli_nonneg hprod_nn hprod_le s'
        · simp only [scenario3PaperTransition, hj, hs, ne_eq, not_false_eq_true, and_self,
            ↓reduceDIte, ↓reduceIte]
          exact fin2_bernoulli_sum _
      · refine ⟨fun s' ↦ ?_, ?_⟩
        · simp only [scenario3PaperTransition, hj, hs, ↓reduceDIte, ↓reduceIte]
          exact hnn _ s s'
        · simp only [scenario3PaperTransition, hj, hs, ↓reduceDIte, ↓reduceIte]
          exact hsum _ s
  · by_cases hj : j = 0
    · refine ⟨fun s' ↦ ?_, ?_⟩
      · simp only [scenario3CorrectedTransition, hj, ↓reduceDIte]
        fin_cases s' <;> norm_num
      · simp only [scenario3CorrectedTransition, hj, ↓reduceDIte]
        norm_num [Fin.sum_univ_two]
    · by_cases hs : s = 1 ∧ a ≠ 0
      · let a₀ : Fin 5 := ⟨a.val - 1, by omega⟩
        let j₀ : Fin 5 := ⟨j.val - 1, by omega⟩
        let fac : ℝ := if a₀ = j₀ then β₃ / (γ₃ * δ₃) else β₃
        have hP1 : Phat j₀ 1 1 ≤ 1 := by
          calc Phat j₀ 1 1 ≤ ∑ s' : Fin 2, Phat j₀ 1 s' :=
                Finset.single_le_sum (fun s' _ ↦ hnn j₀ 1 s') (Finset.mem_univ 1)
            _ = 1 := hsum j₀ 1
        have hfac_nn : 0 ≤ fac := by dsimp only [fac]; split_ifs <;> positivity
        have hfac_le : fac ≤ 1 := by dsimp only [fac]; split_ifs <;> assumption
        have hprod_nn : 0 ≤ fac * Phat j₀ 1 1 := mul_nonneg hfac_nn (hnn j₀ 1 1)
        have hprod_le : fac * Phat j₀ 1 1 ≤ 1 :=
          (mul_le_mul hfac_le hP1 (hnn j₀ 1 1) zero_le_one).trans_eq (one_mul 1)
        refine ⟨fun s' ↦ ?_, ?_⟩
        · simp only [scenario3CorrectedTransition, hj, hs, ne_eq, not_false_eq_true, and_self,
            ↓reduceDIte, ↓reduceIte]
          exact fin2_bernoulli_nonneg hprod_nn hprod_le s'
        · simp only [scenario3CorrectedTransition, hj, hs, ne_eq, not_false_eq_true, and_self,
            ↓reduceDIte, ↓reduceIte]
          exact fin2_bernoulli_sum _
      · refine ⟨fun s' ↦ ?_, ?_⟩
        · simp only [scenario3CorrectedTransition, hj, hs, ↓reduceDIte, ↓reduceIte]
          exact hnn _ s s'
        · simp only [scenario3CorrectedTransition, hj, hs, ↓reduceDIte, ↓reduceIte]
          exact hsum _ s

/-- Scenario 3 `δ₃` monotonicity comparison: under `β₃ / (γ₃ / δ₃)`, increasing `δ₃` strictly
*increases* the receiving SNF's probability of staying available, whereas under
`scenario3CorrectedTransition` (`β₃ / (γ₃ * δ₃)`), increasing `δ₃` strictly *decreases* it. -/
theorem scenario3_delta_strictMono {Phat : Fin 5 → Fin 2 → Fin 2 → ℝ} (a₀ : Fin 5)
    (hPpos : 0 < Phat a₀ 1 1) {β₃ γ₃ δ₃ δ₃' : ℝ}
    (hβpos : 0 < β₃) (hγpos : 0 < γ₃) (hδpos : 0 < δ₃) (hδlt : δ₃ < δ₃') :
    scenario3PaperTransition Phat β₃ γ₃ δ₃ a₀.succ a₀.succ 1 1 <
        scenario3PaperTransition Phat β₃ γ₃ δ₃' a₀.succ a₀.succ 1 1 ∧
      scenario3CorrectedTransition Phat β₃ γ₃ δ₃' a₀.succ a₀.succ 1 1 <
        scenario3CorrectedTransition Phat β₃ γ₃ δ₃ a₀.succ a₀.succ 1 1 := by
  have ha0 : (a₀.succ : Fin 6) ≠ 0 := Fin.succ_ne_zero a₀
  have hδ'pos : 0 < δ₃' := hδpos.trans hδlt
  have ha_id : (⟨(a₀.succ : Fin 6).val - 1, by omega⟩ : Fin 5) = a₀ := Fin.ext rfl
  have h1 : scenario3PaperTransition Phat β₃ γ₃ δ₃ a₀.succ a₀.succ 1 1 =
      (β₃ * Phat a₀ 1 1 / γ₃) * δ₃ := by
    simp only [scenario3PaperTransition, ha0, ha_id, ↓reduceDIte, ↓reduceIte, ne_eq,
      not_false_eq_true, and_self]
    field_simp [hγpos.ne', hδpos.ne']
  have h2 : scenario3PaperTransition Phat β₃ γ₃ δ₃' a₀.succ a₀.succ 1 1 =
      (β₃ * Phat a₀ 1 1 / γ₃) * δ₃' := by
    simp only [scenario3PaperTransition, ha0, ha_id, ↓reduceDIte, ↓reduceIte, ne_eq,
      not_false_eq_true, and_self]
    field_simp [hγpos.ne', hδ'pos.ne']
  have hc1 : scenario3CorrectedTransition Phat β₃ γ₃ δ₃ a₀.succ a₀.succ 1 1 =
      (β₃ * Phat a₀ 1 1 / γ₃) / δ₃ := by
    simp only [scenario3CorrectedTransition, ha0, ha_id, ↓reduceDIte, ↓reduceIte, ne_eq,
      not_false_eq_true, and_self]
    field_simp [hγpos.ne', hδpos.ne']
  have hc2 : scenario3CorrectedTransition Phat β₃ γ₃ δ₃' a₀.succ a₀.succ 1 1 =
      (β₃ * Phat a₀ 1 1 / γ₃) / δ₃' := by
    simp only [scenario3CorrectedTransition, ha0, ha_id, ↓reduceDIte, ↓reduceIte, ne_eq,
      not_false_eq_true, and_self]
    field_simp [hγpos.ne', hδ'pos.ne']
  have hcoef : 0 < β₃ * Phat a₀ 1 1 / γ₃ := by positivity
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    exact mul_lt_mul_of_pos_left hδlt hcoef
  · rw [hc1, hc2]
    exact div_lt_div_of_pos_left hcoef hδpos hδlt

/-- Instantiation of `scenario3_delta_strictMono` on `exOptBaseline` at the dependency
parameter values `(β₃ = 1/4, γ₃ = 4, δ₃ = 1 < 7/4)`. -/
theorem scenario3_delta_table6_witness :
    scenario3PaperTransition exOptBaseline (1 / 4) 4 1 1 1 1 1 <
        scenario3PaperTransition exOptBaseline (1 / 4) 4 (7 / 4) 1 1 1 1 ∧
      scenario3CorrectedTransition exOptBaseline (1 / 4) 4 (7 / 4) 1 1 1 1 <
        scenario3CorrectedTransition exOptBaseline (1 / 4) 4 1 1 1 1 1 :=
  scenario3_delta_strictMono 0 (exOptBaseline_pos 0 1 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Instantiate the 4-patient-type, 5-SNF empirical `SnfTransferModel 4 5` using
`table5ReadmissionRate`, uniform discharge probabilities, and an arbitrary row-stochastic SNF
transition family. -/
noncomputable def studyModel (lossCost : ℝ) (Ptrans : Fin 6 → Fin 6 → Fin 2 → Fin 2 → ℝ)
    (hnn : ∀ a j s s', 0 ≤ Ptrans a j s s')
    (hsum : ∀ a j s, ∑ s' : Fin 2, Ptrans a j s s' = 1)
    (h01 : ∀ a s, Ptrans a 0 s 1 = 1) : SnfTransferModel 4 5 where
  dischargeProb := uniformDischargeProb
  allowedSnfs := fun i ↦ if i = 0 then {0} else {1, 2, 3, 4, 5}
  readmissionRate := table5ReadmissionRate lossCost
  snfTransition := Ptrans
  dischargeProb_nonneg := fun _ ↦ by norm_num [uniformDischargeProb]
  dischargeProb_pos_of_ne_zero := fun _ _ ↦ by norm_num [uniformDischargeProb]
  dischargeProb_lt_one_of_ne_zero := fun _ _ ↦ by norm_num [uniformDischargeProb]
  sum_dischargeProb := sum_uniformDischargeProb
  zero_mem_allowedSnfs_zero := by simp
  readmissionRate_zero_zero := by simp [table5ReadmissionRate]
  snfTransition_nonneg := hnn
  snfTransition_sum_eq_one := hsum
  snfTransition_zero_one := h01

/-- At Scenario 1 parameter `β₁ = 1` (transfers do not impact SNF availability), the empirical
`SnfTransferModel 4 5` built from `table5ReadmissionRate` and `exOptBaseline` satisfies
action-independent myopic optimality (`prop_1`), so every myopic rule is globally discounted and
average-cost optimal. -/
theorem studyModel_scenario1_one_myopic_optimal (lossCost : ℝ) :
    let M : SnfTransferModel 4 5 := studyModel lossCost (scenario1Transition exOptBaseline 1)
      (fun a j s ↦ (scenario1Transition_stochastic (fun j _ _ ↦ (exOptBaseline_pos j _ _).le)
        exOptBaseline_sum_eq_one zero_le_one le_rfl a j s).1)
      (fun a j s ↦ (scenario1Transition_stochastic (fun j _ _ ↦ (exOptBaseline_pos j _ _).le)
        exOptBaseline_sum_eq_one zero_le_one le_rfl a j s).2)
      (fun a s ↦ by simp [scenario1Transition])
    ∀ {f : SnfState 4 5 → Fin 6}, M.IsMyopicRule f →
      (∀ (α : ℝ), 0 ≤ α → α < 1 →
        (∀ x : SnfState 4 5,
          historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x =
            M.discountedOptValue α x) ∧
        (∀ (π : MdpHistoryPolicy (SnfState 4 5) (Fin 6)),
          IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState 4 5,
            historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x ≤
              historyDiscountedCost M.transitionKernel M.cost α π x)) ∧
      (∀ (π : MdpHistoryPolicy (SnfState 4 5) (Fin 6)),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState 4 5,
          historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostInf M.transitionKernel M.cost π x ∧
          historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostSup M.transitionKernel M.cost π x) := by
  intro M f hf
  have h := M.prop_1_of_succ_indep exOptBaseline (fun a j s s' ↦
    scenario1Transition_eq_baseline_at_one exOptBaseline_sum_eq_one a j s s') hf
  exact ⟨h.2.1, h.2.2⟩

end Papers.arxiv_2203_04335
