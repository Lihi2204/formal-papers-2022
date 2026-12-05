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

public import Papers.arxiv_2203_04335.AverageCost

/-!
# Myopic Policy Optimality and Threshold Structure

Formalizes Section 3.3 (, Proposition 3.7 , the second
remark after Proposition 3.7 at line 460, and Proposition 3.9 ) and Appendix
A.3 of Alagoz, Alvarez Avendaño, Oruongo, and Zayas-Cabán, *Optimizing
Patient Transitions to Skilled Nursing Facilities* (`arXiv:2203.04335`):

1. **Myopic policy (`defn:myopic`)**: `IsMyopicRule`, canonical selector `myopicRule`, uniqueness
   under strict readmission-rate inequalities (`isMyopicRule_eq_of_injOn`), and real-SNF restriction
   when available allowed SNFs exist (`isMyopicRule_ne_zero_of_lt`).
2. **Action-independent optimality (`prop:1`)**: unconditional stage-by-stage, `α`-discounted, and
   `liminf`/`limsup` average-cost optimality of every myopic rule over all feasible non-anticipating
   history-dependent policies (`prop_1_of_kernel_indep`, `prop_1_of_succ_indep`, `prop_1`).
3. **Threshold structure (`prop:3`)**: proving that summing inequality \eqref{ass:prop3} over
   `s'' ∈ {0, 1}^ℓ` forces exact equality of transition differences (`snf_prod_diff_eq_of_le`),
   yielding action-persistence under decreased SNF availability for any Bellman operator
   (`prop_3_bellman`), discounted optimality (`prop_3_dcoe`), and average-cost optimality
   (`prop_3_acoe`), together with a nontrivial rational witness (`prop_3_nontrivial_witness`).

## Main declarations

* `Papers.arxiv_2203_04335.SnfTransferModel.IsMyopicRule`,
  `Papers.arxiv_2203_04335.SnfTransferModel.myopicRule`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_1_of_kernel_indep`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_1`,
  `Papers.arxiv_2203_04335.SnfTransferModel.snf_prod_diff_eq_of_le`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_3_bellman`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_3_dcoe`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_3_acoe`,
  `Papers.arxiv_2203_04335.SnfTransferModel.prop_3_nontrivial_witness`.

## Source correspondence

* `main.tex` (`arXiv:2203.04335`), Section 3.3
  (`defn:myopic`, `prop:1`, `prop:3`) and Appendix A.3.

## Formalization Notes

* In Appendix A.3 (, lines 1012–1024), the proof of `prop:3` writes
  `v^{n+1}_α` alongside `v_α` in an intermediate bound and omits observing that \eqref{ass:prop3}
  forces exact equality when summed over `s'' ∈ {0, 1}^ℓ`. The statement of `prop:3` itself is true
  and proved directly below (`prop_3_bellman`, `prop_3_dcoe`, `prop_3_acoe`).
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

namespace Papers.arxiv_2203_04335

namespace SnfTransferModel

variable {k ℓ : ℕ} (M : SnfTransferModel k ℓ)

/-! ### 1. Myopic Policy (Definition `defn:myopic`) -/

/-- A stationary deterministic rule `f` is **myopic** if at every state `x` it selects a feasible
action in `A(x)` minimizing immediate readmission cost `r^a_i`. -/
def IsMyopicRule (f : SnfState k ℓ → Fin (ℓ + 1)) : Prop :=
  IsFeasibleRule M.feasibleActions f ∧
    ∀ (x : SnfState k ℓ) (a : Fin (ℓ + 1)), a ∈ M.feasibleActions x → M.cost x (f x) ≤ M.cost x a

/-- Definitional equality for `SnfTransferModel.IsMyopicRule`. -/
lemma isMyopicRule_def (f : SnfState k ℓ → Fin (ℓ + 1)) :
    M.IsMyopicRule f =
      (IsFeasibleRule M.feasibleActions f ∧
        ∀ (x : SnfState k ℓ) (a : Fin (ℓ + 1)),
          a ∈ M.feasibleActions x → M.cost x (f x) ≤ M.cost x a) :=
  rfl

/-- Characterization of `SnfTransferModel.IsMyopicRule`. -/
@[simp, grind =]
lemma isMyopicRule_iff (f : SnfState k ℓ → Fin (ℓ + 1)) :
    M.IsMyopicRule f ↔
      IsFeasibleRule M.feasibleActions f ∧
        ∀ (x : SnfState k ℓ) (a : Fin (ℓ + 1)),
          a ∈ M.feasibleActions x → M.cost x (f x) ≤ M.cost x a :=
  Iff.rfl

/-- Any myopic rule is feasible for `M.feasibleActions`. -/
lemma IsMyopicRule.feasible {M : SnfTransferModel k ℓ} {f : SnfState k ℓ → Fin (ℓ + 1)}
    (hf : M.IsMyopicRule f) : IsFeasibleRule M.feasibleActions f :=
  hf.1

/-- Any myopic rule minimizes immediate cost over `M.feasibleActions x`. -/
lemma IsMyopicRule.cost_le {M : SnfTransferModel k ℓ} {f : SnfState k ℓ → Fin (ℓ + 1)}
    (hf : M.IsMyopicRule f) {x : SnfState k ℓ} {a : Fin (ℓ + 1)}
    (ha : a ∈ M.feasibleActions x) : M.cost x (f x) ≤ M.cost x a :=
  hf.2 x a ha

/-- A myopic rule attains `Finset.inf'` of immediate cost at every state `x`. -/
lemma IsMyopicRule.cost_eq_inf' {M : SnfTransferModel k ℓ} {f : SnfState k ℓ → Fin (ℓ + 1)}
    (hf : M.IsMyopicRule f) (x : SnfState k ℓ) :
    M.cost x (f x) = Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x) (M.cost x) :=
  le_antisymm (Finset.le_inf' _ _ fun _ ha ↦ hf.cost_le ha)
    (Finset.inf'_le (M.cost x) (hf.feasible x))

/-- Canonical myopic deterministic rule selecting a minimizer of `M.cost x` in `A(x)`. -/
noncomputable def myopicRule (x : SnfState k ℓ) : Fin (ℓ + 1) :=
  (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) (M.cost x)).choose

/-- Definitional equality for `SnfTransferModel.myopicRule`. -/
lemma myopicRule_def :
    M.myopicRule = fun x ↦
      (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) (M.cost x)).choose :=
  rfl

/-- `M.myopicRule` satisfies `M.IsMyopicRule`. -/
theorem isMyopicRule_myopicRule : M.IsMyopicRule M.myopicRule := by
  refine ⟨fun x ↦ ?_, fun x a ha ↦ ?_⟩
  · exact (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) (M.cost x)).choose_spec.1
  · have hspec := (Finset.exists_mem_eq_inf' (M.feasibleActions_nonempty x) (M.cost x)).choose_spec
    calc M.cost x (M.myopicRule x)
        = Finset.inf' (M.feasibleActions x) (M.feasibleActions_nonempty x) (M.cost x) :=
          hspec.2.symm
      _ ≤ M.cost x a := Finset.inf'_le (M.cost x) ha

/-- Existence of a myopic deterministic rule. -/
theorem exists_isMyopicRule : ∃ f : SnfState k ℓ → Fin (ℓ + 1), M.IsMyopicRule f :=
  ⟨M.myopicRule, M.isMyopicRule_myopicRule⟩

/-- Uniqueness of the myopic action at state `x` when readmission rates are pairwise distinct
on `M.feasibleActions x` (`r^j_i ≠ r^{j'}_i` for `j ≠ j'`). -/
lemma isMyopicRule_eq_of_injOn {f₁ f₂ : SnfState k ℓ → Fin (ℓ + 1)}
    (hf₁ : M.IsMyopicRule f₁) (hf₂ : M.IsMyopicRule f₂) {x : SnfState k ℓ}
    (hinj : Set.InjOn (M.cost x) (M.feasibleActions x)) : f₁ x = f₂ x := by
  refine hinj (hf₁.feasible x) (hf₂.feasible x) ?_
  exact le_antisymm (hf₁.cost_le (hf₂.feasible x)) (hf₂.cost_le (hf₁.feasible x))

/-- When a real SNF `j ∈ {1, ..., ℓ}` is allowed and available at `x` with cost strictly below
`r^0_i`, any myopic rule picks a real SNF `f x ≠ 0`. -/
lemma isMyopicRule_ne_zero_of_lt {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : M.IsMyopicRule f)
    {x : SnfState k ℓ} {j : Fin ℓ} (hj_mem : j.succ ∈ M.allowedSnfs x.1) (hj_avail : x.2 j.succ = 1)
    (hj_lt : M.readmissionRate x.1 j.succ < M.readmissionRate x.1 0) : f x ≠ 0 := by
  have hj_raw : j.succ ∈ M.rawFeasible x := Finset.mem_filter.mpr ⟨hj_mem, hj_avail⟩
  have hj_feas : j.succ ∈ M.feasibleActions x := by
    rw [M.feasibleActions_eq_rawFeasible ⟨j.succ, hj_raw⟩]
    exact hj_raw
  intro hf0
  have hle := hf.cost_le hj_feas
  rw [hf0, cost_apply, cost_apply] at hle
  linarith

/-! ### 2. Optimality of the Myopic Policy (`prop:1` and Second Remark, line 460) -/

/-- Under action-independent transition probabilities on `M.feasibleActions`, any myopic rule
attains `M.bellmanOp α v x` for every value function `v` and discount factor `α`. -/
theorem prop_1_bellman_of_kernel_indep (Q : SnfState k ℓ → SnfState k ℓ → ℝ)
    (hPQ : ∀ x : SnfState k ℓ, ∀ a ∈ M.feasibleActions x, ∀ x' : SnfState k ℓ,
      M.transitionKernel x a x' = Q x x')
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : M.IsMyopicRule f) (α : ℝ)
    (v : SnfState k ℓ → ℝ) (x : SnfState k ℓ) :
    M.cost x (f x) + α * ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * v x' =
      M.bellmanOp α v x := by
  rw [bellmanOp_apply]
  refine le_antisymm (Finset.le_inf' _ _ fun a ha ↦ ?_) (Finset.inf'_le _ (hf.feasible x))
  have hsum : ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * v x' =
      ∑ x' : SnfState k ℓ, M.transitionKernel x a x' * v x' := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [hPQ x (f x) (hf.feasible x) x', hPQ x a ha x']
  rw [hsum]
  linarith [hf.cost_le ha]

/-- Under action-independent transition probabilities on `M.feasibleActions`, any myopic rule
attains the minimum in any solution `(g, h)` of the ACOE. -/
theorem prop_1_acoe_of_kernel_indep (Q : SnfState k ℓ → SnfState k ℓ → ℝ)
    (hPQ : ∀ x : SnfState k ℓ, ∀ a ∈ M.feasibleActions x, ∀ x' : SnfState k ℓ,
      M.transitionKernel x a x' = Q x x')
    {g : ℝ} {h : SnfState k ℓ → ℝ}
    (hsol : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g h)
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : M.IsMyopicRule f) (x : SnfState k ℓ) :
    g + h x = M.cost x (f x) + ∑ x' : SnfState k ℓ, M.transitionKernel x (f x) x' * h x' := by
  have hbell := M.prop_1_bellman_of_kernel_indep Q hPQ hf 1 h x
  rw [bellmanOp_apply] at hbell
  simp_rw [one_mul] at hbell
  linarith [hsol x, hbell]

/-- Generalized action-independent optimality: if the feasible transition kernel
`M.transitionKernel x a x'` does not depend on the feasible action `a ∈ A(x)` (allowing arbitrary
non-product availability kernels), then every myopic rule `f` is optimal stage-by-stage, for every
discount factor `0 ≤ α < 1` (attaining `v_α`), and under both `liminf` and `limsup` long-run
average cost criteria over all feasible non-anticipating history-dependent policies. -/
theorem prop_1_of_kernel_indep (Q : SnfState k ℓ → SnfState k ℓ → ℝ)
    (hPQ : ∀ x : SnfState k ℓ, ∀ a ∈ M.feasibleActions x, ∀ x' : SnfState k ℓ,
      M.transitionKernel x a x' = Q x x')
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : M.IsMyopicRule f) :
    (∀ (t : ℕ) (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x ≤
            historyStageCost M.transitionKernel M.cost π t x) ∧
      (∀ (α : ℝ), 0 ≤ α → α < 1 →
        (∀ x : SnfState k ℓ,
          historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x =
            M.discountedOptValue α x) ∧
        (∀ (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
          IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
            historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x ≤
              historyDiscountedCost M.transitionKernel M.cost α π x)) ∧
      (∀ (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
          historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostInf M.transitionKernel M.cost π x ∧
          historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostSup M.transitionKernel M.cost π x) := by
  have hc_min : ∀ x : SnfState k ℓ, ∀ a ∈ M.feasibleActions x, M.cost x (f x) ≤ M.cost x a :=
    fun _ _ ha ↦ hf.cost_le ha
  refine ⟨fun t π hπ x ↦ ?_, fun α hα₀ hα₁ ↦ ?_, fun π hπ x ↦ ?_⟩
  · exact historyStageCost_le_of_transition_indep M.isFeasibleMDPKernel M.cost Q hPQ
      hf.feasible hc_min hπ t x
  · have hsuff := M.prop_dcoe_stationary_suff hα₀ hα₁ hf.feasible fun x ↦
      M.prop_1_bellman_of_kernel_indep Q hPQ hf α (M.discountedOptValue α) x
    exact ⟨hsuff.1, fun π hπ x ↦ historyDiscountedCost_le_of_transition_indep M.isFeasibleMDPKernel
      M.cost Q hPQ hf.feasible hc_min hα₀ hα₁ hπ x⟩
  · exact ⟨historyAvgCostInf_le_of_transition_indep M.isFeasibleMDPKernel M.cost Q hPQ
        hf.feasible hc_min hπ x,
      historyAvgCostSup_le_of_transition_indep M.isFeasibleMDPKernel M.cost Q hPQ
        hf.feasible hc_min hπ x⟩

/-- Action-independent myopic optimality on real SNFs: if `p^{a,j}_{s,s'} = p^j_{s,s'}` for all
`a : Fin (ℓ + 1)`, real SNFs `j : Fin ℓ`, and `s, s' : Fin 2`, then any myopic rule is globally
optimal under stagewise, discounted-cost, and average-cost criteria. -/
theorem prop_1_of_succ_indep (p : Fin ℓ → Fin 2 → Fin 2 → ℝ)
    (hp : ∀ (a : Fin (ℓ + 1)) (j : Fin ℓ) (s s' : Fin 2),
      M.snfTransition a j.succ s s' = p j s s')
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : M.IsMyopicRule f) :
    (∀ (t : ℕ) (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
          historyStageCost M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) t x ≤
            historyStageCost M.transitionKernel M.cost π t x) ∧
      (∀ (α : ℝ), 0 ≤ α → α < 1 →
        (∀ x : SnfState k ℓ,
          historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x =
            M.discountedOptValue α x) ∧
        (∀ (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
          IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
            historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x ≤
              historyDiscountedCost M.transitionKernel M.cost α π x)) ∧
      (∀ (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
          historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostInf M.transitionKernel M.cost π x ∧
          historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostSup M.transitionKernel M.cost π x) := by
  let Q : SnfState k ℓ → SnfState k ℓ → ℝ := fun x x' ↦
    if x'.2 0 = 1 then M.dischargeProb x'.1 * ∏ j : Fin ℓ, p j (x.2 j.succ) (x'.2 j.succ)
    else 0
  refine M.prop_1_of_kernel_indep Q (fun x a _ x' ↦ ?_) hf
  dsimp only [Q]
  split_ifs with hx'
  · rw [M.transitionKernel_of_snd_one hx']
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ hp a j (x.2 j.succ) (x'.2 j.succ)
  · have hy0 : x'.2 0 = 0 := by
      have hne : (x'.2 0).val ≠ 1 := fun h ↦ hx' (Fin.ext h)
      have hlt := (x'.2 0).isLt
      exact Fin.ext (by change (x'.2 0).val = 0; omega)
    exact M.transitionKernel_of_snd_zero hy0

/-- Action-independent myopic optimality: if `p^{a,j}_{s,s'} = p^j_{s,s'}` for all `a, j, s, s'`,
then every myopic rule `f` is optimal under both the `α`-discounted cost criterion (`0 ≤ α < 1`)
and the long-run average cost criterion (`liminf` and `limsup` over all feasible history-dependent
policies). -/
theorem prop_1 (p : Fin (ℓ + 1) → Fin 2 → Fin 2 → ℝ)
    (hp : ∀ (a j : Fin (ℓ + 1)) (s s' : Fin 2), M.snfTransition a j s s' = p j s s')
    {f : SnfState k ℓ → Fin (ℓ + 1)} (hf : M.IsMyopicRule f) :
    (∀ (α : ℝ), 0 ≤ α → α < 1 →
        (∀ x : SnfState k ℓ,
          historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x =
            M.discountedOptValue α x) ∧
        (∀ (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
          IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
            historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) x ≤
              historyDiscountedCost M.transitionKernel M.cost α π x)) ∧
      (∀ (π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1))),
        IsFeasibleHistoryPolicy M.feasibleActions π → ∀ x : SnfState k ℓ,
          historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostInf M.transitionKernel M.cost π x ∧
          historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) x ≤
            historyAvgCostSup M.transitionKernel M.cost π x) :=
  let h := M.prop_1_of_succ_indep (fun j s s' ↦ p j.succ s s')
    (fun a j s s' ↦ hp a j.succ s s') hf
  ⟨h.2.1, h.2.2⟩

/-! ### 3. Threshold-Type Optimal Policy (Proposition `prop:3`) -/

/-- Summing the product of real-SNF transition probabilities over all `s'' ∈ {0, 1}^ℓ` yields `1`.
-/
lemma snf_prod_sum_eq_one (a : Fin (ℓ + 1)) (s : Fin ℓ → Fin 2) :
    ∑ s'' : Fin ℓ → Fin 2, ∏ j : Fin ℓ, M.snfTransition a j.succ (s j) (s'' j) = 1 := by
  rw [← Fintype.prod_sum (fun j s' ↦ M.snfTransition a j.succ (s j) s')]
  exact Finset.prod_eq_one fun j _ ↦ M.snfTransition_sum_eq_one a j.succ (s j)

/-- Summing the second-order product-transition difference inequality across all next SNF
availability vectors `s'' : Fin ℓ → Fin 2` yields `0 ≤ 0`, forcing pointwise equality for every
`s''`. -/
theorem snf_prod_diff_eq_of_le (aStar a' : Fin (ℓ + 1)) (s s' : Fin ℓ → Fin 2)
    (hass : ∀ s'' : Fin ℓ → Fin 2,
      ∏ j : Fin ℓ, M.snfTransition aStar j.succ (s' j) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (s' j) (s'' j) ≤
        ∏ j : Fin ℓ, M.snfTransition aStar j.succ (s j) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (s j) (s'' j)) :
    ∀ s'' : Fin ℓ → Fin 2,
      ∏ j : Fin ℓ, M.snfTransition aStar j.succ (s' j) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (s' j) (s'' j) =
        ∏ j : Fin ℓ, M.snfTransition aStar j.succ (s j) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (s j) (s'' j) := by
  let lhs : (Fin ℓ → Fin 2) → ℝ := fun s'' ↦
    ∏ j : Fin ℓ, M.snfTransition aStar j.succ (s' j) (s'' j) -
      ∏ j : Fin ℓ, M.snfTransition a' j.succ (s' j) (s'' j)
  let rhs : (Fin ℓ → Fin 2) → ℝ := fun s'' ↦
    ∏ j : Fin ℓ, M.snfTransition aStar j.succ (s j) (s'' j) -
      ∏ j : Fin ℓ, M.snfTransition a' j.succ (s j) (s'' j)
  have hdiff_nn : ∀ s'' : Fin ℓ → Fin 2, 0 ≤ rhs s'' - lhs s'' :=
    fun s'' ↦ sub_nonneg.mpr (hass s'')
  have hsum_zero : ∑ s'' : Fin ℓ → Fin 2, (rhs s'' - lhs s'') = 0 := by
    rw [Finset.sum_sub_distrib]
    dsimp only [rhs, lhs]
    simp_rw [Finset.sum_sub_distrib, M.snf_prod_sum_eq_one]
    ring
  have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun s'' _ ↦ hdiff_nn s'').mp hsum_zero
  intro s''
  exact (sub_eq_zero.mp (hpt s'' (Finset.mem_univ s''))).symm

/-- Whenever `x'` has the same patient type as `x`, coordinatewise `≤` availability (`s' ≤ s`),
and `s'_{a^*} = s_{a^*}`, every `a* ∈ A(x)` stays feasible at `x'` and `A(x') ⊆ A(x)`. -/
lemma feasibleActions_subset_of_le {x x' : SnfState k ℓ} {aStar : Fin (ℓ + 1)}
    (hi : x'.1 = x.1) (hle : ∀ j : Fin (ℓ + 1), x'.2 j ≤ x.2 j) (heq : x'.2 aStar = x.2 aStar)
    (haStar : aStar ∈ M.feasibleActions x) :
    aStar ∈ M.feasibleActions x' ∧ M.feasibleActions x' ⊆ M.feasibleActions x := by
  have hraw_sub : M.rawFeasible x' ⊆ M.rawFeasible x := by
    intro a ha
    obtain ⟨ha_all, ha_avail⟩ := M.mem_rawFeasible.mp ha
    refine M.mem_rawFeasible.mpr ⟨hi ▸ ha_all, ?_⟩
    have hle_a := hle a
    have hlt := (x.2 a).isLt
    rw [ha_avail] at hle_a
    exact Fin.ext (by change (x.2 a).val = 1; have : (1 : Fin 2).val = 1 := rfl; omega)
  by_cases hne : (M.rawFeasible x).Nonempty
  · rw [M.feasibleActions_eq_rawFeasible hne] at haStar ⊢
    obtain ⟨ha_all, ha_avail⟩ := M.mem_rawFeasible.mp haStar
    have haStar' : aStar ∈ M.rawFeasible x' :=
      M.mem_rawFeasible.mpr ⟨hi.symm ▸ ha_all, heq.trans ha_avail⟩
    rw [M.feasibleActions_eq_rawFeasible ⟨aStar, haStar'⟩]
    exact ⟨haStar', hraw_sub⟩
  · have hne' : ¬ (M.rawFeasible x').Nonempty := fun ⟨a, ha⟩ ↦ hne ⟨a, hraw_sub ha⟩
    rw [M.feasibleActions_eq_singleton_zero hne] at haStar ⊢
    rw [M.feasibleActions_eq_singleton_zero hne']
    exact ⟨haStar, Finset.Subset.rfl⟩

private lemma transition_diff_eq_of_assProp3 {x x' : SnfState k ℓ} {aStar a' : Fin (ℓ + 1)}
    (hass : ∀ s'' : Fin ℓ → Fin 2,
      ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x'.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x'.2 j.succ) (s'' j) ≤
        ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x.2 j.succ) (s'' j))
    (v : SnfState k ℓ → ℝ) :
    ∑ z : SnfState k ℓ, M.transitionKernel x' aStar z * v z -
        ∑ z : SnfState k ℓ, M.transitionKernel x' a' z * v z =
      ∑ z : SnfState k ℓ, M.transitionKernel x aStar z * v z -
        ∑ z : SnfState k ℓ, M.transitionKernel x a' z * v z := by
  have heq := M.snf_prod_diff_eq_of_le aStar a' (fun j ↦ x.2 j.succ) (fun j ↦ x'.2 j.succ) hass
  have hexp (y : SnfState k ℓ) (a : Fin (ℓ + 1)) :
      ∑ z : SnfState k ℓ, M.transitionKernel y a z * v z =
        ∑ zr : ReachableState k ℓ,
          M.dischargeProb zr.1 *
            (∏ j : Fin ℓ, M.snfTransition a j.succ (y.2 j.succ) (zr.2 j)) *
            v (toSnfState zr) := by
    have hsplit : ∑ z : SnfState k ℓ, M.transitionKernel y a z * v z =
        ∑ z ∈ Finset.univ.filter (fun z : SnfState k ℓ ↦ z.2 0 = 1),
          M.transitionKernel y a z * v z := by
      symm
      refine Finset.sum_filter_of_ne fun z _ hz ↦ ?_
      by_contra hz1
      have hz0 : z.2 0 = 0 := by
        have hlt := (z.2 0).isLt
        have hne : (z.2 0).val ≠ 1 := fun h ↦ hz1 (Fin.ext h)
        exact Fin.ext (by change (z.2 0).val = 0; omega)
      exact hz (by rw [M.transitionKernel_of_snd_zero hz0, zero_mul])
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun (zr : ReachableState k ℓ) _ ↦ toSnfState zr) ?_ ?_ ?_ ?_
    · intro zr _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro zr₁ _ zr₂ _ h; exact toSnfState_injective h
    · intro z hz
      exact ⟨ofSnfState z, Finset.mem_univ _,
        toSnfState_ofSnfState (Finset.mem_filter.mp hz).2⟩
    · intro zr _
      have hk := M.transitionKernel_of_snd_one (x := y) (a := a) (x' := toSnfState zr)
        (toSnfState_snd_zero zr)
      simp only [toSnfState_fst, toSnfState_snd_succ] at hk
      rw [hk]
  rw [hexp x' aStar, hexp x' a', hexp x aStar, hexp x a',
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun zr _ ↦ ?_
  have hzr := heq zr.2
  calc M.dischargeProb zr.1 * (∏ j : Fin ℓ, M.snfTransition aStar j.succ (x'.2 j.succ) (zr.2 j)) *
          v (toSnfState zr) -
        M.dischargeProb zr.1 * (∏ j : Fin ℓ, M.snfTransition a' j.succ (x'.2 j.succ) (zr.2 j)) *
          v (toSnfState zr)
      = M.dischargeProb zr.1 * v (toSnfState zr) *
          (∏ j : Fin ℓ, M.snfTransition aStar j.succ (x'.2 j.succ) (zr.2 j) -
            ∏ j : Fin ℓ, M.snfTransition a' j.succ (x'.2 j.succ) (zr.2 j)) := by ring
    _ = M.dischargeProb zr.1 * v (toSnfState zr) *
          (∏ j : Fin ℓ, M.snfTransition aStar j.succ (x.2 j.succ) (zr.2 j) -
            ∏ j : Fin ℓ, M.snfTransition a' j.succ (x.2 j.succ) (zr.2 j)) := by rw [hzr]
    _ = _ := by ring

/-- Threshold action persistence for an arbitrary Bellman evaluation: for any value function `v`
and `α : ℝ`, if `a* ∈ A(x)` attains `bellmanOp α v x` and the second-order product-transition
difference inequality holds at `x' ≤ x` with `x'.1 = x.1` and `x'.2 a* = x.2 a*`, then
`a* ∈ A(x')` attains `bellmanOp α v x'`. -/
theorem prop_3_bellman {x x' : SnfState k ℓ} {aStar : Fin (ℓ + 1)}
    (hi : x'.1 = x.1) (hle : ∀ j : Fin (ℓ + 1), x'.2 j ≤ x.2 j) (heq : x'.2 aStar = x.2 aStar)
    (haStar : aStar ∈ M.feasibleActions x)
    (hass : ∀ a' ∈ M.feasibleActions x', ∀ s'' : Fin ℓ → Fin 2,
      ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x'.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x'.2 j.succ) (s'' j) ≤
        ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x.2 j.succ) (s'' j))
    (α : ℝ) (v : SnfState k ℓ → ℝ)
    (hopt : M.cost x aStar + α * ∑ z : SnfState k ℓ, M.transitionKernel x aStar z * v z =
      M.bellmanOp α v x) :
    aStar ∈ M.feasibleActions x' ∧
      M.cost x' aStar + α * ∑ z : SnfState k ℓ, M.transitionKernel x' aStar z * v z =
        M.bellmanOp α v x' := by
  obtain ⟨haStar', hsub⟩ := M.feasibleActions_subset_of_le hi hle heq haStar
  refine ⟨haStar', ?_⟩
  rw [bellmanOp_apply]
  refine le_antisymm (Finset.le_inf' _ _ fun a' ha' ↦ ?_) (Finset.inf'_le _ haStar')
  have hdiff := M.transition_diff_eq_of_assProp3 (hass a' ha') v
  have hle_x : M.cost x aStar + α * ∑ z : SnfState k ℓ, M.transitionKernel x aStar z * v z ≤
      M.cost x a' + α * ∑ z : SnfState k ℓ, M.transitionKernel x a' z * v z := by
    rw [hopt, bellmanOp_apply]
    exact Finset.inf'_le _ (hsub ha')
  have hc1 : M.cost x' aStar = M.cost x aStar := by simp [cost_apply, hi]
  have hc2 : M.cost x' a' = M.cost x a' := by simp [cost_apply, hi]
  have hmul : α * ∑ z : SnfState k ℓ, M.transitionKernel x' aStar z * v z -
      α * ∑ z : SnfState k ℓ, M.transitionKernel x' a' z * v z =
      α * ∑ z : SnfState k ℓ, M.transitionKernel x aStar z * v z -
      α * ∑ z : SnfState k ℓ, M.transitionKernel x a' z * v z := by
    rw [← mul_sub, hdiff, mul_sub]
  linarith [hle_x, hmul, hc1, hc2]

/-- Threshold action persistence under the discounted-cost criterion: under the second-order
product-transition difference inequality, if it is `α`-discounted optimal (`0 ≤ α < 1`) to
allocate patient type `i` to `a*` in state `x`, then `a*` attains optimality in `x'` and there
exists an `α`-discounted optimal stationary deterministic rule `f` across all feasible
non-anticipating policies choosing `f x = a*` and `f x' = a*`. -/
theorem prop_3_dcoe {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {x x' : SnfState k ℓ} {aStar : Fin (ℓ + 1)}
    (hi : x'.1 = x.1) (hle : ∀ j : Fin (ℓ + 1), x'.2 j ≤ x.2 j) (heq : x'.2 aStar = x.2 aStar)
    (haStar : aStar ∈ M.feasibleActions x)
    (hass : ∀ a' ∈ M.feasibleActions x', ∀ s'' : Fin ℓ → Fin 2,
      ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x'.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x'.2 j.succ) (s'' j) ≤
        ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x.2 j.succ) (s'' j))
    (hopt : M.cost x aStar + α * ∑ z : SnfState k ℓ,
        M.transitionKernel x aStar z * M.discountedOptValue α z =
      M.bellmanOp α (M.discountedOptValue α) x) :
    aStar ∈ M.feasibleActions x' ∧
      (M.cost x' aStar + α * ∑ z : SnfState k ℓ,
          M.transitionKernel x' aStar z * M.discountedOptValue α z =
        M.bellmanOp α (M.discountedOptValue α) x') ∧
      ∃ f : SnfState k ℓ → Fin (ℓ + 1), IsFeasibleRule M.feasibleActions f ∧
        f x = aStar ∧ f x' = aStar ∧
        (∀ π : MdpHistoryPolicy (SnfState k ℓ) (Fin (ℓ + 1)),
          IsFeasibleHistoryPolicy M.feasibleActions π → ∀ y : SnfState k ℓ,
            historyDiscountedCost M.transitionKernel M.cost α (MdpHistoryPolicy.ofRule f) y ≤
              historyDiscountedCost M.transitionKernel M.cost α π y) := by
  classical
  obtain ⟨haStar', hopt'⟩ := M.prop_3_bellman hi hle heq haStar hass α (M.discountedOptValue α) hopt
  let g0 := feasibleGreedyRule M.transitionKernel M.cost M.feasibleActions
    M.feasibleActions_nonempty α (M.discountedOptValue α)
  let f : SnfState k ℓ → Fin (ℓ + 1) := fun y ↦ if y = x ∨ y = x' then aStar else g0 y
  have hf : IsFeasibleRule M.feasibleActions f := fun y ↦ by
    dsimp only [f]
    split_ifs with hy
    · rcases hy with rfl | rfl <;> assumption
    · exact isFeasibleRule_feasibleGreedyRule _ _ _ _ _ _ y
  have hf_min : ∀ y : SnfState k ℓ, M.cost y (f y) + α * ∑ z : SnfState k ℓ,
      M.transitionKernel y (f y) z * M.discountedOptValue α z =
      M.bellmanOp α (M.discountedOptValue α) y := fun y ↦ by
    dsimp only [f]
    split_ifs with hy
    · rcases hy with rfl | rfl <;> assumption
    · exact feasibleGreedyRule_spec _ _ _ _ _ _ y
  refine ⟨haStar', hopt', f, hf, by simp [f], by simp [f],
    (M.prop_dcoe_stationary_suff hα₀ hα₁ hf hf_min).2⟩

/-- Threshold action persistence under the average-cost criterion: given any ACOE solution
`(g, h)`, if `a* ∈ A(x)` attains the ACOE minimum at `x` and the second-order product-transition
difference inequality holds at `x' ≤ x` with `x'.1 = x.1` and `x'.2 a* = x.2 a*`, then
`a* ∈ A(x')` attains the ACOE minimum at `x'` and there exists an average-cost optimal stationary
deterministic rule `f` with `f x = a*` and `f x' = a*`. -/
theorem prop_3_acoe {g : ℝ} {h : SnfState k ℓ → ℝ}
    (hsol : IsFeasibleAvgBellmanSol M.transitionKernel M.cost M.feasibleActions
      M.feasibleActions_nonempty g h)
    {x x' : SnfState k ℓ} {aStar : Fin (ℓ + 1)}
    (hi : x'.1 = x.1) (hle : ∀ j : Fin (ℓ + 1), x'.2 j ≤ x.2 j) (heq : x'.2 aStar = x.2 aStar)
    (haStar : aStar ∈ M.feasibleActions x)
    (hass : ∀ a' ∈ M.feasibleActions x', ∀ s'' : Fin ℓ → Fin 2,
      ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x'.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x'.2 j.succ) (s'' j) ≤
        ∏ j : Fin ℓ, M.snfTransition aStar j.succ (x.2 j.succ) (s'' j) -
          ∏ j : Fin ℓ, M.snfTransition a' j.succ (x.2 j.succ) (s'' j))
    (hopt : g + h x = M.cost x aStar + ∑ z : SnfState k ℓ, M.transitionKernel x aStar z * h z) :
    aStar ∈ M.feasibleActions x' ∧
      (g + h x' = M.cost x' aStar + ∑ z : SnfState k ℓ, M.transitionKernel x' aStar z * h z) ∧
      ∃ f : SnfState k ℓ → Fin (ℓ + 1), IsFeasibleRule M.feasibleActions f ∧
        f x = aStar ∧ f x' = aStar ∧
        (∀ y : SnfState k ℓ,
          historyAvgCostInf M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) y = g ∧
          historyAvgCostSup M.transitionKernel M.cost (MdpHistoryPolicy.ofRule f) y = g) := by
  classical
  have hopt1 : M.cost x aStar + 1 * ∑ z : SnfState k ℓ, M.transitionKernel x aStar z * h z =
      M.bellmanOp 1 h x := by
    rw [one_mul, bellmanOp_apply]
    simp_rw [one_mul]
    exact hopt.symm.trans (hsol x)
  obtain ⟨haStar', hopt1'⟩ := M.prop_3_bellman hi hle heq haStar hass 1 h hopt1
  have hopt' : g + h x' =
      M.cost x' aStar + ∑ z : SnfState k ℓ, M.transitionKernel x' aStar z * h z := by
    rw [one_mul, bellmanOp_apply] at hopt1'
    simp_rw [one_mul] at hopt1'
    exact (hsol x').trans hopt1'.symm
  let g0 := feasibleGreedyRule M.transitionKernel M.cost M.feasibleActions
    M.feasibleActions_nonempty 1 h
  let f : SnfState k ℓ → Fin (ℓ + 1) := fun y ↦ if y = x ∨ y = x' then aStar else g0 y
  have hf : IsFeasibleRule M.feasibleActions f := fun y ↦ by
    dsimp only [f]
    split_ifs with hy
    · rcases hy with rfl | rfl <;> assumption
    · exact isFeasibleRule_feasibleGreedyRule _ _ _ _ _ _ y
  have hf_min : ∀ y : SnfState k ℓ,
      g + h y = M.cost y (f y) + ∑ z : SnfState k ℓ, M.transitionKernel y (f y) z * h z := by
    intro y
    dsimp only [f]
    split_ifs with hy
    · rcases hy with rfl | rfl <;> assumption
    · have hspec := feasibleGreedyRule_spec M.transitionKernel M.cost M.feasibleActions
        M.feasibleActions_nonempty 1 h y
      rw [one_mul, feasibleBellmanOp_apply] at hspec
      simp_rw [one_mul] at hspec
      exact (hsol y).trans hspec.symm
  exact ⟨haStar', hopt', f, hf, by simp [f], by simp [f],
    M.prop_acoe_stationary_suff hsol hf hf_min⟩

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness for Proposition `prop:3` -/

private def prop3WitnessAllowed : Fin 2 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {1, 2, 3}

private noncomputable def prop3WitnessRate : Fin 2 → Fin 4 → ℝ
  | 0, _ => 0
  | 1, 0 => 20
  | 1, 1 => 1
  | 1, 2 => 9 / 10
  | 1, 3 => 5

private noncomputable def prop3WitnessSnfTrans : Fin 4 → Fin 4 → Fin 2 → Fin 2 → ℝ
  | _, 0, _, s' => if s' = 1 then 1 else 0
  | 1, 1, 0, _ => 1 / 2
  | 1, 1, 1, s' => if s' = 0 then 9 / 10 else 1 / 10
  | 1, 2, _, s' => if s' = 0 then 1 / 10 else 9 / 10
  | 1, 3, _, s' => if s' = 0 then 1 / 4 else 3 / 4
  | 2, 1, 0, s' => if s' = 0 then 1 / 10 else 9 / 10
  | 2, 1, 1, _ => 1 / 2
  | 2, 2, 0, _ => 1 / 2
  | 2, 2, 1, s' => if s' = 0 then 9 / 10 else 1 / 10
  | 2, 3, _, s' => if s' = 0 then 3 / 4 else 1 / 4
  | _, _, _, _ => 1 / 2

private noncomputable def prop3WitnessModel : SnfTransferModel 1 3 where
  dischargeProb := fun _ ↦ 1 / 2
  allowedSnfs := prop3WitnessAllowed
  readmissionRate := prop3WitnessRate
  snfTransition := prop3WitnessSnfTrans
  dischargeProb_nonneg := fun _ ↦ by norm_num
  dischargeProb_pos_of_ne_zero := fun _ _ ↦ by norm_num
  dischargeProb_lt_one_of_ne_zero := fun _ _ ↦ by norm_num
  sum_dischargeProb := by norm_num [Fin.sum_univ_two]
  zero_mem_allowedSnfs_zero := by simp [prop3WitnessAllowed]
  readmissionRate_zero_zero := by simp [prop3WitnessRate]
  snfTransition_nonneg := fun a j s s' ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;> fin_cases s' <;>
      norm_num [prop3WitnessSnfTrans]
  snfTransition_sum_eq_one := fun a j s ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;>
      norm_num [Fin.sum_univ_two, prop3WitnessSnfTrans]
  snfTransition_zero_one := fun a s ↦ by
    fin_cases a <;> fin_cases s <;> norm_num [prop3WitnessSnfTrans]

private noncomputable def prop3WitnessVal (x : SnfState 1 3) : ℝ :=
  if x.1 = 0 then 133123 / 20592
  else if x.2 1 = 1 then 405563 / 61776
  else if x.2 2 = 1 then 413519 / 61776
  else if x.2 3 = 1 then 236083 / 20592
  else 544963 / 20592

private lemma prop3Witness_bellman_expand (x : SnfState 1 3) (a : Fin 4) :
    prop3WitnessModel.cost x a + (4 / 5 : ℝ) *
      ∑ z : SnfState 1 3, prop3WitnessModel.transitionKernel x a z * prop3WitnessVal z =
      prop3WitnessRate x.1 a + (4 / 5 : ℝ) * ∑ i2 : Fin 2, (1 / 2 : ℝ) *
        ∑ s1 : Fin 2, prop3WitnessSnfTrans a 1 (x.2 1) s1 *
        ∑ s2 : Fin 2, prop3WitnessSnfTrans a 2 (x.2 2) s2 *
        ∑ s3 : Fin 2, prop3WitnessSnfTrans a 3 (x.2 3) s3 *
          prop3WitnessVal (i2, Fin.cons 1 (![s1, s2, s3] : Fin 3 → Fin 2)) := by
  have hr : ∀ y : SnfState 1 3,
      prop3WitnessModel.cost y a + (4 / 5 : ℝ) * ∑ z : ReachableState 1 3,
          prop3WitnessModel.dischargeProb z.1 *
            (∏ j : Fin 3, prop3WitnessModel.snfTransition a j.succ (y.2 j.succ) (z.2 j)) *
            prop3WitnessVal (toSnfState z) =
        prop3WitnessRate y.1 a + (4 / 5 : ℝ) * ∑ i2 : Fin 2, (1 / 2 : ℝ) *
          ∑ s1 : Fin 2, prop3WitnessSnfTrans a 1 (y.2 1) s1 *
          ∑ s2 : Fin 2, prop3WitnessSnfTrans a 2 (y.2 2) s2 *
          ∑ s3 : Fin 2, prop3WitnessSnfTrans a 3 (y.2 3) s3 *
            prop3WitnessVal (i2, Fin.cons 1 (![s1, s2, s3] : Fin 3 → Fin 2)) := by
    intro y
    congr 2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i2 _ ↦ ?_
    have heq : ∑ s : Fin 3 → Fin 2,
          prop3WitnessModel.dischargeProb i2 *
            (∏ j : Fin 3, prop3WitnessModel.snfTransition a j.succ (y.2 j.succ) (s j)) *
            prop3WitnessVal (toSnfState (i2, s)) =
        (1 / 2 : ℝ) * ∑ s1 : Fin 2, ∑ s2 : Fin 2, ∑ s3 : Fin 2,
          prop3WitnessSnfTrans a 1 (y.2 1) s1 * prop3WitnessSnfTrans a 2 (y.2 2) s2 *
            prop3WitnessSnfTrans a 3 (y.2 3) s3 *
            prop3WitnessVal (i2, Fin.cons 1 (![s1, s2, s3] : Fin 3 → Fin 2)) := by
      have hbij : ∑ s : Fin 3 → Fin 2,
            prop3WitnessModel.dischargeProb i2 *
              (∏ j : Fin 3, prop3WitnessModel.snfTransition a j.succ (y.2 j.succ) (s j)) *
              prop3WitnessVal (toSnfState (i2, s)) =
          ∑ t : Fin 2 × Fin 2 × Fin 2,
            (1 / 2 : ℝ) * (prop3WitnessSnfTrans a 1 (y.2 1) t.1 *
              prop3WitnessSnfTrans a 2 (y.2 2) t.2.1 *
              prop3WitnessSnfTrans a 3 (y.2 3) t.2.2) *
              prop3WitnessVal (i2, Fin.cons 1 (![t.1, t.2.1, t.2.2] : Fin 3 → Fin 2)) := by
        refine Finset.sum_bij (fun s _ ↦ (s 0, s 1, s 2)) (fun _ _ ↦ Finset.mem_univ _)
          ?_ ?_ ?_
        · intro s₁ _ s₂ _ h
          funext j
          fin_cases j
          · exact congrArg Prod.fst h
          · exact congrArg (fun p ↦ p.2.1) h
          · exact congrArg (fun p ↦ p.2.2) h
        · intro t _
          refine ⟨(![t.1, t.2.1, t.2.2] : Fin 3 → Fin 2), Finset.mem_univ _, rfl⟩
        · intro s _
          rw [Fin.prod_univ_three]
          dsimp only [prop3WitnessModel]
          have hst : toSnfState (i2, s) =
              ((i2, Fin.cons (1 : Fin 2) (![s 0, s 1, s 2] : Fin 3 → Fin 2)) : SnfState 1 3) := by
            refine Prod.ext (toSnfState_fst _) (funext fun j ↦ ?_)
            refine Fin.cases (by simp) (fun j' ↦ ?_) j
            rw [toSnfState_snd_succ]
            fin_cases j' <;> rfl
          rw [hst]
          rfl
      rw [hbij]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s2 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s3 _ ↦ by ring
    rw [heq]
    congr 1
    refine Finset.sum_congr rfl fun s1 _ ↦ ?_
    calc ∑ s2 : Fin 2, ∑ s3 : Fin 2,
            prop3WitnessSnfTrans a 1 (y.2 1) s1 * prop3WitnessSnfTrans a 2 (y.2 2) s2 *
              prop3WitnessSnfTrans a 3 (y.2 3) s3 *
              prop3WitnessVal (i2, Fin.cons 1 (![s1, s2, s3] : Fin 3 → Fin 2))
        = ∑ s2 : Fin 2, prop3WitnessSnfTrans a 1 (y.2 1) s1 *
            (prop3WitnessSnfTrans a 2 (y.2 2) s2 * ∑ s3 : Fin 2,
              prop3WitnessSnfTrans a 3 (y.2 3) s3 *
                prop3WitnessVal (i2, Fin.cons 1 (![s1, s2, s3] : Fin 3 → Fin 2))) := by
          refine Finset.sum_congr rfl fun s2 _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s3 _ ↦ by ring
      _ = prop3WitnessSnfTrans a 1 (y.2 1) s1 * ∑ s2 : Fin 2,
            prop3WitnessSnfTrans a 2 (y.2 2) s2 * ∑ s3 : Fin 2,
              prop3WitnessSnfTrans a 3 (y.2 3) s3 *
                prop3WitnessVal (i2, Fin.cons 1 (![s1, s2, s3] : Fin 3 → Fin 2)) := by
          rw [← Finset.mul_sum]
  have hsum_reach :
      ∑ z : SnfState 1 3, prop3WitnessModel.transitionKernel x a z * prop3WitnessVal z =
        ∑ z : ReachableState 1 3, prop3WitnessModel.dischargeProb z.1 *
          (∏ j : Fin 3, prop3WitnessModel.snfTransition a j.succ (x.2 j.succ) (z.2 j)) *
          prop3WitnessVal (toSnfState z) := by
    have hsplit : ∑ z : SnfState 1 3, prop3WitnessModel.transitionKernel x a z * prop3WitnessVal z =
        ∑ z ∈ Finset.univ.filter (fun z : SnfState 1 3 ↦ z.2 0 = 1),
          prop3WitnessModel.transitionKernel x a z * prop3WitnessVal z := by
      symm
      refine Finset.sum_filter_of_ne fun z _ hz ↦ ?_
      by_contra hz1
      have hz0 : z.2 0 = 0 := by
        have hlt := (z.2 0).isLt
        have hne : (z.2 0).val ≠ 1 := fun h ↦ hz1 (Fin.ext h)
        exact Fin.ext (by change (z.2 0).val = 0; omega)
      exact hz (by rw [prop3WitnessModel.transitionKernel_of_snd_zero hz0, zero_mul])
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun (zr : ReachableState 1 3) _ ↦ toSnfState zr)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ toSnfState_injective h)
      (fun z hz ↦ ⟨ofSnfState z, Finset.mem_univ _,
        toSnfState_ofSnfState (Finset.mem_filter.mp hz).2⟩)
      (fun zr _ ↦ ?_)
    have hk := prop3WitnessModel.transitionKernel_of_snd_one (x := x) (a := a)
      (x' := toSnfState zr) (toSnfState_snd_zero zr)
    simp only [toSnfState_fst, toSnfState_snd_succ] at hk
    rw [hk]
  rw [hsum_reach]
  exact hr x

private lemma prop3Witness_feasible_zero (s : Fin 4 → Fin 2) :
    prop3WitnessModel.feasibleActions (0, s) = {0} := by
  rw [feasibleActions_def]
  split_ifs with h
  · ext a
    rw [mem_rawFeasible, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, _⟩
      simpa [prop3WitnessModel, prop3WitnessAllowed] using ha
    · rintro rfl
      obtain ⟨b, hb⟩ := h
      rw [mem_rawFeasible] at hb
      have hb0 : b = 0 := by
        simpa [prop3WitnessModel, prop3WitnessAllowed] using hb.1
      subst hb0
      exact ⟨by simp [prop3WitnessModel, prop3WitnessAllowed], hb.2⟩
  · rfl

private lemma prop3Witness_mem_feasible_one (s : Fin 4 → Fin 2) (a : Fin 4) :
    a ∈ prop3WitnessModel.feasibleActions (1, s) ↔
      if s 1 = 1 ∨ s 2 = 1 ∨ s 3 = 1 then (a ≠ 0 ∧ s a = 1) else a = 0 := by
  have hraw : ∀ b : Fin 4,
      b ∈ prop3WitnessModel.rawFeasible (1, s) ↔ (b ≠ 0 ∧ s b = 1) := by
    intro b
    rw [mem_rawFeasible]
    change b ∈ prop3WitnessAllowed 1 ∧ s b = 1 ↔ b ≠ 0 ∧ s b = 1
    constructor
    · rintro ⟨hb, hs⟩
      refine ⟨?_, hs⟩
      fin_cases b <;> simp [prop3WitnessAllowed] at hb ⊢
    · rintro ⟨hb, hs⟩
      refine ⟨?_, hs⟩
      fin_cases b <;> simp [prop3WitnessAllowed] at hb ⊢
  have hne : (prop3WitnessModel.rawFeasible (1, s)).Nonempty ↔
      (s 1 = 1 ∨ s 2 = 1 ∨ s 3 = 1) := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨hb0, hbs⟩ := (hraw b).mp hb
      fin_cases b
      · exact (hb0 rfl).elim
      · exact Or.inl hbs
      · exact Or.inr (Or.inl hbs)
      · exact Or.inr (Or.inr hbs)
    · rintro (h1 | h2 | h3)
      · exact ⟨1, (hraw 1).mpr ⟨by decide, h1⟩⟩
      · exact ⟨2, (hraw 2).mpr ⟨by decide, h2⟩⟩
      · exact ⟨3, (hraw 3).mpr ⟨by decide, h3⟩⟩
  by_cases hcond : s 1 = 1 ∨ s 2 = 1 ∨ s 3 = 1
  · have hne' := hne.mpr hcond
    rw [prop3WitnessModel.feasibleActions_eq_rawFeasible hne', hraw a]
    simp [hcond]
  · have hne' : ¬ (prop3WitnessModel.rawFeasible (1, s)).Nonempty :=
      fun h ↦ hcond (hne.mp h)
    rw [prop3WitnessModel.feasibleActions_eq_singleton_zero hne', Finset.mem_singleton]
    simp [hcond]

private lemma prop3Witness_val_fixedPt :
    prop3WitnessModel.bellmanOp (4 / 5) prop3WitnessVal = prop3WitnessVal := by
  ext x
  rcases x with ⟨i, s⟩
  have hs : s = Fin.cons (s 0) (![s 1, s 2, s 3] : Fin 3 → Fin 2) := by
    funext j; fin_cases j <;> rfl
  rw [hs]
  generalize s 0 = s0, s 1 = s1, s 2 = s2, s 3 = s3
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [bellmanOp_apply]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
    · have h0 : (0 : Fin 4) ∈
          prop3WitnessModel.feasibleActions (0, Fin.cons s0 (![s1, s2, s3] : Fin 3 → Fin 2)) := by
        rw [prop3Witness_feasible_zero]
        exact Finset.mem_singleton_self 0
      refine (Finset.inf'_le _ h0).trans_eq ?_
      rw [prop3Witness_bellman_expand]
      fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
        norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · rw [prop3Witness_feasible_zero, Finset.mem_singleton] at ha
      subst ha
      rw [prop3Witness_bellman_expand]
      fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
        norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
  · rw [bellmanOp_apply]
    fin_cases s1 <;> fin_cases s2 <;> fin_cases s3
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((prop3Witness_mem_feasible_one _ 0).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        have ha0 : a = 0 := by simpa using ha
        subst ha0
        rw [prop3Witness_bellman_expand]
        norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _
            ((prop3Witness_mem_feasible_one _ 3).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        fin_cases a <;> simp at ha
        rw [prop3Witness_bellman_expand]
        norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _
            ((prop3Witness_mem_feasible_one _ 2).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        fin_cases a <;> simp at ha
        rw [prop3Witness_bellman_expand]
        norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _
            ((prop3Witness_mem_feasible_one _ 2).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        fin_cases a <;> simp at ha
        all_goals
          rw [prop3Witness_bellman_expand]
          norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _
            ((prop3Witness_mem_feasible_one _ 1).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        fin_cases a <;> simp at ha
        rw [prop3Witness_bellman_expand]
        norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _
            ((prop3Witness_mem_feasible_one _ 1).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        fin_cases a <;> simp at ha
        all_goals
          rw [prop3Witness_bellman_expand]
          norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _
            ((prop3Witness_mem_feasible_one _ 1).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        fin_cases a <;> simp at ha
        all_goals
          rw [prop3Witness_bellman_expand]
          norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _
            ((prop3Witness_mem_feasible_one _ 1).mpr (by simp))).trans_eq
          (by rw [prop3Witness_bellman_expand]
              norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal])
      · rw [prop3Witness_mem_feasible_one] at ha
        fin_cases a <;> simp at ha
        all_goals
          rw [prop3Witness_bellman_expand]
          norm_num [Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]

/-- Intended-domain non-vacuity witness for threshold action persistence: on a non-degenerate
`k = 1, ℓ = 3, α = 4/5` instance whose transitions depend nontrivially on the transfer action,
at `x = (1, 1, 1, 1, 1)` vs `x' = (1, 1, 1, 1, 0)`, myopic allocation selects `2` (`9/10 < 1`),
whereas `a* = 1` strictly optimizes the `4/5`-discounted Bellman equation at `x`, satisfies the
second-order product-transition difference inequality at `(x, x', 1)`, and persists as optimal
at `x'`. -/
theorem prop_3_nontrivial_witness :
    ∃ (M : SnfTransferModel 1 3) (x x' : SnfState 1 3) (aStar : Fin 4),
      x ≠ x' ∧ x'.1 = x.1 ∧ (∀ j : Fin 4, x'.2 j ≤ x.2 j) ∧ x'.2 aStar = x.2 aStar ∧
      aStar ∈ M.feasibleActions x ∧
      M.snfTransition 1 1 1 0 ≠ M.snfTransition 2 1 1 0 ∧
      (∀ f : SnfState 1 3 → Fin 4, M.IsMyopicRule f → f x = 2 ∧ f x' = 2) ∧
      (∀ a' ∈ M.feasibleActions x, a' ≠ aStar →
        M.cost x aStar + (4 / 5 : ℝ) * ∑ z : SnfState 1 3,
            M.transitionKernel x aStar z * M.discountedOptValue (4 / 5) z <
          M.cost x a' + (4 / 5 : ℝ) * ∑ z : SnfState 1 3,
            M.transitionKernel x a' z * M.discountedOptValue (4 / 5) z) ∧
      (∀ a' ∈ M.feasibleActions x', ∀ s'' : Fin 3 → Fin 2,
        ∏ j : Fin 3, M.snfTransition aStar j.succ (x'.2 j.succ) (s'' j) -
            ∏ j : Fin 3, M.snfTransition a' j.succ (x'.2 j.succ) (s'' j) ≤
          ∏ j : Fin 3, M.snfTransition aStar j.succ (x.2 j.succ) (s'' j) -
            ∏ j : Fin 3, M.snfTransition a' j.succ (x.2 j.succ) (s'' j)) ∧
      (aStar ∈ M.feasibleActions x' ∧
        M.cost x' aStar + (4 / 5 : ℝ) * ∑ z : SnfState 1 3,
            M.transitionKernel x' aStar z * M.discountedOptValue (4 / 5) z =
          M.bellmanOp (4 / 5) (M.discountedOptValue (4 / 5)) x') := by
  let x : SnfState 1 3 := (1, Fin.cons (1 : Fin 2) (![1, 1, 1] : Fin 3 → Fin 2))
  let x' : SnfState 1 3 := (1, Fin.cons (1 : Fin 2) (![1, 1, 0] : Fin 3 → Fin 2))
  have hv : prop3WitnessVal = prop3WitnessModel.discountedOptValue (4 / 5) :=
    prop3WitnessModel.eq_discountedOptValue_of_fixedPt (by norm_num) (by norm_num)
      prop3Witness_val_fixedPt
  have hx_ne : x ≠ x' := by
    intro h
    have h3 := congrFun (congrArg Prod.snd h) 3
    simp [x, x'] at h3
  have hle : ∀ j : Fin 4, x'.2 j ≤ x.2 j := fun j ↦ by
    fin_cases j <;> simp [x, x']
  have ha1 : (1 : Fin 4) ∈ prop3WitnessModel.feasibleActions x :=
    (prop3Witness_mem_feasible_one _ 1).mpr (by decide)
  have hopt_x : prop3WitnessModel.cost x 1 + (4 / 5 : ℝ) * ∑ z : SnfState 1 3,
        prop3WitnessModel.transitionKernel x 1 z * prop3WitnessModel.discountedOptValue (4 / 5) z =
      prop3WitnessModel.bellmanOp (4 / 5) (prop3WitnessModel.discountedOptValue (4 / 5)) x := by
    rw [← hv, prop3Witness_val_fixedPt, prop3Witness_bellman_expand]
    norm_num [x, Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
  have hass : ∀ a' ∈ prop3WitnessModel.feasibleActions x', ∀ s'' : Fin 3 → Fin 2,
      ∏ j : Fin 3, prop3WitnessModel.snfTransition 1 j.succ (x'.2 j.succ) (s'' j) -
          ∏ j : Fin 3, prop3WitnessModel.snfTransition a' j.succ (x'.2 j.succ) (s'' j) ≤
        ∏ j : Fin 3, prop3WitnessModel.snfTransition 1 j.succ (x.2 j.succ) (s'' j) -
          ∏ j : Fin 3, prop3WitnessModel.snfTransition a' j.succ (x.2 j.succ) (s'' j) := by
    intro a' ha' s''
    rw [show x' = (1, Fin.cons 1 (![1, 1, 0] : Fin 3 → Fin 2)) from rfl,
      prop3Witness_mem_feasible_one] at ha'
    have ha'_cases : a' = 1 ∨ a' = 2 := by
      fin_cases a' <;> simp at ha' ⊢
    rcases ha'_cases with rfl | rfl
    · simp
    · have hs'' : s'' = (![s'' 0, s'' 1, s'' 2] : Fin 3 → Fin 2) := by
        funext j; fin_cases j <;> rfl
      rw [hs'']
      generalize s'' 0 = b0, s'' 1 = b1, s'' 2 = b2
      simp only [Fin.prod_univ_three]
      fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
        norm_num [x, x', prop3WitnessModel, prop3WitnessSnfTrans]
  have hprop3 := prop3WitnessModel.prop_3_bellman (x := x) (x' := x') (aStar := 1) rfl hle
    (by simp [x, x']) ha1 hass (4 / 5) (prop3WitnessModel.discountedOptValue (4 / 5))
    hopt_x
  refine ⟨prop3WitnessModel, x, x', 1, hx_ne, rfl, hle, by simp [x, x'], ha1,
    by norm_num [prop3WitnessModel, prop3WitnessSnfTrans], ?_, ?_, hass, hprop3⟩
  · intro f hf
    have hf_x : f x = 2 := by
      have hmem := hf.feasible x
      have h2 : (2 : Fin 4) ∈ prop3WitnessModel.feasibleActions x :=
        (prop3Witness_mem_feasible_one _ 2).mpr (by decide)
      have hle2 := hf.cost_le h2
      rw [show x = (1, Fin.cons 1 (![1, 1, 1] : Fin 3 → Fin 2)) from rfl,
        prop3Witness_mem_feasible_one] at hmem
      generalize hfx : f x = a at hmem hle2 ⊢
      fin_cases a <;> simp at hmem
      all_goals first
        | rfl
        | norm_num [x, prop3WitnessModel, prop3WitnessRate] at hle2
    have hf_x' : f x' = 2 := by
      have hmem := hf.feasible x'
      have h2 : (2 : Fin 4) ∈ prop3WitnessModel.feasibleActions x' :=
        (prop3Witness_mem_feasible_one _ 2).mpr (by decide)
      have hle2 := hf.cost_le h2
      rw [show x' = (1, Fin.cons 1 (![1, 1, 0] : Fin 3 → Fin 2)) from rfl,
        prop3Witness_mem_feasible_one] at hmem
      generalize hfx : f x' = a at hmem hle2 ⊢
      fin_cases a <;> simp at hmem
      all_goals first
        | rfl
        | norm_num [x', prop3WitnessModel, prop3WitnessRate] at hle2
    exact ⟨hf_x, hf_x'⟩
  · intro a' ha' hne
    rw [show x = (1, Fin.cons 1 (![1, 1, 1] : Fin 3 → Fin 2)) from rfl,
      prop3Witness_mem_feasible_one] at ha'
    have ha'_cases : a' = 2 ∨ a' = 3 := by
      fin_cases a' <;> simp_all
    rcases ha'_cases with rfl | rfl
    · rw [← hv, prop3Witness_bellman_expand, prop3Witness_bellman_expand]
      norm_num [x, Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]
    · rw [← hv, prop3Witness_bellman_expand, prop3Witness_bellman_expand]
      norm_num [x, Fin.sum_univ_two, prop3WitnessRate, prop3WitnessSnfTrans, prop3WitnessVal]

end SnfTransferModel

end Papers.arxiv_2203_04335
