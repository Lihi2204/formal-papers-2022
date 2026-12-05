module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02828.DiscountedLimit
public import Papers.arxiv_2201_02828.Verification

import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Vanishing-Discount Approach

This module formalizes Section 4 (, `main.tex:430-557`) of Marcin Pitera and
Łukasz Stettner, *"Discrete-time risk sensitive portfolio optimization with proportional
transaction costs"* (`arXiv:2201.02828v1`), establishing:

- Uniform boundedness of the discounted increment constants $\lambda^{(n)}_\alpha$ (Lemma 4.1,
  ).
- Existence of continuous uniformly bounded solutions $(v^{(n)}, \lambda^{(n)})_{n \in \mathbb{N}}$
  to the recursive Bellman equation `\eqref{eq:iteration}` for $\gamma < 0$ via Arzelà–Ascoli
  subsequence extraction, together with the Cesàro optimal value formula
  $\Lambda = \liminf_{n\to\infty} (\gamma n)^{-1} \sum_{k=0}^{n-1} \lambda^{(k)} = \sup_\pi J(\pi)$
  and optimal selector strategy (Theorem 4.2, ), plus a deterministic $d = 1$
  counterexample to the unaveraged ratio $\liminf_{n\to\infty} \lambda^{(n)} / (\gamma n)$.
- Monotonicity and convergence of $(\lambda^{(n)}, v^{(n)})$ in the risk-seeking regime
  $\gamma > 0$ to a continuous bounded stationary Bellman solution $(\lambda, v)$ of
  `\eqref{eq:Bellman0.2}` and `\eqref{eq:Bellman0}` and an optimal Markov strategy
  (Theorem 4.3, ).

All results are proved strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02828.discountedCenteredSol`,
  `Papers.arxiv_2201_02828.discountedStepConst`,
  `Papers.arxiv_2201_02828.discountedIterFn`: normalized discounted value functions
  `\eqref{eq:bar.v.alpha}` and increment constants `\eqref{eq:lambda.n.alpha}`.
- `Papers.arxiv_2201_02828.abs_discountedStepConst_le`,
  `Papers.arxiv_2201_02828.bddAbove_range_abs_discountedStepConst`: uniform bound on
  $|\lambda^{(n)}_\alpha|$ (Lemma 4.1, ).
- `Papers.arxiv_2201_02828.exists_recursiveBellman_and_optimal_value_of_neg`,
  `Papers.arxiv_2201_02828.raw_lambda_div_gamma_n_ne_optimal_value_counterexample`: recursive
  Bellman solution and Cesàro optimal value for $\gamma < 0$ (Theorem 4.2, ).
- `Papers.arxiv_2201_02828.exists_bellman02_of_pos`,
  `Papers.arxiv_2201_02828.exists_bellman0_of_pos`,
  `Papers.arxiv_2201_02828.exists_optimal_strategy_of_pos`: stationary Bellman solution and
  optimal Markov strategy for $\gamma > 0$ (Theorem 4.3, ).

## Source correspondence

- `\eqref{eq:bar.v.alpha}`–`\eqref{eq:lambda.n.alpha}` (`main.tex:433-435`):
  `discountedCenteredSol`, `discountedStepConst`, `discountedIterFn`
- Lemma 4.1 (, `main.tex:439-459`):
  `abs_discountedStepConst_le`, `bddAbove_range_abs_discountedStepConst`
- Theorem 4.2 (, `main.tex:463-501`):
  `exists_recursiveBellman_and_optimal_value_of_neg`,
  `raw_lambda_div_gamma_n_ne_optimal_value_counterexample`
- Theorem 4.3 (, `main.tex:506-557`):
  `exists_bellman02_of_pos`, `exists_bellman0_of_pos`, `exists_optimal_strategy_of_pos`

## Formalization Notes

- In Theorem 4.2 (`main.tex:468`, `494`), the optimal value is written as
  $\Lambda := \liminf_{n\to\infty} \lambda^{(n)} / (\gamma n)$ (and `main.tex:494` prints
  $\sum_{i=1}^n \lambda^{(n)}$ instead of $\sum_{k=0}^{n-1} \lambda^{(k)}$). Since
  $(\lambda^{(n)})_{n \in \mathbb{N}}$ is bounded by Lemma 4.1, $\lambda^{(n)} / (\gamma n) \to 0$
  identically; the true optimal value is the Cesàro average
  $\Lambda := \liminf_{n\to\infty} (\gamma n)^{-1} \sum_{k=0}^{n-1} \lambda^{(k)}$, as shown by
  `raw_lambda_div_gamma_n_ne_optimal_value_counterexample`.
- In the proof of Theorem 4.3 (`main.tex:530-536`), $z^{(n)}(\pi, \gamma)$ is printed as
  $v^{(n+1)}(\pi, \gamma) - v^{(n)}(\pi, \gamma) + \lambda^{(n)}$ instead of
  $v^{(n)}(\pi, \gamma) - v^{(n+1)}(\pi, \gamma) + \lambda^{(n)}$ matching `main.tex:522`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02828

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

section DefinitionsAndLemma41

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Compactness instance for the portfolio simplex subtype `PortfolioSimplex d`. -/
scoped instance instCompactSpacePortfolioSimplexVD (d : ℕ) : CompactSpace (PortfolioSimplex d) :=
  isCompact_iff_compactSpace.mp (isCompact_portfolioSimplex d)

/-- Centered discounted value function `\eqref{eq:bar.v.alpha}` (`main.tex:433`):
$\bar{v}_\alpha(\pi, \delta) := v_\alpha(\pi, \delta) - v_\alpha(\hat{\pi}, \delta)$ where
$\hat{\pi} = (1/d, \dots, 1/d)$. -/
noncomputable def discountedCenteredSol {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (π : Fin d → ℝ) (δ : ℝ) : ℝ :=
  v_α π δ - v_α (uniformWeight d) δ

lemma discountedCenteredSol_def {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (π : Fin d → ℝ) (δ : ℝ) :
    discountedCenteredSol v_α π δ = v_α π δ - v_α (uniformWeight d) δ := rfl

@[simp]
lemma discountedCenteredSol_uniformWeight {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (δ : ℝ) :
    discountedCenteredSol v_α (uniformWeight d) δ = 0 := sub_self _

/-- Discounted increment constant `\eqref{eq:lambda.n.alpha}` (`main.tex:434`):
$\lambda^{(n)}_\alpha := v_\alpha(\hat{\pi}, \gamma e^{-\alpha n}) -
v_\alpha(\hat{\pi}, \gamma e^{-\alpha (n+1)})$. -/
noncomputable def discountedStepConst {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (γ α : ℝ) (n : ℕ) : ℝ :=
  v_α (uniformWeight d) (γ * Real.exp (-α * n)) -
    v_α (uniformWeight d) (γ * Real.exp (-α * (n + 1 : ℕ)))

lemma discountedStepConst_def {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (γ α : ℝ) (n : ℕ) :
    discountedStepConst v_α γ α n =
      v_α (uniformWeight d) (γ * Real.exp (-α * n)) -
        v_α (uniformWeight d) (γ * Real.exp (-α * (n + 1 : ℕ))) := rfl

/-- Indexed centered discounted value function (`main.tex:435`):
$v^{(n)}_\alpha(\pi, \gamma) := \bar{v}_\alpha(\pi, \gamma e^{-\alpha n})$. -/
noncomputable def discountedIterFn {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (π : Fin d → ℝ) (γ α : ℝ) (n : ℕ) : ℝ :=
  discountedCenteredSol v_α π (γ * Real.exp (-α * n))

lemma discountedIterFn_def {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (π : Fin d → ℝ) (γ α : ℝ) (n : ℕ) :
    discountedIterFn v_α π γ α n = discountedCenteredSol v_α π (γ * Real.exp (-α * n)) := rfl

lemma discountedStepConst_add_discountedIterFn_eq {d : ℕ}
    (v_α : (Fin d → ℝ) → ℝ → ℝ) (π : Fin d → ℝ) (γ α : ℝ) (n : ℕ) :
    discountedIterFn v_α π γ α n + discountedStepConst v_α γ α n =
      v_α π (γ * Real.exp (-α * n)) -
        v_α (uniformWeight d) (γ * Real.exp (-α * (n + 1 : ℕ))) := by
  rw [discountedIterFn_def, discountedCenteredSol_def, discountedStepConst_def]; ring

lemma mul_exp_neg_nat_mem_discountedParamSet {γ α : ℝ} (hγ : γ ≠ 0) (hα : 0 < α) (n : ℕ) :
    γ * Real.exp (-α * n) ∈ discountedParamSet γ := by
  induction n with
  | zero => simpa using self_mem_discountedParamSet hγ
  | succ n ih =>
    have h_eq : γ * Real.exp (-α * ((n + 1 : ℕ) : ℝ)) =
        (γ * Real.exp (-α * n)) * Real.exp (-α) := by
      push_cast
      rw [show -α * ((n : ℝ) + 1) = -α * n + -α by ring, Real.exp_add]
      ring
    rw [h_eq]; exact mul_exp_neg_mem_discountedParamSet ih hα

private lemma discountedBellmanOp_sub_const {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h)
    {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v π δ| ≤ M)
    (hα : 0 < α) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) (a : ℝ) :
    discountedBellmanOp P c h α (r 1) (fun x t ↦ v x t - a) π δ =
      discountedBellmanOp P c h α (r 1) v π δ - a := by
  have hv : IsContBdd γ v M := ⟨hv_cont, hv_bdd⟩
  have hva : IsContBdd γ (fun x t ↦ v x t - a) (M + |a|) :=
    ⟨hv_cont.sub continuousOn_const, fun x hx t ht ↦
      (abs_sub _ _).trans (add_le_add (hv_bdd x hx t ht) le_rfl)⟩
  have h_inner : ∀ π' ∈ PortfolioSimplex d,
      discountedBellmanInner P c h α (r 1) (fun x t ↦ v x t - a) π π' δ =
        discountedBellmanInner P c h α (r 1) v π π' δ - a := by
    intro π' hπ'
    have hint := integrable_exp_log_dot_add_v hr hch hv hα hπ hπ' hδ
    have hint' : Integrable (fun ω ↦ Real.exp (δ *
        (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
          δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))))) P := by
      have h_eq : (fun ω ↦ Real.exp (δ *
          (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
            δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))))) =
          fun ω ↦ Real.exp (δ * Real.log (capitalDecay c h π π')) *
            Real.exp (δ * Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
              v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) := by
        ext ω; rw [← Real.exp_add]; congr 1
        rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul]; ring
      rw [h_eq]; exact hint.const_mul _
    have h_fn : (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
        δ⁻¹ * (v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)) - a)) =
        fun ω ↦ (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
          δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) + (-(δ⁻¹ * a)) := by
      ext ω; ring
    rw [discountedBellmanInner_def, discountedBellmanInner_def]
    rw [h_fn, entropicUtility_add_const P hδ.2 hint' (-(δ⁻¹ * a)),
      mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul, sub_eq_add_neg]
  rcases lt_or_gt_of_ne hδ.2 with hδ_neg | hδ_pos
  · rw [discountedBellmanOp_eq_of_neg_of_bdd hr hch hva hα hπ hδ hδ_neg,
      discountedBellmanOp_eq_of_neg_of_bdd hr hch hv hα hπ hδ hδ_neg]
    have hbdd0 := bddAbove_signed_discountedBellmanInner hr hch hv hα hπ hδ (-1) (by simp)
    have hbdd1 := bddAbove_signed_discountedBellmanInner hr hch hva hα hπ hδ (-1) (by simp)
    have h_sup1 : sSup ((fun π' ↦ -discountedBellmanInner P c h α (r 1)
          (fun x t ↦ v x t - a) π π' δ) '' PortfolioSimplex d) ≤
        sSup ((fun π' ↦ -discountedBellmanInner P c h α (r 1) v π π' δ) ''
          PortfolioSimplex d) + a := by
      refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
      rintro _ ⟨π', hπ', rfl⟩; dsimp only; rw [h_inner π' hπ']
      have h1 := le_csSup (by simpa using hbdd0) (Set.mem_image_of_mem _ hπ')
      linarith
    have h_sup2 : sSup ((fun π' ↦ -discountedBellmanInner P c h α (r 1) v π π' δ) ''
          PortfolioSimplex d) ≤
        sSup ((fun π' ↦ -discountedBellmanInner P c h α (r 1)
          (fun x t ↦ v x t - a) π π' δ) '' PortfolioSimplex d) - a := by
      refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
      rintro _ ⟨π', hπ', rfl⟩
      have h1 := le_csSup (by simpa using hbdd1) (Set.mem_image_of_mem _ hπ')
      rw [h_inner π' hπ'] at h1; linarith
    linarith
  · rw [discountedBellmanOp_eq_of_pos_of_bdd hr hch hva hα hπ hδ hδ_pos,
      discountedBellmanOp_eq_of_pos_of_bdd hr hch hv hα hπ hδ hδ_pos]
    have hbdd0 := bddAbove_signed_discountedBellmanInner hr hch hv hα hπ hδ 1 (by simp)
    have hbdd1 := bddAbove_signed_discountedBellmanInner hr hch hva hα hπ hδ 1 (by simp)
    have h_sup1 : sSup ((fun π' ↦ discountedBellmanInner P c h α (r 1)
          (fun x t ↦ v x t - a) π π' δ) '' PortfolioSimplex d) ≤
        sSup ((fun π' ↦ discountedBellmanInner P c h α (r 1) v π π' δ) ''
          PortfolioSimplex d) - a := by
      refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
      rintro _ ⟨π', hπ', rfl⟩; dsimp only; rw [h_inner π' hπ']
      have h1 := le_csSup (by simpa using hbdd0) (Set.mem_image_of_mem _ hπ')
      linarith
    have h_sup2 : sSup ((fun π' ↦ discountedBellmanInner P c h α (r 1) v π π' δ) ''
          PortfolioSimplex d) ≤
        sSup ((fun π' ↦ discountedBellmanInner P c h α (r 1)
          (fun x t ↦ v x t - a) π π' δ) '' PortfolioSimplex d) + a := by
      refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
      rintro _ ⟨π', hπ', rfl⟩
      have h1 := le_csSup (by simpa using hbdd1) (Set.mem_image_of_mem _ hπ')
      rw [h_inner π' hπ'] at h1; linarith
    linarith

/-- **Lemma 4.1 (, `main.tex:439`, explicit bound)**:
for any $\gamma \ne 0$, $\alpha > 0$, $n \in \mathbb{N}$, and continuous bounded solution $v_\alpha$
to `\eqref{eq:Bellman1.d}`,
$|\lambda^{(n)}_\alpha| \le |\gamma| (z^+ - z^- + |\ln \tilde{s}|)$. -/
theorem abs_discountedStepConst_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} {v_α : (Fin d → ℝ) → ℝ → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : γ ≠ 0) (hα : 0 < α)
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v_α p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {M : ℝ} (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v_α π δ| ≤ M)
    (hv_sol : IsDiscountedBellmanSol P c h γ α (r 1) v_α) (n : ℕ) :
    |discountedStepConst v_α γ α n| ≤
      |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) +
        |Real.log (capitalDecayLowerBound c h)|) := by
  let δ_n := γ * Real.exp (-α * n)
  let δ_next := γ * Real.exp (-α * (n + 1 : ℕ))
  have hδ_n : δ_n ∈ discountedParamSet γ := mul_exp_neg_nat_mem_discountedParamSet hγ hα n
  have hδ_next : δ_next ∈ discountedParamSet γ :=
    mul_exp_neg_nat_mem_discountedParamSet hγ hα (n + 1)
  have hδ_mul : δ_n * Real.exp (-α) = δ_next := by
    dsimp [δ_n, δ_next]; push_cast
    rw [show -α * ((n : ℝ) + 1) = -α * n + -α by ring, Real.exp_add]; ring
  have hπ_hat := uniformWeight_mem_portfolioSimplex d
  let a₀ := v_α (uniformWeight d) δ_next
  have h_span : ∀ x ∈ PortfolioSimplex d,
      |v_α x (δ_n * Real.exp (-α)) - a₀| ≤ |δ_n| * |Real.log (capitalDecayLowerBound c h)| :=
    fun x hx ↦ by
      rw [hδ_mul]; dsimp [a₀]
      exact (abs_discountedBellmanSol_sub_le hr hch hα hv_cont hv_bdd hv_sol hx hπ_hat
        hδ_next).trans (mul_le_mul_of_nonneg_right (by
          dsimp [δ_next, δ_n]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; push_cast; nlinarith)) (abs_nonneg γ))
          (abs_nonneg _))
  have h_op_diff := abs_discountedBellmanOp_sub_le hr hch hv_cont hv_bdd continuousOn_const
    (fun _ _ _ _ ↦ le_rfl : ∀ x ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |a₀| ≤ |a₀|)
    hα hπ_hat hδ_n (mul_nonneg (abs_nonneg δ_n) (abs_nonneg _)) h_span
  have h_sub0 := discountedBellmanOp_sub_const hr hch continuousOn_const
    (fun _ _ _ _ ↦ abs_zero.le :
      ∀ x ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |(0 : ℝ)| ≤ 0)
    hα hπ_hat hδ_n (-a₀)
  simp only [sub_neg_eq_add, zero_add] at h_sub0
  rw [h_sub0, sub_add_eq_sub_sub_swap, ← hv_sol _ hπ_hat _ hδ_n] at h_op_diff
  have h_zero := abs_discountedBellmanOp_zero_le_of_delta hr hch hα hπ_hat hδ_n
  have h_tri := abs_add_le
    (discountedBellmanOp P c h α (r 1) v_α (uniformWeight d) δ_n -
      (discountedBellmanOp P c h α (r 1) (fun _ _ ↦ 0) (uniformWeight d) δ_n + a₀))
    (discountedBellmanOp P c h α (r 1) (fun _ _ ↦ 0) (uniformWeight d) δ_n)
  rw [sub_add_eq_sub_sub_swap, sub_add_cancel, ← hv_sol _ hπ_hat _ hδ_n] at h_tri
  have h_abs_δn : |δ_n| ≤ |γ| := abs_le_abs_of_mem_discountedParamSet hδ_n
  have h_z_diff : 0 ≤ zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) :=
    sub_nonneg.mpr (zLowerBound_le_zUpperBound P hch γ (r 1))
  have h_rhs : |δ_n| * |Real.log (capitalDecayLowerBound c h)| +
      |δ_n| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) ≤
      |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) +
        |Real.log (capitalDecayLowerBound c h)|) := by
    nlinarith [abs_nonneg (Real.log (capitalDecayLowerBound c h))]
  change |v_α (uniformWeight d) δ_n - a₀| ≤ _
  linarith [h_tri, h_op_diff, h_zero, h_rhs]

/-- **Lemma 4.1 (, `main.tex:442`, supremum finiteness)**:
$\sup_{\alpha \in (0, 1)} \sup_{n \in \mathbb{N}} |\lambda^{(n)}_\alpha| < \infty$ for the
canonical discounted value function `discountedValueFn`. -/
theorem bddAbove_range_abs_discountedStepConst {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : γ ≠ 0) :
    BddAbove (Set.range fun p : Set.Ioo (0 : ℝ) 1 × ℕ ↦
      |discountedStepConst (discountedValueFn P c h p.1.1 (r 1)) γ p.1.1 p.2|) := by
  refine ⟨|γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) +
      |Real.log (capitalDecayLowerBound c h)|), ?_⟩
  rintro _ ⟨⟨⟨α, hα⟩, n⟩, rfl⟩
  rcases discountedValueFn_bdd (γ := γ) hr hch hα.1 with ⟨M, _, hM⟩
  exact abs_discountedStepConst_le hr hch hγ hα.1
    (discountedValueFn_continuousOn (γ := γ) hr hch hα.1) hM
    (discountedValueFn_isDiscountedBellmanSol hr hch hα.1) n

end DefinitionsAndLemma41

/-! ### 2. Arzelà–Ascoli vanishing-discount subsequence (`\eqref{eq:iteration}`) -/

section VanishingSubsequence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Zero-extended evaluation of a continuous simplex function on $\mathbb{R}^d$. -/
noncomputable def simplexExtVD {d : ℕ} (w : C(PortfolioSimplex d, ℝ))
    (x : Fin d → ℝ) : ℝ := by
  classical exact if hx : x ∈ PortfolioSimplex d then w ⟨x, hx⟩ else 0

lemma simplexExtVD_of_mem {d : ℕ} (w : C(PortfolioSimplex d, ℝ)) {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) : simplexExtVD w x = w ⟨x, hx⟩ := by
  classical simp [simplexExtVD, hx]

private lemma abs_delta_mul_log_div_le_vd {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {π₁ π₂ π' : Fin d → ℝ}
    (hπ₁ : π₁ ∈ PortfolioSimplex d) (hπ₂ : π₂ ∈ PortfolioSimplex d)
    (hπ' : π' ∈ PortfolioSimplex d) (δ : ℝ) :
    |δ * Real.log (capitalDecay c h π₁ π' / capitalDecay c h π₂ π')| ≤
      |δ| * |Real.log (capitalDecayLowerBound c h)| := by
  have h1 := capitalDecay_mem_Icc hch hπ₁ hπ'
  have h2 := capitalDecay_mem_Icc hch hπ₂ hπ'
  have h_log_abs : |Real.log (capitalDecay c h π₁ π' / capitalDecay c h π₂ π')| ≤
      |Real.log (capitalDecayLowerBound c h)| := by
    rw [Real.log_div (capitalDecay_pos hch hπ₁ hπ').ne' (capitalDecay_pos hch hπ₂ hπ').ne',
      abs_of_nonpos (Real.log_nonpos (capitalDecayLowerBound_pos hch).le
        (capitalDecayLowerBound_lt_one hch).le), abs_le]
    constructor <;> linarith [Real.log_le_log (capitalDecayLowerBound_pos hch) h1.1,
      Real.log_nonpos (capitalDecay_pos hch hπ₁ hπ').le h1.2,
      Real.log_le_log (capitalDecayLowerBound_pos hch) h2.1,
      Real.log_nonpos (capitalDecay_pos hch hπ₂ hπ').le h2.2]
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left h_log_abs (abs_nonneg δ)

private lemma entropicUtility_comp_return_eq {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    entropicUtility P δ (fun ω ↦ f (r 1 ω)) = entropicUtility P δ (fun ω ↦ f (r 0 ω)) := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [entropicUtility_zero_param, entropicUtility_zero_param]
    exact ((hr.identDistrib 1).comp hf).integral_eq
  · rw [entropicUtility_eq_inv_mul_log P hδ, entropicUtility_eq_inv_mul_log P hδ]
    congr 2
    exact ((hr.identDistrib 1).comp ((Real.continuous_exp.measurable.comp
      (measurable_const.mul hf)))).integral_eq

private lemma abs_discountedCenteredSol_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    {v_α : (Fin d → ℝ) → ℝ → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) (hα : 0 < α)
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v_α p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {M : ℝ} (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v_α π δ| ≤ M)
    (hv_sol : IsDiscountedBellmanSol P c h γ α (r 1) v_α)
    {π₁ π₂ : Fin d → ℝ} (hπ₁ : π₁ ∈ PortfolioSimplex d) (hπ₂ : π₂ ∈ PortfolioSimplex d)
    {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |discountedCenteredSol v_α π₁ δ - discountedCenteredSol v_α π₂ δ| ≤
      sSup ((fun π' ↦ |γ| * |Real.log (capitalDecay c h π₁ π' /
        capitalDecay c h π₂ π')|) '' PortfolioSimplex d) := by
  rw [discountedCenteredSol_def, discountedCenteredSol_def, sub_sub_sub_cancel_right]
  let R := (fun π' ↦ |γ| * |Real.log (capitalDecay c h π₁ π' /
    capitalDecay c h π₂ π')|) '' PortfolioSimplex d
  have hR_bdd : BddAbove R := ⟨|γ| * |Real.log (capitalDecayLowerBound c h)|, by
    rintro _ ⟨π', hπ', rfl⟩
    have h1 := abs_delta_mul_log_div_le_vd hch hπ₁ hπ₂ hπ' γ
    rw [abs_mul] at h1; exact h1⟩
  have h_pt : ∀ π' ∈ PortfolioSimplex d,
      |δ * Real.log (capitalDecay c h π₁ π' / capitalDecay c h π₂ π')| ≤ sSup R := fun π' hπ' ↦ by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le_abs_of_mem_discountedParamSet hδ)
      (abs_nonneg _)).trans (le_csSup hR_bdd (Set.mem_image_of_mem _ hπ'))
  have h_hi := discountedBellmanSol_sub_le hr hch hα hv_cont hv_bdd hv_sol hπ₁ hπ₂ hδ
  have h_lo := le_discountedBellmanSol_sub hr hch hα hv_cont hv_bdd hv_sol hπ₁ hπ₂ hδ
  have h_sup_le : sSup ((fun π' ↦ δ * Real.log (capitalDecay c h π₁ π' /
      capitalDecay c h π₂ π')) '' PortfolioSimplex d) ≤ sSup R := by
    refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩; exact (le_abs_self _).trans (h_pt π' hπ')
  have h_inf_ge : -sSup R ≤ sInf ((fun π' ↦ δ * Real.log (capitalDecay c h π₁ π' /
      capitalDecay c h π₂ π')) '' PortfolioSimplex d) := by
    refine le_csInf ((portfolioSimplex_nonempty d).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩; linarith [(abs_le.mp (h_pt π' hπ')).1]
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_eval_of_tendsto_continuousMap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hf : Tendsto f atTop (nhds g)) (x : X) :
    Tendsto (fun j ↦ f j x) atTop (nhds (g x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (f j - g).norm_coe_le_norm x) hf

/-- Unified vanishing-discount extraction (`\eqref{eq:arzela1}`–`\eqref{eq:iteration}`,
`main.tex:475-491`, `516-519`): for any $\gamma \ne 0$ under `\eqref{A.1}`, produces a strictly
increasing sequence $\alpha_{\varphi(j)} \searrow 0$ along which the canonical discounted iterates
converge uniformly to a continuous bounded recursive Bellman solution `(lam, v)` solving
`\eqref{eq:iteration}`. -/
theorem exists_vanishing_discount_recursiveBellman {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : γ ≠ 0) :
    ∃ (α_seq : ℕ → ℝ) (v_lim : ℕ → C(PortfolioSimplex d, ℝ)) (lam_lim : ℕ → ℝ),
      (∀ j, 0 < α_seq j) ∧
      Tendsto α_seq atTop (nhds 0) ∧
      (∀ n (π : PortfolioSimplex d),
        Tendsto (fun j ↦ discountedIterFn (discountedValueFn P c h (α_seq j) (r 1))
          π.1 γ (α_seq j) n) atTop (nhds (v_lim n π))) ∧
      (∀ n, Tendsto (fun j ↦ discountedStepConst (discountedValueFn P c h (α_seq j) (r 1))
        γ (α_seq j) n) atTop (nhds (lam_lim n))) ∧
      (∀ n (π : PortfolioSimplex d),
        |v_lim n π| ≤ |γ| * |Real.log (capitalDecayLowerBound c h)|) ∧
      (∀ n, |lam_lim n| ≤ |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) +
        |Real.log (capitalDecayLowerBound c h)|)) ∧
      SatisfiesRecursiveBellman P c h γ (r 0) lam_lim (fun n ↦ simplexExtVD (v_lim n)) := by
  classical
  have : Nonempty (PortfolioSimplex d) := (portfolioSimplex_nonempty d).to_subtype
  let α₀ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hα₀_pos : ∀ k, 0 < α₀ k := fun k ↦ inv_pos.mpr (by positivity)
  have hα₀_tendsto : Tendsto α₀ atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  let V : ℕ → ℕ → C(PortfolioSimplex d, ℝ) := fun k n ↦
    { toFun := fun π ↦
        discountedIterFn (discountedValueFn P c h (α₀ k) (r 1)) π.1 γ (α₀ k) n
      continuous_toFun := by
        have h_cont := discountedValueFn_continuousOn (γ := γ) hr hch (hα₀_pos k)
        have h_sub : Continuous (fun π : PortfolioSimplex d ↦
            discountedValueFn P c h (α₀ k) (r 1) π.1 (γ * Real.exp (-α₀ k * n))) :=
          h_cont.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun π ↦
            ⟨π.2, mul_exp_neg_nat_mem_discountedParamSet hγ (hα₀_pos k) n⟩
        exact h_sub.sub continuous_const }
  let L : ℕ → ℕ → ℝ := fun k n ↦
    discountedStepConst (discountedValueFn P c h (α₀ k) (r 1)) γ (α₀ k) n
  set K_v := |γ| * |Real.log (capitalDecayLowerBound c h)|
  set K_lam := |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) +
    |Real.log (capitalDecayLowerBound c h)|)
  have hV_bdd : ∀ k n (π : PortfolioSimplex d), |V k n π| ≤ K_v := fun k n π ↦ by
    rcases discountedValueFn_bdd (γ := γ) hr hch (hα₀_pos k) with ⟨M, _, hM⟩
    dsimp [V, discountedIterFn, discountedCenteredSol]
    exact (abs_discountedBellmanSol_sub_le hr hch (hα₀_pos k)
      (discountedValueFn_continuousOn (γ := γ) hr hch (hα₀_pos k)) hM
      (discountedValueFn_isDiscountedBellmanSol hr hch (hα₀_pos k))
      π.2 (uniformWeight_mem_portfolioSimplex d)
      (mul_exp_neg_nat_mem_discountedParamSet hγ (hα₀_pos k) n)).trans
      (mul_le_mul_of_nonneg_right
        (abs_le_abs_of_mem_discountedParamSet
          (mul_exp_neg_nat_mem_discountedParamSet hγ (hα₀_pos k) n))
        (abs_nonneg _))
  have hL_bdd : ∀ k n, |L k n| ≤ K_lam := fun k n ↦ by
    rcases discountedValueFn_bdd (γ := γ) hr hch (hα₀_pos k) with ⟨M, _, hM⟩
    exact abs_discountedStepConst_le hr hch hγ (hα₀_pos k)
      (discountedValueFn_continuousOn (γ := γ) hr hch (hα₀_pos k)) hM
      (discountedValueFn_isDiscountedBellmanSol hr hch (hα₀_pos k)) n
  have hV_equi : ∀ n : ℕ, Equicontinuous fun k : ℕ ↦ ⇑(V k n) := fun n π₀ U hU ↦ by
    rcases Metric.uniformity_basis_dist.mem_iff.mp hU with ⟨ε, hε, hεU⟩
    have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
    rcases Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_log_capitalDecay hch)
      (ε / (2 * |γ|)) (div_pos hε (by positivity)) with ⟨η, hη_pos, hη⟩
    refine Metric.nhds_basis_ball.eventually_iff.mpr ⟨η, hη_pos, fun π h_dist k ↦ hεU ?_⟩
    change dist (V k n π₀) (V k n π) < ε
    rcases discountedValueFn_bdd (γ := γ) hr hch (hα₀_pos k) with ⟨M, _, hM⟩
    rw [Real.dist_eq, abs_sub_comm]
    have h_osc := abs_discountedCenteredSol_sub_le hr hch (hα₀_pos k)
      (discountedValueFn_continuousOn (γ := γ) hr hch (hα₀_pos k)) hM
      (discountedValueFn_isDiscountedBellmanSol hr hch (hα₀_pos k)) π.2 π₀.2
      (mul_exp_neg_nat_mem_discountedParamSet hγ (hα₀_pos k) n)
    have h_sup_le : sSup ((fun π' ↦ |γ| * |Real.log (capitalDecay c h π.1 π' /
        capitalDecay c h π₀.1 π')|) '' PortfolioSimplex d) ≤ ε / 2 := by
      refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
      rintro _ ⟨π', hπ', rfl⟩
      have h_log := hη (π.1, π') ⟨π.2, hπ'⟩ (π₀.1, π') ⟨π₀.2, hπ'⟩
        (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp h_dist, by simpa using hη_pos⟩)
      rw [Real.dist_eq, ← Real.log_div (capitalDecay_pos hch π.2 hπ').ne'
        (capitalDecay_pos hch π₀.2 hπ').ne'] at h_log
      exact (mul_le_mul_of_nonneg_left h_log.le hγ_pos.le).trans_eq
        (by field_simp [ne_of_gt hγ_pos])
    change |discountedCenteredSol (discountedValueFn P c h (α₀ k) (r 1)) π.1 _ -
      discountedCenteredSol (discountedValueFn P c h (α₀ k) (r 1)) π₀.1 _| < ε
    linarith
  have hV_pt_compact : ∀ (n : ℕ) (π : PortfolioSimplex d),
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ k : ℕ, V k n π ∈ Q := fun n π ↦
    ⟨Set.Icc (-K_v) K_v, isCompact_Icc, fun k ↦
      ⟨by linarith [(abs_le.mp (hV_bdd k n π)).1], by linarith [(abs_le.mp (hV_bdd k n π)).2]⟩⟩
  let K_prod : Set (ℕ → C(PortfolioSimplex d, ℝ) × ℝ) := Set.pi Set.univ fun n ↦
    closure (Set.range fun k ↦ V k n) ×ˢ Set.Icc (-K_lam) K_lam
  have hK_compact : IsCompact K_prod := isCompact_univ_pi fun n ↦
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous (hV_equi n) (hV_pt_compact n)).prod
      isCompact_Icc
  rcases hK_compact.tendsto_subseq (x := fun k n ↦ (V k n, L k n)) (fun k ↦
    Set.mem_univ_pi.mpr fun n ↦
      ⟨subset_closure (Set.mem_range_self k),
        ⟨by linarith [(abs_le.mp (hL_bdd k n)).1], by linarith [(abs_le.mp (hL_bdd k n)).2]⟩⟩)
    with ⟨lim_pair, _, φ, hφ_mono, hφ_lim⟩
  let v_lim : ℕ → C(PortfolioSimplex d, ℝ) := fun n ↦ (lim_pair n).1
  let lam_lim : ℕ → ℝ := fun n ↦ (lim_pair n).2
  have hv_tendsto : ∀ n : ℕ, Tendsto (fun j ↦ V (φ j) n) atTop (nhds (v_lim n)) := fun n ↦
    continuous_fst.continuousAt.tendsto.comp ((continuous_apply n).continuousAt.tendsto.comp hφ_lim)
  have hlam_tendsto : ∀ n : ℕ, Tendsto (fun j ↦ L (φ j) n) atTop (nhds (lam_lim n)) := fun n ↦
    continuous_snd.continuousAt.tendsto.comp ((continuous_apply n).continuousAt.tendsto.comp hφ_lim)
  have hv_lim_bdd : ∀ n (π : PortfolioSimplex d), |v_lim n π| ≤ K_v := fun n π ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      (tendsto_eval_of_tendsto_continuousMap (hv_tendsto n) π))
      (Eventually.of_forall fun j ↦ hV_bdd (φ j) n π)
  have hlam_lim_bdd : ∀ n, |lam_lim n| ≤ K_lam := fun n ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hlam_tendsto n))
      (Eventually.of_forall fun j ↦ hL_bdd (φ j) n)
  refine ⟨fun j ↦ α₀ (φ j), v_lim, lam_lim, fun j ↦ hα₀_pos (φ j),
    hα₀_tendsto.comp hφ_mono.tendsto_atTop,
    fun n π ↦ tendsto_eval_of_tendsto_continuousMap (hv_tendsto n) π,
    hlam_tendsto, hv_lim_bdd, hlam_lim_bdd, fun n π hπ ↦ ?_⟩
  let w_next : (Fin d → ℝ) → ℝ := simplexExtVD (v_lim (n + 1))
  have hw_cont : ContinuousOn w_next (PortfolioSimplex d) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (PortfolioSimplex d).domRestrict w_next = v_lim (n + 1) by
        ext x; exact simplexExtVD_of_mem _ x.2]
    exact (v_lim (n + 1)).continuous
  let w_const : (Fin d → ℝ) → ℝ → ℝ := fun x _ ↦ w_next x
  have hw_const_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ w_const p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ) :=
    hw_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have hw_const_bdd : ∀ x ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ,
      |w_const x δ| ≤ K_v := fun x hx _ _ ↦ by
    dsimp [w_const, w_next]; rw [simplexExtVD_of_mem _ hx]; exact hv_lim_bdd (n + 1) ⟨x, hx⟩
  have hKv_nonneg : 0 ≤ K_v := mul_nonneg (abs_nonneg γ) (abs_nonneg _)
  have h_op_at_γ : discountedBellmanOp P c h 1 (r 1) w_const π γ =
      γ * sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
        Real.log (π' ⬝ᵥ expVec (r 0 ω)) + Real.log (capitalDecay c h π π') +
          γ⁻¹ * w_next (relativeShift π' (expVec (r 0 ω))))) '' PortfolioSimplex d) := by
    rw [discountedBellmanOp_def]; congr 2; ext y; simp only [Set.mem_image]
    refine exists_congr fun π' ↦ and_congr_right fun hπ' ↦ ?_
    have h_meas : Measurable (fun x : Fin d → ℝ ↦
        Real.log (π' ⬝ᵥ expVec x) + Real.log (capitalDecay c h π π') +
          γ⁻¹ * w_next (relativeShift π' (expVec x))) :=
      ((Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply i)))).add
        measurable_const).add (measurable_const.mul
          ((continuousOn_iff_continuous_domRestrict.mp hw_cont).measurable.comp
            (measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id)
              |>.subtype_mk (h := fun x ↦ relativeShift_expVec_mem_portfolioSimplex hπ' x))))
    dsimp [w_const]
    rw [entropicUtility_comp_return_eq hr h_meas]
  dsimp [w_next] at h_op_at_γ
  dsimp only
  rw [simplexExtVD_of_mem (v_lim n) hπ, ← h_op_at_γ]
  let δ_j : ℕ → ℝ := fun j ↦ γ * Real.exp (-α₀ (φ j) * n)
  have hδj_mem : ∀ j, δ_j j ∈ discountedParamSet γ := fun j ↦
    mul_exp_neg_nat_mem_discountedParamSet hγ (hα₀_pos (φ j)) n
  have hδj_tendsto : Tendsto δ_j atTop (nhds γ) := by
    have h_exp : Tendsto (fun j ↦ Real.exp (-α₀ (φ j) * n)) atTop (nhds 1) := by
      simpa only [neg_zero, zero_mul, Real.exp_zero, Function.comp_def] using
        (Real.continuous_exp.continuousAt (x := -0 * (n : ℝ))).tendsto.comp
          (((hα₀_tendsto.comp hφ_mono.tendsto_atTop).neg).mul tendsto_const_nhds)
    simpa only [δ_j, mul_one] using (tendsto_const_nhds (x := γ)).mul h_exp
  have h_lhs_tendsto : Tendsto (fun j ↦ V (φ j) n ⟨π, hπ⟩ + L (φ j) n) atTop
      (nhds (v_lim n ⟨π, hπ⟩ + lam_lim n)) :=
    (tendsto_eval_of_tendsto_continuousMap (hv_tendsto n) ⟨π, hπ⟩).add (hlam_tendsto n)
  have h_op_diff_tendsto : Tendsto (fun j ↦
      (V (φ j) n ⟨π, hπ⟩ + L (φ j) n) -
        discountedBellmanOp P c h 1 (r 1) w_const π (δ_j j)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (hv_tendsto (n + 1)))
    rw [Real.norm_eq_abs]
    let v_α := discountedValueFn P c h (α₀ (φ j)) (r 1)
    rcases discountedValueFn_bdd (γ := γ) hr hch (hα₀_pos (φ j)) with ⟨M, _, hM⟩
    have hv_cont := discountedValueFn_continuousOn (γ := γ) hr hch (hα₀_pos (φ j))
    have hv_sol := discountedValueFn_isDiscountedBellmanSol hr hch (hα₀_pos (φ j))
    let a_next := v_α (uniformWeight d) (γ * Real.exp (-α₀ (φ j) * (n + 1 : ℕ)))
    have h_eq1 : V (φ j) n ⟨π, hπ⟩ + L (φ j) n =
        discountedBellmanOp P c h (α₀ (φ j)) (r 1) (fun x t ↦ v_α x t - a_next) π (δ_j j) := by
      change discountedIterFn (discountedValueFn P c h (α₀ (φ j)) (r 1)) π γ (α₀ (φ j)) n +
        discountedStepConst (discountedValueFn P c h (α₀ (φ j)) (r 1)) γ (α₀ (φ j)) n = _
      rw [discountedStepConst_add_discountedIterFn_eq,
        hv_sol π hπ (δ_j j) (hδj_mem j),
        discountedBellmanOp_sub_const hr hch hv_cont hM (hα₀_pos (φ j)) hπ (hδj_mem j) a_next]
    let u_j : (Fin d → ℝ) → ℝ → ℝ := fun x _ ↦ simplexExtVD (V (φ j) (n + 1)) x
    have hu_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ u_j p.1 p.2)
        (PortfolioSimplex d ×ˢ discountedParamSet γ) := by
      have h_dom : ContinuousOn (simplexExtVD (V (φ j) (n + 1))) (PortfolioSimplex d) := by
        rw [continuousOn_iff_continuous_domRestrict,
          show (PortfolioSimplex d).domRestrict (simplexExtVD (V (φ j) (n + 1))) =
            V (φ j) (n + 1) by ext x; exact simplexExtVD_of_mem _ x.2]
        exact (V (φ j) (n + 1)).continuous
      exact h_dom.comp continuous_fst.continuousOn fun p hp ↦ hp.1
    have hu_bdd : ∀ x ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |u_j x δ| ≤ K_v :=
      fun x hx _ _ ↦ by
        dsimp [u_j]; rw [simplexExtVD_of_mem _ hx]; exact hV_bdd (φ j) (n + 1) ⟨x, hx⟩
    have h_eq2 : discountedBellmanOp P c h (α₀ (φ j)) (r 1) (fun x t ↦ v_α x t - a_next) π (δ_j j) =
        discountedBellmanOp P c h 1 (r 1) u_j π (δ_j j) := by
      rw [discountedBellmanOp_def, discountedBellmanOp_def]
      congr 2; ext y; simp only [Set.mem_image]
      refine exists_congr fun π' ↦ and_congr_right fun hπ' ↦ ?_
      refine iff_of_eq
        (congrArg (· = y) (congrArg (entropicUtility P (δ_j j)) (funext fun ω ↦ ?_)))
      have h_mul_exp : δ_j j * Real.exp (-α₀ (φ j)) =
          γ * Real.exp (-α₀ (φ j) * (n + 1 : ℕ)) := by
        dsimp [δ_j]; push_cast
        rw [show -α₀ (φ j) * ((n : ℝ) + 1) = -α₀ (φ j) * n + -α₀ (φ j) by ring, Real.exp_add]
        ring
      dsimp [u_j, a_next]
      rw [simplexExtVD_of_mem _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r 1 ω)), h_mul_exp]
      rfl
    rw [h_eq1, h_eq2]
    exact abs_discountedBellmanOp_sub_le hr hch hu_cont hu_bdd hw_const_cont hw_const_bdd
      zero_lt_one hπ (hδj_mem j) (norm_nonneg _) fun x hx ↦ by
        dsimp [u_j, w_const, w_next]
        rw [simplexExtVD_of_mem _ hx, simplexExtVD_of_mem _ hx]
        simpa [Real.norm_eq_abs] using (V (φ j) (n + 1) - v_lim (n + 1)).norm_coe_le_norm ⟨x, hx⟩
  have h_rhs_tendsto : Tendsto (fun j ↦ discountedBellmanOp P c h 1 (r 1) w_const π (δ_j j))
      atTop (nhds (discountedBellmanOp P c h 1 (r 1) w_const π γ)) := by
    have h_op_cont := (continuousOn_discountedBellmanOp hr hch hw_const_cont hKv_nonneg
      hw_const_bdd zero_lt_one).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun δ (hδ : δ ∈ discountedParamSet γ) ↦ ⟨hπ, hδ⟩ :
        Set.MapsTo (fun δ ↦ (π, δ)) (discountedParamSet γ)
          (PortfolioSimplex d ×ˢ discountedParamSet γ))
    exact (h_op_cont.continuousWithinAt (self_mem_discountedParamSet hγ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδj_tendsto
        (Eventually.of_forall hδj_mem))
  have h_lhs_tendsto' : Tendsto (fun j ↦ V (φ j) n ⟨π, hπ⟩ + L (φ j) n) atTop
      (nhds (discountedBellmanOp P c h 1 (r 1) w_const π γ)) := by
    have h_sum := h_op_diff_tendsto.add h_rhs_tendsto
    simpa [sub_add_cancel] using h_sum
  exact tendsto_nhds_unique h_lhs_tendsto h_lhs_tendsto'

end VanishingSubsequence

/-! ### 3. Theorem 4.2 (, $\gamma < 0$) and Cesàro Counterexample -/

section Theorem42

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 4.2 (, `main.tex:463-501`)**:
for $\gamma < 0$ under standing assumption `\eqref{A.1}`, there exist a bounded sequence
$(\lambda^{(n)})_{n \in \mathbb{N}}$, continuous uniformly bounded functions
$v^{(n)} : \mathbb{R}^d \to \mathbb{R}$ solving the recursive Bellman equation
`\eqref{eq:iteration}`, and Borel-measurable Bellman selectors
`sel n : (Fin d → ℝ) → Fin d → ℝ` such that, for every initial allocation $\pi_0 \in \mathcal{S}$,
the Cesàro average
$\Lambda := \liminf_{n\to\infty} (\gamma n)^{-1} \sum_{k=0}^{n-1} \lambda^{(k)}$
equals the optimal long-run risk-sensitive value $\sup_\pi J(\pi)$ and is attained by the
admissible Markov feedback strategy $\pi^*$ generated by `sel`. -/
theorem exists_recursiveBellman_and_optimal_value_of_neg {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) :
    ∃ (lam : ℕ → ℝ) (v : ℕ → (Fin d → ℝ) → ℝ) (sel : ℕ → (Fin d → ℝ) → Fin d → ℝ),
      (∀ n, ContinuousOn (v n) (PortfolioSimplex d)) ∧
      (∃ M : ℝ, ∀ n, ∀ π ∈ PortfolioSimplex d, |v n π| ≤ M) ∧
      SatisfiesRecursiveBellman P c h γ (r 0) lam v ∧
      (∀ n, Measurable (sel n)) ∧
      (∀ n π, sel n π ∈ PortfolioSimplex d) ∧
      (∀ n, ∀ π ∈ PortfolioSimplex d,
        bellmanKernel P c h γ (r 0) (v (n + 1)) π (sel n π) =
          sSup ((fun π' ↦ bellmanKernel P c h γ (r 0) (v (n + 1)) π π') ''
            PortfolioSimplex d)) ∧
      ∀ π₀ ∈ PortfolioSimplex d, ∃ π_star : AdmissibleStrategy d,
        (∀ t ω, π_star.eval r t ω = sel t (preWeight π₀ π_star r t ω)) ∧
        longRunObjective P c h γ π₀ r π_star =
          liminf (fun n : ℕ ↦ (γ * (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, lam k) atTop ∧
        ∀ π : AdmissibleStrategy d,
          longRunObjective P c h γ π₀ r π ≤
            liminf (fun n : ℕ ↦ (γ * (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, lam k) atTop := by
  classical
  rcases exists_vanishing_discount_recursiveBellman hr hch (ne_of_lt hγ) with
    ⟨_, v_lim, lam_lim, _, _, _, _, hv_bdd, _, hsol⟩
  set K_v := |γ| * |Real.log (capitalDecayLowerBound c h)|
  have hv_cont : ∀ n, ContinuousOn (fun x ↦ simplexExtVD (v_lim n) x) (PortfolioSimplex d) :=
    fun n ↦ by
      rw [continuousOn_iff_continuous_domRestrict,
        show (PortfolioSimplex d).domRestrict (fun x ↦ simplexExtVD (v_lim n) x) = v_lim n by
          ext x; exact simplexExtVD_of_mem _ x.2]
      exact (v_lim n).continuous
  have hv_bdd' : ∀ n, ∀ π ∈ PortfolioSimplex d, |simplexExtVD (v_lim n) π| ≤ K_v :=
    fun n π hπ ↦ by rw [simplexExtVD_of_mem _ hπ]; exact hv_bdd n ⟨π, hπ⟩
  rcases exists_optimal_strategy_of_satisfiesRecursiveBellman hch (ne_of_lt hγ) hr
    hv_cont hv_bdd' hsol with ⟨sel, hsel_meas, hsel_mem, hsel_max, h_strat⟩
  refine ⟨lam_lim, fun n ↦ simplexExtVD (v_lim n), sel, hv_cont, ⟨K_v, hv_bdd'⟩,
    hsol, hsel_meas, hsel_mem, hsel_max, fun π₀ hπ₀ ↦ ?_⟩
  rcases h_strat π₀ hπ₀ with ⟨π_star, h_eval, h_star_eq, h_opt⟩
  exact ⟨π_star, h_eval, h_star_eq, fun π ↦ (h_opt π).trans_eq h_star_eq⟩

/-- **Counterexample to unaveraged `\eqref{eq:iteration}` ratio in Theorem 4.2 (`main.tex:468`)**:
in the deterministic $d = 1$ model with $r_0(t, \omega) = 1$, $\gamma = -1$, and
$c = h = (1/2)$, every bounded sequence $(\lambda^{(n)})_{n \in \mathbb{N}}$ satisfies
$\liminf_{n\to\infty} \lambda^{(n)} / (\gamma n) = 0$, whereas every admissible strategy $\pi$
attains $J(\pi) = 1 \ne 0$. -/
theorem raw_lambda_div_gamma_n_ne_optimal_value_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let h : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let r : ℕ → Unit → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let π₀ : Fin 1 → ℝ := fun _ ↦ 1
    IsValidCostRates c h ∧
    IsValidLogReturnModel P 1 (-1) r ∧
    π₀ ∈ PortfolioSimplex 1 ∧
    (∀ (lam : ℕ → ℝ), (∃ C : ℝ, ∀ n, |lam n| ≤ C) →
      liminf (fun n : ℕ ↦ lam n / ((-1 : ℝ) * (n : ℝ))) atTop = 0) ∧
    (∀ π : AdmissibleStrategy 1, longRunObjective P c h (-1) π₀ r π = 1) := by
  dsimp only
  have hch : IsValidCostRates (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 2) :=
    ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hr : IsValidLogReturnModel (Measure.dirac ()) 1 (-1) (fun _ _ _ ↦ (1 : ℝ)) :=
    { measurable := fun _ ↦ measurable_const
      identDistrib := fun _ ↦ IdentDistrib.refl aemeasurable_const
      indep := by
        rw [iIndepFun_iff]
        intro s f _
        rw [Measure.dirac_apply ()]
        by_cases h_all : ∀ i ∈ s, () ∈ f i
        · have h_mem : () ∈ ⋂ i ∈ s, f i := Set.mem_iInter₂.mpr h_all
          rw [Set.indicator_of_mem h_mem, Pi.one_apply]
          symm; refine Finset.prod_eq_one fun i hi ↦ ?_
          rw [Measure.dirac_apply (), Set.indicator_of_mem (h_all i hi), Pi.one_apply]
        · push Not at h_all
          rcases h_all with ⟨i₀, hi₀, h_nmem⟩
          have h_nmem' : () ∉ ⋂ i ∈ s, f i := fun h ↦ h_nmem (Set.mem_iInter₂.mp h i₀ hi₀)
          rw [Set.indicator_of_notMem h_nmem']
          symm; refine Finset.prod_eq_zero hi₀ ?_
          rw [Measure.dirac_apply (), Set.indicator_of_notMem h_nmem]
      integrable_return := fun _ ↦ integrable_const _
      integrable_exp_return := fun _ ↦ integrable_const _ }
  have hπ₀ : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ PortfolioSimplex 1 :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun _ ↦ zero_le_one, by simp⟩
  have h_raw : ∀ (lam : ℕ → ℝ), (∃ C : ℝ, ∀ n, |lam n| ≤ C) →
      liminf (fun n : ℕ ↦ lam n / ((-1 : ℝ) * (n : ℝ))) atTop = 0 := by
    rintro lam ⟨C, hC⟩
    have h_tendsto : Tendsto (fun n : ℕ ↦ lam n / ((-1 : ℝ) * (n : ℝ))) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_one, one_mul,
          abs_of_pos hn_pos]
        exact div_le_div_of_nonneg_right (hC n) hn_pos.le
    exact h_tendsto.liminf_eq
  have h_obj : ∀ π : AdmissibleStrategy 1,
      longRunObjective (Measure.dirac ()) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (-1)
        (fun _ ↦ 1) (fun _ _ _ ↦ 1) π = 1 := by
    intro π
    have h_eq1 : ∀ x ∈ PortfolioSimplex 1, x = fun _ : Fin 1 ↦ (1 : ℝ) := by
      intro x hx
      have h_sum := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx).2
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton] at h_sum
      ext i; fin_cases i; exact h_sum
    have h_step : ∀ (t : ℕ) (ω : Unit),
        stepLogWealth (fun _ : Fin 1 ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ 1) π
          (fun _ _ _ ↦ 1) t ω = 1 := by
      intro t ω
      have h_pre_eq : preWeight (fun _ : Fin 1 ↦ 1) π (fun _ _ _ ↦ 1) t ω =
          fun _ ↦ (1 : ℝ) :=
        h_eq1 _ (preWeight_mem_portfolioSimplex hπ₀ π (fun _ _ _ ↦ 1) t ω)
      have h_wt_eq : π.eval (fun _ _ _ ↦ 1) t ω = fun _ ↦ (1 : ℝ) :=
        h_eq1 _ (π.mem_simplex t _)
      rw [stepLogWealth_def, h_pre_eq, h_wt_eq, capitalDecay_self hch hπ₀,
        Real.log_one, add_zero]
      have h_dot : ((fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ expVec (fun _ : Fin 1 ↦ (1 : ℝ))) =
          Real.exp 1 := by simp [dotProduct, expVec_apply]
      rw [h_dot, Real.log_exp]
    have h_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        entropicUtility (Measure.dirac ()) (-1) (fun ω ↦
          ∑ t ∈ Finset.range n, stepLogWealth (fun _ : Fin 1 ↦ 1 / 2) (fun _ ↦ 1 / 2)
            (fun _ ↦ 1) π (fun _ _ _ ↦ 1) t ω)) atTop (nhds 1) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h_sum : (fun ω : Unit ↦ ∑ t ∈ Finset.range n,
          stepLogWealth (fun _ : Fin 1 ↦ 1 / 2) (fun _ ↦ 1 / 2)
            (fun _ ↦ 1) π (fun _ _ _ ↦ 1) t ω) = fun _ ↦ (n : ℝ) := by
        ext ω; simp only [h_step, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      simp only [h_sum, entropicUtility_const (Measure.dirac ()) (by norm_num : (-1 : ℝ) ≠ 0),
        inv_mul_cancel₀ hn_ne]
    exact h_tendsto.liminf_eq
  exact ⟨hch, hr, hπ₀, h_raw, h_obj⟩

end Theorem42

/-! ### 4. Theorem 4.3 (, $\gamma > 0$) -/

section Theorem43

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_simplexExtVD_comp_relativeShift_expVec {d : ℕ}
    (w : C(PortfolioSimplex d, ℝ)) {π' : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d) :
    Measurable (fun x : Fin d → ℝ ↦ simplexExtVD w (relativeShift π' (expVec x))) := by
  have h_eq : (fun x : Fin d → ℝ ↦ simplexExtVD w (relativeShift π' (expVec x))) =
      fun x ↦ w ⟨relativeShift π' (expVec x), relativeShift_expVec_mem_portfolioSimplex hπ' x⟩ := by
    ext x; exact simplexExtVD_of_mem w (relativeShift_expVec_mem_portfolioSimplex hπ' x)
  rw [h_eq]
  exact w.continuous.measurable.comp
    ((measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id)).subtype_mk
      (h := fun x ↦ relativeShift_expVec_mem_portfolioSimplex hπ' x))

private lemma convex_two_step_diff_of_convexOn {f : ℝ → ℝ} {γ α : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hf : ConvexOn ℝ (Set.Ioc 0 γ) f) (n : ℕ) :
    f (γ * Real.exp (-α * (n + 1 : ℕ))) - f (γ * Real.exp (-α * (n + 2 : ℕ))) ≤
      Real.exp (-α) * (f (γ * Real.exp (-α * n)) - f (γ * Real.exp (-α * (n + 1 : ℕ)))) := by
  let δ₀ := γ * Real.exp (-α * n)
  let δ₁ := γ * Real.exp (-α * (n + 1 : ℕ))
  let δ₂ := γ * Real.exp (-α * (n + 2 : ℕ))
  have hδ₀ : δ₀ ∈ Set.Ioc 0 γ :=
    (discountedParamSet_eq_Ioc_of_pos hγ) ▸ mul_exp_neg_nat_mem_discountedParamSet hγ.ne' hα n
  have hδ₂ : δ₂ ∈ Set.Ioc 0 γ :=
    (discountedParamSet_eq_Ioc_of_pos hγ) ▸ mul_exp_neg_nat_mem_discountedParamSet hγ.ne' hα (n + 2)
  let e := Real.exp (-α)
  have he_pos : 0 < e := Real.exp_pos (-α)
  let a := e / (1 + e)
  let b := 1 / (1 + e)
  have ha : 0 ≤ a := div_nonneg he_pos.le (by linarith)
  have hb : 0 ≤ b := div_nonneg zero_le_one (by linarith)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [ne_of_gt (by linarith : 0 < 1 + e)]; ring
  have h_comb : a * δ₀ + b * δ₂ = δ₁ := by
    have h1 : e * δ₀ = δ₁ := by
      dsimp [e, δ₀, δ₁]; push_cast
      rw [show -α * ((n : ℝ) + 1) = -α + -α * n by ring, Real.exp_add]; ring
    have h2 : δ₂ = e * δ₁ := by
      dsimp [e, δ₁, δ₂]; push_cast
      rw [show -α * ((n : ℝ) + 2) = -α + -α * ((n : ℝ) + 1) by ring, Real.exp_add]; ring
    dsimp [a, b]
    calc (e / (1 + e)) * δ₀ + (1 / (1 + e)) * δ₂
        = (e * δ₀ + δ₂) / (1 + e) := by ring
      _ = (δ₁ + e * δ₁) / (1 + e) := by rw [h1, h2]
      _ = δ₁ := by field_simp [ne_of_gt (by linarith : 0 < 1 + e)]
  have h_ineq := hf.2 hδ₀ hδ₂ ha hb hab
  simp only [smul_eq_mul] at h_ineq
  rw [h_comb] at h_ineq
  simp only [a, b] at h_ineq
  have h_mul := mul_le_mul_of_nonneg_left h_ineq (by linarith : 0 ≤ 1 + e)
  have h_lhs : (1 + e) * f δ₁ = f δ₁ + e * f δ₁ := by ring
  have h_rhs : (1 + e) * (e / (1 + e) * f δ₀ + 1 / (1 + e) * f δ₂) = e * f δ₀ + f δ₂ := by
    field_simp [ne_of_gt (by linarith : 0 < 1 + e)]
  rw [h_lhs, h_rhs] at h_mul
  calc f δ₁ - f δ₂
      = (e * f δ₀ - e * f δ₁) - ((e * f δ₀ + f δ₂) - (f δ₁ + e * f δ₁)) := by ring
    _ ≤ (e * f δ₀ - e * f δ₁) - 0 := sub_le_sub_left (sub_nonneg.mpr h_mul) _
    _ = e * (f δ₀ - f δ₁) := by ring

private lemma tendsto_diff_zero_of_antitone_add_of_bdd {u lam : ℕ → ℝ} {C : ℝ}
    (h_anti : Antitone fun n ↦ u n - u (n + 1) + lam n)
    (hlam_tendsto : ∃ l : ℝ, Tendsto lam atTop (nhds l))
    (hu_bdd : ∀ n, |u n| ≤ C) :
    Tendsto (fun n ↦ u n - u (n + 1)) atTop (nhds 0) := by
  rcases hlam_tendsto with ⟨l, hl⟩
  let z : ℕ → ℝ := fun n ↦ u n - u (n + 1) + lam n
  have hz_bdd : BddBelow (Set.range z) := by
    refine ⟨-(2 * C + (|l| + 1)), ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
    have h_ge_max : z (max n N) ≤ z n := h_anti (le_max_left n N)
    have h_lam_m : |lam (max n N) - l| < 1 := by
      simpa [Real.dist_eq] using hN (max n N) (le_max_right n N)
    dsimp [z] at h_ge_max
    linarith [(abs_le.mp (hu_bdd (max n N))).1, (abs_le.mp (hu_bdd (max n N + 1))).2,
      (abs_lt.mp h_lam_m).1, neg_abs_le l]
  have hz_tendsto : Tendsto z atTop (nhds (⨅ n, z n)) := tendsto_atTop_ciInf h_anti hz_bdd
  let c := (⨅ n, z n) - l
  have h_diff_tendsto : Tendsto (fun n ↦ u n - u (n + 1)) atTop (nhds c) := by
    simpa [z, c] using hz_tendsto.sub hl
  suffices hc : c = 0 by simpa [hc] using h_diff_tendsto
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (hu_bdd 0)
  by_contra hc_ne
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_diff_tendsto ((-c) / 2) (by linarith)
    have h_tele : ∀ m : ℕ, ∑ k ∈ Finset.range m, (u (N + k) - u (N + k + 1)) = u N - u (N + m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, show N + (m + 1) = N + m + 1 by omega]; ring
    obtain ⟨M, hM⟩ := exists_nat_gt ((4 * C + 2) / (-c))
    have h_sum_le : ∑ k ∈ Finset.range M, (u (N + k) - u (N + k + 1)) ≤ M * (c / 2) := by
      calc ∑ k ∈ Finset.range M, (u (N + k) - u (N + k + 1))
          ≤ ∑ _ ∈ Finset.range M, (c / 2) := Finset.sum_le_sum fun k _ ↦ by
            have h1 := hN (N + k) (Nat.le_add_right N k)
            rw [Real.dist_eq, abs_lt] at h1
            linarith
        _ = (M : ℝ) * (c / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [h_tele M] at h_sum_le
    have h_mul_lt : (M : ℝ) * (-c) > 4 * C + 2 := (div_lt_iff₀ (by linarith)).mp hM
    linarith [(abs_le.mp (hu_bdd N)).1, (abs_le.mp (hu_bdd (N + M))).2]
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_diff_tendsto (c / 2) (by linarith)
    have h_tele : ∀ m : ℕ, ∑ k ∈ Finset.range m, (u (N + k) - u (N + k + 1)) = u N - u (N + m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, show N + (m + 1) = N + m + 1 by omega]; ring
    obtain ⟨M, hM⟩ := exists_nat_gt ((4 * C + 2) / c)
    have h_sum_ge : M * (c / 2) ≤ ∑ k ∈ Finset.range M, (u (N + k) - u (N + k + 1)) := by
      calc (M : ℝ) * (c / 2)
          = ∑ _ ∈ Finset.range M, (c / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range M, (u (N + k) - u (N + k + 1)) := Finset.sum_le_sum fun k _ ↦ by
            have h1 := hN (N + k) (Nat.le_add_right N k)
            rw [Real.dist_eq, abs_lt] at h1
            linarith
    rw [h_tele M] at h_sum_ge
    have h_mul_gt : (M : ℝ) * c > 4 * C + 2 := (div_lt_iff₀ hc_pos).mp hM
    linarith [(abs_le.mp (hu_bdd N)).2, (abs_le.mp (hu_bdd (N + M))).1]

/-- **Theorem 4.3 (, `main.tex:506-557`, `\eqref{eq:Bellman0.2}`)**:
for $\gamma > 0$ under standing assumption `\eqref{A.1}`, there exist a constant $\lambda \in
\mathbb{R}$ and a continuous bounded function $v : \mathbb{R}^d \to \mathbb{R}$ solving the
stationary Bellman equation `\eqref{eq:Bellman0.2}`. -/
theorem exists_bellman02_of_pos {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : 0 < γ)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) :
    ∃ (lam : ℝ) (v : (Fin d → ℝ) → ℝ), ContinuousOn v (PortfolioSimplex d) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, |v π| ≤ M) ∧
      SatisfiesBellman02 P c h γ (r 0) lam v := by
  classical
  have : Nonempty (PortfolioSimplex d) := (portfolioSimplex_nonempty d).to_subtype
  rcases exists_vanishing_discount_recursiveBellman hr hch (ne_of_gt hγ) with
    ⟨α_seq, v_lim, lam_lim, hα_pos, hα_tendsto, hv_tendsto, hlam_tendsto, hv_bdd, hlam_bdd, hsol⟩
  have h_conv_step : ∀ (j n : ℕ) (π : PortfolioSimplex d),
      discountedIterFn (discountedValueFn P c h (α_seq j) (r 1)) π.1 γ (α_seq j) (n + 1) -
        discountedIterFn (discountedValueFn P c h (α_seq j) (r 1)) π.1 γ (α_seq j) (n + 2) +
        discountedStepConst (discountedValueFn P c h (α_seq j) (r 1)) γ (α_seq j) (n + 1) ≤
      Real.exp (-α_seq j) *
        (discountedIterFn (discountedValueFn P c h (α_seq j) (r 1)) π.1 γ (α_seq j) n -
          discountedIterFn (discountedValueFn P c h (α_seq j) (r 1)) π.1 γ (α_seq j) (n + 1) +
          discountedStepConst (discountedValueFn P c h (α_seq j) (r 1)) γ (α_seq j) n) := by
    intro j n π
    have h_pi := convex_two_step_diff_of_convexOn hγ (hα_pos j)
      (convexOn_discountedBellmanSol_param hr hch hγ (hα_pos j) π.2) n
    have h_hat := convex_two_step_diff_of_convexOn hγ (hα_pos j)
      (convexOn_discountedBellmanSol_param hr hch hγ (hα_pos j)
        (uniformWeight_mem_portfolioSimplex d)) n
    dsimp [discountedIterFn, discountedCenteredSol, discountedStepConst]
    linarith
  have hlam_anti : Antitone lam_lim := antitone_nat_of_succ_le fun n ↦ by
    have h_hat : ∀ j : ℕ,
        discountedStepConst (discountedValueFn P c h (α_seq j) (r 1)) γ (α_seq j) (n + 1) ≤
        Real.exp (-α_seq j) *
          discountedStepConst (discountedValueFn P c h (α_seq j) (r 1)) γ (α_seq j) n := by
      intro j
      have h1 := h_conv_step j n ⟨uniformWeight d, uniformWeight_mem_portfolioSimplex d⟩
      simp only [discountedIterFn, discountedCenteredSol, sub_self, zero_add] at h1
      exact h1
    have h_exp_tendsto : Tendsto (fun j ↦ Real.exp (-α_seq j)) atTop (nhds 1) := by
      simpa only [neg_zero, Real.exp_zero, Function.comp_def] using
        (Real.continuous_exp.continuousAt (x := -0)).tendsto.comp hα_tendsto.neg
    have h_rhs := h_exp_tendsto.mul (hlam_tendsto n)
    rw [one_mul] at h_rhs
    exact le_of_tendsto_of_tendsto (hlam_tendsto (n + 1)) h_rhs (Eventually.of_forall h_hat)
  set K_lam := |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) +
    |Real.log (capitalDecayLowerBound c h)|)
  have hlam_bddBelow : BddBelow (Set.range lam_lim) :=
    ⟨-K_lam, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hlam_bdd n)).1⟩
  set lam_star := ⨅ n, lam_lim n
  have hlam_lim_tendsto : Tendsto lam_lim atTop (nhds lam_star) :=
    tendsto_atTop_ciInf hlam_anti hlam_bddBelow
  have hz_anti : ∀ π : PortfolioSimplex d,
      Antitone fun n ↦ v_lim n π - v_lim (n + 1) π + lam_lim n := by
    intro π
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h_exp_tendsto : Tendsto (fun j ↦ Real.exp (-α_seq j)) atTop (nhds 1) := by
      simpa only [neg_zero, Real.exp_zero, Function.comp_def] using
        (Real.continuous_exp.continuousAt (x := -0)).tendsto.comp hα_tendsto.neg
    have h_rhs := h_exp_tendsto.mul
      (((hv_tendsto n π).sub (hv_tendsto (n + 1) π)).add (hlam_tendsto n))
    rw [one_mul] at h_rhs
    have h_lhs := ((hv_tendsto (n + 1) π).sub (hv_tendsto (n + 2) π)).add (hlam_tendsto (n + 1))
    exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun j ↦ h_conv_step j n π)
  have hv_diff_zero : ∀ π : PortfolioSimplex d,
      Tendsto (fun n ↦ v_lim n π - v_lim (n + 1) π) atTop (nhds 0) := fun π ↦
    tendsto_diff_zero_of_antitone_add_of_bdd (hz_anti π) ⟨lam_star, hlam_lim_tendsto⟩
      (fun n ↦ hv_bdd n π)
  set K_v := |γ| * |Real.log (capitalDecayLowerBound c h)|
  have hv_equi : Equicontinuous fun n : ℕ ↦ ⇑(v_lim n) := fun π₀ U hU ↦ by
    rcases Metric.uniformity_basis_dist.mem_iff.mp hU with ⟨ε, hε, hεU⟩
    rcases Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_log_capitalDecay hch)
      (ε / (2 * |γ|)) (div_pos hε (by positivity)) with ⟨η, hη_pos, hη⟩
    refine Metric.nhds_basis_ball.eventually_iff.mpr ⟨η, hη_pos, fun π h_dist n ↦ hεU ?_⟩
    change dist (v_lim n π₀) (v_lim n π) < ε
    rw [Real.dist_eq, abs_sub_comm]
    have h_osc : |v_lim n π - v_lim n π₀| ≤
        sSup ((fun π' ↦ |γ| * |Real.log (capitalDecay c h π.1 π' /
          capitalDecay c h π₀.1 π')|) '' PortfolioSimplex d) := by
      refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        ((hv_tendsto n π).sub (hv_tendsto n π₀))) (Eventually.of_forall fun j ↦ ?_)
      rcases discountedValueFn_bdd (γ := γ) hr hch (hα_pos j) with ⟨M, _, hM⟩
      exact abs_discountedCenteredSol_sub_le hr hch (hα_pos j)
        (discountedValueFn_continuousOn (γ := γ) hr hch (hα_pos j)) hM
        (discountedValueFn_isDiscountedBellmanSol hr hch (hα_pos j)) π.2 π₀.2
        (mul_exp_neg_nat_mem_discountedParamSet (ne_of_gt hγ) (hα_pos j) n)
    have h_sup_le : sSup ((fun π' ↦ |γ| * |Real.log (capitalDecay c h π.1 π' /
        capitalDecay c h π₀.1 π')|) '' PortfolioSimplex d) ≤ ε / 2 := by
      refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
      rintro _ ⟨π', hπ', rfl⟩
      have h_log := hη (π.1, π') ⟨π.2, hπ'⟩ (π₀.1, π') ⟨π₀.2, hπ'⟩
        (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp h_dist, by simpa using hη_pos⟩)
      rw [Real.dist_eq, ← Real.log_div (capitalDecay_pos hch π.2 hπ').ne'
        (capitalDecay_pos hch π₀.2 hπ').ne'] at h_log
      exact (mul_le_mul_of_nonneg_left h_log.le (abs_nonneg γ)).trans_eq
        (by field_simp [ne_of_gt (abs_pos.mpr (ne_of_gt hγ))])
    linarith
  have hv_pt_compact : ∀ π : PortfolioSimplex d,
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ n : ℕ, v_lim n π ∈ Q := fun π ↦
    ⟨Set.Icc (-K_v) K_v, isCompact_Icc, fun n ↦
      ⟨by linarith [(abs_le.mp (hv_bdd n π)).1], by linarith [(abs_le.mp (hv_bdd n π)).2]⟩⟩
  have h_comp_v := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hv_equi hv_pt_compact
  rcases (h_comp_v.prod h_comp_v).tendsto_subseq
    (x := fun n : ℕ ↦ (v_lim n, v_lim (n + 1))) (fun n ↦
      ⟨subset_closure (Set.mem_range_self n), subset_closure (Set.mem_range_self (n + 1))⟩)
    with ⟨⟨v_star, v_next⟩, _, ψ, hψ_mono, hψ_lim⟩
  have hv0_tendsto : Tendsto (fun k ↦ v_lim (ψ k)) atTop (nhds v_star) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hv1_tendsto : Tendsto (fun k ↦ v_lim (ψ k + 1)) atTop (nhds v_next) :=
    continuous_snd.continuousAt.tendsto.comp hψ_lim
  have hv_next_eq : v_next = v_star := by
    ext π
    have h0 := tendsto_eval_of_tendsto_continuousMap hv0_tendsto π
    have h1 := tendsto_eval_of_tendsto_continuousMap hv1_tendsto π
    have hdiff := (hv_diff_zero π).comp hψ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 (by simpa [sub_sub_cancel] using h0.sub hdiff)
  rw [hv_next_eq] at hv1_tendsto
  let v_ext : (Fin d → ℝ) → ℝ := simplexExtVD v_star
  have hv_ext_cont : ContinuousOn v_ext (PortfolioSimplex d) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (PortfolioSimplex d).domRestrict v_ext = v_star by
        ext x; exact simplexExtVD_of_mem _ x.2]
    exact v_star.continuous
  have hv_ext_bdd : ∀ π ∈ PortfolioSimplex d, |v_ext π| ≤ ‖v_star‖ := fun π hπ ↦ by
    dsimp [v_ext]; rw [simplexExtVD_of_mem _ hπ]
    simpa [Real.norm_eq_abs] using v_star.norm_coe_le_norm ⟨π, hπ⟩
  refine ⟨lam_star, v_ext, hv_ext_cont, ⟨‖v_star‖, hv_ext_bdd⟩, fun π hπ ↦ ?_⟩
  let w_star_const : (Fin d → ℝ) → ℝ → ℝ := fun x _ ↦ v_ext x
  have hw_star_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ w_star_const p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ) :=
    hv_ext_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have hw_star_bdd : ∀ x ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ,
      |w_star_const x δ| ≤ ‖v_star‖ := fun x hx _ _ ↦ hv_ext_bdd x hx
  have h_op_star_eq : discountedBellmanOp P c h 1 (r 1) w_star_const π γ =
      γ * sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
        Real.log (π' ⬝ᵥ expVec (r 0 ω)) + Real.log (capitalDecay c h π π') +
          γ⁻¹ * v_ext (relativeShift π' (expVec (r 0 ω))))) '' PortfolioSimplex d) := by
    rw [discountedBellmanOp_def]; congr 2; ext y; simp only [Set.mem_image]
    refine exists_congr fun π' ↦ and_congr_right fun hπ' ↦ ?_
    have h_meas : Measurable (fun x : Fin d → ℝ ↦
        Real.log (π' ⬝ᵥ expVec x) + Real.log (capitalDecay c h π π') +
          γ⁻¹ * v_ext (relativeShift π' (expVec x))) :=
      ((Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply i)))).add
        measurable_const).add (measurable_const.mul
          (measurable_simplexExtVD_comp_relativeShift_expVec v_star hπ'))
    dsimp [w_star_const]
    rw [entropicUtility_comp_return_eq hr h_meas]
  dsimp [v_ext]
  rw [simplexExtVD_of_mem v_star hπ, ← h_op_star_eq]
  have h_lhs_k : Tendsto (fun k ↦ v_lim (ψ k) ⟨π, hπ⟩ + lam_lim (ψ k)) atTop
      (nhds (v_star ⟨π, hπ⟩ + lam_star)) :=
    (tendsto_eval_of_tendsto_continuousMap hv0_tendsto ⟨π, hπ⟩).add
      (hlam_lim_tendsto.comp hψ_mono.tendsto_atTop)
  have h_rhs_k : Tendsto (fun k ↦ v_lim (ψ k) ⟨π, hπ⟩ + lam_lim (ψ k)) atTop
      (nhds (discountedBellmanOp P c h 1 (r 1) w_star_const π γ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hv1_tendsto)
    rw [Real.norm_eq_abs]
    let u_k : (Fin d → ℝ) → ℝ → ℝ := fun x _ ↦ simplexExtVD (v_lim (ψ k + 1)) x
    have hu_k_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ u_k p.1 p.2)
        (PortfolioSimplex d ×ˢ discountedParamSet γ) := by
      have h_dom : ContinuousOn (simplexExtVD (v_lim (ψ k + 1))) (PortfolioSimplex d) := by
        rw [continuousOn_iff_continuous_domRestrict,
          show (PortfolioSimplex d).domRestrict (simplexExtVD (v_lim (ψ k + 1))) =
            v_lim (ψ k + 1) by ext x; exact simplexExtVD_of_mem _ x.2]
        exact (v_lim (ψ k + 1)).continuous
      exact h_dom.comp continuous_fst.continuousOn fun p hp ↦ hp.1
    have hu_k_bdd : ∀ x ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |u_k x δ| ≤ K_v :=
      fun x hx _ _ ↦ by
        dsimp [u_k]; rw [simplexExtVD_of_mem _ hx]; exact hv_bdd (ψ k + 1) ⟨x, hx⟩
    have h_sol_k : v_lim (ψ k) ⟨π, hπ⟩ + lam_lim (ψ k) =
        discountedBellmanOp P c h 1 (r 1) u_k π γ := by
      have h1 := hsol (ψ k) π hπ
      dsimp only at h1
      rw [simplexExtVD_of_mem (v_lim (ψ k)) hπ] at h1
      rw [h1, discountedBellmanOp_def]; congr 2; ext y; simp only [Set.mem_image]
      refine exists_congr fun π' ↦ and_congr_right fun hπ' ↦ ?_
      have h_meas : Measurable (fun x : Fin d → ℝ ↦
          Real.log (π' ⬝ᵥ expVec x) + Real.log (capitalDecay c h π π') +
            γ⁻¹ * simplexExtVD (v_lim (ψ k + 1)) (relativeShift π' (expVec x))) :=
        ((Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply i)))).add
          measurable_const).add (measurable_const.mul
            (measurable_simplexExtVD_comp_relativeShift_expVec (v_lim (ψ k + 1)) hπ'))
      dsimp [u_k]
      rw [entropicUtility_comp_return_eq hr h_meas]
    rw [h_sol_k]
    exact abs_discountedBellmanOp_sub_le hr hch hu_k_cont hu_k_bdd hw_star_cont hw_star_bdd
      zero_lt_one hπ (self_mem_discountedParamSet hγ.ne') (norm_nonneg _) fun x hx ↦ by
        dsimp [u_k, w_star_const, v_ext]
        rw [simplexExtVD_of_mem _ hx, simplexExtVD_of_mem _ hx]
        simpa [Real.norm_eq_abs] using (v_lim (ψ k + 1) - v_star).norm_coe_le_norm ⟨x, hx⟩
  exact tendsto_nhds_unique h_lhs_k h_rhs_k

/-- **Theorem 4.3 (, `main.tex:506`, `\eqref{eq:Bellman0}`)**:
for $\gamma > 0$ under standing assumption `\eqref{A.1}`, there exist a constant $\lambda \in
\mathbb{R}$ and a continuous bounded function $v : \mathbb{R}^d \to \mathbb{R}$ solving the
stationary Bellman equation `\eqref{eq:Bellman0}`. -/
theorem exists_bellman0_of_pos {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : 0 < γ)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) :
    ∃ (lam : ℝ) (v : (Fin d → ℝ) → ℝ), ContinuousOn v (PortfolioSimplex d) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, |v π| ≤ M) ∧
      SatisfiesBellman0 P c h γ (r 0) lam v := by
  rcases exists_bellman02_of_pos hch hγ hr with ⟨lam, v, hv_cont, ⟨M, hv_bdd⟩, hsol⟩
  refine ⟨γ⁻¹ * lam, fun π ↦ γ⁻¹ * v π, hv_cont.const_smul γ⁻¹, ⟨|γ⁻¹| * M, fun π hπ ↦ ?_⟩,
    satisfiesBellman0_of_satisfiesBellman02 P c h (ne_of_gt hγ) (r 0) lam v hsol⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bdd π hπ) (abs_nonneg _)

/-- **Theorem 4.3 (, `main.tex:506-513`, full Bellman solution and selector
optimality)**: for $\gamma > 0$ under standing assumption `\eqref{A.1}`, there exist a constant
$\lambda \in \mathbb{R}$, a continuous bounded function $v : \mathbb{R}^d \to \mathbb{R}$ solving
`\eqref{eq:Bellman0.2}`, and a Borel-measurable Bellman selector
`sel : (Fin d → ℝ) → Fin d → ℝ` such that, for every initial allocation $\pi_0 \in \mathcal{S}$,
the Bellman value $\Lambda := \lambda / \gamma$ equals $\sup_\pi J(\pi)$ and is attained by the
admissible Markov feedback strategy $\pi^*$ generated by `sel`. -/
theorem exists_optimal_strategy_of_pos {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : 0 < γ)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) :
    ∃ (lam : ℝ) (v : (Fin d → ℝ) → ℝ) (sel : (Fin d → ℝ) → Fin d → ℝ),
      ContinuousOn v (PortfolioSimplex d) ∧
      (∃ M : ℝ, ∀ π ∈ PortfolioSimplex d, |v π| ≤ M) ∧
      SatisfiesBellman02 P c h γ (r 0) lam v ∧
      Measurable sel ∧
      (∀ π, sel π ∈ PortfolioSimplex d) ∧
      (∀ π ∈ PortfolioSimplex d,
        bellmanKernel P c h γ (r 0) v π (sel π) =
          sSup ((fun π' ↦ bellmanKernel P c h γ (r 0) v π π') '' PortfolioSimplex d)) ∧
      ∀ π₀ ∈ PortfolioSimplex d, ∃ π_star : AdmissibleStrategy d,
        (∀ t ω, π_star.eval r t ω = sel (preWeight π₀ π_star r t ω)) ∧
        longRunObjective P c h γ π₀ r π_star = lam / γ ∧
        ∀ π : AdmissibleStrategy d, longRunObjective P c h γ π₀ r π ≤ lam / γ := by
  rcases exists_bellman02_of_pos hch hγ hr with ⟨lam, v, hv_cont, hv_bdd, hsol⟩
  rcases exists_optimal_strategy_of_satisfiesBellman02 hch (ne_of_gt hγ) hr hv_cont hsol with
    ⟨sel, hsel_meas, hsel_mem, hsel_max, h_strat⟩
  exact ⟨lam, v, sel, hv_cont, hv_bdd, hsol, hsel_meas, hsel_mem, hsel_max, h_strat⟩

end Theorem43

end Papers.arxiv_2201_02828
