module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "On Robustness in
   Nonconvex Optimization with Application to Defense Planning", arXiv:2208.09725,
   https://arxiv.org/abs/2208.09725. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09725.SensitivityTheorem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Defense Planning Applications and Non-Vacuity Instantiations

Formalization of the three military operations research models from Section 3
of `arXiv:2208.09725` together with non-vacuity instantiations of Theorem 2.1
and Corollary 2.2:

1. **Search for Lost Aircraft** (Subsection 3.1): mixed-integer nonlinear search allocation model
   with $s = 20$ ocean squares, prior debris probabilities $\beta_k$, sweep width parameters
   $\bar u^k = 20$, compact mixed-binary feasible set, and closed-form partial gradient
   $\nabla_1 f_{1k}(u^k, x)$.
2. **Technology Investment** (Subsection 3.2): US Army R&D portfolio model with $T = 10$
   technologies, $N = 100$ scenarios across $3$ capability areas ($s = 300$ blocks), $5$-piece
   convex piecewise-linear gap penalty $h(\gamma)$ vanishing identically on $[0, 5]$, and compact
   mixed-binary investment bounds $\underline{b}_t y_t \le z_t \le \bar b_t y_t$.
3. **Missile Load Planner** (Subsection 3.3): US Navy mixed-integer loadout model with $r_k = 2$
   items per block ($f_{1k} = 0$ and shortfall penalty $f_{2k}$ linear in `missilesmin`) and
   exact partial gradient $\nabla_1 f_{2k}(u^k, x)$.

## Main declarations

- `Papers.arxiv_2208_09725.searchPriorProbs` and
  `Papers.arxiv_2208_09725.search_sensitivity_and_radius_bound`:
  Search for Lost Aircraft model and instantiation of Theorem 2.1 and Corollary 2.2.
- `Papers.arxiv_2208_09725.techGapPenalty_eq_zero_of_mem_Icc` and
  `Papers.arxiv_2208_09725.tech_radius_sensitivity`:
  Technology Investment gap penalty $h(\gamma) = 0$ on $[0, 5]$ and Corollary 2.2 instantiation.
- `Papers.arxiv_2208_09725.missileBlockObj` and
  `Papers.arxiv_2208_09725.missile_radius_sensitivity`:
  Missile Load Planner $r_k = 2$ block objective and Corollary 2.2 instantiation.

## Source correspondence

Anchored to `Royset_elastic_rev_arxiv.tex` (`arXiv:2208.09725`,
Section 3, ):

- Subsection 3.1 (Search for Lost Aircraft, p. 5–6): `searchPriorProbs`, `searchFeasibleSet`,
  `searchBlockObj`, `partialGrad1_searchBlockObj`, `search_sensitivity_and_radius_bound`.
- Subsection 3.2 (Technology Investment, p. 6–7): `techGapPenalty`,
  `techGapPenalty_eq_zero_of_mem_Icc`, `techFeasibleSet`, `tech_radius_sensitivity`.
- Subsection 3.3 (Missile Load Planner, p. 8–9): `missileBlockObj`,
  `partialGrad1_missileBlockObj`, `missile_radius_sensitivity`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2208_09725

/-! ### Subsection 3.1: Search for Lost Aircraft -/

section SearchForLostAircraft

/-- Prior debris probabilities $\beta_k$ for $s = 20$ ocean squares in Subsection 3.1:
`0.02` for squares 1–5, `0.04` for 6–10, `0.06` for 11–15, and `0.08` for 16–20. -/
def searchPriorProbs (k : Fin 20) : ℝ :=
  if k.1 < 5 then 0.02
  else if k.1 < 10 then 0.04
  else if k.1 < 15 then 0.06
  else 0.08

/-- Every prior debris probability $\beta_k$ is strictly positive. -/
theorem searchPriorProbs_pos (k : Fin 20) : 0 < searchPriorProbs k := by
  dsimp [searchPriorProbs]
  split_ifs <;> norm_num

/-- The prior debris probabilities across the $s = 20$ squares sum to $1$. -/
theorem sum_searchPriorProbs : ∑ k : Fin 20, searchPriorProbs k = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, searchPriorProbs]
  norm_num

/-- Mixed-binary feasible set $X_{\text{search}}$ in Subsection 3.1 for $x = (y, z) \in
\mathbb{R}^s \times \mathbb{R}^s$: $y_k \in \{0, 1\}$, $0 \le z_k \le \tau y_k$,
$\sum_{k=1}^s z_k \le \tau$, and $\sum_{k=1}^s y_k \le \kappa$. -/
def searchFeasibleSet (s : ℕ) (τ κ : ℝ) : Set (DecisionSpace (s + s)) :=
  {x | (∀ k : Fin s, x.ofLp (Fin.castAdd s k) ∈ ({0, 1} : Set ℝ)) ∧
    (∀ k : Fin s, 0 ≤ x.ofLp (Fin.natAdd s k)) ∧
    (∀ k : Fin s, x.ofLp (Fin.natAdd s k) ≤ τ * x.ofLp (Fin.castAdd s k)) ∧
    (∑ k : Fin s, x.ofLp (Fin.natAdd s k) ≤ τ) ∧
    (∑ k : Fin s, x.ofLp (Fin.castAdd s k) ≤ κ)}

/-- For any $\tau \ge 0$ and $\kappa \ge 0$, `searchFeasibleSet s τ κ` is nonempty
(containing $0$). -/
theorem searchFeasibleSet_nonempty {s : ℕ} {τ κ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) :
    (searchFeasibleSet s τ κ).Nonempty := by
  refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp
  · intro k
    simp
  · intro k
    simp
  · simpa using hτ
  · simpa using hκ

/-- For any $\tau \ge 0$ and $\kappa \ge 0$, `searchFeasibleSet s τ κ` is compact. -/
theorem searchFeasibleSet_isCompact (s : ℕ) {τ κ : ℝ} (hτ : 0 ≤ τ) (_hκ : 0 ≤ κ) :
    IsCompact (searchFeasibleSet s τ κ) := by
  have hclosed : IsClosed (searchFeasibleSet s τ κ) := by
    have h1 : IsClosed {x : DecisionSpace (s + s) |
        ∀ k : Fin s, x.ofLp (Fin.castAdd s k) ∈ ({0, 1} : Set ℝ)} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ ?_
      have h01 : ({0, 1} : Set ℝ) = {0} ∪ {1} := by ext z; simp [or_comm]
      rw [h01]
      exact (isClosed_singleton.union isClosed_singleton).preimage
        (PiLp.continuous_apply 2 (fun _ : Fin (s + s) ↦ ℝ) (Fin.castAdd s k))
    have h2 : IsClosed {x : DecisionSpace (s + s) |
        ∀ k : Fin s, 0 ≤ x.ofLp (Fin.natAdd s k)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_le (continuous_const (y := (0 : ℝ)))
        (PiLp.continuous_apply 2 (fun _ : Fin (s + s) ↦ ℝ) (Fin.natAdd s k))
    have h3 : IsClosed {x : DecisionSpace (s + s) |
        ∀ k : Fin s, x.ofLp (Fin.natAdd s k) ≤ τ * x.ofLp (Fin.castAdd s k)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_le
        (PiLp.continuous_apply 2 (fun _ : Fin (s + s) ↦ ℝ) (Fin.natAdd s k))
        ((continuous_const (y := τ)).mul
          (PiLp.continuous_apply 2 (fun _ : Fin (s + s) ↦ ℝ) (Fin.castAdd s k)))
    have hsum_nat : ∀ (S : Finset (Fin s)),
        Continuous (fun x : DecisionSpace (s + s) ↦ ∑ k ∈ S, x.ofLp (Fin.natAdd s k)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        have heq : (fun x : DecisionSpace (s + s) ↦ ∑ k ∈ insert a t, x.ofLp (Fin.natAdd s k)) =
            fun x : DecisionSpace (s + s) ↦
              x.ofLp (Fin.natAdd s a) + ∑ k ∈ t, x.ofLp (Fin.natAdd s k) := by
          ext x; exact Finset.sum_insert hat
        rw [heq]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (s + s) ↦ ℝ) (Fin.natAdd s a)).add ih
    have hsum_cast : ∀ (S : Finset (Fin s)),
        Continuous (fun x : DecisionSpace (s + s) ↦ ∑ k ∈ S, x.ofLp (Fin.castAdd s k)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        have heq : (fun x : DecisionSpace (s + s) ↦ ∑ k ∈ insert a t, x.ofLp (Fin.castAdd s k)) =
            fun x : DecisionSpace (s + s) ↦
              x.ofLp (Fin.castAdd s a) + ∑ k ∈ t, x.ofLp (Fin.castAdd s k) := by
          ext x; exact Finset.sum_insert hat
        rw [heq]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (s + s) ↦ ℝ) (Fin.castAdd s a)).add ih
    have h4 : IsClosed {x : DecisionSpace (s + s) |
        ∑ k : Fin s, x.ofLp (Fin.natAdd s k) ≤ τ} :=
      isClosed_le (hsum_nat Finset.univ) (continuous_const (y := τ))
    have h5 : IsClosed {x : DecisionSpace (s + s) |
        ∑ k : Fin s, x.ofLp (Fin.castAdd s k) ≤ κ} :=
      isClosed_le (hsum_cast Finset.univ) (continuous_const (y := κ))
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  let R : ℝ := Real.sqrt ((s : ℝ) * (1 + τ ^ 2))
  refine (isCompact_closedBall (0 : DecisionSpace (s + s)) R).of_isClosed_subset hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hx with ⟨hy01, hz_nn, hz_le, _, _⟩
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by positivity), Fin.sum_univ_add]
    have hy_sum : ∑ k : Fin s, ‖x.ofLp (Fin.castAdd s k)‖ ^ 2 ≤ (s : ℝ) := by
      have hterm : ∀ k : Fin s, ‖x.ofLp (Fin.castAdd s k)‖ ^ 2 ≤ 1 := by
        intro k
        rcases hy01 k with h0 | h1
        · simp [h0]
        · rw [Set.mem_singleton_iff] at h1
          simp [h1]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      simpa using hsum
    have hz_sum : ∑ k : Fin s, ‖x.ofLp (Fin.natAdd s k)‖ ^ 2 ≤ (s : ℝ) * τ ^ 2 := by
      have hterm : ∀ k : Fin s, ‖x.ofLp (Fin.natAdd s k)‖ ^ 2 ≤ τ ^ 2 := by
        intro k
        have hy_le : x.ofLp (Fin.castAdd s k) ≤ 1 := by
          rcases hy01 k with h0 | h1
          · linarith
          · rw [Set.mem_singleton_iff] at h1; linarith
        have hz_ub : x.ofLp (Fin.natAdd s k) ≤ τ :=
          (hz_le k).trans (by nlinarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (hz_nn k)]
        exact pow_le_pow_left₀ (hz_nn k) hz_ub 2
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      simpa using hsum
    linarith
  have hnn : 0 ≤ R := Real.sqrt_nonneg _
  by_contra hgt
  push Not at hgt
  have hsq_gt : R ^ 2 < ‖x‖ ^ 2 := (sq_lt_sq₀ hnn (norm_nonneg _)).2 hgt
  linarith

/-- Block objective $f_{1k}(u^k, x) = \beta_k \exp(-\eta u^k z_k / \alpha)$ in Subsection 3.1
($r_k = 1$, $m_k = 1$). -/
noncomputable def searchBlockObj {s : ℕ} (η α : ℝ) (β : Fin s → ℝ) (k : Fin s)
    (uk : BlockSpace (fun _ : Fin s ↦ 1) k) (x : DecisionSpace (s + s)) : ℝ :=
  β k * Real.exp (-η * uk.ofLp 0 * x.ofLp (Fin.natAdd s k) / α)

/-- Smoothness (`ContDiff ℝ 1`) of `searchBlockObj`. -/
theorem searchBlockObj_contDiff {s : ℕ} (η α : ℝ) (β : Fin s → ℝ) (k : Fin s) :
    ContDiff ℝ 1 (Function.uncurry (searchBlockObj η α β k)) := by
  have hcoord1 : ContDiff ℝ 1
      (fun p : BlockSpace (fun _ : Fin s ↦ 1) k × DecisionSpace (s + s) ↦ p.1.ofLp 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).contDiff.comp
      contDiff_fst
  have hcoord2 : ContDiff ℝ 1
      (fun p : BlockSpace (fun _ : Fin s ↦ 1) k × DecisionSpace (s + s) ↦
        p.2.ofLp (Fin.natAdd s k)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd s k)).comp
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (s + s) ↦ ℝ)).toContinuousLinearMap).contDiff.comp contDiff_snd
  have hexp : ContDiff ℝ 1
      (fun p : BlockSpace (fun _ : Fin s ↦ 1) k × DecisionSpace (s + s) ↦
        -η * p.1.ofLp 0 * p.2.ofLp (Fin.natAdd s k) / α) :=
    (((contDiff_const.mul hcoord1).mul hcoord2).div_const α)
  exact contDiff_const.mul hexp.exp

/-- Closed-form partial gradient $\nabla_1 f_{1k}(u^k, x)$ for the Search for Lost Aircraft
model. -/
theorem partialGrad1_searchBlockObj {s : ℕ} (η α : ℝ) (β : Fin s → ℝ) (k : Fin s)
    (uk : BlockSpace (fun _ : Fin s ↦ 1) k) (x : DecisionSpace (s + s)) :
    partialGrad1 (fun j (_ : Fin 1) ↦ searchBlockObj η α β j) k 0 uk x =
      EuclideanSpace.single 0
        (-β k * (η * x.ofLp (Fin.natAdd s k) / α) *
          Real.exp (-η * uk.ofLp 0 * x.ofLp (Fin.natAdd s k) / α)) := by
  let c : ℝ := -β k * (η * x.ofLp (Fin.natAdd s k) / α) *
    Real.exp (-η * uk.ofLp 0 * x.ofLp (Fin.natAdd s k) / α)
  have hd_eval : HasFDerivAt
      (fun z : BlockSpace (fun _ : Fin s ↦ 1) k ↦ z.ofLp 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) ∘L
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap) uk :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).hasFDerivAt
  have hd_arg : HasFDerivAt
      (fun z : BlockSpace (fun _ : Fin s ↦ 1) k ↦
        -η * z.ofLp 0 * x.ofLp (Fin.natAdd s k) / α)
      ((-η * x.ofLp (Fin.natAdd s k) / α) •
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) ∘L
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap)) uk := by
    have h1 := ((hd_eval.const_mul (-η)).mul_const (x.ofLp (Fin.natAdd s k))).mul_const α⁻¹
    have hfn : (fun z : BlockSpace (fun _ : Fin s ↦ 1) k ↦
        -η * z.ofLp 0 * x.ofLp (Fin.natAdd s k) * α⁻¹) =
        fun z ↦ -η * z.ofLp 0 * x.ofLp (Fin.natAdd s k) / α := by
      ext z; ring
    rw [hfn] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hd_obj : HasFDerivAt (fun z : BlockSpace (fun _ : Fin s ↦ 1) k ↦
      searchBlockObj η α β k z x) (innerSL ℝ (EuclideanSpace.single 0 c)) uk := by
    have h1 := (hd_arg.exp).const_mul (β k)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, conj_trivial, smul_eq_mul, c]
    rw [ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.2 hd_obj).gradient

/-- Non-vacuity instantiation of Theorem 2.1 and Corollary 2.2 on the Search for Lost Aircraft
model (`s = 20`, $\eta = 200$, $\alpha = 3600$,
$\tau = 20$, $\kappa = 8$, nominal sweep width $\bar u^k = 20$). -/
theorem search_sensitivity_and_radius_bound :
    let s := 20
    let m : Fin s → ℕ := fun _ ↦ 1
    let r : Fin s → ℕ := fun _ ↦ 1
    let hr : ∀ k : Fin s, 0 < r k := fun _ ↦ zero_lt_one
    let f₀ : DecisionSpace (s + s) → ℝ := fun _ ↦ 0
    let f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace (s + s) → ℝ :=
      fun k _ ↦ searchBlockObj 200 3600 searchPriorProbs k
    let normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k) := fun _ ↦ normSeminorm ℝ _
    let X := searchFeasibleSet s 20 8
    let uBar : ParamSpace m := WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 20))
    VariationalAnalysis.IsLocallyLipschitzAt (minValueFun hr f₀ f X normK)
        (WithLp.toLp 2 (uBar, (0 : ℝ))) ∧
      localLipschitzModulus (minValueFun hr f₀ f X normK)
          (WithLp.toLp 2 (uBar, (0 : ℝ))) ≤
        sensitivityRadiusBound hr f₀ f X normK uBar ∧
      VariationalAnalysis.IsLocallyLipschitzAt (radiusMinValueFun hr f₀ f X normK uBar) 0 ∧
      localLipschitzModulus (radiusMinValueFun hr f₀ f X normK uBar) 0 ≤
        radiusSensitivityBound hr f₀ f X normK uBar := by
  intro s m r hr f₀ f normK X uBar
  have hf₀_lip : LocallyLipschitz f₀ :=
    fun x₀ ↦ ⟨0, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by simp [f₀]⟩
  have hnormK : ∀ k : Fin s, IsNormOn (normK k) := fun k ↦ isNormOn_normSeminorm (BlockSpace m k)
  have hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)) :=
    fun k _ ↦ searchBlockObj_contDiff 200 3600 searchPriorProbs k
  have hX_ne : X.Nonempty := searchFeasibleSet_nonempty (by norm_num) (by norm_num)
  have hX_comp : IsCompact X := searchFeasibleSet_isCompact s (by norm_num) (by norm_num)
  have hthm := sensitivity_theorem hr hf₀_lip hnormK hf_c1 hX_ne hX_comp uBar
  have hcor := radius_sensitivity_corollary hr hf₀_lip hnormK hf_c1 hX_ne hX_comp uBar
  exact ⟨hthm.1, hthm.2.1, hcor.1, hcor.2.1⟩

end SearchForLostAircraft

/-! ### Subsection 3.2: Technology Investment -/

section TechnologyInvestment

/-- Slopes $\alpha_1, \dots, \alpha_5$ of the piecewise-linear gap penalty $h(\gamma)$ in
Subsection 3.2: $(\alpha_1, 4, 40, 400, 0)$ where $\alpha_1 \in \{-2, -5\}$. -/
def techPenaltySlopes (α₁ : ℝ) : Fin 5 → ℝ
  | 0 => α₁
  | 1 => 4
  | 2 => 40
  | 3 => 400
  | 4 => 0

/-- Intercepts $\beta_1, \dots, \beta_5$ of the piecewise-linear gap penalty $h(\gamma)$ in
Subsection 3.2: $(0, -20, -380, -7580, 0)$. -/
def techPenaltyIntercepts : Fin 5 → ℝ
  | 0 => 0
  | 1 => -20
  | 2 => -380
  | 3 => -7580
  | 4 => 0

/-- Piecewise-linear gap penalty $h(\gamma) = \max_{i=1,\dots,5} (\alpha_i \gamma + \beta_i)$ in
Subsection 3.2. -/
def techGapPenalty (α₁ γ : ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i : Fin 5 ↦ techPenaltySlopes α₁ i * γ + techPenaltyIntercepts i)

/-- For $\alpha_1 \le 0$ and any gap $\gamma \in [0, 5]$, `techGapPenalty α₁ γ = 0` (zero penalty
for meeting capability needs within the 0–5% target gap). -/
theorem techGapPenalty_eq_zero_of_mem_Icc {α₁ γ : ℝ} (hα₁ : α₁ ≤ 0) (hγ : γ ∈ Icc (0 : ℝ) 5) :
    techGapPenalty α₁ γ = 0 := by
  refine le_antisymm ?_ ?_
  · rw [techGapPenalty, Finset.sup'_le_iff]
    intro i _
    fin_cases i <;>
      simp only [techPenaltySlopes, techPenaltyIntercepts] <;>
      nlinarith [hγ.1, hγ.2]
  · have h4 := Finset.le_sup'
      (fun i : Fin 5 ↦ techPenaltySlopes α₁ i * γ + techPenaltyIntercepts i)
      (Finset.mem_univ (4 : Fin 5))
    dsimp [techGapPenalty, techPenaltySlopes, techPenaltyIntercepts] at h4 ⊢
    linarith

/-- For any gap $\gamma \ge 5$, `techGapPenalty α₁ γ ≥ 4 * (γ - 5)`. -/
theorem techGapPenalty_ge_four_mul_sub_five (α₁ γ : ℝ) :
    4 * (γ - 5) ≤ techGapPenalty α₁ γ := by
  have h1 := Finset.le_sup'
    (fun i : Fin 5 ↦ techPenaltySlopes α₁ i * γ + techPenaltyIntercepts i)
    (Finset.mem_univ (1 : Fin 5))
  dsimp [techGapPenalty, techPenaltySlopes, techPenaltyIntercepts] at h1 ⊢
  linarith

/-- Mixed-binary feasible set $X_{\text{tech}}$ in Subsection 3.2 for $x = (y, z) \in
\mathbb{R}^T \times \mathbb{R}^T$: $y_t \in \{0, 1\}$ and $\underline{b}_t y_t \le z_t \le
\bar b_t y_t$. -/
def techFeasibleSet (T : ℕ) (bLo bHi : Fin T → ℝ) : Set (DecisionSpace (T + T)) :=
  {x | (∀ t : Fin T, x.ofLp (Fin.castAdd T t) ∈ ({0, 1} : Set ℝ)) ∧
    (∀ t : Fin T, bLo t * x.ofLp (Fin.castAdd T t) ≤ x.ofLp (Fin.natAdd T t)) ∧
    (∀ t : Fin T, x.ofLp (Fin.natAdd T t) ≤ bHi t * x.ofLp (Fin.castAdd T t))}

/-- When $0 \le \underline{b}_t \le \bar b_t$, `techFeasibleSet T bLo bHi` is nonempty. -/
theorem techFeasibleSet_nonempty {T : ℕ} {bLo bHi : Fin T → ℝ}
    (_hb : ∀ t : Fin T, 0 ≤ bLo t ∧ bLo t ≤ bHi t) :
    (techFeasibleSet T bLo bHi).Nonempty := by
  refine ⟨0, ?_, ?_, ?_⟩ <;> intro t <;> simp

/-- When $0 \le \underline{b}_t \le \bar b_t$, `techFeasibleSet T bLo bHi` is compact. -/
theorem techFeasibleSet_isCompact (T : ℕ) {bLo bHi : Fin T → ℝ}
    (hb : ∀ t : Fin T, 0 ≤ bLo t ∧ bLo t ≤ bHi t) :
    IsCompact (techFeasibleSet T bLo bHi) := by
  have hclosed : IsClosed (techFeasibleSet T bLo bHi) := by
    have h1 : IsClosed {x : DecisionSpace (T + T) |
        ∀ t : Fin T, x.ofLp (Fin.castAdd T t) ∈ ({0, 1} : Set ℝ)} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun t ↦ ?_
      have h01 : ({0, 1} : Set ℝ) = {0} ∪ {1} := by ext z; simp [or_comm]
      rw [h01]
      exact (isClosed_singleton.union isClosed_singleton).preimage
        (PiLp.continuous_apply 2 (fun _ : Fin (T + T) ↦ ℝ) (Fin.castAdd T t))
    have h2 : IsClosed {x : DecisionSpace (T + T) |
        ∀ t : Fin T, bLo t * x.ofLp (Fin.castAdd T t) ≤ x.ofLp (Fin.natAdd T t)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦ isClosed_le
        ((continuous_const (y := bLo t)).mul
          (PiLp.continuous_apply 2 (fun _ : Fin (T + T) ↦ ℝ) (Fin.castAdd T t)))
        (PiLp.continuous_apply 2 (fun _ : Fin (T + T) ↦ ℝ) (Fin.natAdd T t))
    have h3 : IsClosed {x : DecisionSpace (T + T) |
        ∀ t : Fin T, x.ofLp (Fin.natAdd T t) ≤ bHi t * x.ofLp (Fin.castAdd T t)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦ isClosed_le
        (PiLp.continuous_apply 2 (fun _ : Fin (T + T) ↦ ℝ) (Fin.natAdd T t))
        ((continuous_const (y := bHi t)).mul
          (PiLp.continuous_apply 2 (fun _ : Fin (T + T) ↦ ℝ) (Fin.castAdd T t)))
    exact h1.inter (h2.inter h3)
  let Bmax : ℝ := ∑ t : Fin T, bHi t
  let R : ℝ := Real.sqrt ((T : ℝ) + (T : ℝ) * Bmax ^ 2)
  refine (isCompact_closedBall (0 : DecisionSpace (T + T)) R).of_isClosed_subset hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hx with ⟨hy01, hz_lo, hz_hi⟩
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by positivity), Fin.sum_univ_add]
    have hy_sum : ∑ t : Fin T, ‖x.ofLp (Fin.castAdd T t)‖ ^ 2 ≤ (T : ℝ) := by
      have hterm : ∀ t : Fin T, ‖x.ofLp (Fin.castAdd T t)‖ ^ 2 ≤ 1 := by
        intro t
        rcases hy01 t with h0 | h1
        · simp [h0]
        · rw [Set.mem_singleton_iff] at h1
          simp [h1]
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hterm t
      simpa using hsum
    have hz_sum : ∑ t : Fin T, ‖x.ofLp (Fin.natAdd T t)‖ ^ 2 ≤ (T : ℝ) * Bmax ^ 2 := by
      have hterm : ∀ t : Fin T, ‖x.ofLp (Fin.natAdd T t)‖ ^ 2 ≤ Bmax ^ 2 := by
        intro t
        have hy_nn : 0 ≤ x.ofLp (Fin.castAdd T t) := by
          rcases hy01 t with h0 | h1
          · linarith
          · rw [Set.mem_singleton_iff] at h1; linarith
        have hy_le : x.ofLp (Fin.castAdd T t) ≤ 1 := by
          rcases hy01 t with h0 | h1
          · linarith
          · rw [Set.mem_singleton_iff] at h1; linarith
        have hz_nn : 0 ≤ x.ofLp (Fin.natAdd T t) :=
          (mul_nonneg (hb t).1 hy_nn).trans (hz_lo t)
        have hz_ub : x.ofLp (Fin.natAdd T t) ≤ Bmax := by
          have hb_le_sum : bHi t ≤ Bmax :=
            Finset.single_le_sum (fun j _ ↦ (hb j).1.trans (hb j).2) (Finset.mem_univ t)
          exact (hz_hi t).trans (by nlinarith [(hb t).1, (hb t).2])
        rw [Real.norm_eq_abs, abs_of_nonneg hz_nn]
        exact pow_le_pow_left₀ hz_nn hz_ub 2
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hterm t
      simpa using hsum
    linarith
  have hnn : 0 ≤ R := Real.sqrt_nonneg _
  by_contra hgt
  push Not at hgt
  have hsq_gt : R ^ 2 < ‖x‖ ^ 2 := (sq_lt_sq₀ hnn (norm_nonneg _)).2 hgt
  linarith

/-- Nominal investment cost $f_0(y, z) = \sum_{t=1}^T z_t$ in Subsection 3.2. -/
noncomputable def techNominalCost (T : ℕ) (x : DecisionSpace (T + T)) : ℝ :=
  ∑ t : Fin T, x.ofLp (Fin.natAdd T t)

/-- `techNominalCost T` is globally Lipschitz. -/
theorem locallyLipschitz_techNominalCost (T : ℕ) : LocallyLipschitz (techNominalCost T) := by
  intro x₀
  refine ⟨(T : ℝ≥0), Set.univ, Filter.univ_mem, fun a _ b _ ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
  simp only [techNominalCost, ← Finset.sum_sub_distrib]
  calc |∑ t : Fin T, (a.ofLp (Fin.natAdd T t) - b.ofLp (Fin.natAdd T t))|
      ≤ ∑ t : Fin T, |a.ofLp (Fin.natAdd T t) - b.ofLp (Fin.natAdd T t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin T, ‖a - b‖ := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) (Fin.natAdd T t)
    _ = (T : ℝ) * ‖a - b‖ := by simp

/-- Scenario-area block item $f_{ik}(u^k, (y, z)) = \frac{1}{N} (\alpha_i (100 - \sum_{t=1}^T
u^k_t z_t) + \beta_i)$ in Subsection 3.2. -/
noncomputable def techBlockObj (T N : ℕ) (α₁ : ℝ) (_k : Fin (3 * N)) (i : Fin 5)
    (uk : BlockSpace (fun _ : Fin (3 * N) ↦ T) _k) (x : DecisionSpace (T + T)) : ℝ :=
  ((N : ℝ))⁻¹ *
    (techPenaltySlopes α₁ i * (100 - ∑ t : Fin T, uk.ofLp t * x.ofLp (Fin.natAdd T t)) +
      techPenaltyIntercepts i)

/-- Smoothness (`ContDiff ℝ 1`) of `techBlockObj`. -/
theorem techBlockObj_contDiff (T N : ℕ) (α₁ : ℝ) (k : Fin (3 * N)) (i : Fin 5) :
    ContDiff ℝ 1 (Function.uncurry (techBlockObj T N α₁ k i)) := by
  have hsum : ContDiff ℝ 1
      (fun p : BlockSpace (fun _ : Fin (3 * N) ↦ T) k × DecisionSpace (T + T) ↦
        ∑ t : Fin T, p.1.ofLp t * p.2.ofLp (Fin.natAdd T t)) := by
    refine ContDiff.sum fun t _ ↦ ?_
    have hc1 : ContDiff ℝ 1
        (fun p : BlockSpace (fun _ : Fin (3 * N) ↦ T) k × DecisionSpace (T + T) ↦ p.1.ofLp t) :=
      ((ContinuousLinearMap.proj (R := ℝ) t).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin T ↦ ℝ)).toContinuousLinearMap).contDiff.comp contDiff_fst
    have hc2 : ContDiff ℝ 1
        (fun p : BlockSpace (fun _ : Fin (3 * N) ↦ T) k × DecisionSpace (T + T) ↦
          p.2.ofLp (Fin.natAdd T t)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd T t)).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (T + T) ↦ ℝ)).toContinuousLinearMap).contDiff.comp contDiff_snd
    exact hc1.mul hc2
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub hsum)).add contDiff_const)

/-- Non-vacuity instantiation of Corollary 2.2 on the Technology Investment
model ($T = 10$ technologies, $N = 100$ scenarios, $s = 300$ blocks, $r_k = 5$, $\alpha_1 = -2$). -/
theorem tech_radius_sensitivity (bLo bHi : Fin 10 → ℝ)
    (hb : ∀ t : Fin 10, 0 ≤ bLo t ∧ bLo t ≤ bHi t)
    (uBar : ParamSpace (fun _ : Fin 300 ↦ 10)) :
    let m : Fin 300 → ℕ := fun _ ↦ 10
    let r : Fin 300 → ℕ := fun _ ↦ 5
    let hr : ∀ k : Fin 300, 0 < r k := fun _ ↦ by norm_num
    let f₀ := techNominalCost 10
    let f := techBlockObj 10 100 (-2)
    let normK : ∀ k : Fin 300, Seminorm ℝ (BlockSpace m k) := fun _ ↦ normSeminorm ℝ _
    let X := techFeasibleSet 10 bLo bHi
    VariationalAnalysis.IsLocallyLipschitzAt (radiusMinValueFun hr f₀ f X normK uBar) 0 ∧
      localLipschitzModulus (radiusMinValueFun hr f₀ f X normK uBar) 0 ≤
        radiusSensitivityBound hr f₀ f X normK uBar := by
  intro m r hr f₀ f normK X
  have hnormK : ∀ k : Fin 300, IsNormOn (normK k) := fun k ↦ isNormOn_normSeminorm (BlockSpace m k)
  have hf_c1 : ∀ k : Fin 300, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)) :=
    fun k i ↦ techBlockObj_contDiff 10 100 (-2) k i
  have hcor := radius_sensitivity_corollary hr (locallyLipschitz_techNominalCost 10)
    hnormK hf_c1 (techFeasibleSet_nonempty hb) (techFeasibleSet_isCompact 10 hb) uBar
  exact ⟨hcor.1, hcor.2.1⟩

end TechnologyInvestment

/-! ### Subsection 3.3: Missile Load Planner -/

section MissileLoadPlanner

/-- Two-element ($r_k = 2$, $m_k = 1$) block objective in the Missile Load Planner
(Subsection 3.3): $f_{1k}(u^k, x) = 0$ and $f_{2k}(u^k, x) = \text{shortPen}_k \cdot
(u^k \cdot \text{mission}_k(x) - \text{commit}_k(x))$. -/
noncomputable def missileBlockObj {s n : ℕ} (shortPen : Fin s → ℝ)
    (missionVar commitVar : Fin s → DecisionSpace n → ℝ)
    (k : Fin s) (i : Fin 2)
    (uk : BlockSpace (fun _ : Fin s ↦ 1) k) (x : DecisionSpace n) : ℝ :=
  if i = 0 then 0 else shortPen k * (uk.ofLp 0 * missionVar k x - commitVar k x)

/-- Smoothness (`ContDiff ℝ 1`) of `missileBlockObj` when `missionVar` and `commitVar` are
linear/continuous-affine functions on `DecisionSpace n`. -/
theorem missileBlockObj_contDiff {s n : ℕ} (shortPen : Fin s → ℝ)
    (missionVar commitVar : Fin s → DecisionSpace n →L[ℝ] ℝ)
    (k : Fin s) (i : Fin 2) :
    ContDiff ℝ 1 (Function.uncurry
      (missileBlockObj shortPen (fun j x ↦ missionVar j x) (fun j x ↦ commitVar j x) k i)) := by
  unfold missileBlockObj
  split_ifs
  · exact contDiff_const
  · have hc1 : ContDiff ℝ 1
        (fun p : BlockSpace (fun _ : Fin s ↦ 1) k × DecisionSpace n ↦ p.1.ofLp 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).contDiff.comp
        contDiff_fst
    have hc2 : ContDiff ℝ 1
        (fun p : BlockSpace (fun _ : Fin s ↦ 1) k × DecisionSpace n ↦ missionVar k p.2) :=
      (missionVar k).contDiff.comp contDiff_snd
    have hc3 : ContDiff ℝ 1
        (fun p : BlockSpace (fun _ : Fin s ↦ 1) k × DecisionSpace n ↦ commitVar k p.2) :=
      (commitVar k).contDiff.comp contDiff_snd
    exact contDiff_const.mul ((hc1.mul hc2).sub hc3)

/-- Closed-form partial gradient $\nabla_1 f_{2k}(u^k, x) = \text{shortPen}_k \cdot
\text{mission}_k(x)$ for the Missile Load Planner. -/
theorem partialGrad1_missileBlockObj {s n : ℕ} (shortPen : Fin s → ℝ)
    (missionVar commitVar : Fin s → DecisionSpace n → ℝ)
    (k : Fin s) (uk : BlockSpace (fun _ : Fin s ↦ 1) k) (x : DecisionSpace n) :
    partialGrad1 (missileBlockObj shortPen missionVar commitVar) k 1 uk x =
      EuclideanSpace.single 0 (shortPen k * missionVar k x) := by
  have hd_eval : HasFDerivAt
      (fun z : BlockSpace (fun _ : Fin s ↦ 1) k ↦ z.ofLp 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) ∘L
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap) uk :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap).hasFDerivAt
  have hd_obj : HasFDerivAt
      (fun z : BlockSpace (fun _ : Fin s ↦ 1) k ↦
        missileBlockObj shortPen missionVar commitVar k 1 z x)
      (innerSL ℝ (EuclideanSpace.single 0 (shortPen k * missionVar k x))) uk := by
    have h1 := ((hd_eval.mul_const (missionVar k x)).sub_const (commitVar k x)).const_mul
      (shortPen k)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, conj_trivial, smul_eq_mul]
    rw [ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply]
    ring
  have hfn : (fun z : BlockSpace (fun _ : Fin s ↦ 1) k ↦
      missileBlockObj shortPen missionVar commitVar k 1 z x) =
      fun z ↦ shortPen k * (z.ofLp 0 * missionVar k x - commitVar k x) := rfl
  rw [partialGrad1_def, hfn]
  exact (hasGradientAt_iff_hasFDerivAt.2 hd_obj).gradient

/-- Instantiation of Corollary 2.2 on the Missile Load Planner structure
($r_k = 2$, $m_k = 1$) over any nonempty compact feasible set $X \subset \mathbb{R}^n$. -/
theorem missile_radius_sensitivity {s n : ℕ}
    {f₀ : DecisionSpace n → ℝ} (hf₀ : LocallyLipschitz f₀)
    (shortPen : Fin s → ℝ)
    (missionVar commitVar : Fin s → DecisionSpace n →L[ℝ] ℝ)
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace (fun _ : Fin s ↦ 1)) :
    let m : Fin s → ℕ := fun _ ↦ 1
    let r : Fin s → ℕ := fun _ ↦ 2
    let hr : ∀ k : Fin s, 0 < r k := fun _ ↦ by norm_num
    let f := missileBlockObj shortPen (fun j x ↦ missionVar j x) (fun j x ↦ commitVar j x)
    let normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k) := fun _ ↦ normSeminorm ℝ _
    VariationalAnalysis.IsLocallyLipschitzAt (radiusMinValueFun hr f₀ f X normK uBar) 0 ∧
      localLipschitzModulus (radiusMinValueFun hr f₀ f X normK uBar) 0 ≤
        radiusSensitivityBound hr f₀ f X normK uBar := by
  intro m r hr f normK
  have hnormK : ∀ k : Fin s, IsNormOn (normK k) := fun k ↦ isNormOn_normSeminorm (BlockSpace m k)
  have hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)) :=
    fun k i ↦ missileBlockObj_contDiff shortPen missionVar commitVar k i
  have hcor := radius_sensitivity_corollary hr hf₀ hnormK hf_c1 hX_ne hX_comp uBar
  exact ⟨hcor.1, hcor.2.1⟩

end MissileLoadPlanner

end Papers.arxiv_2208_09725
