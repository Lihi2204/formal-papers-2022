module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruigang Wang, Armaghan Zafar, Ian R.
   Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation",
   arXiv:2210.15798v1, https://arxiv.org/abs/2210.15798. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15798.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dynamic Programming Risk Bounds and Optimal Policy Properties

This module formalizes Propositions 1--4 of Section III-A and III-B (`theory.tex:8-60`,
`proof.tex:5-159`) of Wang, Zafar, and Manchester (`arXiv:2210.15798v1`):

## Main declarations
- `prop1_risk_le_riskBound`: Bellman superharmonic priority vectors yield an upper bound on the
  infinite-horizon nonlinear outbreak risk for admissible rate sequences with tail monotonicity.
- `prop1_risk_le_riskBound_ocp`: corollary of `prop1_risk_le_riskBound` for tail-constant feasible
  optimal control policies.
- `prop2_bellman_eq`: any globally optimal priority sequence of the relaxed optimal control
  problem satisfies Bellman's equation with equality across the planning horizon.
- `prop3_strict_monotone`: before reaching the lower rate bound `\underline{A}`, both the
  optimal transition matrices `A^*(\ell)` and optimal priority vectors `p^*(\ell)` decrease
  strictly elementwise at every step.
- `prop4_all_in_policy`: whenever the budget `\overline{\Gamma}` is insufficient to reach
  `\underline{A}` in one step, the optimal controller allocates the full budget `\overline{\Gamma}`
  at the initial step (`\Gamma(A(k-1), A^*(0|k)) = \overline{\Gamma}`).

## Source correspondence
- `theory.tex`.
- `proof.tex`.

## Formalization Notes
- In `prop3_strict_monotone`, the `\ell = 0` priority-vector inequality replaces the undefined
  symbol `p^*(-1|k)` in `theory.tex:50` with `C + \alpha p^*(0|k) A(k-1)`.
- Both `prop3_strict_monotone` and `prop4_all_in_policy` assume only nonnegative resource
  weights `0 ≤ W i j` on `{i = j} ∪ E` (matching convexity of `\Gamma(\overline{A}, \cdot)`
  in Remark 10, `theory.tex:94`).
-/

public section

namespace Papers.arxiv_2210_15798

section FeasibilityHelpers

/-- Equal transition matrices with zero off-edge rates imply identical rate parameters. -/
private lemma rates_eq_of_sysMatrix_eq {ι : Type*} {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2) {h : ℝ} (hh : 0 < h) {β₁ β₂ : ι → ι → ℝ} {δ₁ δ₂ : ι → ℝ}
    (h1 : ∀ i j : ι, (i, j) ∉ E → β₁ i j = 0) (h2 : ∀ i j : ι, (i, j) ∉ E → β₂ i j = 0)
    (heq : sysMatrix E h β₁ δ₁ = sysMatrix E h β₂ δ₂) : β₁ = β₂ ∧ δ₁ = δ₂ := by
  have hle1 : EntrywiseLe (sysMatrix E h β₁ δ₁) (sysMatrix E h β₂ δ₂) := heq ▸ EntrywiseLe.refl _
  have hle2 : EntrywiseLe (sysMatrix E h β₂ δ₂) (sysMatrix E h β₁ δ₁) := heq ▸ EntrywiseLe.refl _
  rw [sysMatrix_le_iff hE hh] at hle1 hle2
  refine ⟨funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ le_antisymm (hle2.2 i) (hle1.2 i)⟩
  by_cases hm : (i, j) ∈ E
  · exact le_antisymm (hle1.1 (i, j) hm) (hle2.1 (i, j) hm)
  · rw [h1 i j hm, h2 i j hm]

/-- `EntrywiseLe A B` and `¬ EntrywiseLt A B` imply `A = B`. -/
private lemma eq_of_entrywiseLe_of_not_lt {ι : Type*} {A B : Matrix ι ι ℝ}
    (hle : EntrywiseLe A B) (hnlt : ¬ EntrywiseLt A B) : A = B := by
  ext i j; refine le_antisymm (hle i j) ?_
  by_contra hlt; exact hnlt ⟨hle, i, j, lt_of_not_ge hlt⟩

variable {ι : Type*} [Fintype ι]

/-- Every step of an `IsOcpFeasible` plan is admissible and monotone from `(β_prev, δ_prev)`. -/
lemma isOcpFeasible_admissible {E : Finset (ι × ι)} {W : ι → ι → ℝ}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    {Γ_bar : ℝ} {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {β_plan : ℕ → ι → ι → ℝ} {δ_plan : ℕ → ι → ℝ}
    (hfeas : IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L β_prev δ_prev β_plan δ_plan) :
    (∀ ℓ < L, IsAdmissibleRate E β_low β_high δ_low δ_high (β_plan ℓ) (δ_plan ℓ)) ∧
    (∀ ℓ < L, ∀ e ∈ E, β_plan ℓ e.1 e.2 ≤ β_prev e.1 e.2) ∧
    (∀ ℓ < L, ∀ i, δ_prev i ≤ δ_plan ℓ i) := by
  have hβ_le : ∀ ℓ < L, ∀ e ∈ E, β_plan ℓ e.1 e.2 ≤ β_prev e.1 e.2 := by
    intro ℓ hℓ e he; induction ℓ with
    | zero => simpa using (hfeas.2.1 0 hℓ e he).1
    | succ m ih =>
      have hm := (hfeas.2.1 (m + 1) hℓ e he).1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hm
      exact le_trans hm (ih (Nat.lt_of_succ_lt hℓ))
  have hδ_ge : ∀ ℓ < L, ∀ i, δ_prev i ≤ δ_plan ℓ i := by
    intro ℓ hℓ i; induction ℓ with
    | zero => simpa using (hfeas.2.2.1 0 hℓ i).1
    | succ m ih =>
      have hm := (hfeas.2.2.1 (m + 1) hℓ i).1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hm
      exact le_trans (ih (Nat.lt_of_succ_lt hℓ)) hm
  exact ⟨fun ℓ hℓ ↦ ⟨fun e he ↦ ⟨(hfeas.2.1 ℓ hℓ e he).2, le_trans (hβ_le ℓ hℓ e he)
    (hprev.1 e he).2⟩, fun i j hij ↦ hfeas.1 ℓ hℓ i j hij, fun i ↦ ⟨le_trans (hprev.2.2 i).1
    (hδ_ge ℓ hℓ i), (hfeas.2.2.1 ℓ hℓ i).2⟩⟩, hβ_le, hδ_ge⟩

/-- When `c > 0`, every component of a Bellman superharmonic sequence is strictly positive. -/
private lemma isBellmanSuperharmonic_pos {E : Finset (ι × ι)} {h : ℝ} {W : ι → ι → ℝ}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α Γ_bar : ℝ} (hα : 0 ≤ α) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {β_plan : ℕ → ι → ι → ℝ} {δ_plan : ℕ → ι → ℝ} {p : ℕ → ι → ℝ}
    (hfeas : IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L β_prev δ_prev β_plan δ_plan)
    (hbell : IsBellmanSuperharmonic E h c α L β_plan δ_plan p) :
    ∀ ℓ ≤ L, ∀ j : ι, 0 < p ℓ j := by
  have hadm := (isOcpFeasible_admissible hprev hfeas).1
  have hltL : ∀ ℓ < L, ∀ j : ι, 0 < p ℓ j := fun ℓ hℓ j ↦ by
    have hsum : 0 ≤ ∑ i : ι, p (ℓ + 1) i * sysMatrix E h (β_plan ℓ) (δ_plan ℓ) i j :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (hbell.2.1 (ℓ + 1) (Nat.succ_le_of_lt hℓ) i) (sysMatrix_nonneg hb (hadm ℓ hℓ) i j)
    have hstep := hbell.2.2.1 ℓ hℓ j; have hcj := hc j; nlinarith
  intro ℓ hℓ j
  rcases Nat.eq_or_lt_of_le hℓ with heq | hlt
  · subst ℓ; rw [hbell.2.2.2]; exact hltL (L - 1) (Nat.sub_lt hbell.1 zero_lt_one) j
  · exact hltL ℓ hlt j

/-- Strict elementwise vector inequality yields strict inner product with a positive vector. -/
private lemma vecLt_sum_mul_lt {u v w : ι → ℝ} (huv : VecLt u v) (hw : ∀ i : ι, 0 < w i) :
    (∑ i : ι, u i * w i) < ∑ i : ι, v i * w i := by
  rcases huv with ⟨hle, k, hk⟩
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hle i) (hw i).le)
    ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_right hk (hw k)⟩

/-- Double sum supported on a single pair `(i₀, j₀)` evaluates to `f i₀ j₀`. -/
private lemma sum_sum_eq_single {f : ι → ι → ℝ} (i₀ j₀ : ι)
    (h : ∀ i j : ι, ¬ (i = i₀ ∧ j = j₀) → f i j = 0) :
    ∑ i : ι, ∑ j : ι, f i j = f i₀ j₀ := by
  rw [Finset.sum_eq_single i₀
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ h i j (fun hp ↦ hi hp.1))
    (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot),
    Finset.sum_eq_single j₀ (fun j _ hj ↦ h i₀ j (fun hp ↦ hj hp.2))
    (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)]

end FeasibilityHelpers

section Proposition1

variable {ι : Type*} [Fintype ι]

/-- **Proposition 1** (`theory.tex:8-17`, `proof.tex:5-29`): if `(β_seq, δ_seq)` is an
admissible rate sequence that is monotonically non-increasing in the tail (`A(\ell) \le A(L-1)`
for `\ell \ge L - 1`), and `p` satisfies the Bellman superharmonicity inequalities Eq. (10),
then `riskBound p x0 = p(0) x0` upper-bounds the infinite-horizon nonlinear outbreak risk `R(x0)`.
-/
theorem prop1_risk_le_riskBound {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α : ℝ} (hα : 0 < α) {L : ℕ}
    {β_seq : ℕ → ι → ι → ℝ} {δ_seq : ℕ → ι → ℝ}
    (hadm : ∀ ℓ : ℕ, IsAdmissibleRate E β_low β_high δ_low δ_high (β_seq ℓ) (δ_seq ℓ))
    (hmono_tail : ∀ ℓ : ℕ, L - 1 ≤ ℓ →
      EntrywiseLe (sysMatrix E h (β_seq ℓ) (δ_seq ℓ))
        (sysMatrix E h (β_seq (L - 1)) (δ_seq (L - 1))))
    {p : ℕ → ι → ℝ}
    (hbell : IsBellmanSuperharmonic E h c α L β_seq δ_seq p)
    {x0 : ι → ℝ} (hx0 : ∀ i, x0 i ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ α ^ k * (∑ i : ι, c i * nlTraj E h β_seq δ_seq x0 k i)) ∧
    risk c α (nlTraj E h β_seq δ_seq x0) ≤ riskBound p x0 := by
  let p_seq : ℕ → ι → ℝ := fun ℓ ↦ if ℓ ≤ L then p ℓ else p (L - 1)
  have h1L : 1 ≤ L := hbell.1
  have hLm1 : L - 1 < L := Nat.sub_lt h1L zero_lt_one
  have hp_nonneg : ∀ ℓ : ℕ, ∀ i : ι, 0 ≤ p_seq ℓ i := fun ℓ i ↦ by
    dsimp only [p_seq]; split_ifs with hℓ
    · exact hbell.2.1 ℓ hℓ i
    · exact hbell.2.1 (L - 1) (Nat.sub_le L 1) i
  have hp_tail : ∀ ℓ : ℕ, L - 1 ≤ ℓ → p_seq ℓ = p (L - 1) := fun ℓ hℓ ↦ by
    dsimp only [p_seq]; split_ifs with hle
    · rcases Nat.eq_or_lt_of_le hℓ with rfl | hgt
      · rfl
      · have hEq : ℓ = L := by omega
        subst hEq; exact hbell.2.2.2
    · rfl
  have hp_bell : ∀ ℓ : ℕ, ∀ j : ι,
      c j + α * ∑ i : ι, p_seq (ℓ + 1) i * sysMatrix E h (β_seq ℓ) (δ_seq ℓ) i j ≤ p_seq ℓ j := by
    intro ℓ j; by_cases hℓ : ℓ < L
    · dsimp only [p_seq]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.le_of_lt hℓ) hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_le_of_lt hℓ) hnot)]
      exact hbell.2.2.1 ℓ hℓ j
    · rw [hp_tail ℓ (by omega), hp_tail (ℓ + 1) (by omega)]
      have hlast := hbell.2.2.1 (L - 1) hLm1 j
      rw [Nat.sub_add_cancel h1L, hbell.2.2.2] at hlast
      have hsum_le :
          ∑ i : ι, p (L - 1) i * sysMatrix E h (β_seq ℓ) (δ_seq ℓ) i j ≤
            ∑ i : ι, p (L - 1) i * sysMatrix E h (β_seq (L - 1)) (δ_seq (L - 1)) i j :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hmono_tail ℓ (by omega) i j)
            (hbell.2.1 (L - 1) (Nat.sub_le L 1) i)
      linarith [mul_le_mul_of_nonneg_left hsum_le hα.le]
  let x_hat : ℕ → ι → ℝ := linTraj E h β_seq δ_seq x0
  have hx_hat_nonneg : ∀ ℓ : ℕ, ∀ i : ι, 0 ≤ x_hat ℓ i := by
    intro ℓ; induction ℓ with
    | zero => exact fun i ↦ (hx0 i).1
    | succ k ih =>
      intro i; dsimp only [x_hat]; rw [linTraj_succ]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sysMatrix_nonneg hb (hadm k) i j) (ih j)
  let V : ℕ → ℝ := fun ℓ ↦ ∑ i : ι, p_seq ℓ i * x_hat ℓ i
  have hV_step : ∀ ℓ : ℕ, (∑ j : ι, c j * x_hat ℓ j) + α * V (ℓ + 1) ≤ V ℓ := by
    intro ℓ
    have hV1 : α * V (ℓ + 1) =
        ∑ j : ι, (α * ∑ i : ι, p_seq (ℓ + 1) i * sysMatrix E h (β_seq ℓ) (δ_seq ℓ) i j) *
          x_hat ℓ j := by
      dsimp only [V, x_hat]; simp only [linTraj_succ, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hV1, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hp_bell ℓ j) (hx_hat_nonneg ℓ j)
  have htele : ∀ T : ℕ, partialRisk c α x_hat T + α ^ T * V T ≤ V 0 := by
    intro T; induction T with
    | zero => simp [partialRisk_def]
    | succ T ih =>
      rw [partialRisk_def, Finset.sum_range_succ, ← partialRisk_def]
      have hmul := mul_le_mul_of_nonneg_left (hV_step T) (pow_nonneg hα.le T)
      have hring : α ^ T * ((∑ j : ι, c j * x_hat T j) + α * V (T + 1)) =
          α ^ T * (∑ j : ι, c j * x_hat T j) + α ^ (T + 1) * V (T + 1) := by rw [pow_succ']; ring
      linarith
  have hV0 : V 0 = riskBound p x0 := by
    dsimp only [V, x_hat, p_seq]
    rw [linTraj_zero, ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.zero_le L) hnot), riskBound_def]
  have hcomp := nlTraj_le_linTraj hE hb hadm hx0
  have hpartial_nl : ∀ T : ℕ, partialRisk c α (nlTraj E h β_seq δ_seq x0) T ≤ riskBound p x0 := by
    intro T
    have hle_hat : partialRisk c α (nlTraj E h β_seq δ_seq x0) T ≤ partialRisk c α x_hat T :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hcomp k).2 i) (hc i))
        (pow_nonneg hα.le k)
    have hVT_nonneg : 0 ≤ α ^ T * V T := mul_nonneg (pow_nonneg hα.le T)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nonneg T i) (hx_hat_nonneg T i))
    have hT := htele T; linarith
  exact summable_and_risk_le_of_partialRisk_le hc hα.le (fun k i ↦ (hcomp k).1 i) hpartial_nl

/-- Corollary of **Proposition 1** (`prop1_risk_le_riskBound`, `problem.tex:88`): for any feasible
finite-horizon optimal control plan `(β_plan, δ_plan)` extended constantly for `\ell \ge L` and
any Bellman superharmonic sequence `p`, `riskBound p x0` upper-bounds the nonlinear outbreak risk.
-/
theorem prop1_risk_le_riskBound_ocp {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α Γ_bar : ℝ} (hα : 0 < α) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {β_plan : ℕ → ι → ι → ℝ} {δ_plan : ℕ → ι → ℝ} {p : ℕ → ι → ℝ}
    (hfeas : IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L β_prev δ_prev β_plan δ_plan)
    (hbell : IsBellmanSuperharmonic E h c α L β_plan δ_plan p)
    {x0 : ι → ℝ} (hx0 : ∀ i, x0 i ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ α ^ k *
      (∑ i : ι, c i * nlTraj E h (fun ℓ ↦ if ℓ < L then β_plan ℓ else β_plan (L - 1))
        (fun ℓ ↦ if ℓ < L then δ_plan ℓ else δ_plan (L - 1)) x0 k i)) ∧
    risk c α (nlTraj E h (fun ℓ ↦ if ℓ < L then β_plan ℓ else β_plan (L - 1))
      (fun ℓ ↦ if ℓ < L then δ_plan ℓ else δ_plan (L - 1)) x0) ≤ riskBound p x0 := by
  have hLm1 : L - 1 < L := Nat.sub_lt hbell.1 zero_lt_one
  have hadm_plan := (isOcpFeasible_admissible hprev hfeas).1
  refine prop1_risk_le_riskBound hE hb hc hα
    (β_seq := fun ℓ ↦ if ℓ < L then β_plan ℓ else β_plan (L - 1))
    (δ_seq := fun ℓ ↦ if ℓ < L then δ_plan ℓ else δ_plan (L - 1))
    (fun ℓ ↦ by
      split_ifs with hℓ
      · exact hadm_plan ℓ hℓ
      · exact hadm_plan (L - 1) hLm1)
    (fun ℓ hℓ ↦ by
      rcases Nat.eq_or_lt_of_le hℓ with rfl | hgt
      · exact EntrywiseLe.refl _
      · have hnot : ¬ ℓ < L := by omega
        simp only [hLm1, hnot, ↓reduceIte]; exact EntrywiseLe.refl _)
    ⟨hbell.1, hbell.2.1, fun ℓ hℓ j ↦ by
      dsimp only
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hℓ hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hℓ hn)]
      exact hbell.2.2.1 ℓ hℓ j, hbell.2.2.2⟩
    hx0

end Proposition1

section Proposition2

variable {ι : Type*} [Fintype ι]

/-- Backward Bellman recurrence from index `s < L` down to `0` (`proof.tex:36, 46-48`). -/
private noncomputable def backwardBellman (E : Finset (ι × ι)) (h : ℝ) (c : ι → ℝ) (α : ℝ)
    (β_star : ℕ → ι → ι → ℝ) (δ_star : ℕ → ι → ℝ) (p_star : ℕ → ι → ℝ) (s : ℕ) : ℕ → ι → ℝ
  | 0 => fun j ↦ c j + α * ∑ i : ι, p_star (s + 1) i * sysMatrix E h (β_star s) (δ_star s) i j
  | d + 1 =>
    let prev := backwardBellman E h c α β_star δ_star p_star s d
    fun j ↦ c j + α * ∑ i : ι, prev i *
      sysMatrix E h (β_star (s - (d + 1))) (δ_star (s - (d + 1))) i j

/-- **Proposition 2** (`theory.tex:39-45`, `proof.tex:31-60`): any globally optimal solution
`(p_star, β_star, δ_star)` of the relaxed optimal control problem satisfies Bellman's equation
`p^*(ℓ) = C + α p^*(ℓ + 1) A^*(ℓ)` with equality for every `0 ≤ ℓ < L`. -/
theorem prop2_bellman_eq {E : Finset (ι × ι)} {h : ℝ} {W : ι → ι → ℝ}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p_star : ℕ → ι → ℝ} {β_star : ℕ → ι → ι → ℝ} {δ_star : ℕ → ι → ℝ}
    (hopt : IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L
      β_prev δ_prev x p_star β_star δ_star) :
    ∀ ℓ < L, ∀ j : ι,
      p_star ℓ j =
        c j + α * ∑ i : ι, p_star (ℓ + 1) i * sysMatrix E h (β_star ℓ) (δ_star ℓ) i j := by
  have hfeas := hopt.1.1; have hbell := hopt.1.2
  have hadm := (isOcpFeasible_admissible hprev hfeas).1
  intro s hs j₀; by_contra hne
  have hstrict :
      c j₀ + α * ∑ i : ι, p_star (s + 1) i * sysMatrix E h (β_star s) (δ_star s) i j₀ <
        p_star s j₀ :=
    lt_of_le_of_ne (hbell.2.2.1 s hs j₀) (Ne.symm hne)
  let q : ℕ → ι → ℝ := fun m ↦ backwardBellman E h c α β_star δ_star p_star s (s - m)
  have hq_bounds : ∀ d ≤ s,
      (∀ j : ι, 0 ≤ backwardBellman E h c α β_star δ_star p_star s d j) ∧
      VecLe (backwardBellman E h c α β_star δ_star p_star s d) (p_star (s - d)) := by
    intro d hd; induction d with
    | zero =>
      simp only [backwardBellman, Nat.sub_zero]
      refine ⟨fun j ↦ ?_, fun j ↦ hbell.2.2.1 s hs j⟩
      have hsum : 0 ≤ ∑ i : ι, p_star (s + 1) i * sysMatrix E h (β_star s) (δ_star s) i j :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg
          (hbell.2.1 (s + 1) (Nat.succ_le_of_lt hs) i) (sysMatrix_nonneg hb (hadm s hs) i j)
      linarith [hc j, mul_nonneg hα.le hsum]
    | succ d ih =>
      obtain ⟨ih0, ih_le⟩ := ih (Nat.le_of_succ_le hd)
      have hm_lt : s - (d + 1) < L := by omega
      have hA := sysMatrix_nonneg hb (hadm (s - (d + 1)) hm_lt)
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [backwardBellman]
        have hsum : 0 ≤ ∑ i : ι, backwardBellman E h c α β_star δ_star p_star s d i *
            sysMatrix E h (β_star (s - (d + 1))) (δ_star (s - (d + 1))) i j :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih0 i) (hA i j)
        linarith [hc j, mul_nonneg hα.le hsum]
      · dsimp only [backwardBellman]
        have hstep := hbell.2.2.1 (s - (d + 1)) hm_lt j
        rw [show s - (d + 1) + 1 = s - d by omega] at hstep
        have hsum_le :
            ∑ i : ι, backwardBellman E h c α β_star δ_star p_star s d i *
              sysMatrix E h (β_star (s - (d + 1))) (δ_star (s - (d + 1))) i j ≤
            ∑ i : ι, p_star (s - d) i *
              sysMatrix E h (β_star (s - (d + 1))) (δ_star (s - (d + 1))) i j :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ih_le i) (hA i j)
        linarith [mul_le_mul_of_nonneg_left hsum_le hα.le]
  have hq_lt : ∀ d ≤ s,
      VecLt (backwardBellman E h c α β_star δ_star p_star s d) (p_star (s - d)) := by
    intro d hd; induction d with
    | zero => exact ⟨(hq_bounds 0 hd).2, ⟨j₀, by simpa [backwardBellman] using hstrict⟩⟩
    | succ d ih =>
      obtain ⟨ih_le, k, hk⟩ := ih (Nat.le_of_succ_le hd)
      have hm_lt : s - (d + 1) < L := by omega
      have hA := sysMatrix_nonneg hb (hadm (s - (d + 1)) hm_lt)
      have hdiag := sysMatrix_diag_pos hb (hadm (s - (d + 1)) hm_lt) k
      refine ⟨(hq_bounds (d + 1) hd).2, ⟨k, ?_⟩⟩; dsimp only [backwardBellman]
      have hsum_lt := Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_right (ih_le i) (hA i k))
        ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_right hk hdiag⟩
      have hstep := hbell.2.2.1 (s - (d + 1)) hm_lt k
      rw [show s - (d + 1) + 1 = s - d by omega] at hstep; nlinarith
  let p_tilde : ℕ → ι → ℝ := fun m ↦
    if m ≤ s then q m else if m = L then (if s = L - 1 then q (L - 1) else p_star L) else p_star m
  have hp_tilde_end : p_tilde L = p_tilde (L - 1) := by
    dsimp only [p_tilde]; split_ifs <;> first | rfl | exact hbell.2.2.2 | omega
  have hp_tilde_le_star : ∀ m ≤ L, VecLe (p_tilde m) (p_star m) := by
    intro m hm; dsimp only [p_tilde]; split_ifs with h1 h2 h3
    · have hbnd := (hq_bounds (s - m) (Nat.sub_le s m)).2; rwa [Nat.sub_sub_self h1] at hbnd
    · subst m h3; rw [hbell.2.2.2]; simpa [q] using (hq_bounds 0 (Nat.zero_le _)).2
    · subst m; exact VecLe.refl _
    · exact VecLe.refl _
  have hp_tilde_bell : IsBellmanSuperharmonic E h c α L β_star δ_star p_tilde := by
    refine ⟨hbell.1, fun m hm i ↦ ?_, fun m hm j ↦ ?_, hp_tilde_end⟩
    · dsimp only [p_tilde]; split_ifs with h1 h2 h3
      · exact (hq_bounds (s - m) (Nat.sub_le s m)).1 i
      · exact (hq_bounds (s - (L - 1)) (Nat.sub_le _ _)).1 i
      · exact hbell.2.1 L le_rfl i
      · exact hbell.2.1 m hm i
    · have hA := sysMatrix_nonneg hb (hadm m hm)
      by_cases hlt_s : m < s
      · dsimp only [p_tilde, q]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.le_of_lt hlt_s) hnot),
            ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_le_of_lt hlt_s) hnot),
            show s - m = (s - (m + 1)) + 1 by omega]
        dsimp only [backwardBellman]; rw [show s - ((s - (m + 1)) + 1) = m by omega]
      · by_cases heq_s : m = s
        · subst heq_s; dsimp only [p_tilde, q]
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), Nat.sub_self]
          dsimp only [backwardBellman]
          refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            hα.le) _
          have hle1 := hp_tilde_le_star (m + 1) (Nat.succ_le_of_lt hs) i
          dsimp only [p_tilde, q] at hle1; exact mul_le_mul_of_nonneg_right hle1 (hA i j)
        · have hm_eq : p_tilde m = p_star m := by
            dsimp only [p_tilde]
            rw [ite_eq_right_iff.mpr (fun hle ↦ by omega),
                ite_eq_right_iff.mpr (fun heq ↦ by omega)]
          rw [hm_eq]
          have hle1 := hp_tilde_le_star (m + 1) (Nat.succ_le_of_lt hm)
          have hsum_le :
              ∑ i : ι, p_tilde (m + 1) i * sysMatrix E h (β_star m) (δ_star m) i j ≤
              ∑ i : ι, p_star (m + 1) i * sysMatrix E h (β_star m) (δ_star m) i j :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle1 i) (hA i j)
          have hstep := hbell.2.2.1 m hm j; linarith [mul_le_mul_of_nonneg_left hsum_le hα.le]
  have hp0_lt : VecLt (p_tilde 0) (p_star 0) := by
    have h0 := hq_lt s le_rfl; dsimp only [p_tilde, q]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.zero_le s) hnot)]; simpa using h0
  have hobj_lt : regRiskBound ε p_tilde x < regRiskBound ε p_star x := by
    simp only [regRiskBound_def]; exact vecLt_sum_mul_lt hp0_lt (fun i ↦ by linarith [hx i])
  have hle_opt := hopt.2 p_tilde β_star δ_star ⟨hfeas, hp_tilde_bell⟩; linarith

end Proposition2

section MonotoneFixedPointAndPerturbation

variable {ι : Type*} [Fintype ι]

/-- Monotone iteration `q^(0) = 0`, `q^(m+1) = c + α * (q^(m) ᵥ* A)`. -/
private noncomputable def monotoneBellmanIter (c : ι → ℝ) (α : ℝ) (A : Matrix ι ι ℝ) :
    ℕ → ι → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 => fun j ↦ c j + α * ∑ i : ι, monotoneBellmanIter c α A m i * A i j

/-- Monotone convergence via `iSup` of `monotoneBellmanIter` bounded above by `p_bound`. -/
private lemma exists_bellman_fixedPoint {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {α : ℝ} (hα : 0 < α) {A : Matrix ι ι ℝ} (hA : EntrywiseLe 0 A)
    {p_bound : ι → ℝ} (hp0 : ∀ i, 0 ≤ p_bound i)
    (hp_super : ∀ j : ι, c j + α * ∑ i : ι, p_bound i * A i j ≤ p_bound j) :
    ∃ p_fix : ι → ℝ,
      (∀ i : ι, 0 ≤ p_fix i) ∧ VecLe p_fix p_bound ∧
      (∀ j : ι, p_fix j = c j + α * ∑ i : ι, p_fix i * A i j) := by
  classical
  let q := monotoneBellmanIter c α A
  have hq_nonneg : ∀ m : ℕ, ∀ j : ι, 0 ≤ q m j := by
    intro m; induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro j; dsimp only [q, monotoneBellmanIter]
      have hsum : 0 ≤ ∑ i : ι, q m i * A i j :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih i) (hA i j)
      linarith [hc j, mul_nonneg hα.le hsum]
  have hq_mono : ∀ m : ℕ, ∀ j : ι, q m j ≤ q (m + 1) j := by
    intro m; induction m with
    | zero => intro j; exact hq_nonneg 1 j
    | succ m ih =>
      intro j; dsimp only [q, monotoneBellmanIter]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ih i) (hA i j)) hα.le) _
  have hq_le : ∀ m : ℕ, ∀ j : ι, q m j ≤ p_bound j := by
    intro m; induction m with
    | zero => intro j; exact hp0 j
    | succ m ih =>
      intro j; dsimp only [q, monotoneBellmanIter]
      have hsum : ∑ i : ι, q m i * A i j ≤ ∑ i : ι, p_bound i * A i j :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ih i) (hA i j)
      have hsup := hp_super j; linarith [mul_le_mul_of_nonneg_left hsum hα.le]
  let p_fix : ι → ℝ := fun j ↦ ⨆ m : ℕ, q m j
  have hbdd : ∀ j : ι, BddAbove (Set.range (fun m : ℕ ↦ q m j)) := fun j ↦
    ⟨p_bound j, by rintro _ ⟨m, rfl⟩; exact hq_le m j⟩
  have hmono_fn : ∀ j : ι, Monotone (fun m : ℕ ↦ q m j) := fun j ↦
    monotone_nat_of_le_succ fun m ↦ hq_mono m j
  refine ⟨p_fix, fun j ↦ le_trans (hq_nonneg 0 j) (le_ciSup (hbdd j) 0),
    fun j ↦ ciSup_le fun m ↦ hq_le m j, fun j ↦ ?_⟩
  have ht_lhs :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_atTop_ciSup (hmono_fn j) (hbdd j))
  have hsum_tendsto :
      Filter.Tendsto (fun m : ℕ ↦ ∑ i : ι, q m i * A i j) Filter.atTop
        (nhds (∑ i : ι, p_fix i * A i j)) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((tendsto_atTop_ciSup (hmono_fn a) (hbdd a)).mul_const (A a j)).add ih
  exact tendsto_nhds_unique ht_lhs
    (tendsto_const_nhds.add (Filter.Tendsto.const_mul α hsum_tendsto))

/-- Backward recurrence from `L - 1` down to `0` starting from terminal vector `p_last`. -/
private noncomputable def backwardFromLast (E : Finset (ι × ι)) (h : ℝ) (c : ι → ℝ) (α : ℝ)
    (β_tilde : ℕ → ι → ι → ℝ) (δ_tilde : ℕ → ι → ℝ) (p_last : ι → ℝ) (L : ℕ) : ℕ → ι → ℝ
  | 0 => p_last
  | d + 1 =>
    let prev := backwardFromLast E h c α β_tilde δ_tilde p_last L d
    let ℓ := L - 1 - (d + 1)
    fun j ↦ c j + α * ∑ i : ι, prev i * sysMatrix E h (β_tilde ℓ) (δ_tilde ℓ) i j

/-- Given an elementwise smaller feasible schedule `(β_tilde, δ_tilde)` with strict decrease at
some step `ℓ₀ < L`, construct `p_tilde` with strictly smaller `regRiskBound`. -/
lemma exists_smaller_regRiskBound_of_entrywiseLt {E : Finset (ι × ι)} {h : ℝ}
    {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p_star : ℕ → ι → ℝ} {β_star : ℕ → ι → ι → ℝ} {δ_star : ℕ → ι → ℝ}
    (hstar : IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
      β_prev δ_prev p_star β_star δ_star)
    {β_tilde : ℕ → ι → ι → ℝ} {δ_tilde : ℕ → ι → ℝ}
    (htilde_feas : IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L β_prev δ_prev β_tilde δ_tilde)
    (hA_le : ∀ ℓ < L, EntrywiseLe (sysMatrix E h (β_tilde ℓ) (δ_tilde ℓ))
      (sysMatrix E h (β_star ℓ) (δ_star ℓ)))
    (hA_lt : ∃ ℓ₀ < L, EntrywiseLt (sysMatrix E h (β_tilde ℓ₀) (δ_tilde ℓ₀))
      (sysMatrix E h (β_star ℓ₀) (δ_star ℓ₀))) :
    ∃ p_tilde : ℕ → ι → ℝ,
      IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
        β_prev δ_prev p_tilde β_tilde δ_tilde ∧
      regRiskBound ε p_tilde x < regRiskBound ε p_star x := by
  have h1L : 1 ≤ L := hstar.2.1
  have hLm1 : L - 1 < L := Nat.sub_lt h1L zero_lt_one
  have hadm_tilde := (isOcpFeasible_admissible hprev htilde_feas).1
  have hp_pos := isBellmanSuperharmonic_pos hb hc hα.le hprev hstar.1 hstar.2
  have hsuper_last : ∀ j : ι,
      c j + α * ∑ i : ι, p_star (L - 1) i *
        sysMatrix E h (β_tilde (L - 1)) (δ_tilde (L - 1)) i j ≤ p_star (L - 1) j := by
    intro j
    have hlast := hstar.2.2.2.1 (L - 1) hLm1 j
    rw [Nat.sub_add_cancel h1L, hstar.2.2.2.2] at hlast
    have hsum_le :
        ∑ i : ι, p_star (L - 1) i * sysMatrix E h (β_tilde (L - 1)) (δ_tilde (L - 1)) i j ≤
          ∑ i : ι, p_star (L - 1) i * sysMatrix E h (β_star (L - 1)) (δ_star (L - 1)) i j :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (hA_le (L - 1) hLm1 i j) (hstar.2.2.1 (L - 1) (Nat.sub_le L 1) i)
    linarith [mul_le_mul_of_nonneg_left hsum_le hα.le]
  obtain ⟨p_last, hp_last0, hp_last_le, hp_last_fix⟩ :=
    exists_bellman_fixedPoint (fun i ↦ (hc i).le) hα
      (sysMatrix_nonneg hb (hadm_tilde (L - 1) hLm1))
      (fun i ↦ hstar.2.2.1 (L - 1) (Nat.sub_le L 1) i) hsuper_last
  let bwd := backwardFromLast E h c α β_tilde δ_tilde p_last L
  have hbwd_bounds : ∀ d ≤ L - 1,
      (∀ j : ι, 0 ≤ bwd d j) ∧ VecLe (bwd d) (p_star (L - 1 - d)) := by
    intro d hd; induction d with
    | zero => simp only [bwd, backwardFromLast, Nat.sub_zero]; exact ⟨hp_last0, hp_last_le⟩
    | succ d ih =>
      obtain ⟨ih0, ih_le⟩ := ih (Nat.le_of_succ_le hd)
      have hm_lt : L - 1 - (d + 1) < L := by omega
      have hA_tilde := sysMatrix_nonneg hb (hadm_tilde (L - 1 - (d + 1)) hm_lt)
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [bwd, backwardFromLast]
        have hsum : 0 ≤ ∑ i : ι, bwd d i *
            sysMatrix E h (β_tilde (L - 1 - (d + 1))) (δ_tilde (L - 1 - (d + 1))) i j :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih0 i) (hA_tilde i j)
        linarith [(hc j).le, mul_nonneg hα.le hsum]
      · dsimp only [bwd, backwardFromLast]
        have hstep := hstar.2.2.2.1 (L - 1 - (d + 1)) hm_lt j
        rw [show L - 1 - (d + 1) + 1 = L - 1 - d by omega] at hstep
        have hsum_le :
            ∑ i : ι, bwd d i *
              sysMatrix E h (β_tilde (L - 1 - (d + 1))) (δ_tilde (L - 1 - (d + 1))) i j ≤
            ∑ i : ι, p_star (L - 1 - d) i *
              sysMatrix E h (β_star (L - 1 - (d + 1))) (δ_star (L - 1 - (d + 1))) i j :=
          Finset.sum_le_sum fun i _ ↦
            le_trans (mul_le_mul_of_nonneg_right (ih_le i) (hA_tilde i j))
              (mul_le_mul_of_nonneg_left (hA_le (L - 1 - (d + 1)) hm_lt i j)
                (hstar.2.2.1 (L - 1 - d) (by omega) i))
        linarith [mul_le_mul_of_nonneg_left hsum_le hα.le]
  rcases hA_lt with ⟨ℓ₀, hℓ₀, hA_lt₀⟩
  have hbwd_lt_all : ∀ d : ℕ, L - 1 - ℓ₀ ≤ d → d ≤ L - 1 → VecLt (bwd d) (p_star (L - 1 - d)) := by
    intro d hge hd; induction d with
    | zero =>
      have hℓ₀_eq : ℓ₀ = L - 1 := by omega
      subst hℓ₀_eq; rcases hA_lt₀ with ⟨hA_le₀, i₀, j₀, hA_ij⟩
      refine ⟨hp_last_le, ⟨j₀, ?_⟩⟩
      simp only [bwd, backwardFromLast, Nat.sub_zero]; rw [hp_last_fix j₀]
      have hp_i₀ := hp_pos (L - 1 + 1) (by omega) i₀
      rw [Nat.sub_add_cancel h1L, hstar.2.2.2.2] at hp_i₀
      have hA_tilde₀ := sysMatrix_nonneg hb (hadm_tilde (L - 1) hℓ₀)
      have hsum_lt := Finset.sum_lt_sum
        (fun i _ ↦ le_trans (mul_le_mul_of_nonneg_right (hp_last_le i) (hA_tilde₀ i j₀))
          (mul_le_mul_of_nonneg_left (hA_le₀ i j₀) (hstar.2.2.1 (L - 1) (by omega) i)))
        ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (hp_last_le i₀) (hA_tilde₀ i₀ j₀))
          (mul_lt_mul_of_pos_left hA_ij hp_i₀)⟩
      have hstep := hstar.2.2.2.1 (L - 1) hℓ₀ j₀
      rw [Nat.sub_add_cancel h1L, hstar.2.2.2.2] at hstep; nlinarith
    | succ d ih =>
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · have hℓ₀_eq : ℓ₀ = L - 1 - (d + 1) := by omega
        rcases hA_lt₀ with ⟨hA_le₀, i₀, j₀, hA_ij⟩
        refine ⟨(hbwd_bounds (d + 1) hd).2, ⟨j₀, ?_⟩⟩
        rw [← hℓ₀_eq]; dsimp only [bwd, backwardFromLast]; rw [← hℓ₀_eq]
        have hm_succ : ℓ₀ + 1 = L - 1 - d := by omega
        have hp_i₀ := hp_pos (ℓ₀ + 1) (Nat.succ_le_of_lt hℓ₀) i₀
        have hA_tilde₀ := sysMatrix_nonneg hb (hadm_tilde ℓ₀ hℓ₀)
        have hsum_le :
            ∑ i : ι, bwd d i * sysMatrix E h (β_tilde ℓ₀) (δ_tilde ℓ₀) i j₀ ≤
              ∑ i : ι, p_star (ℓ₀ + 1) i * sysMatrix E h (β_tilde ℓ₀) (δ_tilde ℓ₀) i j₀ := by
          rw [hm_succ]; exact Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right ((hbwd_bounds d (Nat.le_of_succ_le hd)).2 i)
              (hA_tilde₀ i j₀)
        have hsum_lt := Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hA_le₀ i j₀)
            (hstar.2.2.1 (ℓ₀ + 1) (Nat.succ_le_of_lt hℓ₀) i))
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hA_ij hp_i₀⟩
        have hstep := hstar.2.2.2.1 ℓ₀ hℓ₀ j₀
        linarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hsum_le hsum_lt) hα]
      · obtain ⟨ih_le, k, hk⟩ := ih (Nat.le_of_lt_succ hgt) (Nat.le_of_succ_le hd)
        have hm_lt : L - 1 - (d + 1) < L := by omega
        have hA_tilde := sysMatrix_nonneg hb (hadm_tilde (L - 1 - (d + 1)) hm_lt)
        have hdiag := sysMatrix_diag_pos hb (hadm_tilde (L - 1 - (d + 1)) hm_lt) k
        refine ⟨(hbwd_bounds (d + 1) hd).2, ⟨k, ?_⟩⟩; dsimp only [bwd, backwardFromLast]
        have hsum_lt := Finset.sum_lt_sum
          (fun i _ ↦ le_trans (mul_le_mul_of_nonneg_right (ih_le i) (hA_tilde i k))
            (mul_le_mul_of_nonneg_left (hA_le (L - 1 - (d + 1)) hm_lt i k)
              (hstar.2.2.1 (L - 1 - d) (by omega) i)))
          ⟨k, Finset.mem_univ k, lt_of_lt_of_le (mul_lt_mul_of_pos_right hk hdiag)
            (mul_le_mul_of_nonneg_left (hA_le (L - 1 - (d + 1)) hm_lt k k)
              (hstar.2.2.1 (L - 1 - d) (by omega) k))⟩
        have hstep := hstar.2.2.2.1 (L - 1 - (d + 1)) hm_lt k
        rw [show L - 1 - (d + 1) + 1 = L - 1 - d by omega] at hstep; nlinarith
  let p_tilde : ℕ → ι → ℝ := fun ℓ ↦ if ℓ ≤ L - 1 then bwd (L - 1 - ℓ) else p_last
  have hp_tilde_end : p_tilde L = p_tilde (L - 1) := by
    dsimp only [p_tilde]
    rw [ite_eq_right_iff.mpr (fun hle ↦ by omega),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), Nat.sub_self]; rfl
  have hp_tilde_bell : IsBellmanSuperharmonic E h c α L β_tilde δ_tilde p_tilde := by
    refine ⟨h1L, fun ℓ hℓ i ↦ ?_, fun ℓ hℓ j ↦ ?_, hp_tilde_end⟩
    · dsimp only [p_tilde]; split_ifs with hle
      · exact (hbwd_bounds (L - 1 - ℓ) (Nat.sub_le _ _)).1 i
      · exact hp_last0 i
    · by_cases hlast : ℓ = L - 1
      · subst hlast; rw [Nat.sub_add_cancel h1L, hp_tilde_end]; dsimp only [p_tilde]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), Nat.sub_self]
        dsimp only [bwd, backwardFromLast]; exact (hp_last_fix j).ge
      · have hlt : ℓ < L - 1 := by omega
        dsimp only [p_tilde]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.le_of_lt hlt) hnot),
            ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_le_of_lt hlt) hnot),
            show L - 1 - ℓ = (L - 1 - (ℓ + 1)) + 1 by omega]
        dsimp only [bwd, backwardFromLast]
        rw [show L - 1 - ((L - 1 - (ℓ + 1)) + 1) = ℓ by omega]
  have hp0_lt : VecLt (p_tilde 0) (p_star 0) := by
    have h0 := hbwd_lt_all (L - 1) (Nat.sub_le _ _) le_rfl; dsimp only [p_tilde]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.zero_le _) hnot)]; simpa using h0
  refine ⟨p_tilde, ⟨htilde_feas, hp_tilde_bell⟩, ?_⟩
  simp only [regRiskBound_def]; exact vecLt_sum_mul_lt hp0_lt (fun i ↦ by linarith [hx i])

/-- Perturbation multiplier `η ∈ (0, 1)` satisfying `b ≤ η * a` and `w * (-Real.log η) ≤ γ` for
`0 ≤ w`. -/
private lemma exists_perturbation_factor {a b γ w : ℝ}
    (hb : 0 < b) (hba : b < a) (hγ : 0 < γ) (hw : 0 ≤ w) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ b ≤ η * a ∧ w * (-Real.log η) ≤ γ := by
  have ha : 0 < a := lt_trans hb hba
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · exact ⟨b / a, div_pos hb ha, (div_lt_one ha).mpr hba,
      by rw [div_mul_cancel₀ _ ha.ne'], by simpa using hγ.le⟩
  · let η : ℝ := max (Real.exp (-γ / w)) (b / a)
    refine ⟨η, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _),
      max_lt (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hw_pos))
        ((div_lt_one ha).mpr hba),
      (div_le_iff₀ ha).mp (le_max_right _ _), ?_⟩
    have hη_pos : 0 < η := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
    have hmul : -γ ≤ Real.log η * w :=
      (div_le_iff₀ hw_pos).mp ((Real.le_log_iff_exp_le hη_pos).mpr (le_max_left _ _))
    linarith

/-- If two transitions have identical `resourceAlloc` off `(i₀, j₀)` and differ by `c` at
`(i₀, j₀)`, their total `resourceCost` differs by `c`. -/
private lemma resourceCost_single_entry_add (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β₁ β₂ β₃ : ι → ι → ℝ) (δ₁ δ₂ δ₃ : ι → ℝ) (i₀ j₀ : ι) (c : ℝ)
    (hoff : ∀ i j : ι, ¬ (i = i₀ ∧ j = j₀) →
      resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂ i j = resourceAlloc E Δ_bar β₁ δ₁ β₃ δ₃ i j)
    (hat : resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂ i₀ j₀ =
      resourceAlloc E Δ_bar β₁ δ₁ β₃ δ₃ i₀ j₀ + c) :
    resourceCost E W Δ_bar β₁ δ₁ β₂ δ₂ =
      resourceCost E W Δ_bar β₁ δ₁ β₃ δ₃ + W i₀ j₀ * c := by
  simp only [resourceCost_def]
  have hdiff : ∑ i : ι, ∑ j : ι,
      (W i j * resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂ i j -
        W i j * resourceAlloc E Δ_bar β₁ δ₁ β₃ δ₃ i j) = W i₀ j₀ * c := by
    rw [sum_sum_eq_single i₀ j₀ (fun i j hne ↦ by rw [hoff i j hne, sub_self]), hat, mul_add,
      add_sub_cancel_left]
  simp only [Finset.sum_sub_distrib] at hdiff; linarith

/-- Monotone scalar rate perturbation `u_tilde` preserves lower bounds, monotonicity,
off-step costs, and adds `-log η` at step `s`. -/
private lemma scalar_perturbation_props {u_low u_prev η : ℝ} {L L_under s : ℕ}
    {u_star : ℕ → ℝ} (hu_low : 0 < u_low) (hL1 : 1 ≤ L_under) (hL2 : L_under ≤ L)
    (hs : s < L_under) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hη_ba : u_low ≤ η * u_star (L_under - 1))
    (h_step : ∀ ℓ < L, u_star ℓ ≤ (if ℓ = 0 then u_prev else u_star (ℓ - 1)))
    (h_lb : ∀ ℓ < L, u_low ≤ u_star ℓ)
    (h_tail : ∀ ℓ, L_under ≤ ℓ → ℓ < L → u_star ℓ = u_low) :
    let u_tilde : ℕ → ℝ := fun ℓ ↦ if s ≤ ℓ ∧ ℓ < L_under then η * u_star ℓ else u_star ℓ
    (∀ ℓ < L, u_low ≤ u_tilde ℓ) ∧
    (∀ ℓ < L, u_tilde ℓ ≤ (if ℓ = 0 then u_prev else u_tilde (ℓ - 1))) ∧
    (∀ ℓ < L, ℓ ≠ s →
      Real.log ((if ℓ = 0 then u_prev else u_tilde (ℓ - 1)) / u_tilde ℓ) ≤
        Real.log ((if ℓ = 0 then u_prev else u_star (ℓ - 1)) / u_star ℓ)) ∧
    (Real.log ((if s = 0 then u_prev else u_tilde (s - 1)) / u_tilde s) =
      Real.log ((if s = 0 then u_prev else u_star (s - 1)) / u_star s) + (-Real.log η)) := by
  intro u_tilde
  have hLm1 : L_under - 1 < L := by omega
  have h_mono : ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≤ ℓ₂ → ℓ₂ < L → u_star ℓ₂ ≤ u_star ℓ₁ := by
    intro ℓ₁ ℓ₂ hle hlt; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      have hst := h_step (ℓ₁ + d + 1) hlt
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero _)), Nat.add_sub_cancel] at hst
      exact le_trans hst (ih (Nat.le_add_right ℓ₁ d) (Nat.lt_of_succ_lt hlt))
  have hu_lb : ∀ ℓ, s ≤ ℓ → ℓ < L_under → u_low ≤ η * u_star ℓ := fun ℓ hge hlt ↦
    le_trans hη_ba (mul_le_mul_of_nonneg_left (h_mono ℓ (L_under - 1) (by omega) hLm1) hη_pos.le)
  have hu_lt : ∀ ℓ, s ≤ ℓ → ℓ < L_under → η * u_star ℓ < u_star ℓ := fun ℓ hge hlt ↦ by
    have hpos : 0 < u_star ℓ := lt_of_lt_of_le hu_low (h_lb ℓ (by omega)); nlinarith
  refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ hne ↦ ?_, ?_⟩
  · dsimp only [u_tilde]; split_ifs with hc
    · exact hu_lb ℓ hc.1 hc.2
    · exact h_lb ℓ hℓ
  · have horig := h_step ℓ hℓ; by_cases h0 : ℓ = 0
    · subst h0; simp only [↓reduceIte, u_tilde] at horig ⊢; split_ifs with hc
      · exact le_trans (hu_lt 0 hc.1 hc.2).le horig
      · exact horig
    · simp only [h0, ↓reduceIte, u_tilde] at horig ⊢
      by_cases hlt_s : ℓ < s
      · rw [ite_eq_right_iff.mpr (fun hc ↦ by omega), ite_eq_right_iff.mpr (fun hc ↦ by omega)]
        exact horig
      · by_cases hlt_Lu : ℓ < L_under
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, hlt_Lu⟩ hn)]
          by_cases heq_s : ℓ = s
          · subst heq_s; rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]
            exact le_trans (hu_lt ℓ le_rfl hs).le horig
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn)]
            exact mul_le_mul_of_nonneg_left horig hη_pos.le
        · rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]
          by_cases heq_Lu : ℓ = L_under
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn),
              h_tail ℓ (by omega) hℓ]
            exact hu_lb (ℓ - 1) (by omega) (by omega)
          · rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]; exact horig
  · by_cases h0 : ℓ = 0
    · subst h0; simp only [↓reduceIte, u_tilde]; rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]
    · simp only [h0, ↓reduceIte, u_tilde]
      by_cases h_in : s ≤ ℓ - 1 ∧ ℓ < L_under
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h_in.1, by omega⟩ hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, h_in.2⟩ hn),
            mul_div_mul_left _ _ hη_pos.ne']
      · by_cases heq_Lu : ℓ = L_under
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by omega, by omega⟩ hn),
              ite_eq_right_iff.mpr (fun hc ↦ by omega)]
          have hnum : 0 < u_star (ℓ - 1) := lt_of_lt_of_le hu_low (h_lb (ℓ - 1) (by omega))
          have hden : 0 < u_star ℓ := lt_of_lt_of_le hu_low (h_lb ℓ hℓ)
          exact Real.log_le_log (div_pos (mul_pos hη_pos hnum) hden)
            (div_le_div_of_nonneg_right (by nlinarith) hden.le)
        · rw [ite_eq_right_iff.mpr (fun hc ↦ by omega), ite_eq_right_iff.mpr (fun hc ↦ by omega)]
  · have hprev_eq : (if s = 0 then u_prev else u_tilde (s - 1)) =
        (if s = 0 then u_prev else u_star (s - 1)) := by
      by_cases h0 : s = 0; · simp [h0]
      · simp only [h0, ↓reduceIte, u_tilde]; rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]
    have hnum_pos : 0 < (if s = 0 then u_prev else u_star (s - 1)) := by
      split_ifs with h0
      · have h0s := h_step 0 (by omega); simp only [↓reduceIte] at h0s
        exact lt_of_lt_of_le hu_low (le_trans (h_lb 0 (by omega)) h0s)
      · exact lt_of_lt_of_le hu_low (h_lb (s - 1) (by omega))
    have hden_pos : 0 < u_star s := lt_of_lt_of_le hu_low (h_lb s (by omega))
    rw [hprev_eq]; dsimp only [u_tilde]
    simp only [le_rfl, hs, and_self, ↓reduceIte, div_mul_eq_div_div_swap,
      Real.log_div (div_pos hnum_pos hden_pos).ne' hη_pos.ne', sub_eq_add_neg]

/-- Perturbing a single strictly slack edge or node rate at step `s < L_under` using available
budget `γ > 0` yields a strictly smaller `IsOcpFeasible` transition schedule. -/
private lemma exists_strictly_better_schedule {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {Γ_bar : ℝ} {L L_under : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    {β_star : ℕ → ι → ι → ℝ} {δ_star : ℕ → ι → ℝ}
    (hfeas : IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L β_prev δ_prev β_star δ_star)
    (hL1 : 1 ≤ L_under) (hL2 : L_under ≤ L)
    (hL_gt : EntrywiseLt (sysMatrix E h β_low δ_high)
      (sysMatrix E h (β_star (L_under - 1)) (δ_star (L_under - 1))))
    (hL_eq : ∀ ℓ : ℕ, L_under ≤ ℓ → ℓ < L →
      sysMatrix E h (β_star ℓ) (δ_star ℓ) = sysMatrix E h β_low δ_high)
    {s : ℕ} (hs : s < L_under) {γ : ℝ} (hγ : 0 < γ)
    (hbudget :
      resourceCost E W Δ_bar (if s = 0 then β_prev else β_star (s - 1))
        (if s = 0 then δ_prev else δ_star (s - 1)) (β_star s) (δ_star s) + γ ≤ Γ_bar) :
    ∃ (β_tilde : ℕ → ι → ι → ℝ) (δ_tilde : ℕ → ι → ℝ),
      IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L β_prev δ_prev β_tilde δ_tilde ∧
      (∀ ℓ < L, EntrywiseLe (sysMatrix E h (β_tilde ℓ) (δ_tilde ℓ))
        (sysMatrix E h (β_star ℓ) (δ_star ℓ))) ∧
      EntrywiseLt (sysMatrix E h (β_tilde s) (δ_tilde s))
        (sysMatrix E h (β_star s) (δ_star s)) := by
  classical
  have hTail : ∀ ℓ : ℕ, L_under ≤ ℓ → ℓ < L → β_star ℓ = β_low ∧ δ_star ℓ = δ_high :=
    fun ℓ hge hlt ↦ rates_eq_of_sysMatrix_eq hE hb.1 (hfeas.1 ℓ hlt)
      (fun i j hm ↦ (hb.2.2.1 i j hm).1) (hL_eq ℓ hge hlt)
  rcases hL_gt with ⟨_, i₀, j₀, hij₀⟩
  simp only [sysMatrix_apply] at hij₀
  split_ifs at hij₀ with hij_eq hmem_edge
  · -- Case 1: diagonal perturbation `i₀ = j₀`
    subst hij_eq
    have hδ_lt : δ_star (L_under - 1) i₀ < δ_high i₀ := by nlinarith [hb.1]
    have hΔ_hi : δ_high i₀ < Δ_bar i₀ := (hb.2.2.2.1 i₀).2.2.1
    obtain ⟨η, hη_pos, hη_lt_one, hη_ba, hcost_η⟩ :=
      exists_perturbation_factor (a := Δ_bar i₀ - δ_star (L_under - 1) i₀)
        (b := Δ_bar i₀ - δ_high i₀) (by linarith) (by linarith) hγ (hW i₀ i₀ (Or.inl rfl))
    obtain ⟨hu_lb, hu_mono, hu_log, hu_at_s⟩ := scalar_perturbation_props
      (u_low := Δ_bar i₀ - δ_high i₀) (u_prev := Δ_bar i₀ - δ_prev i₀)
      (u_star := fun ℓ ↦ Δ_bar i₀ - δ_star ℓ i₀)
      (by linarith) hL1 hL2 hs hη_pos hη_lt_one hη_ba
      (fun ℓ hℓ ↦ by have := (hfeas.2.2.1 ℓ hℓ i₀).1; split_ifs at this ⊢ <;> linarith)
      (fun ℓ hℓ ↦ sub_le_sub_left (hfeas.2.2.1 ℓ hℓ i₀).2 _)
      (fun ℓ hge hlt ↦ by rw [congr_fun (hTail ℓ hge hlt).2 i₀])
    let δ_tilde : ℕ → ι → ℝ := fun ℓ i ↦
      if i = i₀ then Δ_bar i₀ -
        (if s ≤ ℓ ∧ ℓ < L_under then η * (Δ_bar i₀ - δ_star ℓ i₀) else Δ_bar i₀ - δ_star ℓ i₀)
      else δ_star ℓ i
    have hA_le : ∀ ℓ < L, EntrywiseLe
        (sysMatrix E h (β_star ℓ) (δ_tilde ℓ)) (sysMatrix E h (β_star ℓ) (δ_star ℓ)) := by
      intro ℓ hℓ i j; simp only [sysMatrix_apply]; split_ifs with hij hmem
      · subst hij; by_cases hi : i = i₀
        · subst hi; simp only [δ_tilde, ↓reduceIte]; by_cases hc : s ≤ ℓ ∧ ℓ < L_under
          · simp only [hc, and_self, ↓reduceIte]
            have hpos : 0 < Δ_bar i - δ_star ℓ i :=
              sub_pos.mpr (lt_of_le_of_lt (hfeas.2.2.1 ℓ hℓ i).2 hΔ_hi)
            have hlt' : η * (Δ_bar i - δ_star ℓ i) < Δ_bar i - δ_star ℓ i := by nlinarith
            linarith [mul_lt_mul_of_pos_left hlt' hb.1]
          · simp only [hc, ↓reduceIte, sub_sub_cancel]; exact le_rfl
        · simp only [δ_tilde, hi, ↓reduceIte]; exact le_rfl
      · exact le_rfl
      · exact le_rfl
    refine ⟨β_star, δ_tilde, ?_, hA_le, hA_le s (Nat.lt_of_lt_of_le hs hL2), ⟨i₀, i₀, ?_⟩⟩
    · refine ⟨hfeas.1, hfeas.2.1, fun ℓ hℓ i ↦ ?_, fun ℓ hℓ ↦ ?_⟩
      · by_cases hi : i = i₀
        · subst hi; refine ⟨?_, ?_⟩
          · have hm := hu_mono ℓ hℓ; dsimp only [δ_tilde] at hm ⊢
            by_cases h0 : ℓ = 0
            · subst h0; simp only [↓reduceIte] at hm ⊢; linarith
            · simp only [h0, ↓reduceIte] at hm ⊢; linarith
          · dsimp only [δ_tilde]; simp only [↓reduceIte]; have := hu_lb ℓ hℓ; linarith
        · dsimp only [δ_tilde]; simp only [hi, ↓reduceIte]; exact hfeas.2.2.1 ℓ hℓ i
      · by_cases heq_s : ℓ = s
        · subst heq_s
          have hprev_eq : (if ℓ = 0 then δ_prev else δ_tilde (ℓ - 1)) =
              (if ℓ = 0 then δ_prev else δ_star (ℓ - 1)) := by
            by_cases h0 : ℓ = 0; · simp [h0]
            · simp only [h0, ↓reduceIte, δ_tilde]; funext i; by_cases hi : i = i₀
              · subst hi; have hnot : ¬(ℓ ≤ ℓ - 1 ∧ ℓ - 1 < L_under) := by omega
                simp only [↓reduceIte, hnot, sub_sub_cancel]
              · simp only [hi, ↓reduceIte]
          rw [hprev_eq]
          have hrc := resourceCost_single_entry_add E W Δ_bar
            (if ℓ = 0 then β_prev else β_star (ℓ - 1))
            (β_star ℓ) (β_star ℓ)
            (if ℓ = 0 then δ_prev else δ_star (ℓ - 1))
            (δ_tilde ℓ) (δ_star ℓ) i₀ i₀ (-Real.log η)
            (fun i j hne ↦ by
              simp only [resourceAlloc_apply]
              by_cases hij : i = j
              · subst hij
                have hne' : i ≠ i₀ := fun h' ↦ hne ⟨h', h'⟩
                simp [δ_tilde, hne']
              · simp [hij])
            (by
              simp only [resourceAlloc_apply, ↓reduceIte, δ_tilde, sub_sub_cancel, le_rfl, hs,
                and_self]
              have hl := hu_at_s
              by_cases h0 : ℓ = 0
              · subst h0; simp only [↓reduceIte, le_rfl, hs] at hl ⊢; exact hl
              · have hnot : ¬(ℓ ≤ ℓ - 1 ∧ ℓ - 1 < L_under) := by omega
                simp only [h0, ↓reduceIte, le_rfl, hs, hnot] at hl ⊢; exact hl)
          linarith [hrc, hcost_η, hbudget]
        · refine le_trans ?_ (hfeas.2.2.2 ℓ hℓ); by_cases h0 : ℓ = 0
          · subst h0
            have h0_eq : δ_tilde 0 = δ_star 0 := funext fun i ↦ by
              by_cases hi : i = i₀
              · subst hi; have hnot : ¬(s ≤ 0 ∧ 0 < L_under) := by omega
                simp only [δ_tilde, ↓reduceIte, hnot, sub_sub_cancel]
              · simp only [δ_tilde, hi, ↓reduceIte]
            rw [h0_eq]
          · simp only [h0, ↓reduceIte, resourceCost_def, resourceAlloc_apply]
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs with hij hmem
            · subst hij; by_cases hi : i = i₀
              · subst hi; have hl := hu_log ℓ hℓ heq_s; simp only [h0, ↓reduceIte] at hl
                simp only [δ_tilde, ↓reduceIte, sub_sub_cancel]
                exact mul_le_mul_of_nonneg_left hl (hW i i (Or.inl rfl))
              · dsimp only [δ_tilde]; simp [hi]
            · exact le_rfl
            · exact le_rfl
    · simp only [sysMatrix_apply, ↓reduceIte, δ_tilde, le_rfl, hs, and_self]
      have hpos : 0 < Δ_bar i₀ - δ_star s i₀ :=
        sub_pos.mpr (lt_of_le_of_lt (hfeas.2.2.1 s (by omega) i₀).2 hΔ_hi)
      have hlt' : η * (Δ_bar i₀ - δ_star s i₀) < Δ_bar i₀ - δ_star s i₀ := by nlinarith
      linarith [mul_lt_mul_of_pos_left hlt' hb.1]
  · -- Case 2: off-diagonal edge perturbation `(i₀, j₀) ∈ E`
    have hβ_lt : β_low i₀ j₀ < β_star (L_under - 1) i₀ j₀ := by nlinarith [hb.1]
    have hβ_low_pos : 0 < β_low i₀ j₀ := (hb.2.1 (i₀, j₀) hmem_edge).1
    obtain ⟨η, hη_pos, hη_lt_one, hη_ba, hcost_η⟩ :=
      exists_perturbation_factor (a := β_star (L_under - 1) i₀ j₀) (b := β_low i₀ j₀)
        hβ_low_pos hβ_lt hγ (hW i₀ j₀ (Or.inr hmem_edge))
    obtain ⟨hu_lb, hu_mono, hu_log, hu_at_s⟩ := scalar_perturbation_props
      (u_low := β_low i₀ j₀) (u_prev := β_prev i₀ j₀) (u_star := fun ℓ ↦ β_star ℓ i₀ j₀)
      hβ_low_pos hL1 hL2 hs hη_pos hη_lt_one hη_ba
      (fun ℓ hℓ ↦ (hfeas.2.1 ℓ hℓ (i₀, j₀) hmem_edge).1)
      (fun ℓ hℓ ↦ (hfeas.2.1 ℓ hℓ (i₀, j₀) hmem_edge).2)
      (fun ℓ hge hlt ↦ congr_fun (congr_fun (hTail ℓ hge hlt).1 i₀) j₀)
    let β_tilde : ℕ → ι → ι → ℝ := fun ℓ i j ↦
      if i = i₀ ∧ j = j₀ then
        (if s ≤ ℓ ∧ ℓ < L_under then η * β_star ℓ i₀ j₀ else β_star ℓ i₀ j₀)
      else β_star ℓ i j
    have hA_le : ∀ ℓ < L, EntrywiseLe
        (sysMatrix E h (β_tilde ℓ) (δ_star ℓ)) (sysMatrix E h (β_star ℓ) (δ_star ℓ)) := by
      intro ℓ hℓ i j; simp only [sysMatrix_apply]; split_ifs with hij hmem
      · exact le_rfl
      · by_cases heq : i = i₀ ∧ j = j₀
        · rcases heq with ⟨rfl, rfl⟩; simp only [β_tilde, and_self, ↓reduceIte]
          by_cases hc : s ≤ ℓ ∧ ℓ < L_under
          · simp only [hc, and_self, ↓reduceIte]
            have hpos := lt_of_lt_of_le hβ_low_pos (hfeas.2.1 ℓ hℓ (i, j) hmem).2
            exact mul_le_mul_of_nonneg_left (by nlinarith) hb.1.le
          · simp only [hc, ↓reduceIte]; exact le_rfl
        · simp only [β_tilde, heq, ↓reduceIte]; exact le_rfl
      · exact le_rfl
    refine ⟨β_tilde, δ_star, ?_, hA_le, hA_le s (Nat.lt_of_lt_of_le hs hL2), ⟨i₀, j₀, ?_⟩⟩
    · refine ⟨fun ℓ hℓ i j hnot ↦ ?_, fun ℓ hℓ e he ↦ ?_, hfeas.2.2.1, fun ℓ hℓ ↦ ?_⟩
      · by_cases heq : i = i₀ ∧ j = j₀
        · exact absurd (heq.1 ▸ heq.2 ▸ hmem_edge) hnot
        · dsimp only [β_tilde]; simp only [heq, ↓reduceIte]; exact hfeas.1 ℓ hℓ i j hnot
      · by_cases heq : e.1 = i₀ ∧ e.2 = j₀
        · rcases heq with ⟨he1, he2⟩; refine ⟨?_, ?_⟩
          · have hm := hu_mono ℓ hℓ; dsimp only [β_tilde]
            by_cases h0 : ℓ = 0
            · subst h0; simp only [↓reduceIte, he1, he2, and_self] at hm ⊢; exact hm
            · simp only [h0, ↓reduceIte, he1, he2, and_self] at hm ⊢; exact hm
          · dsimp only [β_tilde]; simp only [he1, he2, and_self, ↓reduceIte]; exact hu_lb ℓ hℓ
        · dsimp only [β_tilde]; simp only [heq, ↓reduceIte]; exact hfeas.2.1 ℓ hℓ e he
      · by_cases heq_s : ℓ = s
        · subst heq_s
          have hprev_eq : (if ℓ = 0 then β_prev else β_tilde (ℓ - 1)) =
              (if ℓ = 0 then β_prev else β_star (ℓ - 1)) := by
            by_cases h0 : ℓ = 0; · simp [h0]
            · simp only [h0, ↓reduceIte, β_tilde]; funext i j; by_cases heq : i = i₀ ∧ j = j₀
              · rcases heq with ⟨rfl, rfl⟩
                have hnot : ¬(ℓ ≤ ℓ - 1 ∧ ℓ - 1 < L_under) := by omega
                simp only [and_self, ↓reduceIte, hnot]
              · simp only [heq, ↓reduceIte]
          rw [hprev_eq]
          have hrc := resourceCost_single_entry_add E W Δ_bar
            (if ℓ = 0 then β_prev else β_star (ℓ - 1))
            (β_tilde ℓ) (β_star ℓ)
            (if ℓ = 0 then δ_prev else δ_star (ℓ - 1))
            (δ_star ℓ) (δ_star ℓ) i₀ j₀ (-Real.log η)
            (fun i j hne ↦ by
              simp only [resourceAlloc_apply]
              by_cases hij : i = j
              · simp only [hij, ↓reduceIte]
              · simp only [hij, ↓reduceIte]; congr 2; simp [β_tilde, hne])
            (by
              simp only [resourceAlloc_apply, hij_eq, ↓reduceIte, β_tilde, and_self, hmem_edge,
                le_rfl, hs]
              have hl := hu_at_s
              by_cases h0 : ℓ = 0
              · subst h0; simp only [↓reduceIte, le_rfl, hs] at hl ⊢; exact hl
              · have hnot : ¬(ℓ ≤ ℓ - 1 ∧ ℓ - 1 < L_under) := by omega
                simp only [h0, ↓reduceIte, le_rfl, hs, hnot] at hl ⊢; exact hl)
          linarith [hrc, hcost_η, hbudget]
        · refine le_trans ?_ (hfeas.2.2.2 ℓ hℓ); by_cases h0 : ℓ = 0
          · subst h0
            have h0_eq : β_tilde 0 = β_star 0 := funext fun i ↦ funext fun j ↦ by
              by_cases heq : i = i₀ ∧ j = j₀
              · rcases heq with ⟨rfl, rfl⟩
                have hnot : ¬(s ≤ 0 ∧ 0 < L_under) := by omega
                simp only [β_tilde, and_self, ↓reduceIte, hnot]
              · simp only [β_tilde, heq, ↓reduceIte]
            rw [h0_eq]
          · simp only [h0, ↓reduceIte, resourceCost_def, resourceAlloc_apply]
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs with hij hmem
            · exact le_rfl
            · by_cases heq : i = i₀ ∧ j = j₀
              · rcases heq with ⟨rfl, rfl⟩; have hl := hu_log ℓ hℓ heq_s
                simp only [h0, ↓reduceIte] at hl
                simp only [β_tilde, and_self, ↓reduceIte]
                exact mul_le_mul_of_nonneg_left hl (hW i j (Or.inr hmem))
              · dsimp only [β_tilde]; simp [heq]
            · exact le_rfl
    · simp only [sysMatrix_apply, hij_eq, ↓reduceIte, hmem_edge, β_tilde, le_rfl, hs, and_self]
      have hpos := lt_of_lt_of_le hβ_low_pos (hfeas.2.1 s (by omega) (i₀, j₀) hmem_edge).2
      exact mul_lt_mul_of_pos_left (by nlinarith) hb.1
  · exact absurd hij₀ (lt_irrefl 0)

end MonotoneFixedPointAndPerturbation

section Proposition3And4

variable {ι : Type*} [Fintype ι]

/-- **Proposition 3** (`theory.tex:47-53`, `proof.tex:62-134`): before reaching the lower rate
bound `\underline{A}` at step `\underline{L}`, both the optimal transition matrices `A^*(\ell)`
and optimal priority vectors `p^*(\ell)` decrease strictly elementwise at every step. -/
theorem prop3_strict_monotone {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hΓ : 0 < Γ_bar) {L L_under : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p_star : ℕ → ι → ℝ} {β_star : ℕ → ι → ι → ℝ} {δ_star : ℕ → ι → ℝ}
    (hopt : IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L
      β_prev δ_prev x p_star β_star δ_star)
    (hL2 : L_under ≤ L)
    (hL_char : ∀ ℓ < L, EntrywiseLt (sysMatrix E h β_low δ_high)
      (sysMatrix E h (β_star ℓ) (δ_star ℓ)) ↔ ℓ < L_under) :
    ∀ ℓ < L_under,
      EntrywiseLt (sysMatrix E h (β_star ℓ) (δ_star ℓ))
        (sysMatrix E h (if ℓ = 0 then β_prev else β_star (ℓ - 1))
          (if ℓ = 0 then δ_prev else δ_star (ℓ - 1))) ∧
      VecLt (p_star ℓ)
        (if ℓ = 0 then fun j ↦ c j + α * ∑ i : ι, p_star 0 i * sysMatrix E h β_prev δ_prev i j
          else p_star (ℓ - 1)) := by
  rcases Nat.eq_zero_or_pos L_under with rfl | hL1
  · intro ℓ hℓ; exact absurd hℓ (Nat.not_lt_zero ℓ)
  have hfeas := hopt.1.1; have hbell := hopt.1.2
  have hadm := (isOcpFeasible_admissible hprev hfeas).1
  have hp_pos := isBellmanSuperharmonic_pos hb hc hα.le hprev hfeas hbell
  have hbell_eq := prop2_bellman_eq hb (fun i ↦ (hc i).le) hα hε hprev hx hopt
  have hL_gt : EntrywiseLt (sysMatrix E h β_low δ_high)
      (sysMatrix E h (β_star (L_under - 1)) (δ_star (L_under - 1))) :=
    (hL_char (L_under - 1) (by omega)).mpr (by omega)
  have hL_eq : ∀ ℓ : ℕ, L_under ≤ ℓ → ℓ < L →
      sysMatrix E h (β_star ℓ) (δ_star ℓ) = sysMatrix E h β_low δ_high := by
    intro ℓ hge hlt
    have hle : EntrywiseLe (sysMatrix E h β_low δ_high) (sysMatrix E h (β_star ℓ) (δ_star ℓ)) := by
      rw [sysMatrix_le_iff hE hb.1]
      exact ⟨fun e he ↦ (hfeas.2.1 ℓ hlt e he).2, fun i ↦ (hfeas.2.2.1 ℓ hlt i).2⟩
    exact (eq_of_entrywiseLe_of_not_lt hle (fun hgt ↦ by
      have := (hL_char ℓ hlt).mp hgt; omega)).symm
  have hA_strict : ∀ s < L_under,
      EntrywiseLt (sysMatrix E h (β_star s) (δ_star s))
        (sysMatrix E h (if s = 0 then β_prev else β_star (s - 1))
          (if s = 0 then δ_prev else δ_star (s - 1))) := by
    intro s hs; have hsL : s < L := Nat.lt_of_lt_of_le hs hL2
    let β_b := if s = 0 then β_prev else β_star (s - 1)
    let δ_b := if s = 0 then δ_prev else δ_star (s - 1)
    have hA_le : EntrywiseLe (sysMatrix E h (β_star s) (δ_star s)) (sysMatrix E h β_b δ_b) := by
      rw [sysMatrix_le_iff hE hb.1]
      exact ⟨fun e he ↦ by
               have h1 := (hfeas.2.1 s hsL e he).1
               dsimp only [β_b]; split_ifs at h1 ⊢ <;> exact h1,
             fun i ↦ by
               have h1 := (hfeas.2.2.1 s hsL i).1
               dsimp only [δ_b]; split_ifs at h1 ⊢ <;> exact h1⟩
    by_contra hnot
    obtain ⟨hβ_eq, hδ_eq⟩ := rates_eq_of_sysMatrix_eq hE hb.1 (hfeas.1 s hsL)
      (fun i j hm ↦ by
        dsimp only [β_b]; split_ifs with h0
        · exact hprev.2.1 i j hm
        · exact hfeas.1 (s - 1) (by omega) i j hm)
      (eq_of_entrywiseLe_of_not_lt hA_le hnot)
    have hcost0 :
        resourceCost E W Δ_bar (if s = 0 then β_prev else β_star (s - 1))
          (if s = 0 then δ_prev else δ_star (s - 1)) (β_star s) (δ_star s) = 0 := by
      rw [show (if s = 0 then β_prev else β_star (s - 1)) = β_b from rfl,
          show (if s = 0 then δ_prev else δ_star (s - 1)) = δ_b from rfl, hβ_eq, hδ_eq]
      exact resourceCost_self E W
        (fun e he ↦ by dsimp only [β_b]; split_ifs
                       · exact lt_of_lt_of_le (hb.2.1 e he).1 (hprev.1 e he).1
                       · exact lt_of_lt_of_le (hb.2.1 e he).1 ((hadm (s - 1) (by omega)).1 e he).1)
        (fun i ↦ by dsimp only [δ_b]; split_ifs
                    · exact lt_of_le_of_lt (hprev.2.2 i).2 (hb.2.2.2.1 i).2.2.1
                    · exact lt_of_le_of_lt (hfeas.2.2.1 (s - 1) (by omega) i).2
                        (hb.2.2.2.1 i).2.2.1)
    obtain ⟨β_tilde, δ_tilde, htilde_feas, hA_tilde_le, hA_tilde_lt⟩ :=
      exists_strictly_better_schedule hE hW hb hfeas hL1 hL2 hL_gt hL_eq hs hΓ (by linarith)
    obtain ⟨p_tilde, htilde_rel, hobj_lt⟩ :=
      exists_smaller_regRiskBound_of_entrywiseLt hb hc hα hε hprev hx hopt.1 htilde_feas
        hA_tilde_le ⟨s, hsL, hA_tilde_lt⟩
    have hle_opt := hopt.2 p_tilde β_tilde δ_tilde htilde_rel; linarith
  have hp_tail_const : ∀ m : ℕ, L_under ≤ m → m ≤ L → p_star m = p_star (L - 1) := by
    intro m hm_ge hm_le; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le
    induction d generalizing m with
    | zero => rw [show m = L by omega]; exact hbell.2.2.2
    | succ d ih =>
      rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
      · exact hbell.2.2.2
      · have ih1 := ih (m + 1) (by omega) (Nat.succ_le_of_lt hm_lt) (by omega)
        funext j; rw [hbell_eq m hm_lt j, ih1, hL_eq m hm_ge hm_lt]
        have hLm1 : L - 1 < L := Nat.sub_lt hbell.1 zero_lt_one
        have heq_last : sysMatrix E h (β_star (L - 1)) (δ_star (L - 1)) =
            sysMatrix E h β_low δ_high := by
          by_cases hLuL : L_under = L; · omega
          · exact hL_eq (L - 1) (by omega) hLm1
        rw [hbell_eq (L - 1) hLm1 j, heq_last, Nat.sub_add_cancel hbell.1, hbell.2.2.2]
  have hp_last_le : VecLe (p_star L_under) (p_star (L_under - 1)) := by
    by_cases hLuL : L_under = L
    · subst hLuL; rw [hbell.2.2.2]; exact VecLe.refl _
    · have hLu_lt : L_under < L := by omega
      intro j
      rw [hbell_eq L_under hLu_lt j, hbell_eq (L_under - 1) (by omega) j, Nat.sub_add_cancel hL1,
          hp_tail_const (L_under + 1) (by omega) (Nat.succ_le_of_lt hLu_lt),
          hp_tail_const L_under le_rfl (Nat.le_of_lt hLu_lt), hL_eq L_under le_rfl hLu_lt]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hL_gt.1 i j) (hbell.2.1 (L - 1) (Nat.sub_le L 1) i))
        hα.le) _
  have hstep_lt : ∀ m < L_under, VecLe (p_star (m + 1)) (p_star m) →
      VecLt (p_star m)
        (if m = 0 then fun j ↦ c j + α * ∑ i : ι, p_star 0 i * sysMatrix E h β_prev δ_prev i j
          else p_star (m - 1)) := by
    intro m hm hle1
    have hmL : m < L := Nat.lt_of_lt_of_le hm hL2
    rcases hA_strict m hm with ⟨hA_le, i₁, j₁, hA_lt⟩
    let β_b := if m = 0 then β_prev else β_star (m - 1)
    let δ_b := if m = 0 then δ_prev else δ_star (m - 1)
    have hp_before : ∀ j : ι,
        (if m = 0 then fun j ↦ c j + α * ∑ i : ι, p_star 0 i * sysMatrix E h β_prev δ_prev i j
          else p_star (m - 1)) j =
        c j + α * ∑ i : ι, p_star m i * sysMatrix E h β_b δ_b i j := by
      intro j; dsimp only [β_b, δ_b]; split_ifs with h0
      · subst h0; rfl
      · rw [hbell_eq (m - 1) (by omega) j, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    refine ⟨fun j ↦ ?_, ⟨j₁, ?_⟩⟩
    · rw [hp_before j, hbell_eq m hmL j]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        le_trans (mul_le_mul_of_nonneg_right (hle1 i) (sysMatrix_nonneg hb (hadm m hmL) i j))
          (mul_le_mul_of_nonneg_left (hA_le i j) (hbell.2.1 m (Nat.le_of_lt hmL) i))) hα.le) _
    · rw [hp_before j₁, hbell_eq m hmL j₁]
      have hp_i₁ := hp_pos m (Nat.le_of_lt hmL) i₁
      have hsum_lt := Finset.sum_lt_sum
        (fun i _ ↦ le_trans (mul_le_mul_of_nonneg_right (hle1 i)
            (sysMatrix_nonneg hb (hadm m hmL) i j₁))
          (mul_le_mul_of_nonneg_left (hA_le i j₁) (hbell.2.1 m (Nat.le_of_lt hmL) i)))
        ⟨i₁, Finset.mem_univ i₁, lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (hle1 i₁) (sysMatrix_nonneg hb (hadm m hmL) i₁ j₁))
          (mul_lt_mul_of_pos_left hA_lt hp_i₁)⟩
      nlinarith
  have hp_strict : ∀ ℓ < L_under,
      VecLt (p_star ℓ)
        (if ℓ = 0 then fun j ↦ c j + α * ∑ i : ι, p_star 0 i * sysMatrix E h β_prev δ_prev i j
          else p_star (ℓ - 1)) := by
    intro ℓ hℓ; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt hℓ)
    induction d generalizing ℓ with
    | zero =>
      have hℓ_eq : ℓ = L_under - 1 := by omega
      subst hℓ_eq; refine hstep_lt (L_under - 1) (by omega) ?_
      rw [Nat.sub_add_cancel hL1]; exact hp_last_le
    | succ d ih =>
      have ih1 := ih (ℓ + 1) (by omega) (by omega)
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero ℓ)), Nat.add_sub_cancel] at ih1
      exact hstep_lt ℓ hℓ ih1.1
  exact fun ℓ hℓ ↦ ⟨hA_strict ℓ hℓ, hp_strict ℓ hℓ⟩

/-- **Proposition 4** (`theory.tex:55-60`, `proof.tex:135-159`): if the single-step budget
`\overline{\Gamma}` is strictly smaller than the resource required to transition directly from
`A(k-1)` to `\underline{A}`, then the optimal relaxed OCP controller is an all-in policy at the
first step (`\Gamma(A(k-1), A^*(0|k)) = \overline{\Gamma}`). -/
theorem prop4_all_in_policy {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p_star : ℕ → ι → ℝ} {β_star : ℕ → ι → ι → ℝ} {δ_star : ℕ → ι → ℝ}
    (hopt : IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L
      β_prev δ_prev x p_star β_star δ_star)
    (hcost : Γ_bar < resourceCost E W Δ_bar β_prev δ_prev β_low δ_high) :
    resourceCost E W Δ_bar β_prev δ_prev (β_star 0) (δ_star 0) = Γ_bar := by
  classical
  have hfeas := hopt.1.1; have h1L : 1 ≤ L := hopt.1.2.1
  have hcost_le : resourceCost E W Δ_bar β_prev δ_prev (β_star 0) (δ_star 0) ≤ Γ_bar := by
    simpa using hfeas.2.2.2 0 h1L
  by_contra hne
  have hcost_lt : resourceCost E W Δ_bar β_prev δ_prev (β_star 0) (δ_star 0) < Γ_bar :=
    lt_of_le_of_ne hcost_le hne
  let γ : ℝ := Γ_bar - resourceCost E W Δ_bar β_prev δ_prev (β_star 0) (δ_star 0)
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hA_low_le : ∀ ℓ < L,
      EntrywiseLe (sysMatrix E h β_low δ_high) (sysMatrix E h (β_star ℓ) (δ_star ℓ)) := by
    intro ℓ hℓ; rw [sysMatrix_le_iff hE hb.1]
    exact ⟨fun e he ↦ (hfeas.2.1 ℓ hℓ e he).2, fun i ↦ (hfeas.2.2.1 ℓ hℓ i).2⟩
  have hA0_gt :
      EntrywiseLt (sysMatrix E h β_low δ_high) (sysMatrix E h (β_star 0) (δ_star 0)) := by
    refine ⟨hA_low_le 0 h1L, ?_⟩; by_contra hnot
    obtain ⟨hβ0, hδ0⟩ := rates_eq_of_sysMatrix_eq hE hb.1 (fun i j hm ↦ (hb.2.2.1 i j hm).1)
      (hfeas.1 0 h1L) (eq_of_entrywiseLe_of_not_lt (hA_low_le 0 h1L) (fun hlt ↦ hnot hlt.2))
    rw [← hβ0, ← hδ0] at hcost_lt; linarith
  let S : Finset ℕ := (Finset.range L).filter
    (fun ℓ ↦ EntrywiseLt (sysMatrix E h β_low δ_high) (sysMatrix E h (β_star ℓ) (δ_star ℓ)))
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1L, hA0_gt⟩⟩
  let m : ℕ := S.max' hS_ne
  obtain ⟨hm_range, hm_gt⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hm_lt : m < L := Finset.mem_range.mp hm_range
  let L_under : ℕ := m + 1
  have hLu1 : 1 ≤ L_under := Nat.succ_le_succ (Nat.zero_le m)
  have hLu2 : L_under ≤ L := Nat.succ_le_of_lt hm_lt
  have hLu_eq : ∀ ℓ : ℕ, L_under ≤ ℓ → ℓ < L →
      sysMatrix E h (β_star ℓ) (δ_star ℓ) = sysMatrix E h β_low δ_high := by
    intro ℓ hge hlt
    have hnot_mem : ℓ ∉ S := fun hmem ↦ by have hle := Finset.le_max' S ℓ hmem; omega
    exact (eq_of_entrywiseLe_of_not_lt (hA_low_le ℓ hlt)
      (fun hgt ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hgt⟩))).symm
  have hbudget0 :
      resourceCost E W Δ_bar (if (0 : ℕ) = 0 then β_prev else β_star (0 - 1))
        (if (0 : ℕ) = 0 then δ_prev else δ_star (0 - 1)) (β_star 0) (δ_star 0) + γ ≤ Γ_bar := by
    simp only [↓reduceIte, γ]; linarith
  obtain ⟨β_tilde, δ_tilde, htilde_feas, hA_tilde_le, hA_tilde_lt⟩ :=
    exists_strictly_better_schedule hE hW hb hfeas hLu1 hLu2
      (by simpa [L_under] using hm_gt) hLu_eq hLu1 hγ hbudget0
  obtain ⟨p_tilde, htilde_rel, hobj_lt⟩ :=
    exists_smaller_regRiskBound_of_entrywiseLt hb hc hα hε hprev hx hopt.1 htilde_feas
      hA_tilde_le ⟨0, h1L, hA_tilde_lt⟩
  have hle_opt := hopt.2 p_tilde β_tilde δ_tilde htilde_rel; linarith

end Proposition3And4

end Papers.arxiv_2210_15798
