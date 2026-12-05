module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Rigter, Danial Dervovic, Parisa
   Hassanzadeh, Jason Long, Parisa Zehtabi, Daniele Magazzeni, "Optimal Admission Control for
   Multiclass Queues with Time-Varying Arrival Rates via State Abstraction", arXiv:2203.08019
   (v1), https://arxiv.org/abs/2203.08019. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08019.Bellman
public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Statistics.Survival.Defs

import PaperLib.Probability.ConvexOrder.Increasing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# STA-HMDP Solution Algorithm: Threshold Policy, Mean Shortage, and Value Iteration

Formalization of the exact finite-backup solution theory for the discrete-time STA-HMDP of
`arXiv:2203.08019v1` (`tex/methods_algorithm.tex:18-113`, `tex/supplementary.tex:3-159`),
proved under standard Lean axioms:

* `Papers.arxiv_2203_08019.critPrice`: critical admission price,
  `critPrice_nonneg`, `critPrice_full`, `staQAcc_eq_critPrice_form`, `staQAcc_ge_staQRej_iff`.
* `staOptVal_eq_piecewiseLinear`: repaired Proposition 1 with capacity guard `totalBusy n <
  Nserv`, plus
  `prop1_pwl_vf_unguarded_counterexample`.
* `Papers.arxiv_2203_08019.staThresholdPolicy`: repaired Proposition 2
  with `staThresholdPolicy_isMeasurable`, `staThresholdPolicy_isGreedy`,
  `staPolicyVal_staThresholdPolicy_eq_staOptVal`, and `prop2_thr_pol_unguarded_counterexample`.
* `Papers.arxiv_2203_08019.meanShortage`: mean shortage `\phi_\mu(p)` bridged to
  `ProbabilityTheory.callPriceMeasure` and `\int_{(p, \infty)} (y - p) d\mu`, plus
  `meanShortage_antitone` and `abs_meanShortage_sub_le`.
* `Papers.arxiv_2203_08019.staQRej_eq_meanShortage` and
  `staQRej_eq_meanShortage_finProbOpt`: repaired Proposition 3, plus
  `prop3_unguarded_counterexample`.
* `Papers.arxiv_2203_08019.alg1Step`, `Papers.arxiv_2203_08019.alg1Iterate`,
  `Papers.arxiv_2203_08019.alg1Iterate_eq`: Algorithm 1 backward iteration.

## Formalization Notes

Propositions 1, 2, and 3 in `tex/methods_algorithm.tex:25-82` omit the free-server guard
`ServerAllocation.totalBusy n < Nserv` (`\sum_k n_k < N_{serv}`), failing at full buffers
(`prop1_pwl_vf_unguarded_counterexample`, `prop2_thr_pol_unguarded_counterexample`,
`prop3_unguarded_counterexample`). The formalized theorems include the explicit guard.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2203_08019

private lemma nat_backward_ind_sa {P : ℕ → Prop} (N : ℕ)
    (hbase : ∀ i, N ≤ i → P i) (hstep : ∀ i < N, P (i + 1) → P i) (i : ℕ) : P i := by
  by_cases hle : i ≤ N
  · suffices h : ∀ d m : ℕ, m ≤ N → N - m = d → P m from h (N - i) i hle rfl
    intro d
    induction d with
    | zero =>
      intro m hm h0
      have hmn : m = N := by omega
      subst hmn; exact hbase m le_rfl
    | succ d ih => intro m hm hmd; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))
  · exact hbase i (by omega)

private lemma dirac_one_integrable : Integrable id (Measure.dirac (1 : ℝ)) :=
  integrable_dirac (by simp)

private lemma dirac_one_Iio_zero : Measure.dirac (1 : ℝ) (Set.Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [Set.indicator]

private lemma unit_full_not_lt :
    ¬ ServerAllocation.totalBusy (⟨fun _ ↦ 1, by simp⟩ : ServerAllocation Unit 1) < 1 := by
  simp [ServerAllocation.totalBusy_def]

/-! ### Critical price function and Q-value decomposition -/

section CriticalPrice

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Critical admission price $p^*_{cr}(\mathbf{n}, k^+, t_i)$:
minimum task price at which accepting class `k` at state `(n, i)` matches rejection value,
defined to be `0` when `kPlus = none` or `H ≤ i`. -/
def critPrice (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) : ℝ :=
  if i < H then
    match kPlus with
    | none => 0
    | some k =>
      (staQRej lam hlam mu hmu priceLaw htH H i n -
        staQRej lam hlam mu hmu priceLaw htH H i (ServerAllocation.acceptAllocation n k)) /
        finProb mu tH k (epochTime tH H i)
  else 0

theorem critPrice_def (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    critPrice lam hlam mu hmu priceLaw htH H i n kPlus =
      if i < H then
        match kPlus with
        | none => 0
        | some k =>
          (staQRej lam hlam mu hmu priceLaw htH H i n -
            staQRej lam hlam mu hmu priceLaw htH H i (ServerAllocation.acceptAllocation n k)) /
            finProb mu tH k (epochTime tH H i)
      else 0 := by rfl

theorem critPrice_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    {i : ℕ} (hi : H ≤ i) (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    critPrice lam hlam mu hmu priceLaw htH H i n kPlus = 0 := by
  rw [critPrice_def]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem critPrice_terminal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    critPrice lam hlam mu hmu priceLaw htH H H n kPlus = 0 :=
  critPrice_of_le lam hlam mu hmu priceLaw htH H le_rfl n kPlus

@[simp, grind =]
theorem critPrice_none (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) :
    critPrice lam hlam mu hmu priceLaw htH H i n none = 0 := by
  rw [critPrice_def]; split_ifs <;> rfl

theorem critPrice_some_of_lt (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) (k : κ) :
    critPrice lam hlam mu hmu priceLaw htH H i n (some k) =
      (staQRej lam hlam mu hmu priceLaw htH H i n -
        staQRej lam hlam mu hmu priceLaw htH H i (ServerAllocation.acceptAllocation n k)) /
        finProb mu tH k (epochTime tH H i) := by
  rw [critPrice_def]; simp [hi]

/-- At full server occupancy (`¬ totalBusy n < Nserv`), the critical price evaluates to `0`. -/
theorem critPrice_full (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    {n : ServerAllocation κ Nserv} (hn : ¬ ServerAllocation.totalBusy n < Nserv)
    (kPlus : Option κ) : critPrice lam hlam mu hmu priceLaw htH H i n kPlus = 0 := by
  rw [critPrice_def]
  split_ifs
  · cases kPlus with
    | none => rfl
    | some k => simp [ServerAllocation.acceptAllocation_of_not_lt hn k]
  · rfl

/-- Nonnegativity of `critPrice` from workload antitonicity `staQRej_antitone`. -/
theorem critPrice_nonneg (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    0 ≤ critPrice lam hlam mu hmu priceLaw htH H i n kPlus := by
  rw [critPrice_def]
  split_ifs with hi
  · cases kPlus with
    | none => exact le_rfl
    | some k =>
      have hnum : 0 ≤ staQRej lam hlam mu hmu priceLaw htH H i n -
          staQRej lam hlam mu hmu priceLaw htH H i (ServerAllocation.acceptAllocation n k) :=
        sub_nonneg.mpr (staQRej_antitone lam hlam mu hmu priceLaw hint htH H i
          (ServerAllocation.le_acceptAllocation n k))
      exact div_nonneg hnum
        (finProb_nonneg hmu (epochTime_le_horizon htH (Nat.zero_lt_of_lt hi) hi.le) k)
  · exact le_rfl

/-- Exact representation of `staQAcc` via `critPrice` (,
`tex/supplementary.tex:60-63`). -/
theorem staQAcc_eq_critPrice_form (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) {n : ServerAllocation κ Nserv}
    (hn : ServerAllocation.totalBusy n < Nserv) (k : κ) (p : ℝ) :
    staQAcc lam hlam mu hmu priceLaw htH H i n (some k) p =
      finProb mu tH k (epochTime tH H i) *
        (p - critPrice lam hlam mu hmu priceLaw htH H i n (some k)) +
        staQRej lam hlam mu hmu priceLaw htH H i n := by
  have hfin : 0 < finProb mu tH k (epochTime tH H i) :=
    finProb_pos hmu_pos (epochTime_lt_horizon htH_pos hi) k
  rw [staQAcc_some lam hlam mu hmu priceLaw htH H hi hn k p,
    critPrice_some_of_lt lam hlam mu hmu priceLaw htH H hi n k, mul_sub,
    mul_div_cancel₀ _ hfin.ne']
  ring

/-- Acceptance `Q`-value dominates rejection `Q`-value iff `critPrice ≤ p` (,
`tex/supplementary.tex:72-75`). -/
theorem staQAcc_ge_staQRej_iff (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) {n : ServerAllocation κ Nserv}
    (hn : ServerAllocation.totalBusy n < Nserv) (k : κ) (p : ℝ) :
    staQRej lam hlam mu hmu priceLaw htH H i n ≤
        staQAcc lam hlam mu hmu priceLaw htH H i n (some k) p ↔
      critPrice lam hlam mu hmu priceLaw htH H i n (some k) ≤ p := by
  have hfin : 0 < finProb mu tH k (epochTime tH H i) :=
    finProb_pos hmu_pos (epochTime_lt_horizon htH_pos hi) k
  rw [staQAcc_eq_critPrice_form lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi hn k p,
    le_add_iff_nonneg_left, mul_nonneg_iff_of_pos_left hfin, sub_nonneg]

end CriticalPrice

/-! ### Proposition 1: Piecewise-linear optimal value function and full-buffer counterexample -/

section PiecewiseLinearValue

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Repaired Proposition 1 (, `tex/methods_algorithm.tex:20-33`): for
`i < H`, `staOptVal` is piecewise linear in `p`, switching from `staQRej` to
`finProb * (p - critPrice) + staQRej` only when `kPlus = some k`, a server is free
(`totalBusy n < Nserv`), and `critPrice ≤ p`. -/
theorem staOptVal_eq_piecewiseLinear (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p =
      match kPlus with
      | none => staQRej lam hlam mu hmu priceLaw htH H i n
      | some k =>
        if ServerAllocation.totalBusy n < Nserv ∧
            critPrice lam hlam mu hmu priceLaw htH H i n (some k) ≤ p then
          finProb mu tH k (epochTime tH H i) *
            (p - critPrice lam hlam mu hmu priceLaw htH H i n (some k)) +
            staQRej lam hlam mu hmu priceLaw htH H i n
        else staQRej lam hlam mu hmu priceLaw htH H i n := by
  cases kPlus with
  | none => exact staOptVal_none lam hlam mu hmu priceLaw htH H i n p
  | some k =>
    rw [staOptVal_step lam hlam mu hmu priceLaw htH H hi, staBellmanIntegrand_some]
    by_cases hn : ServerAllocation.totalBusy n < Nserv
    · have hqacc : p * finProb mu tH k (epochTime tH H i) +
          staQRej lam hlam mu hmu priceLaw htH H i (ServerAllocation.acceptAllocation n k) =
          finProb mu tH k (epochTime tH H i) *
            (p - critPrice lam hlam mu hmu priceLaw htH H i n (some k)) +
            staQRej lam hlam mu hmu priceLaw htH H i n := by
        rw [← staQAcc_some lam hlam mu hmu priceLaw htH H hi hn k p,
          staQAcc_eq_critPrice_form lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi hn k p]
      have hfin := finProb_pos hmu_pos (epochTime_lt_horizon htH_pos hi) k
      simp only [hn, true_and, ↓reduceIte, hqacc]
      split_ifs with hp
      · exact max_eq_right (le_add_of_nonneg_left (mul_nonneg hfin.le (sub_nonneg.mpr hp)))
      · exact max_eq_left (by nlinarith [not_le.mp hp])
    · simp [hn]

/-- Counterexample showing that omitting `totalBusy n < Nserv` in Proposition 1
(, `tex/methods_algorithm.tex:25-33`) strictly overestimates `staOptVal`
at a full buffer (`Nserv = 1`, `n.counts () = 1`). -/
theorem prop1_pwl_vf_unguarded_counterexample :
    let n : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
    let pL : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1
    (0 : ℕ) < 1 ∧ (0 : ℝ) < 1 ∧ (∀ _ : Unit, (0 : ℝ) < 1) ∧
      (∀ k, IsProbabilityMeasure (pL k)) ∧ (∀ k, Integrable id (pL k)) ∧
      (∀ k, pL k (Set.Iio 0) = 0) ∧
      critPrice (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        pL zero_le_one 1 0 n (some ()) ≤ 1 ∧
      staOptVal (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        pL zero_le_one 1 0 n (some ()) 1 <
        finProb (fun _ : Unit ↦ 1) 1 () (epochTime 1 1 0) *
          (1 - critPrice (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
            (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n (some ())) +
          staQRej (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
            (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n := by
  intro n pL
  have hfull : ¬ ServerAllocation.totalBusy n < 1 := unit_full_not_lt
  have hq0 : staQRej (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n = 0 := by
    rw [staQRej_eq _ _ _ _ _ _ 1 Nat.zero_lt_one]; simp [staOneStepExpect_apply]
  have hcp0 : critPrice (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n (some ()) = 0 :=
    critPrice_full _ _ _ _ _ _ 1 0 hfull (some ())
  have hfin := finProb_pos (fun _ : Unit ↦ zero_lt_one)
    (epochTime_lt_horizon zero_lt_one Nat.zero_lt_one) ()
  have hval0 : staOptVal (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n (some ()) 1 = 0 := by
    rw [staOptVal_eq_piecewiseLinear _ _ _ _ _ _ zero_lt_one (fun _ ↦ zero_lt_one) 1
      Nat.zero_lt_one n (some ()) 1]; simp [hfull, hq0]
  refine ⟨Nat.zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ inferInstance,
    fun _ ↦ dirac_one_integrable, fun _ ↦ dirac_one_Iio_zero,
    by rw [hcp0]; exact zero_le_one, ?_⟩
  rw [hval0, hcp0, hq0, sub_zero, mul_one, add_zero]
  exact hfin

end PiecewiseLinearValue

/-! ### Proposition 2: Optimal threshold policy and full-buffer counterexample -/

section ThresholdPolicy

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Repaired optimal threshold policy (, `tex/methods_algorithm.tex:49-60`):
accepts iff `i < H`, `kPlus = some k`, `totalBusy n < Nserv`, and `critPrice ≤ p`. -/
def staThresholdPolicy (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) : AdmissionAction :=
  if i < H then
    match kPlus with
    | none => .reject
    | some k =>
      if ServerAllocation.totalBusy n < Nserv ∧
          critPrice lam hlam mu hmu priceLaw htH H i n (some k) ≤ p then
        .accept
      else .reject
  else .reject

theorem staThresholdPolicy_def (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) :
    staThresholdPolicy lam hlam mu hmu priceLaw htH H i n kPlus p =
      if i < H then
        match kPlus with
        | none => .reject
        | some k =>
          if ServerAllocation.totalBusy n < Nserv ∧
              critPrice lam hlam mu hmu priceLaw htH H i n (some k) ≤ p then
            .accept
          else .reject
      else .reject := by rfl

theorem staThresholdPolicy_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : H ≤ i)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staThresholdPolicy lam hlam mu hmu priceLaw htH H i n kPlus p = .reject := by
  rw [staThresholdPolicy_def]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem staThresholdPolicy_terminal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) :
    staThresholdPolicy lam hlam mu hmu priceLaw htH H H n kPlus p = .reject :=
  staThresholdPolicy_of_le lam hlam mu hmu priceLaw htH H le_rfl n kPlus p

@[simp, grind =]
theorem staThresholdPolicy_none (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv) (p : ℝ) :
    staThresholdPolicy lam hlam mu hmu priceLaw htH H i n none p = .reject := by
  rw [staThresholdPolicy_def]; split_ifs <;> rfl

theorem staThresholdPolicy_eq_accept_iff (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) :
    staThresholdPolicy lam hlam mu hmu priceLaw htH H i n kPlus p = .accept ↔
      i < H ∧ ∃ k, kPlus = some k ∧ ServerAllocation.totalBusy n < Nserv ∧
        critPrice lam hlam mu hmu priceLaw htH H i n (some k) ≤ p := by
  rw [staThresholdPolicy_def]
  cases kPlus with
  | none => split_ifs <;> simp
  | some k => by_cases hi : i < H <;> simp [hi]

theorem staThresholdPolicy_mem_staFeasibleActions (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) :
    staThresholdPolicy lam hlam mu hmu priceLaw htH H i n kPlus p ∈
      staFeasibleActions n kPlus := by
  cases hact : staThresholdPolicy lam hlam mu hmu priceLaw htH H i n kPlus p with
  | reject => exact reject_mem_staFeasibleActions n kPlus
  | accept =>
    rw [accept_mem_staFeasibleActions_iff]
    obtain ⟨_, k, rfl, hn, _⟩ :=
      (staThresholdPolicy_eq_accept_iff lam hlam mu hmu priceLaw htH H i n kPlus p).mp hact
    exact ⟨rfl, hn⟩

/-- Borel measurability of the acceptance price set of `staThresholdPolicy`, enabling Bellman
policy verification via `staPolicyVal_le_staOptVal`. -/
theorem staThresholdPolicy_isMeasurable (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv) (k : κ) :
    MeasurableSet
      {p : ℝ | staThresholdPolicy lam hlam mu hmu priceLaw htH H i n (some k) p = .accept} := by
  have heq :
      {p : ℝ | staThresholdPolicy lam hlam mu hmu priceLaw htH H i n (some k) p = .accept} =
        if i < H ∧ ServerAllocation.totalBusy n < Nserv then
          Set.Ici (critPrice lam hlam mu hmu priceLaw htH H i n (some k))
        else ∅ := by
    ext p; rw [Set.mem_ofPred_eq, staThresholdPolicy_eq_accept_iff]
    by_cases hi : i < H <;> by_cases hn : ServerAllocation.totalBusy n < Nserv <;> simp [hi, hn]
  rw [heq]; split_ifs <;> simp

/-- `staThresholdPolicy` is greedy with respect to the optimal `Q`-values on feasible states. -/
theorem staThresholdPolicy_isGreedy (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) (k : κ) (p : ℝ)
    (hn : ServerAllocation.totalBusy n < Nserv) :
    staThresholdPolicy lam hlam mu hmu priceLaw htH H i n (some k) p = .accept ↔
      staQRej lam hlam mu hmu priceLaw htH H i n ≤
        p * finProb mu tH k (epochTime tH H i) +
          staQRej lam hlam mu hmu priceLaw htH H i (ServerAllocation.acceptAllocation n k) := by
  rw [staThresholdPolicy_eq_accept_iff, ← staQAcc_some lam hlam mu hmu priceLaw htH H hi hn k p,
    staQAcc_ge_staQRej_iff lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi hn k p]
  simp [hi, hn]

/-- Optimality of `staThresholdPolicy` (repaired Proposition 2, ): its
policy value equals `staOptVal` everywhere. -/
theorem staPolicyVal_staThresholdPolicy_eq_staOptVal (lam : κ → ℝ → ℝ)
    (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staPolicyVal lam hlam mu hmu priceLaw htH H
        (staThresholdPolicy lam hlam mu hmu priceLaw htH H) i n kPlus p =
      staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p :=
  staPolicyVal_eq_staOptVal_of_greedy lam hlam mu hmu priceLaw htH H
    (staThresholdPolicy lam hlam mu hmu priceLaw htH H)
    (fun _ hm n' k' p' hn' ↦
      staThresholdPolicy_isGreedy lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hm n' k' p' hn')
    i n kPlus p

/-- Counterexample showing that omitting `totalBusy n < Nserv` in Proposition 2
(, `tex/methods_algorithm.tex:52-59`) yields an infeasible `.accept`
action at a full buffer (`Nserv = 1`, `n.counts () = 1`). -/
theorem prop2_thr_pol_unguarded_counterexample :
    let n : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
    let pL : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1
    let unguardedAction : AdmissionAction :=
      if (some () : Option Unit).isSome ∧
          critPrice (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
            (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n (some ()) ≤ 1 then
        .accept
      else .reject
    (0 : ℕ) < 1 ∧ (0 : ℝ) < 1 ∧ (∀ _ : Unit, (0 : ℝ) < 1) ∧
      (∀ k, IsProbabilityMeasure (pL k)) ∧ (∀ k, Integrable id (pL k)) ∧
      (∀ k, pL k (Set.Iio 0) = 0) ∧
      unguardedAction = .accept ∧ unguardedAction ∉ staFeasibleActions n (some ()) ∧
      staThresholdPolicy (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
        (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n (some ()) 1 = .reject := by
  intro n pL unguardedAction
  have hfull : ¬ ServerAllocation.totalBusy n < 1 := unit_full_not_lt
  have hcp0 : critPrice (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n (some ()) = 0 :=
    critPrice_full _ _ _ _ _ _ 1 0 hfull (some ())
  have hact : unguardedAction = .accept := by simp [unguardedAction, hcp0]
  have hnmem : unguardedAction ∉ staFeasibleActions n (some ()) := by
    rw [hact, accept_mem_staFeasibleActions_iff]; exact fun h ↦ hfull h.2
  have hpol : staThresholdPolicy (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) pL zero_le_one 1 0 n (some ()) 1 = .reject := by
    rw [staThresholdPolicy_def]; simp [hfull]
  exact ⟨Nat.zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ inferInstance,
    fun _ ↦ dirac_one_integrable, fun _ ↦ dirac_one_Iio_zero, hact, hnmem, hpol⟩

end ThresholdPolicy

/-! ### Mean shortage function -/

section MeanShortage

/-- Mean shortage function $\phi_\mu(p) = \int_p^\infty (1 - F_\mu(y))\,\mathrm{d}y$
(`tex/methods_algorithm.tex:84-86`, `tex/supplementary.tex:113-146`). -/
def meanShortage (μ : Measure ℝ) (p : ℝ) : ℝ :=
  ∫ y in Set.Ioi p, survivalFun μ y

theorem meanShortage_def (μ : Measure ℝ) :
    meanShortage μ = fun p ↦ ∫ y in Set.Ioi p, survivalFun μ y := by rfl

@[simp, grind =]
theorem meanShortage_apply (μ : Measure ℝ) (p : ℝ) :
    meanShortage μ p = ∫ y in Set.Ioi p, survivalFun μ y := by rfl

theorem meanShortage_nonneg (μ : Measure ℝ) (p : ℝ) : 0 ≤ meanShortage μ p := by
  rw [meanShortage_apply]
  exact setIntegral_nonneg measurableSet_Ioi fun y _ ↦ survivalFun_nonneg μ y

/-- Exact identification of `meanShortage` with `ProbabilityTheory.callPriceMeasure`. -/
theorem meanShortage_eq_callPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (p : ℝ) : meanShortage μ p = callPriceMeasure μ p := by
  rw [meanShortage_apply, callPriceMeasure_eq_setIntegral_survivalFun hμ p]

/-- Excess-expectation identity  (`tex/supplementary.tex:143-146`):
$\int_{(p, \infty)} (1 - F_\mu(y))\,\mathrm{d}y = \int_{(p, \infty)} (y - p)\,\mathrm{d}\mu(y)$.
-/
theorem meanShortage_eq_setIntegral_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (p : ℝ) : meanShortage μ p = ∫ y in Set.Ioi p, (y - p) ∂μ := by
  rw [meanShortage_apply]; exact integral_survivalFun_Ioi_eq_setIntegral_sub hμ p

theorem meanShortage_antitone {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : Antitone (meanShortage μ) := fun p₁ p₂ h ↦ by
  rw [meanShortage_eq_callPriceMeasure hμ p₁, meanShortage_eq_callPriceMeasure hμ p₂]
  exact antitone_callPriceMeasure hμ h

/-- `1`-Lipschitz continuity of `meanShortage` via `ProbabilityTheory.callPayoff`. -/
theorem abs_meanShortage_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (p₁ p₂ : ℝ) :
    |meanShortage μ p₁ - meanShortage μ p₂| ≤ |p₁ - p₂| := by
  have hi₁ := integrable_callPayoff_of_integrable_id hμ p₁
  have hi₂ := integrable_callPayoff_of_integrable_id hμ p₂
  rw [meanShortage_eq_callPriceMeasure hμ p₁, meanShortage_eq_callPriceMeasure hμ p₂,
    callPriceMeasure_apply, callPriceMeasure_apply, ← integral_sub hi₁ hi₂]
  calc |∫ y, (callPayoff p₁ y - callPayoff p₂ y) ∂μ|
      ≤ ∫ y, |callPayoff p₁ y - callPayoff p₂ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, |p₁ - p₂| ∂μ := integral_mono (hi₁.sub hi₂).abs (integrable_const _) fun y ↦ by
        simpa [Real.dist_eq] using (lipschitzWith_one_callPayoff_left y).dist_le_mul p₁ p₂
    _ = |p₁ - p₂| := by rw [integral_const, probReal_univ, one_smul]

theorem lipschitzWith_one_meanShortage {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : LipschitzWith 1 (meanShortage μ) :=
  LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
    simpa [Real.dist_eq] using abs_meanShortage_sub_le hμ p₁ p₂

theorem meanShortage_dirac_zero : meanShortage (Measure.dirac 0) 0 = 0 := by
  rw [meanShortage_apply]
  exact setIntegral_eq_zero_of_forall_eq_zero fun y (hy : 0 < y) ↦ by
    simp [survivalFun_dirac, not_lt.mpr hy.le]

end MeanShortage

section FinProbOpt

variable {κ : Type*}

/-- Completion probability lifted to `Option κ`, returning `0` on `none` (`k^+ = \bot`). -/
def finProbOpt (mu : κ → ℝ) (tH : ℝ) (kPlus : Option κ) (t : ℝ) : ℝ :=
  match kPlus with
  | none => 0
  | some k => finProb mu tH k t

theorem finProbOpt_def (mu : κ → ℝ) (tH : ℝ) (kPlus : Option κ) (t : ℝ) :
    finProbOpt mu tH kPlus t =
      match kPlus with
      | none => 0
      | some k => finProb mu tH k t := by rfl

@[simp, grind =]
theorem finProbOpt_none (mu : κ → ℝ) (tH t : ℝ) : finProbOpt mu tH none t = 0 := by rfl

@[simp, grind =]
theorem finProbOpt_some (mu : κ → ℝ) (tH : ℝ) (k : κ) (t : ℝ) :
    finProbOpt mu tH (some k) t = finProb mu tH k t := by rfl

@[simp, grind =]
theorem finProbOpt_terminal (mu : κ → ℝ) (tH : ℝ) (kPlus : Option κ) :
    finProbOpt mu tH kPlus tH = 0 := by cases kPlus <;> simp

theorem finProbOpt_nonneg {mu : κ → ℝ} (hmu : ∀ k, 0 ≤ mu k) {tH t : ℝ} (ht : t ≤ tH)
    (kPlus : Option κ) : 0 ≤ finProbOpt mu tH kPlus t := by
  cases kPlus with
  | none => simp
  | some k => exact finProb_nonneg hmu ht k

end FinProbOpt

/-! ### Proposition 3: Mean-shortage Bellman recursion and full-buffer counterexample -/

section MeanShortageBellman

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

private lemma integral_staOptVal_next_eq_meanShortage (lam : κ → ℝ → ℝ)
    (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) (n' : ServerAllocation κ Nserv) (kPlus' : Option κ) :
    ∫ p', staOptVal lam hlam mu hmu priceLaw htH H (i + 1) n' kPlus' p'
        ∂(priceMeasure priceLaw kPlus') =
      match kPlus' with
      | none => staQRej lam hlam mu hmu priceLaw htH H (i + 1) n'
      | some k' =>
        staQRej lam hlam mu hmu priceLaw htH H (i + 1) n' +
          if ServerAllocation.totalBusy n' < Nserv then
            finProb mu tH k' (epochTime tH H (i + 1)) *
              meanShortage (priceLaw k')
                (critPrice lam hlam mu hmu priceLaw htH H (i + 1) n' (some k'))
          else 0 := by
  have hprob : IsProbabilityMeasure (priceMeasure priceLaw kPlus') := inferInstance
  by_cases hi1 : i + 1 < H
  · cases kPlus' with
    | none =>
      simp only [staOptVal_none, priceMeasure_none, integral_const, probReal_univ, one_smul]
    | some k' =>
      simp only [priceMeasure_some]
      by_cases hn' : ServerAllocation.totalBusy n' < Nserv
      · have heq : staOptVal lam hlam mu hmu priceLaw htH H (i + 1) n' (some k') = fun p' ↦
            staQRej lam hlam mu hmu priceLaw htH H (i + 1) n' +
              finProb mu tH k' (epochTime tH H (i + 1)) * callPayoff
                (critPrice lam hlam mu hmu priceLaw htH H (i + 1) n' (some k')) p' := by
          ext p'
          rw [staOptVal_eq_piecewiseLinear lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi1
            n' (some k') p']
          simp only [hn', true_and, callPayoff_apply]
          split_ifs with hp
          · rw [max_eq_left (sub_nonneg.mpr hp)]; ring
          · rw [max_eq_right (sub_nonpos.mpr (not_le.mp hp).le), mul_zero, add_zero]
        rw [heq, integral_add (integrable_const _)
          ((integrable_callPayoff_of_integrable_id (hint k') _).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          ← callPriceMeasure_apply, ← meanShortage_eq_callPriceMeasure (hint k')]
        simp [hn']
      · have heq : staOptVal lam hlam mu hmu priceLaw htH H (i + 1) n' (some k') = fun _ ↦
            staQRej lam hlam mu hmu priceLaw htH H (i + 1) n' := funext fun p' ↦ by
          rw [staOptVal_eq_piecewiseLinear lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi1
            n' (some k') p']; simp [hn']
        rw [heq, integral_const, probReal_univ, one_smul]; simp [hn']
  · have heq : i + 1 = H := by omega
    have hH : 0 < H := by omega
    rw [heq]
    cases kPlus' with
    | none => simp
    | some k' => simp [epochTime_horizon hH]

/-- Repaired Proposition 3 (, `tex/methods_algorithm.tex:72-86`,
`tex/supplementary.tex:100-159`), explicit `Option κ` match form with the capacity guard
`ServerAllocation.totalBusy n' < Nserv` on the `accept` mean-shortage bonus term. -/
theorem staQRej_eq_meanShortage (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) :
    staQRej lam hlam mu hmu priceLaw htH H i n =
      ∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu (tH / (H : ℝ)) k (n.counts k) (n'.counts k)) *
          ∑ kPlus' : Option κ,
            (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
              (epochTime tH H i) kPlus').toReal *
              match kPlus' with
              | none => staQRej lam hlam mu hmu priceLaw htH H (i + 1) n'
              | some k' =>
                staQRej lam hlam mu hmu priceLaw htH H (i + 1) n' +
                  if ServerAllocation.totalBusy n' < Nserv then
                    finProb mu tH k' (epochTime tH H (i + 1)) *
                      meanShortage (priceLaw k')
                        (critPrice lam hlam mu hmu priceLaw htH H (i + 1) n' (some k'))
                  else 0 := by
  rw [staQRej_eq lam hlam mu hmu priceLaw htH H hi n]
  simp only [staOneStepExpect_apply, departurePMF_toReal]
  refine Finset.sum_congr rfl fun n' _ ↦ congr_arg _ (Finset.sum_congr rfl fun kPlus' _ ↦
    congr_arg _ (integral_staOptVal_next_eq_meanShortage lam hlam mu hmu priceLaw hint htH
      htH_pos hmu_pos H hi n' kPlus'))

/-- Repaired Proposition 3, unified `finProbOpt` / `priceMeasure`
form matching  with the `totalBusy n' < Nserv` guard. -/
theorem staQRej_eq_meanShortage_finProbOpt (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) :
    staQRej lam hlam mu hmu priceLaw htH H i n =
      ∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu (tH / (H : ℝ)) k (n.counts k) (n'.counts k)) *
          ∑ kPlus' : Option κ,
            (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
              (epochTime tH H i) kPlus').toReal *
              (staQRej lam hlam mu hmu priceLaw htH H (i + 1) n' +
                if ServerAllocation.totalBusy n' < Nserv then
                  finProbOpt mu tH kPlus' (epochTime tH H (i + 1)) *
                    meanShortage (priceMeasure priceLaw kPlus')
                      (critPrice lam hlam mu hmu priceLaw htH H (i + 1) n' kPlus')
                else 0) := by
  rw [staQRej_eq_meanShortage lam hlam mu hmu priceLaw hint htH htH_pos hmu_pos H hi n]
  refine Finset.sum_congr rfl fun n' _ ↦ congr_arg _ (Finset.sum_congr rfl fun kPlus' _ ↦
    congr_arg _ ?_)
  cases kPlus' <;> simp

/-- Counterexample showing that omitting `totalBusy n' < Nserv` in Proposition 3
(, `tex/methods_algorithm.tex:72-82`) strictly overestimates
`staQRej` at `Nserv = 1, H = 2, i = 0, tH = 1, mu = 1, lam = 1, priceLaw = Measure.dirac 1`
when starting at full capacity (`n.counts () = 1`). -/
theorem prop3_unguarded_counterexample :
    let lam : Unit → ℝ → ℝ := fun _ _ ↦ 1
    let hlam : ∀ k s, 0 ≤ lam k s := fun _ _ ↦ zero_le_one
    let mu : Unit → ℝ := fun _ ↦ 1
    let hmu : ∀ k, 0 ≤ mu k := fun _ ↦ zero_le_one
    let priceLaw : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1
    let n : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
    let hΔt : 0 ≤ (1 : ℝ) / ((2 : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg 2)
    let unguardedRHS : ℝ :=
      ∑ n' : ServerAllocation Unit 1,
        (∏ k : Unit, serverFinProb mu ((1 : ℝ) / (2 : ℕ)) k (n.counts k) (n'.counts k)) *
          ∑ kPlus' : Option Unit,
            (arrivalOptionPMF lam hlam hΔt (epochTime 1 2 0) kPlus').toReal *
              (staQRej lam hlam mu hmu priceLaw zero_le_one 2 1 n' +
                finProbOpt mu 1 kPlus' (epochTime 1 2 1) *
                  meanShortage (priceMeasure priceLaw kPlus')
                    (critPrice lam hlam mu hmu priceLaw zero_le_one 2 1 n' kPlus'))
    (0 : ℕ) < 2 ∧ (0 : ℝ) < 1 ∧ (∀ k, 0 < mu k) ∧
      (∀ k, IsProbabilityMeasure (priceLaw k)) ∧
      (∀ k, Integrable id (priceLaw k)) ∧
      (∀ k, priceLaw k (Set.Iio 0) = 0) ∧
      staQRej lam hlam mu hmu priceLaw zero_le_one 2 0 n < unguardedRHS := by
  intro lam hlam mu hmu priceLaw n hΔt unguardedRHS
  have hfull : ¬ ServerAllocation.totalBusy n < 1 := unit_full_not_lt
  have hq := staQRej_eq_meanShortage_finProbOpt lam hlam mu hmu priceLaw
    (fun _ ↦ dirac_one_integrable) zero_le_one zero_lt_one (fun _ ↦ zero_lt_one)
    2 (by omega : 0 < 2) n
  have hterm_le (n' : ServerAllocation Unit 1) (kPlus' : Option Unit) :
      (arrivalOptionPMF lam hlam hΔt (epochTime 1 2 0) kPlus').toReal *
        (staQRej lam hlam mu hmu priceLaw zero_le_one 2 1 n' +
          if ServerAllocation.totalBusy n' < 1 then
            finProbOpt mu 1 kPlus' (epochTime 1 2 1) *
              meanShortage (priceMeasure priceLaw kPlus')
                (critPrice lam hlam mu hmu priceLaw zero_le_one 2 1 n' kPlus')
          else 0) ≤
      (arrivalOptionPMF lam hlam hΔt (epochTime 1 2 0) kPlus').toReal *
        (staQRej lam hlam mu hmu priceLaw zero_le_one 2 1 n' +
          finProbOpt mu 1 kPlus' (epochTime 1 2 1) *
            meanShortage (priceMeasure priceLaw kPlus')
              (critPrice lam hlam mu hmu priceLaw zero_le_one 2 1 n' kPlus')) := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ENNReal.toReal_nonneg
    split_ifs
    · exact le_rfl
    · exact mul_nonneg
        (finProbOpt_nonneg hmu (epochTime_le_horizon zero_le_one (by omega) (by omega)) kPlus')
        (meanShortage_nonneg _ _)
  have harr_pos :
      0 < (arrivalOptionPMF lam hlam hΔt (epochTime 1 2 0) (some ())).toReal := by
    rw [arrivalOptionPMF_some_toReal]
    have hsum1 : (∑ k : Unit, lam k (epochTime 1 2 0)) = 1 := by simp [lam]
    have hexp_lt : noArrivalProb lam ((1 : ℝ) / ((2 : ℕ) : ℝ)) (epochTime 1 2 0) < 1 := by
      rw [noArrivalProb_def, hsum1, Real.exp_lt_one_iff]; norm_num
    rw [arrivalClassProb_def, hsum1]; simp only [one_ne_zero, ↓reduceIte, lam, div_one, one_mul]
    linarith
  have hfin_pos : 0 < finProbOpt mu 1 (some ()) (epochTime 1 2 1) := by
    rw [finProbOpt_some]
    exact finProb_pos (fun _ ↦ zero_lt_one)
      (epochTime_lt_horizon zero_lt_one (by omega : 1 < 2)) ()
  have hms_pos : 0 < meanShortage (priceMeasure priceLaw (some ()))
      (critPrice lam hlam mu hmu priceLaw zero_le_one 2 1 n (some ())) := by
    rw [critPrice_full lam hlam mu hmu priceLaw zero_le_one 2 1 hfull (some ()),
      priceMeasure_some, meanShortage_eq_callPriceMeasure dirac_one_integrable 0,
      callPriceMeasure_apply, integral_dirac' (f := callPayoff 0) (1 : ℝ)
        (lipschitzWith_one_callPayoff_right 0).continuous.stronglyMeasurable,
      callPayoff_apply]
    norm_num
  refine ⟨by omega, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ inferInstance,
    fun _ ↦ dirac_one_integrable, fun _ ↦ dirac_one_Iio_zero, ?_⟩
  rw [hq]
  refine Finset.sum_lt_sum (fun n' _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun kPlus' _ ↦ hterm_le n' kPlus')
    (Finset.prod_nonneg fun k _ ↦ serverFinProb_nonneg hmu hΔt k (n.counts k) (n'.counts k)))
    ⟨n, Finset.mem_univ _, mul_lt_mul_of_pos_left (Finset.sum_lt_sum
      (fun kPlus' _ ↦ hterm_le n kPlus') ⟨some (), Finset.mem_univ _, ?_⟩) ?_⟩
  · simp only [hfull, ↓reduceIte, add_zero]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos hfin_pos hms_pos)) harr_pos
  · rw [Fintype.prod_unique]; simp [n, serverFinProb_def, Real.exp_pos]

end MeanShortageBellman

/-! ### Algorithm 1: Finite-horizon backward value iteration -/

section Algorithm1

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Single backward step of Algorithm 1 (, `tex/methods_algorithm.tex:96-113`),
updating `(qNext, pNext)` at stage `i + 1` to `(qCurr, pCurr)` at stage `i`. -/
def alg1Step (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (state : (ServerAllocation κ Nserv → ℝ) × (ServerAllocation κ Nserv → Option κ → ℝ)) :
    (ServerAllocation κ Nserv → ℝ) × (ServerAllocation κ Nserv → Option κ → ℝ) :=
  let Δt := tH / (H : ℝ)
  have hΔt : 0 ≤ Δt := div_nonneg htH (Nat.cast_nonneg H)
  let qCurr : ServerAllocation κ Nserv → ℝ := fun n ↦
    ∑ n' : ServerAllocation κ Nserv,
      (departurePMF mu hmu hΔt n n').toReal *
        ∑ kPlus' : Option κ,
          (arrivalOptionPMF lam hlam hΔt (epochTime tH H i) kPlus').toReal *
            match kPlus' with
            | none => state.1 n'
            | some k' =>
              state.1 n' +
                if ServerAllocation.totalBusy n' < Nserv then
                  finProb mu tH k' (epochTime tH H (i + 1)) *
                    meanShortage (priceLaw k') (state.2 n' (some k'))
                else 0
  let pCurr : ServerAllocation κ Nserv → Option κ → ℝ := fun n kPlus ↦
    if i < H then
      match kPlus with
      | none => 0
      | some k =>
        (qCurr n - qCurr (ServerAllocation.acceptAllocation n k)) /
          finProb mu tH k (epochTime tH H i)
    else 0
  (qCurr, pCurr)

theorem alg1Step_fst (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (state : (ServerAllocation κ Nserv → ℝ) × (ServerAllocation κ Nserv → Option κ → ℝ))
    (n : ServerAllocation κ Nserv) :
    (alg1Step lam hlam mu hmu priceLaw htH H i state).1 n =
      ∑ n' : ServerAllocation κ Nserv,
        (departurePMF mu hmu (div_nonneg htH (Nat.cast_nonneg H)) n n').toReal *
          ∑ kPlus' : Option κ,
            (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
              (epochTime tH H i) kPlus').toReal *
              match kPlus' with
              | none => state.1 n'
              | some k' =>
                state.1 n' +
                  if ServerAllocation.totalBusy n' < Nserv then
                    finProb mu tH k' (epochTime tH H (i + 1)) *
                      meanShortage (priceLaw k') (state.2 n' (some k'))
                  else 0 := by rfl

theorem alg1Step_snd (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (state : (ServerAllocation κ Nserv → ℝ) × (ServerAllocation κ Nserv → Option κ → ℝ))
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    (alg1Step lam hlam mu hmu priceLaw htH H i state).2 n kPlus =
      if i < H then
        match kPlus with
        | none => 0
        | some k =>
          ((alg1Step lam hlam mu hmu priceLaw htH H i state).1 n -
            (alg1Step lam hlam mu hmu priceLaw htH H i state).1
              (ServerAllocation.acceptAllocation n k)) /
            finProb mu tH k (epochTime tH H i)
      else 0 := by rfl

/-- Backward value iteration (Algorithm 1, ) returning `(qRej_i, critPrice_i)`
starting from `(0, 0)` at the horizon `i = H`. -/
def alg1Iterate (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) :
    (ServerAllocation κ Nserv → ℝ) × (ServerAllocation κ Nserv → Option κ → ℝ) :=
  if i < H then
    alg1Step lam hlam mu hmu priceLaw htH H i (alg1Iterate lam hlam mu hmu priceLaw htH H (i + 1))
  else (fun _ ↦ 0, fun _ _ ↦ 0)
termination_by H - i

theorem alg1Iterate_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : H ≤ i) :
    alg1Iterate (Nserv := Nserv) lam hlam mu hmu priceLaw htH H i =
      (fun _ : ServerAllocation κ Nserv ↦ 0, fun _ (_ : Option κ) ↦ 0) := by
  rw [alg1Iterate]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem alg1Iterate_terminal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) :
    alg1Iterate (Nserv := Nserv) lam hlam mu hmu priceLaw htH H H =
      (fun _ : ServerAllocation κ Nserv ↦ 0, fun _ (_ : Option κ) ↦ 0) :=
  alg1Iterate_of_le lam hlam mu hmu priceLaw htH H le_rfl

theorem alg1Iterate_step (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : i < H) :
    alg1Iterate (Nserv := Nserv) lam hlam mu hmu priceLaw htH H i =
      alg1Step lam hlam mu hmu priceLaw htH H i
        (alg1Iterate (Nserv := Nserv) lam hlam mu hmu priceLaw htH H (i + 1)) := by
  conv_lhs => rw [alg1Iterate]; simp [hi]

/-- Exact correctness of Algorithm 1: at every epoch `i`, `alg1Iterate`
recovers the exact optimal pair `(staQRej, critPrice)`. -/
theorem alg1Iterate_eq (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k) (H i : ℕ) :
    alg1Iterate (Nserv := Nserv) lam hlam mu hmu priceLaw htH H i =
      (staQRej lam hlam mu hmu priceLaw htH H i,
        critPrice lam hlam mu hmu priceLaw htH H i) := by
  refine nat_backward_ind_sa
    (P := fun m ↦ alg1Iterate (Nserv := Nserv) lam hlam mu hmu priceLaw htH H m =
      (staQRej lam hlam mu hmu priceLaw htH H m, critPrice lam hlam mu hmu priceLaw htH H m))
    H (fun m hm ↦ ?_) (fun m hm ih ↦ ?_) i
  · rw [alg1Iterate_of_le lam hlam mu hmu priceLaw htH H hm]
    ext n kPlus
    · exact (staQRej_of_le lam hlam mu hmu priceLaw htH H hm n).symm
    · exact (critPrice_of_le lam hlam mu hmu priceLaw htH H hm n kPlus).symm
  · rw [alg1Iterate_step lam hlam mu hmu priceLaw htH H hm, ih]
    have hq :
        (alg1Step (Nserv := Nserv) lam hlam mu hmu priceLaw htH H m
          (staQRej lam hlam mu hmu priceLaw htH H (m + 1),
            critPrice lam hlam mu hmu priceLaw htH H (m + 1))).1 =
          staQRej lam hlam mu hmu priceLaw htH H m := by
      ext n; rw [alg1Step_fst]; simp only [departurePMF_toReal]
      exact (staQRej_eq_meanShortage lam hlam mu hmu priceLaw hint htH htH_pos hmu_pos H hm
        n).symm
    refine Prod.ext hq ?_
    ext n kPlus; rw [alg1Step_snd]; dsimp only; rw [critPrice_def, hq]

end Algorithm1

end Papers.arxiv_2203_08019

end
