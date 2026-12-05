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

public import Papers.arxiv_2203_08019.Model

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments

/-!
# STA-HMDP Bellman Recursions, Policy Verification, and Workload Antitonicity

This module formalizes the finite-horizon hybrid Bellman recursion, policy evaluation and
optimality verification (`staPolicyVal_le_staOptVal`), coordinatewise workload antitonicity
(`staQRej_antitone`), and the concrete `Synthetic Small` non-vacuity check (`syntheticSmall_valid`)
for `arXiv:2203.08019v1`.

## Main declarations

* `Papers.arxiv_2203_08019.staBellmanIntegrand`, `Papers.arxiv_2203_08019.staQRej`,
  `Papers.arxiv_2203_08019.staQAcc`, `Papers.arxiv_2203_08019.staOptVal`,
  `Papers.arxiv_2203_08019.staOptQVal`: backward-induction optimal `Q`-values and optimal value
  function for the STA-HMDP.
* `Papers.arxiv_2203_08019.staOptVal_eq_sup`, `Papers.arxiv_2203_08019.staQRej_eq`,
  `Papers.arxiv_2203_08019.integrable_staOptVal`: Bellman optimality equations and
  integrability over continuous task prices.
* `Papers.arxiv_2203_08019.staPolicyQRej`, `Papers.arxiv_2203_08019.staPolicyVal`,
  `Papers.arxiv_2203_08019.staPolicyVal_le_staOptVal`,
  `Papers.arxiv_2203_08019.staPolicyVal_eq_staOptVal_of_greedy`: policy evaluation and
  Bellman verification theorem.
* `Papers.arxiv_2203_08019.staQRej_antitone`: increasing busy-server counts reduces future
  expected value coordinatewise.
* `Papers.arxiv_2203_08019.SmallClass`, `Papers.arxiv_2203_08019.syntheticSmall_valid`:
  joint non-vacuity witness on the paper's `Synthetic Small` domain (`Nserv = 10`, three task
  classes, `tH = 28800`, sinusoid Lipschitz arrival rates, Lomax price distributions).

## Source correspondence

* ,  (`tex/mdp_prelims.tex:25-34`, `arXiv:2203.08019v1`):
  hybrid Bellman optimality equation and policy verification (`staOptVal_eq_sup`,
  `staPolicyVal_le_staOptVal`).
* ,  (`tex/methods_formulation.tex:84-99`,
  `tex/methods_algorithm.tex:13-16`): exact `accept` and `reject` Bellman equations
  (`staQAcc_some`, `staQRej_eq`).
* `tex/experiments.tex:67-69`: `Synthetic Small` specification (`syntheticSmall_valid`).

## Formalization Notes

See `README.md#formalization-notes` for full-buffer boundary conditions (`totalBusy n < Nserv`)
in `tex/methods_algorithm.tex`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2203_08019

private lemma nat_le_backward_ind {P : ℕ → Prop} (N : ℕ)
    (hN : P N) (hstep : ∀ i < N, P (i + 1) → P i) {i : ℕ} (hi : i ≤ N) : P i := by
  suffices h : ∀ d m : ℕ, m ≤ N → N - m = d → P m from h (N - i) i hi rfl
  intro d
  induction d with
  | zero =>
    intro m hm h0
    have hmn : m = N := by omega
    subst hmn
    exact hN
  | succ d ih =>
    intro m hm hmd
    exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

private lemma nat_backward_ind {P : ℕ → Prop} (N : ℕ)
    (hbase : ∀ i, N ≤ i → P i) (hstep : ∀ i < N, P (i + 1) → P i) (i : ℕ) : P i := by
  by_cases hle : i ≤ N
  · exact nat_le_backward_ind N (hbase N le_rfl) hstep hle
  · exact hbase i (by omega)

/-! ### Optimal Bellman value recursion for the STA-HMDP -/

section BellmanRecursion

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Single-step backward Bellman expectation operator at epoch `i` over binomial server
departures, next-epoch task arrivals, and continuous task prices. -/
def staOneStepExpect (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (v : ServerAllocation κ Nserv → Option κ → ℝ → ℝ)
    (n : ServerAllocation κ Nserv) : ℝ :=
  let Δt := tH / (H : ℝ)
  have hΔt : 0 ≤ Δt := div_nonneg htH (Nat.cast_nonneg H)
  ∑ n' : ServerAllocation κ Nserv,
    (departurePMF mu hmu hΔt n n').toReal *
      ∑ kPlus' : Option κ,
        (arrivalOptionPMF lam hlam hΔt (epochTime tH H i) kPlus').toReal *
          ∫ p', v n' kPlus' p' ∂(priceMeasure priceLaw kPlus')

theorem staOneStepExpect_def (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (v : ServerAllocation κ Nserv → Option κ → ℝ → ℝ) :
    staOneStepExpect lam hlam mu hmu priceLaw htH H i v = fun n ↦
      ∑ n' : ServerAllocation κ Nserv,
        (departurePMF mu hmu (div_nonneg htH (Nat.cast_nonneg H)) n n').toReal *
          ∑ kPlus' : Option κ,
            (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
              (epochTime tH H i) kPlus').toReal *
              ∫ p', v n' kPlus' p' ∂(priceMeasure priceLaw kPlus') := by
  ext n; simp [staOneStepExpect]

theorem staOneStepExpect_apply (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (v : ServerAllocation κ Nserv → Option κ → ℝ → ℝ)
    (n : ServerAllocation κ Nserv) :
    staOneStepExpect lam hlam mu hmu priceLaw htH H i v n =
      let Δt := tH / (H : ℝ)
      let hΔt : 0 ≤ Δt := div_nonneg htH (Nat.cast_nonneg H)
      ∑ n' : ServerAllocation κ Nserv,
        (departurePMF mu hmu hΔt n n').toReal *
          ∑ kPlus' : Option κ,
            (arrivalOptionPMF lam hlam hΔt (epochTime tH H i) kPlus').toReal *
              ∫ p', v n' kPlus' p' ∂(priceMeasure priceLaw kPlus') := by
  rfl

theorem staOneStepExpect_mono (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    {v₁ v₂ : ServerAllocation κ Nserv → Option κ → ℝ → ℝ}
    (hv₁ : ∀ n' kPlus', Integrable (v₁ n' kPlus') (priceMeasure priceLaw kPlus'))
    (hv₂ : ∀ n' kPlus', Integrable (v₂ n' kPlus') (priceMeasure priceLaw kPlus'))
    (hle : ∀ n' kPlus' p', v₁ n' kPlus' p' ≤ v₂ n' kPlus' p')
    (n : ServerAllocation κ Nserv) :
    staOneStepExpect lam hlam mu hmu priceLaw htH H i v₁ n ≤
      staOneStepExpect lam hlam mu hmu priceLaw htH H i v₂ n := by
  simp only [staOneStepExpect_apply]
  refine Finset.sum_le_sum fun n' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun kPlus' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact integral_mono (hv₁ n' kPlus') (hv₂ n' kPlus') fun p' ↦ hle n' kPlus' p'

theorem staOneStepExpect_nonneg (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    {v : ServerAllocation κ Nserv → Option κ → ℝ → ℝ}
    (hnn : ∀ n' kPlus', ∀ᵐ p' ∂(priceMeasure priceLaw kPlus'), 0 ≤ v n' kPlus' p')
    (n : ServerAllocation κ Nserv) :
    0 ≤ staOneStepExpect lam hlam mu hmu priceLaw htH H i v n := by
  simp only [staOneStepExpect_apply]
  refine Finset.sum_nonneg fun n' _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun kPlus' _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  exact integral_nonneg_of_ae (hnn n' kPlus')

/-- Single-stage STA-HMDP optimal value at `(i, n, kPlus, p)` expressed in terms of the stage-`i`
rejection `Q`-value vector `qRej : ServerAllocation κ Nserv → ℝ`. -/
def staBellmanIntegrand (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) : ℝ :=
  match kPlus with
  | none => qRej n
  | some k =>
    if ServerAllocation.totalBusy n < Nserv then
      max (qRej n)
        (p * finProb mu tH k (epochTime tH H i) + qRej (ServerAllocation.acceptAllocation n k))
    else qRej n

theorem staBellmanIntegrand_def (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) :
    staBellmanIntegrand mu tH H i qRej n kPlus p =
      match kPlus with
      | none => qRej n
      | some k =>
        if ServerAllocation.totalBusy n < Nserv then
          max (qRej n)
            (p * finProb mu tH k (epochTime tH H i) +
              qRej (ServerAllocation.acceptAllocation n k))
        else qRej n := by rfl

@[simp, grind =]
theorem staBellmanIntegrand_none (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) (p : ℝ) :
    staBellmanIntegrand mu tH H i qRej n none p = qRej n := by rfl

@[simp, grind =]
theorem staBellmanIntegrand_some (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) (k : κ) (p : ℝ) :
    staBellmanIntegrand mu tH H i qRej n (some k) p =
      if ServerAllocation.totalBusy n < Nserv then
        max (qRej n)
          (p * finProb mu tH k (epochTime tH H i) +
            qRej (ServerAllocation.acceptAllocation n k))
      else qRej n := by rfl

theorem integrable_staBellmanIntegrand (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : Integrable id ν) :
    Integrable (staBellmanIntegrand mu tH H i qRej n kPlus) ν := by
  cases kPlus with
  | none =>
    have heq : staBellmanIntegrand mu tH H i qRej n none = fun _ ↦ qRej n := by
      ext p; exact staBellmanIntegrand_none mu tH H i qRej n p
    rw [heq]
    exact integrable_const (qRej n)
  | some k =>
    have heq : staBellmanIntegrand mu tH H i qRej n (some k) = fun p ↦
        if ServerAllocation.totalBusy n < Nserv then
          max (qRej n)
            (p * finProb mu tH k (epochTime tH H i) + qRej (ServerAllocation.acceptAllocation n k))
        else qRej n := by
      ext p; exact staBellmanIntegrand_some mu tH H i qRej n k p
    rw [heq]
    split_ifs
    · refine Integrable.sup (integrable_const (qRej n)) ?_
      exact (hν.mul_const (finProb mu tH k (epochTime tH H i))).add
        (integrable_const (qRej (ServerAllocation.acceptAllocation n k)))
    · exact integrable_const (qRej n)

/-- Optimal rejection `Q`-value $Q_{\pi^*}(\mathbf{n}, \mathtt{rej}, t_i)$
computed by backward induction over decision epochs `i = H, H - 1, ..., 0`. -/
def staQRej (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv) : ℝ :=
  if i < H then
    staOneStepExpect lam hlam mu hmu priceLaw htH H i
      (staBellmanIntegrand mu tH H (i + 1) (staQRej lam hlam mu hmu priceLaw htH H (i + 1))) n
  else 0
termination_by H - i

theorem staQRej_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : H ≤ i) (n : ServerAllocation κ Nserv) :
    staQRej lam hlam mu hmu priceLaw htH H i n = 0 := by
  rw [staQRej]
  simp [not_lt.mpr hi]

@[simp, grind =]
theorem staQRej_terminal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) (n : ServerAllocation κ Nserv) :
    staQRej lam hlam mu hmu priceLaw htH H H n = 0 :=
  staQRej_of_le lam hlam mu hmu priceLaw htH H le_rfl n

theorem staQRej_step (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) :
    staQRej lam hlam mu hmu priceLaw htH H i n =
      staOneStepExpect lam hlam mu hmu priceLaw htH H i
        (staBellmanIntegrand mu tH H (i + 1)
          (staQRej lam hlam mu hmu priceLaw htH H (i + 1))) n := by
  conv_lhs => rw [staQRej]
  simp [hi]

/-- Optimal value function $V_{\pi^*}(\mathbf{x}, t_i)$ of the STA-HMDP at
state `(n, kPlus, p)` and epoch `i`. -/
def staOptVal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) : ℝ :=
  if i < H then
    staBellmanIntegrand mu tH H i (staQRej lam hlam mu hmu priceLaw htH H i) n kPlus p
  else 0

theorem staOptVal_def (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p =
      if i < H then
        staBellmanIntegrand mu tH H i (staQRej lam hlam mu hmu priceLaw htH H i) n kPlus p
      else 0 := by rfl

theorem staOptVal_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : H ≤ i)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p = 0 := by
  rw [staOptVal_def]
  simp [not_lt.mpr hi]

@[simp, grind =]
theorem staOptVal_terminal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptVal lam hlam mu hmu priceLaw htH H H n kPlus p = 0 :=
  staOptVal_of_le lam hlam mu hmu priceLaw htH H le_rfl n kPlus p

@[simp, grind =]
theorem staOptVal_none (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (p : ℝ) :
    staOptVal lam hlam mu hmu priceLaw htH H i n none p =
      staQRej lam hlam mu hmu priceLaw htH H i n := by
  rw [staOptVal_def]
  split_ifs with h
  · simp
  · rw [staQRej_of_le lam hlam mu hmu priceLaw htH H (not_lt.mp h)]

theorem staOptVal_step (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : i < H)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p =
      staBellmanIntegrand mu tH H i (staQRej lam hlam mu hmu priceLaw htH H i) n kPlus p := by
  rw [staOptVal_def]
  simp [hi]

theorem integrable_staOptVal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    Integrable (staOptVal lam hlam mu hmu priceLaw htH H i n kPlus)
      (priceMeasure priceLaw kPlus) := by
  by_cases hi : i < H
  · have heq : staOptVal lam hlam mu hmu priceLaw htH H i n kPlus =
        staBellmanIntegrand mu tH H i (staQRej lam hlam mu hmu priceLaw htH H i) n kPlus := by
      ext p; exact staOptVal_step lam hlam mu hmu priceLaw htH H hi n kPlus p
    rw [heq]
    exact integrable_staBellmanIntegrand mu tH H i _ n kPlus
      (integrable_id_priceMeasure priceLaw hint kPlus)
  · have heq : staOptVal lam hlam mu hmu priceLaw htH H i n kPlus = fun _ ↦ 0 := by
      ext p; exact staOptVal_of_le lam hlam mu hmu priceLaw htH H (not_lt.mp hi) n kPlus p
    rw [heq]
    exact integrable_zero _ _ _

/-- Optimal acceptance `Q`-value $Q_{\pi^*}(\mathbf{x}, \mathtt{acc}, t_i)$. -/
def staQAcc (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) : ℝ :=
  if i < H then
    staReward mu tH n kPlus p .accept (epochTime tH H i) +
      match kPlus with
      | none => staOptVal lam hlam mu hmu priceLaw htH H i n none 0
      | some k => staOptVal lam hlam mu hmu priceLaw htH H i
          (ServerAllocation.acceptAllocation n k) none 0
  else 0

theorem staQAcc_def (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staQAcc lam hlam mu hmu priceLaw htH H i n kPlus p =
      if i < H then
        staReward mu tH n kPlus p .accept (epochTime tH H i) +
          match kPlus with
          | none => staOptVal lam hlam mu hmu priceLaw htH H i n none 0
          | some k => staOptVal lam hlam mu hmu priceLaw htH H i
              (ServerAllocation.acceptAllocation n k) none 0
      else 0 := by rfl

theorem staQAcc_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : H ≤ i)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staQAcc lam hlam mu hmu priceLaw htH H i n kPlus p = 0 := by
  rw [staQAcc_def]
  simp [not_lt.mpr hi]

/-- Exact acceptance `Q`-value identity when `i < H`, `kPlus = some k`,
and at least one server is free (`totalBusy n < Nserv`). -/
theorem staQAcc_some (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : i < H)
    {n : ServerAllocation κ Nserv} (hn : ServerAllocation.totalBusy n < Nserv) (k : κ) (p : ℝ) :
    staQAcc lam hlam mu hmu priceLaw htH H i n (some k) p =
      p * finProb mu tH k (epochTime tH H i) +
        staQRej lam hlam mu hmu priceLaw htH H i (ServerAllocation.acceptAllocation n k) := by
  rw [staQAcc_def]
  simp [hi, staReward_accept_some mu tH hn, staOptVal_none]

/-- Unified STA-HMDP optimal action-value function $Q_{\pi^*}(\mathbf{x}, a, t_i)$. -/
def staOptQVal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) (a : AdmissionAction) : ℝ :=
  match a with
  | .reject => staQRej lam hlam mu hmu priceLaw htH H i n
  | .accept => staQAcc lam hlam mu hmu priceLaw htH H i n kPlus p

@[simp, grind =]
theorem staOptQVal_reject (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptQVal lam hlam mu hmu priceLaw htH H i n kPlus p .reject =
      staQRej lam hlam mu hmu priceLaw htH H i n := by rfl

@[simp, grind =]
theorem staOptQVal_accept (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptQVal lam hlam mu hmu priceLaw htH H i n kPlus p .accept =
      staQAcc lam hlam mu hmu priceLaw htH H i n kPlus p := by rfl

/-- Hybrid Bellman optimality equation: `staOptVal` equals the maximum of
`staOptQVal` over all feasible actions `staFeasibleActions n kPlus`. -/
theorem staOptVal_eq_sup (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p =
      (staFeasibleActions n kPlus).sup' (staFeasibleActions_nonempty n kPlus)
        (staOptQVal lam hlam mu hmu priceLaw htH H i n kPlus p) := by
  by_cases hi : i < H
  · cases kPlus with
    | none =>
      have hfeas : staFeasibleActions n none = {.reject} :=
        Finset.ext fun a ↦ by cases a <;> simp
      simp_rw [hfeas]
      simp [staOptVal_none]
    | some k =>
      by_cases hn : ServerAllocation.totalBusy n < Nserv
      · have hfeas : staFeasibleActions n (some k) = {.reject, .accept} :=
          Finset.ext fun a ↦ by cases a <;> simp [hn]
        simp_rw [hfeas]
        rw [Finset.sup'_insert (by simp : ({.accept} : Finset AdmissionAction).Nonempty),
          Finset.sup'_singleton, staOptQVal_reject, staOptQVal_accept,
          staQAcc_some lam hlam mu hmu priceLaw htH H hi hn k p,
          staOptVal_step lam hlam mu hmu priceLaw htH H hi, staBellmanIntegrand_some]
        simp [hn]
      · have hfeas : staFeasibleActions n (some k) = {.reject} :=
          Finset.ext fun a ↦ by cases a <;> simp [hn]
        simp_rw [hfeas]
        simp [staOptVal_step lam hlam mu hmu priceLaw htH H hi, hn]
  · have hle : H ≤ i := not_lt.mp hi
    rw [staOptVal_of_le lam hlam mu hmu priceLaw htH H hle]
    symm
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · cases a
      · simp [staQRej_of_le lam hlam mu hmu priceLaw htH H hle]
      · simp [staQAcc_of_le lam hlam mu hmu priceLaw htH H hle]
    · have h0 : staOptQVal lam hlam mu hmu priceLaw htH H i n kPlus p .reject = 0 := by
        simp [staQRej_of_le lam hlam mu hmu priceLaw htH H hle]
      rw [← h0]
      exact Finset.le_sup' (staOptQVal lam hlam mu hmu priceLaw htH H i n kPlus p)
        (reject_mem_staFeasibleActions n kPlus)

/-- Exact Bellman recursion expressing `staQRej` at step `i < H` directly
as the expectation of `staOptVal` at step `i + 1`. -/
theorem staQRej_eq (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ) {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) :
    staQRej lam hlam mu hmu priceLaw htH H i n =
      staOneStepExpect lam hlam mu hmu priceLaw htH H i
        (staOptVal lam hlam mu hmu priceLaw htH H (i + 1)) n := by
  rw [staQRej_step lam hlam mu hmu priceLaw htH H hi]
  simp only [staOneStepExpect_apply]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun kPlus' _ ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p' ↦ ?_)
  by_cases hi1 : i + 1 < H
  · exact (staOptVal_step lam hlam mu hmu priceLaw htH H hi1 n' kPlus' p').symm
  · have heq : i + 1 = H := by omega
    rw [heq, staOptVal_terminal]
    cases kPlus' with
    | none => simp
    | some k =>
      have hH : 0 < H := by omega
      simp only [staBellmanIntegrand_some, staQRej_terminal, epochTime_horizon hH,
        finProb_terminal, mul_zero, add_zero, max_self, ite_self]

theorem staQRej_nonneg (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    (hnonneg : ∀ k, priceLaw k (Set.Iio 0) = 0)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) (n : ServerAllocation κ Nserv) :
    0 ≤ staQRej lam hlam mu hmu priceLaw htH H i n := by
  refine nat_backward_ind
    (P := fun m ↦ ∀ n : ServerAllocation κ Nserv, 0 ≤ staQRej lam hlam mu hmu priceLaw htH H m n)
    H (fun m hm n ↦ by rw [staQRej_of_le lam hlam mu hmu priceLaw htH H hm])
    (fun m hm ih n ↦ ?_) i n
  rw [staQRej_eq lam hlam mu hmu priceLaw htH H hm]
  refine staOneStepExpect_nonneg lam hlam mu hmu priceLaw htH H m (fun n' kPlus' ↦ ?_) n
  have h0 : priceMeasure priceLaw kPlus' (Set.Iio 0) = 0 :=
    priceMeasure_Iio_zero priceLaw hnonneg kPlus'
  have hae : ∀ᵐ p' ∂(priceMeasure priceLaw kPlus'), 0 ≤ p' := by
    rw [ae_iff]
    convert h0 using 2
    ext x
    simp
  filter_upwards [hae] with p' _
  by_cases hm1 : m + 1 < H
  · rw [staOptVal_step lam hlam mu hmu priceLaw htH H hm1]
    cases kPlus' with
    | none => simpa using ih n'
    | some k =>
      simp only [staBellmanIntegrand_some]
      split_ifs
      · exact le_max_of_le_left (ih n')
      · exact ih n'
  · rw [staOptVal_of_le lam hlam mu hmu priceLaw htH H (not_lt.mp hm1)]

/-- Workload antitonicity: increasing busy server counts (`n₁ ≤ n₂`) reduces the optimal
future value `staQRej` coordinatewise. -/
theorem staQRej_antitone (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) :
    Antitone (fun n : ServerAllocation κ Nserv ↦
      staQRej lam hlam mu hmu priceLaw htH H i n) := by
  refine nat_backward_ind
    (P := fun m ↦ Antitone (fun n : ServerAllocation κ Nserv ↦
      staQRej lam hlam mu hmu priceLaw htH H m n))
    H (fun m hm n₁ n₂ _ ↦ by
      dsimp only
      rw [staQRej_of_le lam hlam mu hmu priceLaw htH H hm,
        staQRej_of_le lam hlam mu hmu priceLaw htH H hm])
    (fun m hm ih n₁ n₂ h12 ↦ ?_) i
  dsimp only
  rw [staQRej_eq lam hlam mu hmu priceLaw htH H hm n₁,
    staQRej_eq lam hlam mu hmu priceLaw htH H hm n₂]
  simp only [staOneStepExpect_apply]
  refine sum_departurePMF_antitone_le mu hmu (div_nonneg htH (Nat.cast_nonneg H)) h12 ?_
  intro a b hab
  refine Finset.sum_le_sum fun kPlus' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine integral_mono
    (integrable_staOptVal lam hlam mu hmu priceLaw hint htH H (m + 1) b kPlus')
    (integrable_staOptVal lam hlam mu hmu priceLaw hint htH H (m + 1) a kPlus')
    fun p' ↦ ?_
  by_cases hm1 : m + 1 < H
  · rw [staOptVal_step lam hlam mu hmu priceLaw htH H hm1,
      staOptVal_step lam hlam mu hmu priceLaw htH H hm1]
    cases kPlus' with
    | none => simpa using ih hab
    | some k =>
      simp only [staBellmanIntegrand_some]
      by_cases hb : ServerAllocation.totalBusy b < Nserv
      · have ha : ServerAllocation.totalBusy a < Nserv :=
          (ServerAllocation.totalBusy_mono hab).trans_lt hb
        simp only [hb, ha, ↓reduceIte]
        exact max_le_max (ih hab)
          (add_le_add_right (ih (ServerAllocation.acceptAllocation_mono hab hb k)) _)
      · simp only [hb, ↓reduceIte]
        split_ifs
        · exact (ih hab).trans (le_max_left _ _)
        · exact ih hab
  · have hge := not_lt.mp hm1
    rw [staOptVal_of_le lam hlam mu hmu priceLaw htH H hge,
      staOptVal_of_le lam hlam mu hmu priceLaw htH H hge]

end BellmanRecursion

/-! ### Policy evaluation and Bellman verification -/

section PolicyVerification

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Single-stage policy value step for decision rule `d : ServerAllocation κ Nserv → Option κ → ℝ →
AdmissionAction` given continuation `qRej`. -/
def staPolicyStepVal (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (d : ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) : ℝ :=
  match kPlus with
  | none => qRej n
  | some k =>
    if d n (some k) p = .accept ∧ ServerAllocation.totalBusy n < Nserv then
      p * finProb mu tH k (epochTime tH H i) + qRej (ServerAllocation.acceptAllocation n k)
    else qRej n

@[simp, grind =]
theorem staPolicyStepVal_none (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (d : ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) (p : ℝ) :
    staPolicyStepVal mu tH H i d qRej n none p = qRej n := by rfl

@[simp, grind =]
theorem staPolicyStepVal_some (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (d : ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) (k : κ) (p : ℝ) :
    staPolicyStepVal mu tH H i d qRej n (some k) p =
      if d n (some k) p = .accept ∧ ServerAllocation.totalBusy n < Nserv then
        p * finProb mu tH k (epochTime tH H i) + qRej (ServerAllocation.acceptAllocation n k)
      else qRej n := by rfl

theorem staPolicyStepVal_le_staBellmanIntegrand (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (d : ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    {q₁ q₂ : ServerAllocation κ Nserv → ℝ} (hq : ∀ n, q₁ n ≤ q₂ n)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staPolicyStepVal mu tH H i d q₁ n kPlus p ≤ staBellmanIntegrand mu tH H i q₂ n kPlus p := by
  cases kPlus with
  | none => simpa using hq n
  | some k =>
    simp only [staPolicyStepVal_some, staBellmanIntegrand_some]
    split_ifs with h1 h2 h3
    · exact le_max_of_le_right
        (add_le_add_right (hq (ServerAllocation.acceptAllocation n k)) _)
    · exact absurd h1.2 h2
    · exact (hq n).trans (le_max_left _ _)
    · exact hq n

theorem integrable_staPolicyStepVal (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (d : ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (hd_meas : ∀ n k, MeasurableSet {p : ℝ | d n (some k) p = .accept})
    (qRej : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : Integrable id ν) :
    Integrable (staPolicyStepVal mu tH H i d qRej n kPlus) ν := by
  cases kPlus with
  | none =>
    have heq : staPolicyStepVal mu tH H i d qRej n none = fun _ ↦ qRej n := by
      ext p; exact staPolicyStepVal_none mu tH H i d qRej n p
    rw [heq]
    exact integrable_const (qRej n)
  | some k =>
    have heq : staPolicyStepVal mu tH H i d qRej n (some k) = fun p ↦
        if d n (some k) p = .accept ∧ ServerAllocation.totalBusy n < Nserv then
          p * finProb mu tH k (epochTime tH H i) + qRej (ServerAllocation.acceptAllocation n k)
        else qRej n := by
      ext p; exact staPolicyStepVal_some mu tH H i d qRej n k p
    rw [heq]
    by_cases hn : ServerAllocation.totalBusy n < Nserv
    · have hpart : (fun p : ℝ ↦ if d n (some k) p = .accept ∧
          ServerAllocation.totalBusy n < Nserv then
            p * finProb mu tH k (epochTime tH H i) + qRej (ServerAllocation.acceptAllocation n k)
          else qRej n) =
          Set.indicator {p : ℝ | d n (some k) p = .accept}
            (fun p ↦ p * finProb mu tH k (epochTime tH H i) +
              qRej (ServerAllocation.acceptAllocation n k)) +
          Set.indicator ({p : ℝ | d n (some k) p = .accept})ᶜ
            (fun _ ↦ qRej n) := by
        ext p
        by_cases hp : d n (some k) p = .accept <;> simp [hp, hn]
      rw [hpart]
      refine Integrable.add ?_ ?_
      · exact ((hν.mul_const (finProb mu tH k (epochTime tH H i))).add
          (integrable_const _)).indicator (hd_meas n k)
      · exact (integrable_const (qRej n)).indicator (hd_meas n k).compl
    · simp [hn]

/-- Post-rejection continuation value $Q_\pi(\mathbf{n}, \mathtt{rej}, t_i)$ of a Markovian
policy `pol`. -/
def staPolicyQRej (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (i : ℕ) (n : ServerAllocation κ Nserv) : ℝ :=
  if i < H then
    staOneStepExpect lam hlam mu hmu priceLaw htH H i
      (staPolicyStepVal mu tH H (i + 1) (pol (i + 1))
        (staPolicyQRej lam hlam mu hmu priceLaw htH H pol (i + 1))) n
  else 0
termination_by H - i

theorem staPolicyQRej_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    {i : ℕ} (hi : H ≤ i) (n : ServerAllocation κ Nserv) :
    staPolicyQRej lam hlam mu hmu priceLaw htH H pol i n = 0 := by
  rw [staPolicyQRej]
  simp [not_lt.mpr hi]

theorem staPolicyQRej_step (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) :
    staPolicyQRej lam hlam mu hmu priceLaw htH H pol i n =
      staOneStepExpect lam hlam mu hmu priceLaw htH H i
        (staPolicyStepVal mu tH H (i + 1) (pol (i + 1))
          (staPolicyQRej lam hlam mu hmu priceLaw htH H pol (i + 1))) n := by
  conv_lhs => rw [staPolicyQRej]
  simp [hi]

/-- Value function $V_\pi(\mathbf{x}, t_i)$ of a Markovian policy `pol` on the STA-HMDP. -/
def staPolicyVal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) : ℝ :=
  if i < H then
    staPolicyStepVal mu tH H i (pol i)
      (staPolicyQRej lam hlam mu hmu priceLaw htH H pol i) n kPlus p
  else 0

theorem staPolicyVal_of_le (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    {i : ℕ} (hi : H ≤ i) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staPolicyVal lam hlam mu hmu priceLaw htH H pol i n kPlus p = 0 := by
  rw [staPolicyVal]
  simp [not_lt.mpr hi]

theorem staPolicyVal_step (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    {i : ℕ} (hi : i < H) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staPolicyVal lam hlam mu hmu priceLaw htH H pol i n kPlus p =
      staPolicyStepVal mu tH H i (pol i) (staPolicyQRej lam hlam mu hmu priceLaw htH H pol i)
        n kPlus p := by
  rw [staPolicyVal]
  simp [hi]

theorem staPolicyQRej_le_staQRej (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (hpol_meas : ∀ i n k, MeasurableSet {p : ℝ | pol i n (some k) p = .accept})
    (i : ℕ) (n : ServerAllocation κ Nserv) :
    staPolicyQRej lam hlam mu hmu priceLaw htH H pol i n ≤
      staQRej lam hlam mu hmu priceLaw htH H i n := by
  refine nat_backward_ind
    (P := fun m ↦ ∀ n, staPolicyQRej lam hlam mu hmu priceLaw htH H pol m n ≤
      staQRej lam hlam mu hmu priceLaw htH H m n)
    H (fun m hm n ↦ by
      rw [staPolicyQRej_of_le lam hlam mu hmu priceLaw htH H pol hm,
        staQRej_of_le lam hlam mu hmu priceLaw htH H hm])
    (fun m hm ih n ↦ ?_) i n
  rw [staPolicyQRej_step lam hlam mu hmu priceLaw htH H pol hm,
    staQRej_step lam hlam mu hmu priceLaw htH H hm]
  exact staOneStepExpect_mono lam hlam mu hmu priceLaw htH H m
    (fun n' kPlus' ↦ integrable_staPolicyStepVal mu tH H (m + 1) (pol (m + 1))
      (hpol_meas (m + 1)) _ n' kPlus' (integrable_id_priceMeasure priceLaw hint kPlus'))
    (fun n' kPlus' ↦ integrable_staBellmanIntegrand mu tH H (m + 1) _ n' kPlus'
      (integrable_id_priceMeasure priceLaw hint kPlus'))
    (fun n' kPlus' p' ↦ staPolicyStepVal_le_staBellmanIntegrand mu tH H (m + 1)
      (pol (m + 1)) ih n' kPlus' p') n

/-- Bellman policy verification theorem: for every price-measurable Markovian policy `pol`, its
value `staPolicyVal` is bounded above everywhere by `staOptVal`. -/
theorem staPolicyVal_le_staOptVal (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (hpol_meas : ∀ i n k, MeasurableSet {p : ℝ | pol i n (some k) p = .accept})
    (i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staPolicyVal lam hlam mu hmu priceLaw htH H pol i n kPlus p ≤
      staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p := by
  by_cases hi : i < H
  · rw [staPolicyVal_step lam hlam mu hmu priceLaw htH H pol hi,
      staOptVal_step lam hlam mu hmu priceLaw htH H hi]
    exact staPolicyStepVal_le_staBellmanIntegrand mu tH H i (pol i)
      (staPolicyQRej_le_staQRej lam hlam mu hmu priceLaw hint htH H pol hpol_meas i) n kPlus p
  · rw [staPolicyVal_of_le lam hlam mu hmu priceLaw htH H pol (not_lt.mp hi),
      staOptVal_of_le lam hlam mu hmu priceLaw htH H (not_lt.mp hi)]

/-- Optimality attainment: any policy `pol` that agrees with greedy maximization of the optimal
Bellman value at every `(i, n, k, p)` achieves `staPolicyVal = staOptVal`. -/
theorem staPolicyVal_eq_staOptVal_of_greedy (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H : ℕ)
    (pol : ℕ → ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    (hgreedy : ∀ i < H, ∀ (n : ServerAllocation κ Nserv) (k : κ) (p : ℝ),
      ServerAllocation.totalBusy n < Nserv →
        (pol i n (some k) p = .accept ↔
          staQRej lam hlam mu hmu priceLaw htH H i n ≤
            p * finProb mu tH k (epochTime tH H i) +
              staQRej lam hlam mu hmu priceLaw htH H i
                (ServerAllocation.acceptAllocation n k))) :
    ∀ i n kPlus p,
      staPolicyVal lam hlam mu hmu priceLaw htH H pol i n kPlus p =
        staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p := by
  have hQ : ∀ i n, staPolicyQRej lam hlam mu hmu priceLaw htH H pol i n =
      staQRej lam hlam mu hmu priceLaw htH H i n := by
    refine nat_backward_ind
      (P := fun m ↦ ∀ n, staPolicyQRej lam hlam mu hmu priceLaw htH H pol m n =
        staQRej lam hlam mu hmu priceLaw htH H m n)
      H (fun m hm n ↦ by
        rw [staPolicyQRej_of_le lam hlam mu hmu priceLaw htH H pol hm,
          staQRej_of_le lam hlam mu hmu priceLaw htH H hm])
      (fun m hm ih n ↦ ?_)
    rw [staPolicyQRej_step lam hlam mu hmu priceLaw htH H pol hm,
      staQRej_step lam hlam mu hmu priceLaw htH H hm]
    simp only [staOneStepExpect_apply]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun kPlus' _ ↦ ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p' ↦ ?_)
    by_cases hm1 : m + 1 < H
    · cases kPlus' with
      | none => simp [ih n']
      | some k =>
        simp only [staPolicyStepVal_some, staBellmanIntegrand_some]
        by_cases hn' : ServerAllocation.totalBusy n' < Nserv
        · simp only [hn', and_true, ↓reduceIte, ih n',
            ih (ServerAllocation.acceptAllocation n' k)]
          split_ifs with hacc
          · exact (max_eq_right ((hgreedy (m + 1) hm1 n' k p' hn').mp hacc)).symm
          · have hlt := not_le.mp (mt (hgreedy (m + 1) hm1 n' k p' hn').mpr hacc)
            exact (max_eq_left hlt.le).symm
        · simp [hn', ih n']
    · have hge := not_lt.mp hm1
      have hq1 : staPolicyQRej (Nserv := Nserv) lam hlam mu hmu priceLaw htH H pol (m + 1) =
          fun _ ↦ 0 :=
        funext fun x ↦ staPolicyQRej_of_le lam hlam mu hmu priceLaw htH H pol hge x
      have hq2 : staQRej (Nserv := Nserv) lam hlam mu hmu priceLaw htH H (m + 1) =
          fun _ ↦ 0 :=
        funext fun x ↦ staQRej_of_le lam hlam mu hmu priceLaw htH H hge x
      rw [hq1, hq2]
      cases kPlus' with
      | none => simp
      | some k =>
        have heq : m + 1 = H := by omega
        have hH : 0 < H := by omega
        simp [heq, epochTime_horizon hH]
  intro i n kPlus p
  by_cases hi : i < H
  · rw [staPolicyVal_step lam hlam mu hmu priceLaw htH H pol hi,
      staOptVal_step lam hlam mu hmu priceLaw htH H hi]
    cases kPlus with
    | none => simp [hQ i n]
    | some k =>
      simp only [staPolicyStepVal_some, staBellmanIntegrand_some]
      by_cases hn : ServerAllocation.totalBusy n < Nserv
      · simp only [hn, and_true, ↓reduceIte, hQ i n, hQ i (ServerAllocation.acceptAllocation n k)]
        split_ifs with hacc
        · exact (max_eq_right ((hgreedy i hi n k p hn).mp hacc)).symm
        · have hlt := not_le.mp (mt (hgreedy i hi n k p hn).mpr hacc)
          exact (max_eq_left hlt.le).symm
      · simp [hn, hQ i n]
  · rw [staPolicyVal_of_le lam hlam mu hmu priceLaw htH H pol (not_lt.mp hi),
      staOptVal_of_le lam hlam mu hmu priceLaw htH H (not_lt.mp hi)]

end PolicyVerification

/-! ### Synthetic Small domain non-vacuity witness -/

section SyntheticSmallWitness

/-- Task classes `{slow, medium, fast}` of the paper's `Synthetic Small` domain
(`tex/experiments.tex:69`). -/
inductive SmallClass : Type
  | slow
  | medium
  | fast
  deriving DecidableEq, Repr

namespace SmallClass

/-- Finite-type instance on `SmallClass`. -/
instance instFintype : Fintype SmallClass where
  elems := {.slow, .medium, .fast}
  complete k := by cases k <;> simp

end SmallClass

/-- Service rates `{1/2000, 1/1000, 1/500}` of the `Synthetic Small` domain
(`tex/experiments.tex:69`). -/
def smallMu : SmallClass → ℝ
  | .slow => 1 / 2000
  | .medium => 1 / 1000
  | .fast => 1 / 500

/-- Sinusoid arrival rates on `[0, 28800]` matching the `Synthetic Small` domain
(`tex/experiments.tex:67`, Figure `\ref{fig:dt_performance}` / `small_sinusoid_arrivals.png`). -/
def smallLam : SmallClass → ℝ → ℝ
  | .slow, t => (3 / 40 : ℝ) * (1 + Real.sin (2 * Real.pi * t / 28800))
  | .medium, t => (1 / 10 : ℝ) * (1 + Real.sin (2 * Real.pi * t / 28800 + Real.pi / 4))
  | .fast, t => (1 / 8 : ℝ) * (1 + Real.cos (2 * Real.pi * t / 28800))

/-- Lomax(`shape = 3`, `scale ∈ {1600, 900, 400}`) price distributions realized via
`TauCeti.Probability.generalizedParetoMeasure (scale / 3) (1 / 3)`
(`tex/experiments.tex:67-69`). -/
def smallPriceLaw : SmallClass → Measure ℝ
  | .slow => TauCeti.Probability.generalizedParetoMeasure (1600 / 3) (1 / 3)
  | .medium => TauCeti.Probability.generalizedParetoMeasure (900 / 3) (1 / 3)
  | .fast => TauCeti.Probability.generalizedParetoMeasure (400 / 3) (1 / 3)

theorem smallMu_pos (k : SmallClass) : 0 < smallMu k := by
  cases k <;> norm_num [smallMu]

theorem smallLam_nonneg (k : SmallClass) (t : ℝ) : 0 ≤ smallLam k t := by
  cases k <;> simp only [smallLam]
  · exact mul_nonneg (by norm_num) (by linarith [Real.neg_one_le_sin (2 * Real.pi * t / 28800)])
  · exact mul_nonneg (by norm_num)
      (by linarith [Real.neg_one_le_sin (2 * Real.pi * t / 28800 + Real.pi / 4)])
  · exact mul_nonneg (by norm_num) (by linarith [Real.neg_one_le_cos (2 * Real.pi * t / 28800)])

theorem smallLam_lipschitz (k : SmallClass) : ∃ Ck : ℝ≥0, LipschitzWith Ck (smallLam k) := by
  let L : ℝ≥0 := ⟨(1 / 8) * (2 * Real.pi / 28800), by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
  rw [Real.dist_eq]
  have hω : (2 * Real.pi / 28800 : ℝ) ≥ 0 := by positivity
  cases k <;> simp only [smallLam]
  · have harg : 2 * Real.pi * t₁ / 28800 - 2 * Real.pi * t₂ / 28800 =
        (2 * Real.pi / 28800) * (t₁ - t₂) := by ring
    have hsin : |Real.sin (2 * Real.pi * t₁ / 28800) - Real.sin (2 * Real.pi * t₂ / 28800)| ≤
        (2 * Real.pi / 28800) * |t₁ - t₂| := by
      calc |Real.sin (2 * Real.pi * t₁ / 28800) - Real.sin (2 * Real.pi * t₂ / 28800)|
          ≤ |2 * Real.pi * t₁ / 28800 - 2 * Real.pi * t₂ / 28800| :=
            Real.abs_sin_sub_sin_le _ _
        _ = (2 * Real.pi / 28800) * |t₁ - t₂| := by
            rw [harg, abs_mul, abs_of_nonneg hω]
    have hsub : (3 / 40 : ℝ) * (1 + Real.sin (2 * Real.pi * t₁ / 28800)) -
        (3 / 40 : ℝ) * (1 + Real.sin (2 * Real.pi * t₂ / 28800)) =
        (3 / 40 : ℝ) * (Real.sin (2 * Real.pi * t₁ / 28800) -
          Real.sin (2 * Real.pi * t₂ / 28800)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 40), Real.dist_eq]
    calc (3 / 40 : ℝ) * |Real.sin (2 * Real.pi * t₁ / 28800) -
            Real.sin (2 * Real.pi * t₂ / 28800)|
        ≤ (3 / 40 : ℝ) * ((2 * Real.pi / 28800) * |t₁ - t₂|) := by gcongr
      _ ≤ (L : ℝ) * |t₁ - t₂| := by
          change (3 / 40 : ℝ) * ((2 * Real.pi / 28800) * |t₁ - t₂|) ≤
            ((1 / 8 : ℝ) * (2 * Real.pi / 28800)) * |t₁ - t₂|
          have h1 : (3 / 40 : ℝ) ≤ 1 / 8 := by norm_num
          nlinarith [abs_nonneg (t₁ - t₂)]
  · have harg : (2 * Real.pi * t₁ / 28800 + Real.pi / 4) -
        (2 * Real.pi * t₂ / 28800 + Real.pi / 4) =
        (2 * Real.pi / 28800) * (t₁ - t₂) := by ring
    have hsin : |Real.sin (2 * Real.pi * t₁ / 28800 + Real.pi / 4) -
          Real.sin (2 * Real.pi * t₂ / 28800 + Real.pi / 4)| ≤
        (2 * Real.pi / 28800) * |t₁ - t₂| := by
      calc |Real.sin (2 * Real.pi * t₁ / 28800 + Real.pi / 4) -
            Real.sin (2 * Real.pi * t₂ / 28800 + Real.pi / 4)|
          ≤ |(2 * Real.pi * t₁ / 28800 + Real.pi / 4) -
              (2 * Real.pi * t₂ / 28800 + Real.pi / 4)| := Real.abs_sin_sub_sin_le _ _
        _ = (2 * Real.pi / 28800) * |t₁ - t₂| := by
            rw [harg, abs_mul, abs_of_nonneg hω]
    have hsub : (1 / 10 : ℝ) * (1 + Real.sin (2 * Real.pi * t₁ / 28800 + Real.pi / 4)) -
        (1 / 10 : ℝ) * (1 + Real.sin (2 * Real.pi * t₂ / 28800 + Real.pi / 4)) =
        (1 / 10 : ℝ) * (Real.sin (2 * Real.pi * t₁ / 28800 + Real.pi / 4) -
          Real.sin (2 * Real.pi * t₂ / 28800 + Real.pi / 4)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), Real.dist_eq]
    calc (1 / 10 : ℝ) * |Real.sin (2 * Real.pi * t₁ / 28800 + Real.pi / 4) -
            Real.sin (2 * Real.pi * t₂ / 28800 + Real.pi / 4)|
        ≤ (1 / 10 : ℝ) * ((2 * Real.pi / 28800) * |t₁ - t₂|) := by gcongr
      _ ≤ (L : ℝ) * |t₁ - t₂| := by
          change (1 / 10 : ℝ) * ((2 * Real.pi / 28800) * |t₁ - t₂|) ≤
            ((1 / 8 : ℝ) * (2 * Real.pi / 28800)) * |t₁ - t₂|
          have h1 : (1 / 10 : ℝ) ≤ 1 / 8 := by norm_num
          nlinarith [abs_nonneg (t₁ - t₂)]
  · have harg : 2 * Real.pi * t₁ / 28800 - 2 * Real.pi * t₂ / 28800 =
        (2 * Real.pi / 28800) * (t₁ - t₂) := by ring
    have hcos : |Real.cos (2 * Real.pi * t₁ / 28800) - Real.cos (2 * Real.pi * t₂ / 28800)| ≤
        (2 * Real.pi / 28800) * |t₁ - t₂| := by
      calc |Real.cos (2 * Real.pi * t₁ / 28800) - Real.cos (2 * Real.pi * t₂ / 28800)|
          ≤ |2 * Real.pi * t₁ / 28800 - 2 * Real.pi * t₂ / 28800| :=
            Real.abs_cos_sub_cos_le _ _
        _ = (2 * Real.pi / 28800) * |t₁ - t₂| := by
            rw [harg, abs_mul, abs_of_nonneg hω]
    have hsub : (1 / 8 : ℝ) * (1 + Real.cos (2 * Real.pi * t₁ / 28800)) -
        (1 / 8 : ℝ) * (1 + Real.cos (2 * Real.pi * t₂ / 28800)) =
        (1 / 8 : ℝ) * (Real.cos (2 * Real.pi * t₁ / 28800) -
          Real.cos (2 * Real.pi * t₂ / 28800)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), Real.dist_eq]
    calc (1 / 8 : ℝ) * |Real.cos (2 * Real.pi * t₁ / 28800) -
            Real.cos (2 * Real.pi * t₂ / 28800)|
        ≤ (1 / 8 : ℝ) * ((2 * Real.pi / 28800) * |t₁ - t₂|) := by gcongr
      _ = (L : ℝ) * |t₁ - t₂| := by
          change (1 / 8 : ℝ) * ((2 * Real.pi / 28800) * |t₁ - t₂|) =
            ((1 / 8 : ℝ) * (2 * Real.pi / 28800)) * |t₁ - t₂|
          ring

/-- Probability-measure instance for `smallPriceLaw k`. -/
instance instIsProbabilityMeasure_smallPriceLaw (k : SmallClass) :
    IsProbabilityMeasure (smallPriceLaw k) := by
  cases k <;> simp only [smallPriceLaw] <;>
    exact TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (by norm_num) _

theorem smallPriceLaw_integrable_id (k : SmallClass) : Integrable id (smallPriceLaw k) := by
  cases k <;> simp only [smallPriceLaw] <;>
    exact (TauCeti.Probability.integrable_id_generalizedParetoMeasure_iff
      (by norm_num)).mpr (by norm_num)

theorem smallPriceLaw_Iio_zero (k : SmallClass) : smallPriceLaw k (Set.Iio 0) = 0 := by
  have hae : ∀ᵐ x ∂(smallPriceLaw k), 0 < x := by
    cases k <;> simp only [smallPriceLaw] <;>
      exact (TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure _ _).mono
        fun _ hx ↦ hx.1
  rw [← MeasureTheory.measure_mono_null (fun x (hx : x ∈ Set.Iio (0 : ℝ)) ↦ not_lt.mpr
      (le_of_lt (Set.mem_Iio.mp hx))) (ae_iff.mp hae)]

/-- Joint non-vacuity theorem showing all Problem 1 and STA-HMDP hypotheses hold simultaneously on
the `Synthetic Small` domain (`Nserv = 10`, `tH = 28800`, 3 task classes, Lipschitz arrival rates,
positive service rates, nonnegative integrable Lomax prices) with strictly positive optimal value.
-/
theorem syntheticSmall_valid :
    (0 : ℝ) < 28800 ∧
    (∀ k, 0 < smallMu k) ∧
    (∀ k t, 0 ≤ smallLam k t) ∧
    (∀ k, ∃ Ck : ℝ≥0, LipschitzWith Ck (smallLam k)) ∧
    (∀ k, IsProbabilityMeasure (smallPriceLaw k)) ∧
    (∀ k, Integrable id (smallPriceLaw k)) ∧
    (∀ k, smallPriceLaw k (Set.Iio 0) = 0) ∧
    0 < staOptVal smallLam smallLam_nonneg smallMu (fun k ↦ (smallMu_pos k).le)
      smallPriceLaw (by norm_num : (0 : ℝ) ≤ 28800) 2 0
      (0 : ServerAllocation SmallClass 10) (some .fast) 100 := by
  refine ⟨by norm_num, smallMu_pos, smallLam_nonneg, smallLam_lipschitz,
    fun k ↦ instIsProbabilityMeasure_smallPriceLaw k, smallPriceLaw_integrable_id,
    smallPriceLaw_Iio_zero, ?_⟩
  have hQ0 : 0 ≤ staQRej smallLam smallLam_nonneg smallMu (fun k ↦ (smallMu_pos k).le)
      smallPriceLaw (by norm_num : (0 : ℝ) ≤ 28800) 2 0
      (ServerAllocation.acceptAllocation (0 : ServerAllocation SmallClass 10) .fast) :=
    staQRej_nonneg smallLam smallLam_nonneg smallMu (fun k ↦ (smallMu_pos k).le)
      smallPriceLaw smallPriceLaw_Iio_zero (by norm_num) 2 0 _
  have hfin : 0 < finProb smallMu 28800 .fast (epochTime 28800 2 0) :=
    finProb_pos smallMu_pos (by rw [epochTime_def]; norm_num) .fast
  have hstep := staOptVal_step smallLam smallLam_nonneg smallMu (fun k ↦ (smallMu_pos k).le)
    smallPriceLaw (by norm_num : (0 : ℝ) ≤ 28800) 2 (by omega : (0 : ℕ) < 2)
    (0 : ServerAllocation SmallClass 10) (some .fast) 100
  rw [hstep, staBellmanIntegrand_some]
  have hbusy : ServerAllocation.totalBusy (0 : ServerAllocation SmallClass 10) < 10 := by
    simp
  simp only [hbusy, ↓reduceIte]
  exact lt_max_of_lt_right (by nlinarith)

end SyntheticSmallWitness

end Papers.arxiv_2203_08019

end
