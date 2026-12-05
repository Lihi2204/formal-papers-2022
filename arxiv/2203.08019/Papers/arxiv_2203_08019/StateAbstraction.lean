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

public import Papers.arxiv_2203_08019.SolutionAlgorithm
public import PaperLib.Probability.Control.StateAbstraction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# State Abstraction for the STA-HMDP and Suboptimality Bounds (`arXiv:2203.08019v1`)

Weighted state abstraction, Abstract STA-HMDP, backward value iteration (Algorithm 2), and
Abel–Hershkowitz–Littman suboptimality bounds (`tex/methods_aggregation.tex:4-60, 76-106`,
`tex/supplementary.tex:162-231, 340-400`), proved under standard Lean axioms:

* `prop5_q_close_of_qRej_and_critPrice`, `prop5_full_buffer_counterexample`: repaired
  Proposition 5 with availability guard and full-buffer counterexample.
* `absCanAccept`, `absFeasibleActions`, `absDeparturePMF`, `absStaOneStepExpect`,
  `absStaBellmanIntegrand`, `absStaQRej`, `absStaCritPrice`, `absStaQAcc`, `absStaOptVal`,
  `absStaOptQVal`: weighted Abstract STA-HMDP operators.
* `absStaThresholdPolicy`, `prop6_absThreshold_optimal`, `prop6_unguarded_counterexample`:
  repaired Proposition 6 with `absCanAccept` guard and counterexample.
* `absStaQRej_eq_meanShortage`, `alg2Step`, `alg2Iterate`, `alg2Iterate_eq`: Algorithm 2
  backward value iteration.
* `absFhOptValue_sub_liftedGreedy_le`, `staOptVal_sub_liftedAbstractGreedy_le`:
  Abel–Hershkowitz–Littman suboptimality bounds.

## Formalization Notes

* `tex/methods_aggregation.tex:36-43`: omits `totalBusy n₁ < Nserv ↔
  totalBusy n₂ < Nserv` (`prop5_full_buffer_counterexample`).
* `tex/methods_aggregation.tex:83-95`: omits `absCanAccept` on acceptance,
  producing an infeasible `.accept` action on full fibers (`prop6_unguarded_counterexample`).
* `tex/supplementary.tex:349`: writes `\widehat{x}'[\mathbf{n}]`
  in place of `\widehat{x}'[n_A]` and omits the `absCanAccept` guard on the mean-shortage term.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2203_08019

private lemma nat_le_backward_ind_abs {P : ℕ → Prop} (N : ℕ)
    (hN : P N) (hstep : ∀ i < N, P (i + 1) → P i) {i : ℕ} (hi : i ≤ N) : P i := by
  suffices h : ∀ d m : ℕ, m ≤ N → N - m = d → P m from h (N - i) i hi rfl
  intro d; induction d with
  | zero => intro m hm h0; rw [show m = N by omega]; exact hN
  | succ d ih => intro m hm hmd; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

private lemma nat_backward_ind_abs {P : ℕ → Prop} (N : ℕ)
    (hbase : ∀ i, N ≤ i → P i) (hstep : ∀ i < N, P (i + 1) → P i) (i : ℕ) : P i := by
  by_cases hle : i ≤ N
  · exact nat_le_backward_ind_abs N (hbase N le_rfl) hstep hle
  · exact hbase i (by omega)

private lemma two_mul_sum_Ico_sub_eq_abs (t N : ℕ) (ht : t ≤ N) :
    2 * ∑ k ∈ Finset.Ico t N, ((N - k : ℕ) : ℝ) = (N - t : ℝ) * ((N - t : ℝ) + 1) := by
  refine nat_le_backward_ind_abs
    (P := fun j ↦ 2 * ∑ k ∈ Finset.Ico j N, ((N - k : ℕ) : ℝ) =
      (N - j : ℝ) * ((N - j : ℝ) + 1)) N (by simp) (fun j hj ih ↦ ?_) ht
  rw [Finset.sum_eq_sum_Ico_succ_bot hj, mul_add, ih, Nat.cast_sub hj.le,
    show (N : ℝ) - ((j + 1 : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) - 1 by push_cast; ring]; ring

/-! ### Proposition 5: Q-value closeness from rejection and critical-price closeness -/

section Proposition5

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- When all servers are busy (`¬ totalBusy n < Nserv`), the optimal acceptance `Q`-value
reduces to `staQRej`. -/
theorem staQAcc_of_not_lt (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (H i : ℕ) {n : ServerAllocation κ Nserv}
    (hn : ¬ ServerAllocation.totalBusy n < Nserv) (kPlus : Option κ) (p : ℝ) :
    staQAcc lam hlam mu hmu priceLaw htH H i n kPlus p =
      staQRej lam hlam mu hmu priceLaw htH H i n := by
  by_cases hi : i < H
  · rw [staQAcc_def]; simp only [hi, ↓reduceIte]
    cases kPlus with
    | none => simp [staOptVal_none]
    | some k =>
      simp [ServerAllocation.acceptAllocation_of_not_lt hn,
        staReward_accept_some_of_not_lt mu tH hn]
  · rw [staQAcc_of_le lam hlam mu hmu priceLaw htH H (not_lt.mp hi),
      staQRej_of_le lam hlam mu hmu priceLaw htH H (not_lt.mp hi)]

/-- Repaired Proposition 5 (, `tex/methods_aggregation.tex:36-43`,
`tex/supplementary.tex:162-187`): under matching server availability
`totalBusy n₁ < Nserv ↔ totalBusy n₂ < Nserv`, `ε/2`-closeness of `staQRej` and `critPrice`
implies `ε`-closeness of `staOptQVal` for all arrivals `kPlus`, prices `p`, and actions `a`. -/
theorem prop5_q_close_of_qRej_and_critPrice (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H i : ℕ) {n₁ n₂ : ServerAllocation κ Nserv}
    (havail : ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv)
    {ε : ℝ}
    (hqRej : |staQRej lam hlam mu hmu priceLaw htH H i n₁ -
      staQRej lam hlam mu hmu priceLaw htH H i n₂| ≤ ε / 2)
    (hcp : ∀ k : κ, |critPrice lam hlam mu hmu priceLaw htH H i n₁ (some k) -
      critPrice lam hlam mu hmu priceLaw htH H i n₂ (some k)| ≤ ε / 2)
    (kPlus : Option κ) (p : ℝ) (a : AdmissionAction) :
    |staOptQVal lam hlam mu hmu priceLaw htH H i n₁ kPlus p a -
      staOptQVal lam hlam mu hmu priceLaw htH H i n₂ kPlus p a| ≤ ε := by
  have hε : 0 ≤ ε := by linarith [abs_nonneg (staQRej lam hlam mu hmu priceLaw htH H i n₁ -
    staQRej lam hlam mu hmu priceLaw htH H i n₂)]
  cases a with
  | reject => simp only [staOptQVal_reject]; exact hqRej.trans (by linarith)
  | accept =>
    simp only [staOptQVal_accept]
    by_cases hi : i < H
    · cases kPlus with
      | none =>
        simp only [staQAcc_def, hi, ↓reduceIte, staReward_accept_none, staOptVal_none, zero_add]
        exact hqRej.trans (by linarith)
      | some k =>
        by_cases hn₁ : ServerAllocation.totalBusy n₁ < Nserv
        · have hn₂ := havail.mp hn₁
          rw [staQAcc_eq_critPrice_form lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi hn₁ k p,
            staQAcc_eq_critPrice_form lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi hn₂ k p]
          have hfin_nn := finProb_nonneg hmu
            (epochTime_le_horizon htH (Nat.zero_lt_of_lt hi) hi.le) k
          have hfin_le := finProb_le_one mu tH k (epochTime tH H i)
          set f := finProb mu tH k (epochTime tH H i)
          set c₁ := critPrice lam hlam mu hmu priceLaw htH H i n₁ (some k)
          set c₂ := critPrice lam hlam mu hmu priceLaw htH H i n₂ (some k)
          set q₁ := staQRej lam hlam mu hmu priceLaw htH H i n₁
          set q₂ := staQRej lam hlam mu hmu priceLaw htH H i n₂
          rw [show (f * (p - c₁) + q₁) - (f * (p - c₂) + q₂) = f * (c₂ - c₁) + (q₁ - q₂) by ring]
          have hsum := abs_add_le (f * (c₂ - c₁)) (q₁ - q₂)
          rw [abs_mul, abs_of_nonneg hfin_nn, abs_sub_comm c₂ c₁] at hsum
          linarith [mul_le_mul hfin_le (hcp k) (abs_nonneg _) zero_le_one]
        · have hn₂ : ¬ ServerAllocation.totalBusy n₂ < Nserv := fun h ↦ hn₁ (havail.mpr h)
          rw [staQAcc_of_not_lt lam hlam mu hmu priceLaw htH H i hn₁,
            staQAcc_of_not_lt lam hlam mu hmu priceLaw htH H i hn₂]
          exact hqRej.trans (by linarith)
    · have hge := not_lt.mp hi
      rw [staQAcc_of_le lam hlam mu hmu priceLaw htH H hge,
        staQAcc_of_le lam hlam mu hmu priceLaw htH H hge]
      simpa using hε

/-- Counterexample showing that omitting the matching-availability guard
`totalBusy n₁ < Nserv ↔ totalBusy n₂ < Nserv` in Proposition 5 causes accept
`Q`-values at a full buffer `n₁ = 1` and empty buffer `n₂ = 0` to differ by more than `ε = 1`
at `p = 10` even though `staQRej` and `critPrice` agree identically. -/
theorem prop5_full_buffer_counterexample :
    let lam : Unit → ℝ → ℝ := fun _ _ ↦ 1
    let hlam : ∀ k s, 0 ≤ lam k s := fun _ _ ↦ zero_le_one
    let mu : Unit → ℝ := fun _ ↦ 1
    let hmu : ∀ k, 0 ≤ mu k := fun _ ↦ zero_le_one
    let priceLaw : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1
    let n₁ : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
    let n₂ : ServerAllocation Unit 1 := 0
    (0 : ℕ) < 1 ∧ (0 : ℝ) < 1 ∧ (∀ k, 0 < mu k) ∧
      (∀ k, IsProbabilityMeasure (priceLaw k)) ∧ (∀ k, Integrable id (priceLaw k)) ∧
      (∀ k, priceLaw k (Set.Iio 0) = 0) ∧
      |staQRej lam hlam mu hmu priceLaw zero_le_one 1 0 n₁ -
        staQRej lam hlam mu hmu priceLaw zero_le_one 1 0 n₂| ≤ (1 : ℝ) / 2 ∧
      (∀ k : Unit, |critPrice lam hlam mu hmu priceLaw zero_le_one 1 0 n₁ (some k) -
        critPrice lam hlam mu hmu priceLaw zero_le_one 1 0 n₂ (some k)| ≤ (1 : ℝ) / 2) ∧
      (1 : ℝ) < |staOptQVal lam hlam mu hmu priceLaw zero_le_one 1 0 n₁ (some ()) 10 .accept -
        staOptQVal lam hlam mu hmu priceLaw zero_le_one 1 0 n₂ (some ()) 10 .accept| := by
  intro lam hlam mu hmu priceLaw n₁ n₂
  have hq (m : ServerAllocation Unit 1) :
      staQRej lam hlam mu hmu priceLaw zero_le_one 1 0 m = 0 := by
    rw [staQRej_eq lam hlam mu hmu priceLaw zero_le_one 1 Nat.zero_lt_one m]
    simp [staOneStepExpect_apply]
  have hfull : ¬ ServerAllocation.totalBusy n₁ < 1 := by simp [n₁, ServerAllocation.totalBusy_def]
  have hemp : ServerAllocation.totalBusy n₂ < 1 := by simp [n₂]
  have hacc_eq : ServerAllocation.acceptAllocation n₂ () = n₁ := by ext k; simp [n₁, n₂]
  have hcp₁ := critPrice_full lam hlam mu hmu priceLaw zero_le_one 1 0 hfull (some ())
  have hcp₂ : critPrice lam hlam mu hmu priceLaw zero_le_one 1 0 n₂ (some ()) = 0 := by
    rw [critPrice_some_of_lt lam hlam mu hmu priceLaw zero_le_one 1 Nat.zero_lt_one n₂ (),
      hacc_eq, hq n₁, hq n₂, sub_zero, zero_div]
  have hqa₁ :
      staOptQVal lam hlam mu hmu priceLaw zero_le_one 1 0 n₁ (some ()) 10 .accept = 0 := by
    rw [staOptQVal_accept, staQAcc_of_not_lt lam hlam mu hmu priceLaw zero_le_one 1 0 hfull, hq]
  have hqa₂ : staOptQVal lam hlam mu hmu priceLaw zero_le_one 1 0 n₂ (some ()) 10 .accept =
      10 * finProb mu 1 () (epochTime 1 1 0) := by
    rw [staOptQVal_accept, staQAcc_some lam hlam mu hmu priceLaw zero_le_one 1 Nat.zero_lt_one
      hemp () 10, hacc_eq, hq n₁, add_zero]
  have hfin_half : (1 : ℝ) / 2 < finProb mu 1 () (epochTime 1 1 0) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp : Real.exp (-(1 : ℝ)) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    rw [finProb_def, epochTime_zero, sub_zero]; simp only [mu]; linarith
  refine ⟨Nat.zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ inferInstance,
    fun _ ↦ integrable_dirac (by simp), fun _ ↦ ?_, by rw [hq n₁, hq n₂]; norm_num,
    fun _ ↦ by rw [hcp₁, hcp₂]; norm_num, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [Set.indicator]
  · rw [hqa₁, hqa₂, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; linarith

end Proposition5

/-! ### Weighted Abstract STA-HMDP operators and value functions -/

section AbstractSTAHMDP

section AvailabilityAndKernel

variable {κ : Type*} [Fintype κ] {Nserv : ℕ} {AbsAlloc : Type*}

/-- Abstract server-availability predicate: an abstract allocation `nA` can accept a task iff
some (and under `havail`, every) ground allocation in `ψ⁻¹(nA)` has a free server. -/
def absCanAccept (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) : Prop :=
  ∃ n : ServerAllocation κ Nserv, ψ n = nA ∧ ServerAllocation.totalBusy n < Nserv

theorem absCanAccept_def (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) :
    absCanAccept ψ nA =
      (∃ n : ServerAllocation κ Nserv, ψ n = nA ∧ ServerAllocation.totalBusy n < Nserv) := by rfl

theorem absCanAccept_iff (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) :
    absCanAccept ψ nA ↔
      ∃ n : ServerAllocation κ Nserv, ψ n = nA ∧ ServerAllocation.totalBusy n < Nserv := by rfl

/-- Fiber-availability characterization: under `havail`, `absCanAccept ψ nA` agrees with
`totalBusy n < Nserv` for every representative `n` with `ψ n = nA`. -/
theorem absCanAccept_iff_of_compat (ψ : ServerAllocation κ Nserv → AbsAlloc)
    (havail : ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
      (ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv))
    {n : ServerAllocation κ Nserv} {nA : AbsAlloc} (hψ : ψ n = nA) :
    absCanAccept ψ nA ↔ ServerAllocation.totalBusy n < Nserv := by
  rw [absCanAccept_iff]
  exact ⟨fun ⟨m, hm, hlt⟩ ↦ (havail m n (hm.trans hψ.symm)).mp hlt, fun hlt ↦ ⟨n, hψ, hlt⟩⟩

theorem absCanAccept_psi_iff (ψ : ServerAllocation κ Nserv → AbsAlloc)
    (havail : ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
      (ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv))
    (n : ServerAllocation κ Nserv) :
    absCanAccept ψ (ψ n) ↔ ServerAllocation.totalBusy n < Nserv :=
  absCanAccept_iff_of_compat ψ havail rfl

/-- Constructive decidability of `absCanAccept ψ nA` over the finite allocation space. -/
instance instDecidableAbsCanAccept [DecidableEq κ] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) :
    Decidable (absCanAccept ψ nA) := decidable_of_iff' _ (absCanAccept_iff ψ nA)

/-- Admissible action finset at abstract state `(nA, kPlus)`. -/
def absFeasibleActions [DecidableEq κ] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc)
    (nA : AbsAlloc) (kPlus : Option κ) : Finset AdmissionAction :=
  if kPlus.isSome ∧ absCanAccept ψ nA then {.reject, .accept} else {.reject}

theorem absFeasibleActions_def [DecidableEq κ] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) (kPlus : Option κ) :
    absFeasibleActions ψ nA kPlus =
      if kPlus.isSome ∧ absCanAccept ψ nA then {.reject, .accept} else {.reject} := by rfl

theorem absFeasibleActions_nonempty [DecidableEq κ] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) (kPlus : Option κ) :
    (absFeasibleActions ψ nA kPlus).Nonempty := by rw [absFeasibleActions_def]; split_ifs <;> simp

@[simp]
theorem reject_mem_absFeasibleActions [DecidableEq κ] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) (kPlus : Option κ) :
    AdmissionAction.reject ∈ absFeasibleActions ψ nA kPlus := by
  rw [absFeasibleActions_def]; split_ifs <;> simp

@[simp, grind =]
theorem accept_mem_absFeasibleActions_iff [DecidableEq κ] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (nA : AbsAlloc) (kPlus : Option κ) :
    AdmissionAction.accept ∈ absFeasibleActions ψ nA kPlus ↔
      kPlus.isSome ∧ absCanAccept ψ nA := by
  rw [absFeasibleActions_def]; split_ifs with h <;> simp [h]

/-- Feasible action sets agree on fibers (`staFeasibleActions n kPlus = absFeasibleActions ψ (ψ n)
kPlus`) under `havail`. -/
theorem staFeasibleActions_eq_absFeasibleActions [DecidableEq κ] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc)
    (havail : ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
      (ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv))
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    staFeasibleActions n kPlus = absFeasibleActions ψ (ψ n) kPlus := by
  ext a; cases a with | reject => simp | accept => simp [absCanAccept_psi_iff ψ havail n]

end AvailabilityAndKernel

section AbstractKernelAndIntegrand

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
  {AbsAlloc : Type*} [DecidableEq AbsAlloc]
  (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
  (hw : IsMDPStateWeight ψ w)

/-- Weighted abstract departure transition kernel  built directly from
`ProbabilityTheory.abstractStatePMF`. -/
def absDeparturePMF (mu : κ → ℝ) (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (nA : AbsAlloc) : PMF AbsAlloc :=
  abstractStatePMF ψ w hw (fun n (_ : Unit) ↦ departurePMF mu hmu hΔt n) nA ()

theorem absDeparturePMF_def (mu : κ → ℝ) (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (nA : AbsAlloc) :
    absDeparturePMF ψ w hw mu hmu hΔt nA =
      abstractStatePMF ψ w hw (fun n (_ : Unit) ↦ departurePMF mu hmu hΔt n) nA () := by rfl

/-- Exact fiber-sum transition probability formula
(`tex/supplementary.tex:353-356`). -/
theorem absDeparturePMF_toReal_eq (mu : κ → ℝ) (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (nA nA' : AbsAlloc) :
    (absDeparturePMF ψ w hw mu hmu hΔt nA nA').toReal =
      ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA), w n *
        ∑ n' ∈ Finset.univ.filter (fun n' ↦ ψ n' = nA'),
          ∏ k : κ, serverFinProb mu Δt k (n.counts k) (n'.counts k) := by
  rw [absDeparturePMF_def, toReal_abstractStatePMF_apply]; simp only [departurePMF_toReal]

/-- Single-stage Abstract STA-HMDP optimal value integrand at `(i, nA, kPlus, p)`. -/
def absStaBellmanIntegrand (mu : κ → ℝ) (tH : ℝ) (H i : ℕ) (qRej : AbsAlloc → ℝ)
    (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) : ℝ :=
  match kPlus with
  | none => qRej nA
  | some k =>
    if absCanAccept ψ nA then
      max (qRej nA) (p * finProb mu tH k (epochTime tH H i) +
        ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
          w n * qRej (ψ (ServerAllocation.acceptAllocation n k)))
    else qRej nA

theorem absStaBellmanIntegrand_def (mu : κ → ℝ) (tH : ℝ) (H i : ℕ) (qRej : AbsAlloc → ℝ)
    (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaBellmanIntegrand ψ w mu tH H i qRej nA kPlus p =
      match kPlus with
      | none => qRej nA
      | some k =>
        if absCanAccept ψ nA then
          max (qRej nA) (p * finProb mu tH k (epochTime tH H i) +
            ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
              w n * qRej (ψ (ServerAllocation.acceptAllocation n k)))
        else qRej nA := by rfl

@[simp, grind =]
theorem absStaBellmanIntegrand_none (mu : κ → ℝ) (tH : ℝ) (H i : ℕ) (qRej : AbsAlloc → ℝ)
    (nA : AbsAlloc) (p : ℝ) :
    absStaBellmanIntegrand ψ w mu tH H i qRej nA none p = qRej nA := by rfl

@[simp, grind =]
theorem absStaBellmanIntegrand_some (mu : κ → ℝ) (tH : ℝ) (H i : ℕ) (qRej : AbsAlloc → ℝ)
    (nA : AbsAlloc) (k : κ) (p : ℝ) :
    absStaBellmanIntegrand ψ w mu tH H i qRej nA (some k) p =
      if absCanAccept ψ nA then
        max (qRej nA) (p * finProb mu tH k (epochTime tH H i) +
          ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
            w n * qRej (ψ (ServerAllocation.acceptAllocation n k)))
      else qRej nA := by rfl

theorem integrable_absStaBellmanIntegrand (mu : κ → ℝ) (tH : ℝ) (H i : ℕ) (qRej : AbsAlloc → ℝ)
    (nA : AbsAlloc) (kPlus : Option κ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : Integrable id ν) :
    Integrable (absStaBellmanIntegrand ψ w mu tH H i qRej nA kPlus) ν := by
  classical
  change Integrable (fun p ↦ absStaBellmanIntegrand ψ w mu tH H i qRej nA kPlus p) ν
  cases kPlus with
  | none => simp only [absStaBellmanIntegrand_none]; exact integrable_const _
  | some k =>
    simp only [absStaBellmanIntegrand_some]; split_ifs
    · exact Integrable.sup (integrable_const _) ((hν.mul_const _).add (integrable_const _))
    · exact integrable_const _

end AbstractKernelAndIntegrand

section AbstractOperators

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
  {AbsAlloc : Type*} [Fintype AbsAlloc] [DecidableEq AbsAlloc]
  (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
  (hw : IsMDPStateWeight ψ w)

theorem absDeparturePMF_toReal_sum_mul (mu : κ → ℝ) (hmu : ∀ j, 0 ≤ mu j) {Δt : ℝ}
    (hΔt : 0 ≤ Δt) (nA : AbsAlloc) (v : AbsAlloc → ℝ) :
    ∑ nA' : AbsAlloc, (absDeparturePMF ψ w hw mu hmu hΔt nA nA').toReal * v nA' =
      ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA), w n *
        ∑ n' : ServerAllocation κ Nserv, (departurePMF mu hmu hΔt n n').toReal * v (ψ n') := by
  rw [absDeparturePMF_def]
  exact abstractStatePMF_toReal_eq ψ w hw (fun n (_ : Unit) ↦ departurePMF mu hmu hΔt n) nA () v

variable (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
  (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH)

/-- Single-step backward Bellman expectation operator on the Abstract STA-HMDP. -/
def absStaOneStepExpect (H i : ℕ) (v : AbsAlloc → Option κ → ℝ → ℝ) (nA : AbsAlloc) : ℝ :=
  let Δt := tH / (H : ℝ)
  have hΔt : 0 ≤ Δt := div_nonneg htH (Nat.cast_nonneg H)
  ∑ nA' : AbsAlloc, (absDeparturePMF ψ w hw mu hmu hΔt nA nA').toReal *
    ∑ kPlus' : Option κ, (arrivalOptionPMF lam hlam hΔt (epochTime tH H i) kPlus').toReal *
      ∫ p', v nA' kPlus' p' ∂(priceMeasure priceLaw kPlus')

theorem absStaOneStepExpect_def (H i : ℕ) (v : AbsAlloc → Option κ → ℝ → ℝ) :
    absStaOneStepExpect ψ w hw lam hlam mu hmu priceLaw htH H i v = fun nA ↦
      ∑ nA' : AbsAlloc,
        (absDeparturePMF ψ w hw mu hmu (div_nonneg htH (Nat.cast_nonneg H)) nA nA').toReal *
          ∑ kPlus' : Option κ,
            (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
              (epochTime tH H i) kPlus').toReal *
              ∫ p', v nA' kPlus' p' ∂(priceMeasure priceLaw kPlus') := by
  ext nA; rfl

theorem absStaOneStepExpect_apply (H i : ℕ) (v : AbsAlloc → Option κ → ℝ → ℝ) (nA : AbsAlloc) :
    absStaOneStepExpect ψ w hw lam hlam mu hmu priceLaw htH H i v nA =
      let Δt := tH / (H : ℝ)
      let hΔt : 0 ≤ Δt := div_nonneg htH (Nat.cast_nonneg H)
      ∑ nA' : AbsAlloc, (absDeparturePMF ψ w hw mu hmu hΔt nA nA').toReal *
        ∑ kPlus' : Option κ, (arrivalOptionPMF lam hlam hΔt (epochTime tH H i) kPlus').toReal *
          ∫ p', v nA' kPlus' p' ∂(priceMeasure priceLaw kPlus') := by rfl

/-- Optimal rejection `Q`-value $\widehat{Q}_{\pi^*}(n_A, \mathtt{rej}, t_i)$ in the Abstract
STA-HMDP. -/
def absStaQRej (H i : ℕ) (nA : AbsAlloc) : ℝ :=
  if i < H then
    absStaOneStepExpect ψ w hw lam hlam mu hmu priceLaw htH H i
      (absStaBellmanIntegrand ψ w mu tH H (i + 1) (absStaQRej H (i + 1))) nA
  else 0
termination_by H - i

theorem absStaQRej_of_le (H : ℕ) {i : ℕ} (hi : H ≤ i) (nA : AbsAlloc) :
    absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA = 0 := by
  rw [absStaQRej]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem absStaQRej_terminal (H : ℕ) (nA : AbsAlloc) :
    absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H H nA = 0 :=
  absStaQRej_of_le ψ w hw lam hlam mu hmu priceLaw htH H le_rfl nA

theorem absStaQRej_step (H : ℕ) {i : ℕ} (hi : i < H) (nA : AbsAlloc) :
    absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA =
      absStaOneStepExpect ψ w hw lam hlam mu hmu priceLaw htH H i
        (absStaBellmanIntegrand ψ w mu tH H (i + 1)
          (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H (i + 1))) nA := by
  conv_lhs => rw [absStaQRej]
  simp [hi]

/-- Optimal value function $\widehat{V}_{\pi^*}(\widehat{\mathbf{x}}, t_i)$
in the Abstract STA-HMDP. -/
def absStaOptVal (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) : ℝ :=
  if i < H then
    absStaBellmanIntegrand ψ w mu tH H i
      (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i) nA kPlus p
  else 0

theorem absStaOptVal_def (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p =
      if i < H then
        absStaBellmanIntegrand ψ w mu tH H i
          (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i) nA kPlus p
      else 0 := by rfl

theorem absStaOptVal_of_le (H : ℕ) {i : ℕ} (hi : H ≤ i) (nA : AbsAlloc)
    (kPlus : Option κ) (p : ℝ) :
    absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p = 0 := by
  rw [absStaOptVal_def]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem absStaOptVal_terminal (H : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H H nA kPlus p = 0 :=
  absStaOptVal_of_le ψ w hw lam hlam mu hmu priceLaw htH H le_rfl nA kPlus p

@[simp, grind =]
theorem absStaOptVal_none (H i : ℕ) (nA : AbsAlloc) (p : ℝ) :
    absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA none p =
      absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA := by
  rw [absStaOptVal_def]; split_ifs with h
  · simp
  · rw [absStaQRej_of_le ψ w hw lam hlam mu hmu priceLaw htH H (not_lt.mp h)]

theorem absStaOptVal_step (H : ℕ) {i : ℕ} (hi : i < H) (nA : AbsAlloc)
    (kPlus : Option κ) (p : ℝ) :
    absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p =
      absStaBellmanIntegrand ψ w mu tH H i
        (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i) nA kPlus p := by
  rw [absStaOptVal_def]; simp [hi]

theorem integrable_absStaOptVal [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) :
    Integrable (absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus)
      (priceMeasure priceLaw kPlus) := by
  change Integrable (fun p ↦ absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p) _
  by_cases hi : i < H
  · simp only [absStaOptVal_step ψ w hw lam hlam mu hmu priceLaw htH H hi]
    exact integrable_absStaBellmanIntegrand ψ w mu tH H i _ nA kPlus
      (integrable_id_priceMeasure priceLaw hint kPlus)
  · simp only [absStaOptVal_of_le ψ w hw lam hlam mu hmu priceLaw htH H (not_lt.mp hi)]
    exact integrable_zero _ _ _

theorem absStaQRej_eq (H : ℕ) {i : ℕ} (hi : i < H) (nA : AbsAlloc) :
    absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA =
      absStaOneStepExpect ψ w hw lam hlam mu hmu priceLaw htH H i
        (absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H (i + 1)) nA := by
  rw [absStaQRej_step ψ w hw lam hlam mu hmu priceLaw htH H hi]
  simp only [absStaOneStepExpect_apply]
  refine Finset.sum_congr rfl fun nA' _ ↦ congrArg _ (Finset.sum_congr rfl fun kPlus' _ ↦
    congrArg _ (integral_congr_ae (ae_of_all _ fun p' ↦ ?_)))
  by_cases hi1 : i + 1 < H
  · exact (absStaOptVal_step ψ w hw lam hlam mu hmu priceLaw htH H hi1 nA' kPlus' p').symm
  · have heq : i + 1 = H := by omega
    have hH : 0 < H := by omega
    rw [heq, absStaOptVal_terminal]
    cases kPlus' with | none => simp | some k => simp [epochTime_horizon hH]

/-- Abstract critical admission price $\widehat{p}^*_{cr}(n_A, k^+, t_i)$
(, `tex/supplementary.tex:373-379`). -/
def absStaCritPrice (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) : ℝ :=
  if i < H then
    match kPlus with
    | none => 0
    | some k => (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA -
        ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
          w n * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i
            (ψ (ServerAllocation.acceptAllocation n k))) / finProb mu tH k (epochTime tH H i)
  else 0

theorem absStaCritPrice_def (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) :
    absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus =
      if i < H then
        match kPlus with
        | none => 0
        | some k => (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA -
            ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
              w n * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i
                (ψ (ServerAllocation.acceptAllocation n k))) / finProb mu tH k (epochTime tH H i)
      else 0 := by rfl

theorem absStaCritPrice_of_le (H : ℕ) {i : ℕ} (hi : H ≤ i) (nA : AbsAlloc)
    (kPlus : Option κ) :
    absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus = 0 := by
  rw [absStaCritPrice_def]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem absStaCritPrice_terminal (H : ℕ) (nA : AbsAlloc) (kPlus : Option κ) :
    absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H H nA kPlus = 0 :=
  absStaCritPrice_of_le ψ w hw lam hlam mu hmu priceLaw htH H le_rfl nA kPlus

@[simp, grind =]
theorem absStaCritPrice_none (H i : ℕ) (nA : AbsAlloc) :
    absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA none = 0 := by
  rw [absStaCritPrice_def]; split_ifs <;> rfl

theorem absStaCritPrice_some_of_lt (H : ℕ) {i : ℕ} (hi : i < H) (nA : AbsAlloc) (k : κ) :
    absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) =
      (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA -
        ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
          w n * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i
            (ψ (ServerAllocation.acceptAllocation n k))) /
        finProb mu tH k (epochTime tH H i) := by rw [absStaCritPrice_def]; simp [hi]

private lemma sum_w_absStaQRej_accept_of_not_canAccept (H i : ℕ) {nA : AbsAlloc}
    (hnA : ¬ absCanAccept ψ nA) (k : κ) :
    ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
        w n * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i
          (ψ (ServerAllocation.acceptAllocation n k)) =
      absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA := by
  have hcongr : ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
      w n * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i
        (ψ (ServerAllocation.acceptAllocation n k)) =
      ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
        w n * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hψ := (Finset.mem_filter.mp hn).2
      rw [ServerAllocation.acceptAllocation_of_not_lt fun hlt ↦ hnA ⟨n, hψ, hlt⟩, hψ]
  rw [hcongr, ← Finset.sum_mul, hw.sum_eq_one nA, one_mul]

theorem absStaCritPrice_full (H i : ℕ) {nA : AbsAlloc} (hnA : ¬ absCanAccept ψ nA)
    (kPlus : Option κ) :
    absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus = 0 := by
  rw [absStaCritPrice_def]; split_ifs
  · cases kPlus with
    | none => rfl
    | some k =>
      simp [sum_w_absStaQRej_accept_of_not_canAccept ψ w hw lam hlam mu hmu priceLaw htH H i
        hnA k]
  · rfl

/-- Optimal acceptance `Q`-value $\widehat{Q}_{\pi^*}(\widehat{\mathbf{x}}, \mathtt{acc}, t_i)$
(, `tex/supplementary.tex:361-365`) in the Abstract STA-HMDP. -/
def absStaQAcc (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) : ℝ :=
  if i < H then
    match kPlus with
    | none => absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA none 0
    | some k => (if absCanAccept ψ nA then p * finProb mu tH k (epochTime tH H i) else 0) +
        ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
          w n * absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i
            (ψ (ServerAllocation.acceptAllocation n k)) none 0
  else 0

theorem absStaQAcc_def (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p =
      if i < H then
        match kPlus with
        | none => absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA none 0
        | some k => (if absCanAccept ψ nA then p * finProb mu tH k (epochTime tH H i) else 0) +
            ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
              w n * absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i
                (ψ (ServerAllocation.acceptAllocation n k)) none 0
      else 0 := by rfl

theorem absStaQAcc_of_le (H : ℕ) {i : ℕ} (hi : H ≤ i) (nA : AbsAlloc)
    (kPlus : Option κ) (p : ℝ) :
    absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p = 0 := by
  rw [absStaQAcc_def]; simp [not_lt.mpr hi]

theorem absStaQAcc_some (H : ℕ) {i : ℕ} (hi : i < H) {nA : AbsAlloc}
    (hnA : absCanAccept ψ nA) (k : κ) (p : ℝ) :
    absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) p =
      p * finProb mu tH k (epochTime tH H i) +
        ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
          w n * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i
            (ψ (ServerAllocation.acceptAllocation n k)) := by
  rw [absStaQAcc_def]; simp only [hi, ↓reduceIte, absStaOptVal_none]; split_ifs; rfl

theorem absStaQAcc_of_not_canAccept (H i : ℕ) {nA : AbsAlloc} (hnA : ¬ absCanAccept ψ nA)
    (kPlus : Option κ) (p : ℝ) :
    absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p =
      absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA := by
  by_cases hi : i < H
  · rw [absStaQAcc_def]; simp only [hi, ↓reduceIte]
    cases kPlus with
    | none => simp
    | some k =>
      simp only [absStaOptVal_none, hnA, ↓reduceIte, zero_add]
      exact sum_w_absStaQRej_accept_of_not_canAccept ψ w hw lam hlam mu hmu priceLaw htH H i hnA k
  · rw [absStaQAcc_of_le ψ w hw lam hlam mu hmu priceLaw htH H (not_lt.mp hi),
      absStaQRej_of_le ψ w hw lam hlam mu hmu priceLaw htH H (not_lt.mp hi)]

/-- Unified Abstract STA-HMDP optimal action-value function
$\widehat{Q}_{\pi^*}(\widehat{\mathbf{x}}, a, t_i)$. -/
def absStaOptQVal (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ)
    (a : AdmissionAction) : ℝ :=
  match a with
  | .reject => absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA
  | .accept => absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p

@[simp, grind =]
theorem absStaOptQVal_reject (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p .reject =
      absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA := by rfl

@[simp, grind =]
theorem absStaOptQVal_accept (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p .accept =
      absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p := by rfl

theorem absStaOptVal_eq_sup (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p =
      (absFeasibleActions ψ nA kPlus).sup' (absFeasibleActions_nonempty ψ nA kPlus)
        (absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p) := by
  classical
  by_cases hi : i < H
  · cases kPlus with
    | none =>
      have hfeas : absFeasibleActions ψ nA none = {.reject} :=
        Finset.ext fun a ↦ by cases a <;> simp
      simp_rw [hfeas]; simp
    | some k =>
      rw [absStaOptVal_step ψ w hw lam hlam mu hmu priceLaw htH H hi, absStaBellmanIntegrand_some]
      by_cases hnA : absCanAccept ψ nA
      · have hfeas : absFeasibleActions ψ nA (some k) = {.reject, .accept} :=
          Finset.ext fun a ↦ by cases a <;> simp [hnA]
        simp_rw [hfeas]
        rw [Finset.sup'_insert (by simp : ({.accept} : Finset AdmissionAction).Nonempty),
          Finset.sup'_singleton, absStaOptQVal_reject, absStaOptQVal_accept,
          absStaQAcc_some ψ w hw lam hlam mu hmu priceLaw htH H hi hnA k p]; simp [hnA]
      · have hfeas : absFeasibleActions ψ nA (some k) = {.reject} :=
          Finset.ext fun a ↦ by cases a <;> simp [hnA]
        simp_rw [hfeas]; simp [hnA]
  · have hle := not_lt.mp hi
    rw [absStaOptVal_of_le ψ w hw lam hlam mu hmu priceLaw htH H hle]
    symm; refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · cases a <;> simp [absStaQRej_of_le, absStaQAcc_of_le, hle]
    · exact (absStaQRej_of_le ψ w hw lam hlam mu hmu priceLaw htH H hle nA).symm.trans_le
        (Finset.le_sup' (absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p)
          (reject_mem_absFeasibleActions ψ nA kPlus))

end AbstractOperators

/-! ### Proposition 6: Abstract optimal threshold policy and Algorithm 2 -/

section Proposition6AndAlgorithm2

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
  {AbsAlloc : Type*} [Fintype AbsAlloc] [DecidableEq AbsAlloc]
  (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
  (hw : IsMDPStateWeight ψ w)
  (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
  (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH)

/-- Exact critical-price representation of `absStaQAcc` (,
`tex/supplementary.tex:224-229`). -/
theorem absStaQAcc_eq_critPrice_form (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) {nA : AbsAlloc} (hnA : absCanAccept ψ nA) (k : κ) (p : ℝ) :
    absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) p =
      finProb mu tH k (epochTime tH H i) *
          (p - absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k)) +
        absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA := by
  have hfin := finProb_pos hmu_pos (epochTime_lt_horizon htH_pos hi) k
  rw [absStaQAcc_some ψ w hw lam hlam mu hmu priceLaw htH H hi hnA k p,
    absStaCritPrice_some_of_lt ψ w hw lam hlam mu hmu priceLaw htH H hi nA k,
    mul_sub, mul_div_cancel₀ _ hfin.ne']; ring

/-- Acceptance `Q`-value in the Abstract STA-HMDP dominates rejection iff `absStaCritPrice ≤ p`
(`tex/supplementary.tex:230`). -/
theorem absStaQAcc_ge_absStaQRej_iff (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) {nA : AbsAlloc} (hnA : absCanAccept ψ nA) (k : κ) (p : ℝ) :
    absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA ≤
        absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) p ↔
      absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) ≤ p := by
  have hfin := finProb_pos hmu_pos (epochTime_lt_horizon htH_pos hi) k
  rw [absStaQAcc_eq_critPrice_form ψ w hw lam hlam mu hmu priceLaw htH htH_pos hmu_pos H hi hnA
    k p, le_add_iff_nonneg_left, mul_nonneg_iff_of_pos_left hfin, sub_nonneg]

/-- Repaired optimal threshold policy for the Abstract STA-HMDP (,
`tex/methods_aggregation.tex:83-95`): accepts iff `i < H`, `kPlus = some k`,
`absCanAccept ψ nA`, and `absStaCritPrice ≤ p`. -/
def absStaThresholdPolicy (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    AdmissionAction :=
  if i < H then
    match kPlus with
    | none => .reject
    | some k => if absCanAccept ψ nA ∧
        absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) ≤ p
      then .accept else .reject
  else .reject

theorem absStaThresholdPolicy_def (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p =
      if i < H then
        match kPlus with
        | none => .reject
        | some k => if absCanAccept ψ nA ∧
            absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) ≤ p
          then .accept else .reject
      else .reject := by rfl

theorem absStaThresholdPolicy_of_le (H : ℕ) {i : ℕ} (hi : H ≤ i) (nA : AbsAlloc)
    (kPlus : Option κ) (p : ℝ) :
    absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p = .reject := by
  rw [absStaThresholdPolicy_def]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem absStaThresholdPolicy_terminal (H : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H H nA kPlus p = .reject :=
  absStaThresholdPolicy_of_le ψ w hw lam hlam mu hmu priceLaw htH H le_rfl nA kPlus p

@[simp, grind =]
theorem absStaThresholdPolicy_none (H i : ℕ) (nA : AbsAlloc) (p : ℝ) :
    absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA none p = .reject := by
  rw [absStaThresholdPolicy_def]; split_ifs <;> rfl

theorem absStaThresholdPolicy_eq_accept_iff (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ)
    (p : ℝ) :
    absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p = .accept ↔
      i < H ∧ ∃ k, kPlus = some k ∧ absCanAccept ψ nA ∧
        absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) ≤ p := by
  rw [absStaThresholdPolicy_def]
  cases kPlus with | none => split_ifs <;> simp | some k => by_cases hi : i < H <;> simp [hi]

theorem absStaThresholdPolicy_mem_absFeasibleActions (H i : ℕ) (nA : AbsAlloc)
    (kPlus : Option κ) (p : ℝ) :
    absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p ∈
      absFeasibleActions ψ nA kPlus := by
  cases hact : absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p with
  | reject => exact reject_mem_absFeasibleActions ψ nA kPlus
  | accept =>
    obtain ⟨_, k, rfl, hnA, _⟩ := (absStaThresholdPolicy_eq_accept_iff ψ w hw lam hlam mu hmu
      priceLaw htH H i nA kPlus p).mp hact; simp [hnA]

theorem absStaThresholdPolicy_isMeasurable (H i : ℕ) (nA : AbsAlloc) (k : κ) :
    MeasurableSet {p : ℝ |
      absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) p = .accept} := by
  classical
  have heq : {p : ℝ | absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA
        (some k) p = .accept} =
      if i < H ∧ absCanAccept ψ nA then
        Set.Ici (absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k))
      else ∅ := Set.ext fun p ↦ by
    rw [Set.mem_ofPred_eq, absStaThresholdPolicy_eq_accept_iff]
    by_cases hi : i < H <;> by_cases hnA : absCanAccept ψ nA <;> simp [hi, hnA]
  rw [heq]; split_ifs <;> simp

/-- Repaired Proposition 6 (, `tex/methods_aggregation.tex:83-95`,
`tex/supplementary.tex:189-231`): `absStaThresholdPolicy` selects a feasible action that attains
`absStaOptVal` and maximizes `absStaOptQVal` over `absFeasibleActions`. -/
theorem prop6_absThreshold_optimal (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H i : ℕ) (nA : AbsAlloc) (kPlus : Option κ) (p : ℝ) :
    absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p ∈
        absFeasibleActions ψ nA kPlus ∧
      absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p
          (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p) =
        absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p ∧
      ∀ a ∈ absFeasibleActions ψ nA kPlus,
        absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p a ≤
          absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p
            (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p) := by
  have heq : absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p
      (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p) =
      absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p := by
    by_cases hi : i < H
    · cases kPlus with
      | none => rw [absStaThresholdPolicy_none, absStaOptQVal_reject, absStaOptVal_none]
      | some k =>
        rw [absStaOptVal_step ψ w hw lam hlam mu hmu priceLaw htH H hi,
          absStaBellmanIntegrand_some]
        by_cases hnA : absCanAccept ψ nA
        · simp only [hnA, ↓reduceIte]
          have hiff := absStaQAcc_ge_absStaQRej_iff ψ w hw lam hlam mu hmu priceLaw htH htH_pos
            hmu_pos H hi hnA k p
          rw [← absStaQAcc_some ψ w hw lam hlam mu hmu priceLaw htH H hi hnA k p]
          by_cases hp : absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i nA (some k) ≤ p
          · rw [absStaThresholdPolicy_def]
            simp only [hi, hnA, hp, ↓reduceIte, and_self, absStaOptQVal_accept,
              max_eq_right (hiff.mpr hp)]
          · rw [absStaThresholdPolicy_def]
            simp only [hi, hnA, hp, ↓reduceIte, and_false, absStaOptQVal_reject,
              max_eq_left (not_le.mp (mt hiff.mp hp)).le]
        · rw [absStaThresholdPolicy_def]; simp [hi, hnA]
    · have hle := not_lt.mp hi
      rw [absStaThresholdPolicy_of_le ψ w hw lam hlam mu hmu priceLaw htH H hle,
        absStaOptQVal_reject, absStaQRej_of_le ψ w hw lam hlam mu hmu priceLaw htH H hle,
        absStaOptVal_of_le ψ w hw lam hlam mu hmu priceLaw htH H hle]
  refine ⟨absStaThresholdPolicy_mem_absFeasibleActions ψ w hw lam hlam mu hmu priceLaw htH H i
      nA kPlus p, heq, fun a ha ↦ ?_⟩
  rw [heq, absStaOptVal_eq_sup]
  exact Finset.le_sup' (absStaOptQVal ψ w hw lam hlam mu hmu priceLaw htH H i nA kPlus p) ha

/-- Counterexample showing that omitting `absCanAccept` in Proposition 6 (,
`tex/methods_aggregation.tex:88-95`) produces an infeasible `.accept` action on a full fiber. -/
theorem prop6_unguarded_counterexample :
    let lam : Unit → ℝ → ℝ := fun _ _ ↦ 1
    let hlam : ∀ k s, 0 ≤ lam k s := fun _ _ ↦ zero_le_one
    let mu : Unit → ℝ := fun _ ↦ 1
    let hmu : ∀ k, 0 ≤ mu k := fun _ ↦ zero_le_one
    let priceLaw : Unit → Measure ℝ := fun _ ↦ Measure.dirac 1
    let ψ : ServerAllocation Unit 1 → ServerAllocation Unit 1 := id
    let w : ServerAllocation Unit 1 → ℝ := fun _ ↦ 1
    have hw : IsMDPStateWeight ψ w := by
      rw [isMDPStateWeight_iff]
      exact ⟨fun _ ↦ zero_le_one, fun nA ↦ by simp [ψ, w, Finset.filter_eq']⟩
    let nA : ServerAllocation Unit 1 := ⟨fun _ ↦ 1, by simp⟩
    let unguardedAction : AdmissionAction := if (some () : Option Unit).isSome ∧
        absStaCritPrice ψ w hw lam hlam mu hmu priceLaw zero_le_one 1 0 nA (some ()) ≤ 1 then
      .accept else .reject
    (0 : ℕ) < 1 ∧ (0 : ℝ) < 1 ∧ (∀ k, 0 < mu k) ∧ (∀ k, IsProbabilityMeasure (priceLaw k)) ∧
      (∀ k, Integrable id (priceLaw k)) ∧ (∀ k, priceLaw k (Set.Iio 0) = 0) ∧
      unguardedAction = .accept ∧ unguardedAction ∉ absFeasibleActions ψ nA (some ()) ∧
      absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw zero_le_one 1 0 nA (some ()) 1 =
        .reject := by
  intro lam hlam mu hmu priceLaw ψ w hw nA unguardedAction
  have hnA : ¬ absCanAccept ψ nA := by
    rintro ⟨m, rfl, hlt⟩; simp [nA, ServerAllocation.totalBusy_def] at hlt
  have hcp0 := absStaCritPrice_full ψ w hw lam hlam mu hmu priceLaw zero_le_one 1 0 hnA (some ())
  have hact : unguardedAction = .accept := by simp [unguardedAction, hcp0]
  have hnmem : unguardedAction ∉ absFeasibleActions ψ nA (some ()) := by
    rw [hact, accept_mem_absFeasibleActions_iff]; exact fun h ↦ hnA h.2
  refine ⟨Nat.zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ inferInstance,
    fun _ ↦ integrable_dirac (by simp), fun _ ↦ ?_, hact, hnmem, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [Set.indicator]
  · rw [absStaThresholdPolicy_def]; simp [hnA]

private lemma integral_absStaOptVal_next_eq_meanShortage
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) (nA' : AbsAlloc) (kPlus' : Option κ) :
    ∫ p', absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA' kPlus' p'
        ∂(priceMeasure priceLaw kPlus') =
      match kPlus' with
      | none => absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA'
      | some k' => absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA' +
          if absCanAccept ψ nA' then finProb mu tH k' (epochTime tH H (i + 1)) *
            meanShortage (priceLaw k') (absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H
              (i + 1) nA' (some k'))
          else 0 := by
  have hprob : IsProbabilityMeasure (priceMeasure priceLaw kPlus') := inferInstance
  by_cases hi1 : i + 1 < H
  · cases kPlus' with
    | none =>
      simp only [absStaOptVal_none, priceMeasure_none, integral_const, probReal_univ, one_smul]
    | some k' =>
      simp only [priceMeasure_some]
      by_cases hnA' : absCanAccept ψ nA'
      · set qr := absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA'
        set cp := absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA' (some k')
        set fp := finProb mu tH k' (epochTime tH H (i + 1))
        have heq : absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA' (some k') =
            fun p' ↦ qr + fp * callPayoff cp p' := funext fun p' ↦ by
          rw [absStaOptVal_step ψ w hw lam hlam mu hmu priceLaw htH H hi1,
            absStaBellmanIntegrand_some]
          have hqacc := absStaQAcc_some ψ w hw lam hlam mu hmu priceLaw htH H hi1 hnA' k' p'
          have hcp := absStaQAcc_eq_critPrice_form ψ w hw lam hlam mu hmu priceLaw htH htH_pos
            hmu_pos H hi1 hnA' k' p'
          simp only [hnA', ↓reduceIte, ← hqacc, hcp, callPayoff_apply]
          have hfin := finProb_pos hmu_pos (epochTime_lt_horizon htH_pos hi1) k'
          by_cases hp : cp ≤ p'
          · rw [max_eq_right (le_add_of_nonneg_left (mul_nonneg hfin.le (sub_nonneg.mpr hp))),
              max_eq_left (sub_nonneg.mpr hp)]; ring
          · rw [max_eq_left (by nlinarith [not_le.mp hp]),
              max_eq_right (sub_nonpos.mpr (not_le.mp hp).le), mul_zero, add_zero]
        rw [heq, integral_add (integrable_const _) ((integrable_callPayoff_of_integrable_id
            (hint k') _).const_mul _), integral_const, probReal_univ, one_smul,
          integral_const_mul, ← callPriceMeasure_apply,
          ← meanShortage_eq_callPriceMeasure (hint k')]
        simp [hnA']
      · simp_rw [absStaOptVal_step ψ w hw lam hlam mu hmu priceLaw htH H hi1,
          absStaBellmanIntegrand_some]
        simp [hnA']
  · obtain ⟨heq, hH⟩ : i + 1 = H ∧ 0 < H := by omega
    rw [heq]; cases kPlus' with | none => simp | some k => simp [epochTime_horizon hH]

/-- Repaired Abstract STA-HMDP mean-shortage Bellman equation (,
`tex/supplementary.tex:343-350`), correcting `x'[n]` to `x'[n_A]` and guarding acceptance by
`absCanAccept ψ nA'`. -/
theorem absStaQRej_eq_meanShortage [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H : ℕ) {i : ℕ} (hi : i < H) (nA : AbsAlloc) :
    absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i nA =
      ∑ nA' : AbsAlloc,
        (absDeparturePMF ψ w hw mu hmu (div_nonneg htH (Nat.cast_nonneg H)) nA nA').toReal *
          ∑ kPlus' : Option κ, (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
              (epochTime tH H i) kPlus').toReal *
              match kPlus' with
              | none => absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA'
              | some k' => absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H (i + 1) nA' +
                  if absCanAccept ψ nA' then finProb mu tH k' (epochTime tH H (i + 1)) *
                    meanShortage (priceLaw k') (absStaCritPrice ψ w hw lam hlam mu hmu priceLaw
                      htH H (i + 1) nA' (some k'))
                  else 0 := by
  rw [absStaQRej_eq ψ w hw lam hlam mu hmu priceLaw htH H hi nA]
  simp only [absStaOneStepExpect_apply]
  refine Finset.sum_congr rfl fun nA' _ ↦ congrArg _ (Finset.sum_congr rfl fun kPlus' _ ↦
    congrArg _ (integral_absStaOptVal_next_eq_meanShortage ψ w hw lam hlam mu hmu priceLaw htH
      hint htH_pos hmu_pos H hi nA' kPlus'))

/-- Single backward step of Algorithm 2 (, `tex/supplementary.tex:383-400`),
updating `(qNext, pNext)` at stage `i + 1` to `(qCurr, pCurr)` at stage `i`. -/
def alg2Step (H i : ℕ) (state : (AbsAlloc → ℝ) × (AbsAlloc → Option κ → ℝ)) :
    (AbsAlloc → ℝ) × (AbsAlloc → Option κ → ℝ) :=
  let Δt := tH / (H : ℝ); have hΔt : 0 ≤ Δt := div_nonneg htH (Nat.cast_nonneg H)
  let qCurr : AbsAlloc → ℝ := fun nA ↦ ∑ nA' : AbsAlloc,
    (absDeparturePMF ψ w hw mu hmu hΔt nA nA').toReal * ∑ kPlus' : Option κ,
      (arrivalOptionPMF lam hlam hΔt (epochTime tH H i) kPlus').toReal * match kPlus' with
        | none => state.1 nA'
        | some k' => state.1 nA' + if absCanAccept ψ nA' then
            finProb mu tH k' (epochTime tH H (i + 1)) *
              meanShortage (priceLaw k') (state.2 nA' (some k'))
          else 0
  let pCurr : AbsAlloc → Option κ → ℝ := fun nA kPlus ↦ if i < H then match kPlus with
      | none => 0
      | some k => (qCurr nA - ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
          w n * qCurr (ψ (ServerAllocation.acceptAllocation n k))) /
          finProb mu tH k (epochTime tH H i)
    else 0
  (qCurr, pCurr)

theorem alg2Step_fst (H i : ℕ) (state : (AbsAlloc → ℝ) × (AbsAlloc → Option κ → ℝ))
    (nA : AbsAlloc) :
    (alg2Step ψ w hw lam hlam mu hmu priceLaw htH H i state).1 nA =
      ∑ nA' : AbsAlloc,
        (absDeparturePMF ψ w hw mu hmu (div_nonneg htH (Nat.cast_nonneg H)) nA nA').toReal *
          ∑ kPlus' : Option κ, (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
              (epochTime tH H i) kPlus').toReal *
              match kPlus' with
              | none => state.1 nA'
              | some k' => state.1 nA' + if absCanAccept ψ nA' then
                    finProb mu tH k' (epochTime tH H (i + 1)) *
                      meanShortage (priceLaw k') (state.2 nA' (some k'))
                  else 0 := by rfl

theorem alg2Step_snd (H i : ℕ) (state : (AbsAlloc → ℝ) × (AbsAlloc → Option κ → ℝ))
    (nA : AbsAlloc) (kPlus : Option κ) :
    (alg2Step ψ w hw lam hlam mu hmu priceLaw htH H i state).2 nA kPlus =
      if i < H then
        match kPlus with
        | none => 0
        | some k => ((alg2Step ψ w hw lam hlam mu hmu priceLaw htH H i state).1 nA -
            ∑ n ∈ Finset.univ.filter (fun n ↦ ψ n = nA),
              w n * (alg2Step ψ w hw lam hlam mu hmu priceLaw htH H i state).1
                (ψ (ServerAllocation.acceptAllocation n k))) /
            finProb mu tH k (epochTime tH H i)
      else 0 := by rfl

/-- Backward value iteration (Algorithm 2, ) returning
`(absStaQRej_i, absStaCritPrice_i)` starting from `(0, 0)` at horizon `i = H`. -/
def alg2Iterate (H i : ℕ) : (AbsAlloc → ℝ) × (AbsAlloc → Option κ → ℝ) :=
  if i < H then alg2Step ψ w hw lam hlam mu hmu priceLaw htH H i (alg2Iterate H (i + 1))
  else (fun _ ↦ 0, fun _ _ ↦ 0)
termination_by H - i

theorem alg2Iterate_of_le (H : ℕ) {i : ℕ} (hi : H ≤ i) :
    alg2Iterate ψ w hw lam hlam mu hmu priceLaw htH H i = (fun _ ↦ 0, fun _ _ ↦ 0) := by
  rw [alg2Iterate]; simp [not_lt.mpr hi]

@[simp, grind =]
theorem alg2Iterate_terminal (H : ℕ) :
    alg2Iterate ψ w hw lam hlam mu hmu priceLaw htH H H = (fun _ ↦ 0, fun _ _ ↦ 0) :=
  alg2Iterate_of_le ψ w hw lam hlam mu hmu priceLaw htH H le_rfl

theorem alg2Iterate_step (H : ℕ) {i : ℕ} (hi : i < H) :
    alg2Iterate ψ w hw lam hlam mu hmu priceLaw htH H i =
      alg2Step ψ w hw lam hlam mu hmu priceLaw htH H i
        (alg2Iterate ψ w hw lam hlam mu hmu priceLaw htH H (i + 1)) := by
  conv_lhs => rw [alg2Iterate]; simp [hi]

/-- Exact correctness of Algorithm 2: `alg2Iterate` computes
`(absStaQRej, absStaCritPrice)` at every epoch `i`. -/
theorem alg2Iterate_eq [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k)
    (H i : ℕ) :
    alg2Iterate ψ w hw lam hlam mu hmu priceLaw htH H i =
      (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H i,
        absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H i) := by
  refine nat_backward_ind_abs (P := fun m ↦ alg2Iterate ψ w hw lam hlam mu hmu priceLaw htH H m =
      (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H m,
        absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H m))
    H (fun m hm ↦ ?_) (fun m hm ih ↦ ?_) i
  · rw [alg2Iterate_of_le ψ w hw lam hlam mu hmu priceLaw htH H hm]
    exact Prod.ext (funext fun nA ↦ (absStaQRej_of_le ψ w hw lam hlam mu hmu priceLaw htH H hm
      nA).symm) (funext fun nA ↦ funext fun kPlus ↦ (absStaCritPrice_of_le ψ w hw lam hlam mu hmu
      priceLaw htH H hm nA kPlus).symm)
  · rw [alg2Iterate_step ψ w hw lam hlam mu hmu priceLaw htH H hm, ih]
    have hq : (alg2Step ψ w hw lam hlam mu hmu priceLaw htH H m
        (absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H (m + 1),
          absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H (m + 1))).1 =
        absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H m := funext fun nA ↦ by
      rw [alg2Step_fst]; exact (absStaQRej_eq_meanShortage ψ w hw lam hlam mu hmu priceLaw htH
        hint htH_pos hmu_pos H hm nA).symm
    refine Prod.ext hq (funext fun nA ↦ funext fun kPlus ↦ ?_)
    rw [alg2Step_snd]; dsimp only; rw [absStaCritPrice_def, hq]

end Proposition6AndAlgorithm2

end AbstractSTAHMDP

/-! ### Abel–Hershkowitz–Littman suboptimality bounds -/

section AbelHershkowitzLittman

/-- Product weighting extending `w : ServerAllocation κ Nserv → ℝ` constantly across discrete
arrival-price coordinates `Option κ × P`. -/
theorem isMDPStateWeight_prod {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
    {AbsAlloc : Type*} [DecidableEq AbsAlloc] {P : Type*} [Fintype P] [DecidableEq P]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
    (hw : IsMDPStateWeight ψ w) :
    IsMDPStateWeight (fun x : ServerAllocation κ Nserv × Option κ × P ↦ (ψ x.1, x.2))
      (fun x : ServerAllocation κ Nserv × Option κ × P ↦ w x.1) := by
  rw [isMDPStateWeight_iff]; refine ⟨fun x ↦ hw.nonneg x.1, fun ⟨nA, kp⟩ ↦ ?_⟩
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner (n : ServerAllocation κ Nserv) :
      ∑ y : Option κ × P, (if (ψ n, y) = (nA, kp) then w n else 0) =
        if ψ n = nA then w n else 0 := by
    simp only [Prod.mk.injEq]; by_cases hn : ψ n = nA <;> simp [hn]
  simp_rw [hinner, ← Finset.sum_filter]; exact hw.sum_eq_one nA

/-- Finite-horizon Abel–Hershkowitz–Littman suboptimality bound (,
`tex/methods_aggregation.tex:21-31`) for any finite discrete price space `P`, proved via
`ProbabilityTheory.fhOptValue_sub_liftedGreedy_const_le` and
`staFeasibleActions_eq_absFeasibleActions`. -/
theorem absFhOptValue_sub_liftedGreedy_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
    {AbsAlloc : Type*} [Fintype AbsAlloc] [DecidableEq AbsAlloc]
    {P : Type*} [Fintype P] [DecidableEq P]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
    (hw : IsMDPStateWeight ψ w)
    (havail : ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
      (ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv))
    (PKernel : ℕ → (ServerAllocation κ Nserv × Option κ × P) → AdmissionAction →
      PMF (ServerAllocation κ Nserv × Option κ × P))
    (rKernel : ℕ → (ServerAllocation κ Nserv × Option κ × P) → AdmissionAction → ℝ)
    (H : ℕ) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hQ_close : ∀ i < H, ∀ x₁ x₂ : ServerAllocation κ Nserv × Option κ × P,
      (ψ x₁.1, x₁.2) = (ψ x₂.1, x₂.2) → ∀ a ∈ staFeasibleActions x₁.1 x₁.2.1,
        |fhActionVal PKernel rKernel i (fhOptValue (fun _ x ↦ staFeasibleActions x.1 x.2.1)
            (fun _ x ↦ staFeasibleActions_nonempty x.1 x.2.1) PKernel rKernel 0 H (i + 1)) x₁ a -
          fhActionVal PKernel rKernel i (fhOptValue (fun _ x ↦ staFeasibleActions x.1 x.2.1)
            (fun _ x ↦ staFeasibleActions_nonempty x.1 x.2.1) PKernel rKernel 0 H (i + 1)) x₂ a| ≤
          ε₀)
    {πHat : ℕ → (AbsAlloc × Option κ × P) → AdmissionAction}
    (hπHat : IsFhGreedyPolicy (fun _ xHat ↦ absFeasibleActions ψ xHat.1 xHat.2.1)
      (fun _ xHat ↦ absFeasibleActions_nonempty ψ xHat.1 xHat.2.1)
      (fun k ↦ abstractStatePMF (fun x ↦ (ψ x.1, x.2)) (fun x ↦ w x.1)
        (isMDPStateWeight_prod ψ w hw) (PKernel k))
      (fun k ↦ abstractStateReward (fun x ↦ (ψ x.1, x.2)) (fun x ↦ w x.1) (rKernel k)) 0 H πHat)
    {i : ℕ} (hi : i ≤ H) (x : ServerAllocation κ Nserv × Option κ × P) :
    0 ≤ fhOptValue (fun _ s ↦ staFeasibleActions s.1 s.2.1)
          (fun _ s ↦ staFeasibleActions_nonempty s.1 s.2.1) PKernel rKernel 0 H i x -
        fhPolicyValue PKernel rKernel 0 H
          (liftAbstractFhPolicy (fun s ↦ (ψ s.1, s.2)) πHat) i x ∧
      fhOptValue (fun _ s ↦ staFeasibleActions s.1 s.2.1)
          (fun _ s ↦ staFeasibleActions_nonempty s.1 s.2.1) PKernel rKernel 0 H i x -
        fhPolicyValue PKernel rKernel 0 H
          (liftAbstractFhPolicy (fun s ↦ (ψ s.1, s.2)) πHat) i x ≤
        ((H - i : ℝ) * ((H - i : ℝ) + 1)) * ε₀ :=
  fhOptValue_sub_liftedGreedy_const_le
    (fun s : ServerAllocation κ Nserv × Option κ × P ↦ (ψ s.1, s.2))
    (fun s ↦ w s.1) (isMDPStateWeight_prod ψ w hw)
    (fun _ s ↦ staFeasibleActions s.1 s.2.1) (fun _ s ↦ staFeasibleActions_nonempty s.1 s.2.1)
    (fun _ sHat ↦ absFeasibleActions ψ sHat.1 sHat.2.1)
    (fun _ sHat ↦ absFeasibleActions_nonempty ψ sHat.1 sHat.2.1) PKernel rKernel H
    (fun _ _ s ↦ staFeasibleActions_eq_absFeasibleActions ψ havail s.1 s.2.1)
    hε₀ hQ_close hπHat hi x

/-- Lift an abstract hybrid STA-HMDP policy `absPol : ℕ → AbsAlloc → Option κ → ℝ →
AdmissionAction` to the ground STA-HMDP along `ψ : ServerAllocation κ Nserv → AbsAlloc`. -/
def liftAbstractThresholdPolicy {κ : Type*} [Fintype κ] {Nserv : ℕ} {AbsAlloc : Type*}
    (ψ : ServerAllocation κ Nserv → AbsAlloc)
    (absPol : ℕ → AbsAlloc → Option κ → ℝ → AdmissionAction)
    (i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) : AdmissionAction :=
  absPol i (ψ n) kPlus p

theorem liftAbstractThresholdPolicy_def {κ : Type*} [Fintype κ] {Nserv : ℕ} {AbsAlloc : Type*}
    (ψ : ServerAllocation κ Nserv → AbsAlloc)
    (absPol : ℕ → AbsAlloc → Option κ → ℝ → AdmissionAction) :
    liftAbstractThresholdPolicy ψ absPol = fun i n kPlus p ↦ absPol i (ψ n) kPlus p := by rfl

@[simp, grind =]
theorem liftAbstractThresholdPolicy_apply {κ : Type*} [Fintype κ] {Nserv : ℕ} {AbsAlloc : Type*}
    (ψ : ServerAllocation κ Nserv → AbsAlloc)
    (absPol : ℕ → AbsAlloc → Option κ → ℝ → AdmissionAction)
    (i : ℕ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    liftAbstractThresholdPolicy ψ absPol i n kPlus p = absPol i (ψ n) kPlus p := by rfl

theorem liftAbstractThresholdPolicy_absStaThresholdPolicy_isMeasurable
    {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
    {AbsAlloc : Type*} [Fintype AbsAlloc] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
    (hw : IsMDPStateWeight ψ w) (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH)
    (H i : ℕ) (n : ServerAllocation κ Nserv) (k : κ) :
    MeasurableSet {p : ℝ | liftAbstractThresholdPolicy ψ
      (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H) i n (some k) p = .accept} :=
  absStaThresholdPolicy_isMeasurable ψ w hw lam hlam mu hmu priceLaw htH H i (ψ n) k

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ c : ℝ} (ha : |a₁ - a₂| ≤ c) (hb : |b₁ - b₂| ≤ c) :
    |max a₁ b₁ - max a₂ b₂| ≤ c := by
  rw [abs_le] at ha hb ⊢
  have h1 : max a₂ b₂ ≤ max a₁ b₁ + c := max_le (by linarith [le_max_left a₁ b₁])
    (by linarith [le_max_right a₁ b₁])
  have h2 : max a₁ b₁ ≤ max a₂ b₂ + c := max_le (by linarith [le_max_left a₂ b₂])
    (by linarith [le_max_right a₂ b₂])
  exact ⟨by linarith, by linarith⟩

private lemma pmf_sum_mul_le {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ x, f x ≤ C) : ∑ x : α, (p x).toReal * f x ≤ C :=
  (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])

private lemma abs_pmf_sum_mul_le {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : |∑ x : α, (p x).toReal * f x| ≤ C := by
  refine abs_le.mpr ⟨?_, pmf_sum_mul_le p fun x ↦ (abs_le.mp (hf x)).2⟩
  have hneg := pmf_sum_mul_le p fun x ↦ (show -f x ≤ C by linarith [(abs_le.mp (hf x)).1])
  simp_rw [mul_neg, Finset.sum_neg_distrib] at hneg; linarith

private lemma abs_fiber_weighted_sum_sub_le {S Shat : Type*} [Fintype S] [DecidableEq Shat]
    (ψ : S → Shat) (w : S → ℝ) (hw : IsMDPStateWeight ψ w) (sHat : Shat) {f : S → ℝ} {a C : ℝ}
    (hf : ∀ s, ψ s = sHat → |f s - a| ≤ C) :
    |∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s * f s - a| ≤ C := by
  rw [show a = ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s = sHat), w s * a by
      rw [← Finset.sum_mul, hw.sum_eq_one sHat, one_mul], ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul, abs_of_nonneg (hw.nonneg _)]
  exact (Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
    (hf s (Finset.mem_filter.mp hs).2) (hw.nonneg s)).trans_eq
    (by rw [← Finset.sum_mul, hw.sum_eq_one sHat, one_mul])

private lemma staPolicyStepVal_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
    (mu : κ → ℝ) (tH : ℝ) (H i : ℕ)
    (d : ServerAllocation κ Nserv → Option κ → ℝ → AdmissionAction)
    {q₁ q₂ : ServerAllocation κ Nserv → ℝ} {C : ℝ} (hq : ∀ n, q₁ n - q₂ n ≤ C)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staPolicyStepVal mu tH H i d q₁ n kPlus p -
      staPolicyStepVal mu tH H i d q₂ n kPlus p ≤ C := by
  cases kPlus with
  | none => simpa using hq n
  | some k =>
    simp only [staPolicyStepVal_some]
    split_ifs <;> [linarith [hq (ServerAllocation.acceptAllocation n k)]; exact hq n]

private lemma abs_staQRej_acceptAllocation_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Nserv : ℕ} (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH)
    (hmu_pos : ∀ k, 0 < mu k) (H : ℕ) {ε : ℝ} {j : ℕ} (hj : j < H)
    {u n' : ServerAllocation κ Nserv}
    (hq : |staQRej lam hlam mu hmu priceLaw htH H j u -
      staQRej lam hlam mu hmu priceLaw htH H j n'| ≤ ε / 2)
    {k : κ} (hc : |critPrice lam hlam mu hmu priceLaw htH H j u (some k) -
      critPrice lam hlam mu hmu priceLaw htH H j n' (some k)| ≤ ε / 2) :
    |staQRej lam hlam mu hmu priceLaw htH H j (ServerAllocation.acceptAllocation u k) -
      staQRej lam hlam mu hmu priceLaw htH H j (ServerAllocation.acceptAllocation n' k)| ≤ ε := by
  have hfin_pos := finProb_pos hmu_pos (epochTime_lt_horizon htH_pos hj) k
  have hid (m : ServerAllocation κ Nserv) :
      staQRej lam hlam mu hmu priceLaw htH H j (ServerAllocation.acceptAllocation m k) =
        staQRej lam hlam mu hmu priceLaw htH H j m - finProb mu tH k (epochTime tH H j) *
          critPrice lam hlam mu hmu priceLaw htH H j m (some k) := by
    rw [critPrice_some_of_lt lam hlam mu hmu priceLaw htH H hj m k,
      mul_div_cancel₀ _ hfin_pos.ne']; ring
  rw [hid u, hid n']
  set q₁ := staQRej lam hlam mu hmu priceLaw htH H j u
  set q₂ := staQRej lam hlam mu hmu priceLaw htH H j n'
  set c₁ := critPrice lam hlam mu hmu priceLaw htH H j u (some k)
  set c₂ := critPrice lam hlam mu hmu priceLaw htH H j n' (some k)
  set f := finProb mu tH k (epochTime tH H j)
  rw [show (q₁ - f * c₁) - (q₂ - f * c₂) = (q₁ - q₂) + f * (c₂ - c₁) by ring]
  have hsum := abs_add_le (q₁ - q₂) (f * (c₂ - c₁))
  rw [abs_mul, abs_of_nonneg hfin_pos.le, abs_sub_comm c₂ c₁] at hsum
  linarith [mul_le_mul (finProb_le_one mu tH k (epochTime tH H j)) hc (abs_nonneg _) zero_le_one]

section ContinuousAHL

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
  {AbsAlloc : Type*} [Fintype AbsAlloc] [DecidableEq AbsAlloc]
  (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
  (hw : IsMDPStateWeight ψ w)
  (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
  (priceLaw : κ → Measure ℝ) {tH : ℝ} (htH : 0 ≤ tH)
  (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k) (H : ℕ) {ε : ℝ}
  (havail : ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
    (ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv))
  (hqRej : ∀ j < H, ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
    |staQRej lam hlam mu hmu priceLaw htH H j n₁ -
      staQRej lam hlam mu hmu priceLaw htH H j n₂| ≤ ε / 2)
  (hcp : ∀ j < H, ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ → ∀ k : κ,
    |critPrice lam hlam mu hmu priceLaw htH H j n₁ (some k) -
      critPrice lam hlam mu hmu priceLaw htH H j n₂ (some k)| ≤ ε / 2)

include htH_pos hmu_pos hqRej hcp in
private lemma abs_accept_fiber_sub_le {j : ℕ} (hj : j < H) {D : ℝ}
    (hD : ∀ m : ServerAllocation κ Nserv,
      |absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H j (ψ m) -
        staQRej lam hlam mu hmu priceLaw htH H j m| ≤ D)
    (n : ServerAllocation κ Nserv) (k : κ) :
    |∑ u ∈ Finset.univ.filter (fun u ↦ ψ u = ψ n),
        w u * absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H j
          (ψ (ServerAllocation.acceptAllocation u k)) -
      staQRej lam hlam mu hmu priceLaw htH H j (ServerAllocation.acceptAllocation n k)| ≤
      D + ε := by
  refine abs_fiber_weighted_sum_sub_le ψ w hw (ψ n) fun u hu ↦
    (abs_sub_le _ (staQRej lam hlam mu hmu priceLaw htH H j
      (ServerAllocation.acceptAllocation u k)) _).trans (add_le_add
        (hD (ServerAllocation.acceptAllocation u k)) (abs_staQRej_acceptAllocation_sub_le lam hlam
          mu hmu priceLaw htH htH_pos hmu_pos H hj (hqRej j hj u n hu) (hcp j hj u n hu k)))

include htH_pos hmu_pos havail hqRej hcp in
private lemma abs_absStaQRej_sub_staQRej_le [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {j : ℕ} (hj : j ≤ H) (n : ServerAllocation κ Nserv) :
    |absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H j (ψ n) -
      staQRej lam hlam mu hmu priceLaw htH H j n| ≤ ((H - j : ℕ) : ℝ) * (3 / 2 * ε) := by
  refine nat_le_backward_ind_abs (P := fun t ↦ ∀ n,
    |absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H t (ψ n) -
      staQRej lam hlam mu hmu priceLaw htH H t n| ≤ ((H - t : ℕ) : ℝ) * (3 / 2 * ε))
    H (fun n ↦ by simp) (fun t ht ih n ↦ ?_) hj n
  have hε : 0 ≤ ε := by have := hqRej t ht n n rfl; rw [sub_self, abs_zero] at this; linarith
  let B : ℝ := ((H - (t + 1) : ℕ) : ℝ) * (3 / 2 * ε)
  have hB_nn : 0 ≤ B := by positivity
  let absExp : ServerAllocation κ Nserv → ℝ := fun m ↦ ∑ n' : ServerAllocation κ Nserv,
    (departurePMF mu hmu (div_nonneg htH (Nat.cast_nonneg H)) m n').toReal * ∑ kPlus' : Option κ,
      (arrivalOptionPMF lam hlam (div_nonneg htH (Nat.cast_nonneg H))
        (epochTime tH H t) kPlus').toReal * ∫ p', absStaOptVal ψ w hw lam hlam mu hmu priceLaw
        htH H (t + 1) (ψ n') kPlus' p' ∂(priceMeasure priceLaw kPlus')
  rw [absStaQRej_eq ψ w hw lam hlam mu hmu priceLaw htH H ht, absStaOneStepExpect_apply,
    absDeparturePMF_toReal_sum_mul]
  change |∑ m ∈ Finset.univ.filter (fun m ↦ ψ m = ψ n), w m * absExp m -
      staQRej lam hlam mu hmu priceLaw htH H t n| ≤ _
  refine (abs_fiber_weighted_sum_sub_le ψ w hw (ψ n) (C := B + 3 / 2 * ε)
    fun m hm ↦ ?_).trans_eq ?_
  · rw [show absExp m - staQRej lam hlam mu hmu priceLaw htH H t n =
      (absExp m - staQRej lam hlam mu hmu priceLaw htH H t m) +
        (staQRej lam hlam mu hmu priceLaw htH H t m -
          staQRej lam hlam mu hmu priceLaw htH H t n) by ring]
    have hstep1 : |absExp m - staQRej lam hlam mu hmu priceLaw htH H t m| ≤ B + ε := by
      dsimp only [absExp]
      rw [staQRej_eq lam hlam mu hmu priceLaw htH H ht m, staOneStepExpect_apply,
        ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
      refine abs_pmf_sum_mul_le _ fun n' ↦ ?_
      rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
      refine abs_pmf_sum_mul_le _ fun kPlus' ↦ ?_
      have hi₁ := integrable_absStaOptVal ψ w hw lam hlam mu hmu priceLaw htH hint H (t + 1)
        (ψ n') kPlus'
      have hi₂ := integrable_staOptVal lam hlam mu hmu priceLaw hint htH H (t + 1) n' kPlus'
      rw [← integral_sub hi₁ hi₂]
      by_cases ht1 : t + 1 < H
      · refine abs_integral_le_integral_abs.trans ((integral_mono (hi₁.sub hi₂).abs
          (integrable_const (B + ε)) fun p' ↦ ?_).trans_eq (by simp))
        dsimp only [Pi.sub_apply, B]
        cases kPlus' with
        | none => simp only [absStaOptVal_none, staOptVal_none]; linarith [ih n']
        | some k =>
          rw [absStaOptVal_step ψ w hw lam hlam mu hmu priceLaw htH H ht1,
            absStaBellmanIntegrand_some, staOptVal_step lam hlam mu hmu priceLaw htH H ht1,
            staBellmanIntegrand_some]
          have hacc := absCanAccept_psi_iff ψ havail n'
          by_cases hn : ServerAllocation.totalBusy n' < Nserv
          · simp only [hacc.mpr hn, hn, ↓reduceIte]
            refine abs_max_sub_max_le (by linarith [ih n']) ?_
            simpa [add_sub_add_left_eq_sub] using abs_accept_fiber_sub_le ψ w hw lam hlam mu hmu
              priceLaw htH htH_pos hmu_pos H hqRej hcp ht1 ih n' k
          · simp only [mt hacc.mp hn, hn, ↓reduceIte]; linarith [ih n']
      · simp [show t + 1 = H by omega, add_nonneg hB_nn hε]
    exact (abs_add_le _ _).trans (by linarith [hqRej t ht m n hm])
  · have hsub : (H - t : ℕ) = (H - (t + 1) : ℕ) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]; dsimp only [B]; ring

include htH_pos hmu_pos havail hqRej hcp in
private lemma liftedAbstractGreedy_step_gap_le [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {j : ℕ} (hj : j < H)
    (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    staBellmanIntegrand mu tH H j (staQRej lam hlam mu hmu priceLaw htH H j) n kPlus p -
        staPolicyStepVal mu tH H j (liftAbstractThresholdPolicy ψ
            (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H) j)
          (staQRej lam hlam mu hmu priceLaw htH H j) n kPlus p ≤ 4 * ((H - j : ℕ) : ℝ) * ε := by
  have hε : 0 ≤ ε := by have := hqRej j hj n n rfl; rw [sub_self, abs_zero] at this; linarith
  have hHj : (1 : ℝ) ≤ ((H - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ H - j)
  have hnn : 0 ≤ 4 * ((H - j : ℕ) : ℝ) * ε := by positivity
  cases kPlus with
  | none => simp only [staBellmanIntegrand_none, staPolicyStepVal_none, sub_self]; exact hnn
  | some k =>
    simp only [staBellmanIntegrand_some, staPolicyStepVal_some, liftAbstractThresholdPolicy_apply]
    by_cases hn : ServerAllocation.totalBusy n < Nserv
    · have hnA := (absCanAccept_psi_iff ψ havail n).mpr hn; simp only [hn, and_true, ↓reduceIte]
      have hD : ∀ m, |absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H j (ψ m) -
          staQRej lam hlam mu hmu priceLaw htH H j m| ≤ ((H - j : ℕ) : ℝ) * (3 / 2 * ε) :=
        fun m ↦ abs_absStaQRej_sub_staQRej_le ψ w hw lam hlam mu hmu priceLaw htH htH_pos hmu_pos
          H havail hqRej hcp hint hj.le m
      have hR := abs_le.mp (hD n)
      have hfib := abs_le.mp (abs_accept_fiber_sub_le ψ w hw lam hlam mu hmu priceLaw htH htH_pos
        hmu_pos H hqRej hcp hj hD n k)
      have hiff := absStaQAcc_ge_absStaQRej_iff ψ w hw lam hlam mu hmu priceLaw htH htH_pos
        hmu_pos H hj hnA k p
      have hqacc := absStaQAcc_some ψ w hw lam hlam mu hmu priceLaw htH H hj hnA k p
      by_cases hp : absStaCritPrice ψ w hw lam hlam mu hmu priceLaw htH H j (ψ n) (some k) ≤ p
      · have hqle := hiff.mpr hp; rw [hqacc] at hqle
        rw [absStaThresholdPolicy_def]; simp only [hj, hnA, hp, ↓reduceIte, and_self]
        exact sub_le_iff_le_add.mpr (max_le (by nlinarith [hR.1, hR.2, hfib.1, hfib.2, hqle])
          (le_add_of_nonneg_left hnn))
      · have hqlt : absStaQAcc ψ w hw lam hlam mu hmu priceLaw htH H j (ψ n) (some k) p ≤
            absStaQRej ψ w hw lam hlam mu hmu priceLaw htH H j (ψ n) :=
          (not_le.mp (mt hiff.mp hp)).le
        rw [hqacc] at hqlt; rw [absStaThresholdPolicy_def]
        simp only [hj, hnA, hp, ↓reduceIte, and_false]
        rw [ite_eq_right_iff.mpr fun h ↦ by cases h]
        exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left hnn)
          (by nlinarith [hR.1, hR.2, hfib.1, hfib.2, hqlt]))
    · simp only [hn, and_false, ↓reduceIte, sub_self]; exact hnn

include htH_pos hmu_pos havail hqRej hcp in
private lemma staQRej_sub_staPolicyQRej_le [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {j : ℕ} (hj : j ≤ H)
    (n : ServerAllocation κ Nserv) :
    staQRej lam hlam mu hmu priceLaw htH H j n - staPolicyQRej lam hlam mu hmu priceLaw htH H
        (liftAbstractThresholdPolicy ψ
          (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H)) j n ≤
      ∑ t ∈ Finset.Ico (j + 1) H, 4 * ((H - t : ℕ) : ℝ) * ε := by
  let πGA := liftAbstractThresholdPolicy ψ
    (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H)
  have hmeas := liftAbstractThresholdPolicy_absStaThresholdPolicy_isMeasurable ψ w hw lam hlam mu
    hmu priceLaw htH H
  refine nat_le_backward_ind_abs (P := fun j ↦ ∀ n, staQRej lam hlam mu hmu priceLaw htH H j n -
      staPolicyQRej lam hlam mu hmu priceLaw htH H πGA j n ≤
      ∑ t ∈ Finset.Ico (j + 1) H, 4 * ((H - t : ℕ) : ℝ) * ε)
    H (fun n ↦ by simp [staPolicyQRej_of_le]) (fun j hj ih n ↦ ?_) hj n
  rw [staQRej_step lam hlam mu hmu priceLaw htH H hj,
    staPolicyQRej_step lam hlam mu hmu priceLaw htH H πGA hj,
    staOneStepExpect_apply, staOneStepExpect_apply, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]; refine pmf_sum_mul_le _ fun n' ↦ ?_
  rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]; refine pmf_sum_mul_le _ fun kPlus' ↦ ?_
  by_cases hj1 : j + 1 < H
  · have hi₁ := integrable_staBellmanIntegrand mu tH H (j + 1)
      (staQRej lam hlam mu hmu priceLaw htH H (j + 1)) n' kPlus'
      (integrable_id_priceMeasure priceLaw hint kPlus')
    have hi₂ := integrable_staPolicyStepVal mu tH H (j + 1) (πGA (j + 1)) (hmeas (j + 1))
      (staPolicyQRej lam hlam mu hmu priceLaw htH H πGA (j + 1)) n' kPlus'
      (integrable_id_priceMeasure priceLaw hint kPlus')
    let C : ℝ := 4 * ((H - (j + 1) : ℕ) : ℝ) * ε +
      ∑ t ∈ Finset.Ico (j + 1 + 1) H, 4 * ((H - t : ℕ) : ℝ) * ε
    rw [← integral_sub hi₁ hi₂, Finset.sum_eq_sum_Ico_succ_bot hj1]
    refine (integral_mono (hi₁.sub hi₂) (integrable_const C) fun p' ↦ by
      dsimp only [Pi.sub_apply, C]
      linarith [liftedAbstractGreedy_step_gap_le ψ w hw lam hlam mu hmu priceLaw htH htH_pos
          hmu_pos H havail hqRej hcp hint hj1 n' kPlus' p',
        staPolicyStepVal_sub_le mu tH H (j + 1) (πGA (j + 1)) ih n' kPlus' p']).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  · obtain ⟨heq, hH⟩ : j + 1 = H ∧ 0 < H := by omega
    rw [heq, Finset.Ico_self, Finset.sum_empty]
    cases kPlus' with
    | none => simp [staQRej_terminal, staPolicyQRej_of_le _ _ _ _ _ _ _ _ le_rfl]
    | some k =>
      simp [staQRej_terminal, staPolicyQRej_of_le _ _ _ _ _ _ _ _ le_rfl, epochTime_horizon hH]

end ContinuousAHL

/-- Continuous-price hybrid STA-HMDP Abel–Hershkowitz–Littman suboptimality bound
(, `tex/methods_aggregation.tex:21-31`): lifting the optimal abstract
threshold policy `absStaThresholdPolicy` to the ground STA-HMDP via
`liftAbstractThresholdPolicy` incurs at most `2 * (H - i) * (H - i + 1) * ε` suboptimality
whenever `staQRej` and `critPrice` vary by at most `ε / 2` on `ψ`-fibers and `havail` holds. -/
theorem staOptVal_sub_liftedAbstractGreedy_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Nserv : ℕ} {AbsAlloc : Type*} [Fintype AbsAlloc] [DecidableEq AbsAlloc]
    (ψ : ServerAllocation κ Nserv → AbsAlloc) (w : ServerAllocation κ Nserv → ℝ)
    (hw : IsMDPStateWeight ψ w)
    (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (htH_pos : 0 < tH) (hmu_pos : ∀ k, 0 < mu k) (H : ℕ) {ε : ℝ}
    (havail : ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
      (ServerAllocation.totalBusy n₁ < Nserv ↔ ServerAllocation.totalBusy n₂ < Nserv))
    (hqRej : ∀ j < H, ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ →
      |staQRej lam hlam mu hmu priceLaw htH H j n₁ -
        staQRej lam hlam mu hmu priceLaw htH H j n₂| ≤ ε / 2)
    (hcp : ∀ j < H, ∀ n₁ n₂ : ServerAllocation κ Nserv, ψ n₁ = ψ n₂ → ∀ k : κ,
      |critPrice lam hlam mu hmu priceLaw htH H j n₁ (some k) -
        critPrice lam hlam mu hmu priceLaw htH H j n₂ (some k)| ≤ ε / 2)
    {i : ℕ} (hi : i ≤ H) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    0 ≤ staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p -
        staPolicyVal lam hlam mu hmu priceLaw htH H (liftAbstractThresholdPolicy ψ
          (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H)) i n kPlus p ∧
      staOptVal lam hlam mu hmu priceLaw htH H i n kPlus p -
        staPolicyVal lam hlam mu hmu priceLaw htH H (liftAbstractThresholdPolicy ψ
          (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H)) i n kPlus p ≤
        2 * ((H - i : ℝ) * ((H - i : ℝ) + 1)) * ε := by
  let πGA := liftAbstractThresholdPolicy ψ
    (absStaThresholdPolicy ψ w hw lam hlam mu hmu priceLaw htH H)
  have hmeas := liftAbstractThresholdPolicy_absStaThresholdPolicy_isMeasurable ψ w hw lam hlam mu
    hmu priceLaw htH H
  refine ⟨sub_nonneg.mpr (staPolicyVal_le_staOptVal lam hlam mu hmu priceLaw hint htH H πGA
    hmeas i n kPlus p), ?_⟩
  by_cases hilt : i < H
  · rw [staOptVal_step lam hlam mu hmu priceLaw htH H hilt,
      staPolicyVal_step lam hlam mu hmu priceLaw htH H πGA hilt]
    have hsum : ∑ t ∈ Finset.Ico i H, 4 * ((H - t : ℕ) : ℝ) * ε =
        2 * ((H - i : ℝ) * ((H - i : ℝ) + 1)) * ε := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, show (4 : ℝ) = 2 * 2 by norm_num,
        mul_assoc (2 : ℝ) 2, two_mul_sum_Ico_sub_eq_abs i H hi]
    rw [← hsum, Finset.sum_eq_sum_Ico_succ_bot hilt]
    linarith [liftedAbstractGreedy_step_gap_le ψ w hw lam hlam mu hmu priceLaw htH htH_pos
        hmu_pos H havail hqRej hcp hint hilt n kPlus p,
      staPolicyStepVal_sub_le mu tH H i (πGA i) (staQRej_sub_staPolicyQRej_le ψ w hw lam hlam mu
        hmu priceLaw htH htH_pos hmu_pos H havail hqRej hcp hint hi) n kPlus p]
  · rw [show i = H by omega, staOptVal_terminal,
      staPolicyVal_of_le lam hlam mu hmu priceLaw htH H πGA le_rfl]; simp

end AbelHershkowitzLittman

end Papers.arxiv_2203_08019

end
