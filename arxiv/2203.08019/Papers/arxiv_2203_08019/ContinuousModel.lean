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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous-Time HJB Model, Lemma 1, and Duhamel Formula (`arXiv:2203.08019v1`)

This module formalizes the continuous-time problem formulation,
Hamilton-Jacobi-Bellman drift operator, global existence and uniqueness of the continuous-time
optimal rejection value function `contQRej` via Picard iteration and Grönwall's inequality,
critical price `contCritPrice`, optimal value `contOptVal`,
piecewise-linear value representation, and the exact Kolmogorov/Duhamel
departure-semigroup identity for `arXiv:2203.08019v1`.

## Main declarations

* `Papers.arxiv_2203_08019.contRemoveOne`: single-class busy-server decrement preserving the
  capacity constraint `sum_le`.
* `Papers.arxiv_2203_08019.contArrivalBonus`, `Papers.arxiv_2203_08019.contArrivalDrift`,
  `Papers.arxiv_2203_08019.contHJBDrift`: continuous-time HJB generator drift and its
  identification with `finProb * meanShortage` (`contArrivalBonus_eq_finProb_mul_meanShortage`).
* `Papers.arxiv_2203_08019.contQRej`: unique continuous-time rejection value function solving
  the terminal-value HJB integral equation (`contQRej_eq_integral`, `contQRej_unique`), with
  nonnegativity (`contQRej_nonneg`) and Lipschitz continuity (`contQRej_norm_le_and_lipschitz`).
* `Papers.arxiv_2203_08019.contCritPrice`, `Papers.arxiv_2203_08019.contOptVal`,
  `Papers.arxiv_2203_08019.contOptVal_eq_piecewiseLinear`: continuous-time critical price and
  repaired Lemma 1 with full-buffer guard `totalBusy n < Nserv`.
* `Papers.arxiv_2203_08019.hasDerivAt_sum_departure_mul`,
  `Papers.arxiv_2203_08019.contQRej_duhamel`: Kolmogorov differential identity for the
  multiclass binomial departure kernel and the exact Duhamel equation on `[a, b] ⊆ [0, tH]`.

## Source correspondence

*  (`tex/problem_description.tex:2-6`),
  ,  (`tex/proof_prop4.tex:6-34`):
  continuous-time value functions and HJB optimality equations.

## Formalization Notes

Lemma 1 (, `tex/proof_prop4.tex:10-22`) omits the free-server guard
`ServerAllocation.totalBusy n < Nserv`; `contOptVal` and `contOptVal_eq_piecewiseLinear` include
the explicit capacity guard matching Proposition 1.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2203_08019

/-! ### Departure decrement, arrival bonus, and continuous-time HJB drift -/

section ArrivalBonus

variable {κ : Type*}

/-- Expected instantaneous acceptance surplus for class `k` at time `t` given acceptance and
rejection continuation values `qAcc` and `qRej`. -/
def contArrivalBonus (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ) (k : κ)
    (t qAcc qRej : ℝ) : ℝ :=
  ∫ p, max (p * finProb mu tH k t + qAcc - qRej) 0 ∂(priceLaw k)

theorem contArrivalBonus_def (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ) (k : κ) :
    contArrivalBonus mu priceLaw tH k = fun t qAcc qRej ↦
      ∫ p, max (p * finProb mu tH k t + qAcc - qRej) 0 ∂(priceLaw k) := by rfl

@[simp, grind =]
theorem contArrivalBonus_apply (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ) (k : κ)
    (t qAcc qRej : ℝ) :
    contArrivalBonus mu priceLaw tH k t qAcc qRej =
      ∫ p, max (p * finProb mu tH k t + qAcc - qRej) 0 ∂(priceLaw k) := by rfl

theorem contArrivalBonus_nonneg (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ) (k : κ)
    (t qAcc qRej : ℝ) :
    0 ≤ contArrivalBonus mu priceLaw tH k t qAcc qRej :=
  integral_nonneg fun _ ↦ le_max_right _ _

theorem contArrivalBonus_terminal_zero (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ)
    (k : κ) : contArrivalBonus mu priceLaw tH k tH 0 0 = 0 := by
  simp [contArrivalBonus_apply]

theorem integrable_contArrivalBonus_integrand (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (hint : ∀ j, Integrable id (priceLaw j)) [∀ j, IsFiniteMeasure (priceLaw j)]
    (tH : ℝ) (k : κ) (t qAcc qRej : ℝ) :
    Integrable (fun p : ℝ ↦ max (p * finProb mu tH k t + qAcc - qRej) 0) (priceLaw k) := by
  have h1 : Integrable (fun p : ℝ ↦ p * finProb mu tH k t + (qAcc - qRej)) (priceLaw k) :=
    ((hint k).mul_const _).add (integrable_const _)
  have h2 : (fun p : ℝ ↦ max (p * finProb mu tH k t + qAcc - qRej) 0) =
      fun p : ℝ ↦ max (p * finProb mu tH k t + (qAcc - qRej)) 0 := by ext p; ring_nf
  rw [h2]; exact h1.sup (integrable_const 0)

/-- Exact identification of `contArrivalBonus` with `finProb * meanShortage` for `t < tH`. -/
theorem contArrivalBonus_eq_finProb_mul_meanShortage {mu : κ → ℝ} (hmu : ∀ j, 0 < mu j)
    (priceLaw : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (priceLaw j)]
    (hint : ∀ j, Integrable id (priceLaw j)) {tH t : ℝ} (ht : t < tH) (k : κ)
    (qAcc qRej : ℝ) :
    contArrivalBonus mu priceLaw tH k t qAcc qRej =
      finProb mu tH k t * meanShortage (priceLaw k) ((qRej - qAcc) / finProb mu tH k t) := by
  have hfin : 0 < finProb mu tH k t := finProb_pos hmu ht k
  have hfun : (fun p : ℝ ↦ max (p * finProb mu tH k t + qAcc - qRej) 0) =
      fun p : ℝ ↦ finProb mu tH k t * callPayoff ((qRej - qAcc) / finProb mu tH k t) p := by
    ext p
    rw [callPayoff_apply, mul_max_of_nonneg _ _ hfin.le, mul_sub,
      mul_div_cancel₀ _ hfin.ne', mul_zero]
    ring_nf
  rw [contArrivalBonus_apply, hfun, integral_const_mul, ← callPriceMeasure_apply,
    ← meanShortage_eq_callPriceMeasure (hint k)]

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rw [abs_le]
  constructor <;>
    · simp only [max_def]; split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

theorem abs_contArrivalBonus_sub_le (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    (tH : ℝ) (k : κ) (t₁ t₂ a₁ a₂ r₁ r₂ : ℝ) :
    |contArrivalBonus mu priceLaw tH k t₁ a₁ r₁ -
        contArrivalBonus mu priceLaw tH k t₂ a₂ r₂| ≤
      (∫ p : ℝ, |p| ∂(priceLaw k)) * |finProb mu tH k t₁ - finProb mu tH k t₂| +
        |a₁ - a₂| + |r₁ - r₂| := by
  have hi₁ := integrable_contArrivalBonus_integrand mu priceLaw hint tH k t₁ a₁ r₁
  have hi₂ := integrable_contArrivalBonus_integrand mu priceLaw hint tH k t₂ a₂ r₂
  have habs : Integrable (fun p : ℝ ↦ |p|) (priceLaw k) := (hint k).abs
  let d : ℝ := |finProb mu tH k t₁ - finProb mu tH k t₂|
  have hb : Integrable (fun p : ℝ ↦ |p| * d + (|a₁ - a₂| + |r₁ - r₂|)) (priceLaw k) :=
    (habs.mul_const d).add (integrable_const _)
  rw [contArrivalBonus_apply, contArrivalBonus_apply, ← integral_sub hi₁ hi₂]
  calc |∫ p, (max (p * finProb mu tH k t₁ + a₁ - r₁) 0 -
          max (p * finProb mu tH k t₂ + a₂ - r₂) 0) ∂(priceLaw k)|
      ≤ ∫ p, |max (p * finProb mu tH k t₁ + a₁ - r₁) 0 -
          max (p * finProb mu tH k t₂ + a₂ - r₂) 0| ∂(priceLaw k) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p, (|p| * d + (|a₁ - a₂| + |r₁ - r₂|)) ∂(priceLaw k) :=
        integral_mono (hi₁.sub hi₂).abs hb fun p ↦ by
          have hre : (p * finProb mu tH k t₁ + a₁ - r₁) - (p * finProb mu tH k t₂ + a₂ - r₂) =
              p * (finProb mu tH k t₁ - finProb mu tH k t₂) + ((a₁ - a₂) - (r₁ - r₂)) := by ring
          have ha := abs_add_le (p * (finProb mu tH k t₁ - finProb mu tH k t₂))
            ((a₁ - a₂) - (r₁ - r₂))
          have hb' := abs_sub (a₁ - a₂) (r₁ - r₂)
          rw [abs_mul] at ha
          exact (abs_max_zero_sub_le _ _).trans (by rw [hre]; linarith)
    _ = (∫ p : ℝ, |p| ∂(priceLaw k)) * d + |a₁ - a₂| + |r₁ - r₂| := by
        rw [integral_add (habs.mul_const d) (integrable_const _),
          integral_mul_const d (fun p : ℝ ↦ |p|), integral_const, probReal_univ, one_smul]
        ring

theorem contArrivalBonus_le_abs_integral (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    (tH : ℝ) (k : κ) (t qAcc qRej : ℝ) :
    contArrivalBonus mu priceLaw tH k t qAcc qRej ≤
      (∫ p : ℝ, |p| ∂(priceLaw k)) * |finProb mu tH k t| + |qAcc - qRej| := by
  have hi := integrable_contArrivalBonus_integrand mu priceLaw hint tH k t qAcc qRej
  have habs : Integrable (fun p : ℝ ↦ |p|) (priceLaw k) := (hint k).abs
  have hb : Integrable (fun p : ℝ ↦ |p| * |finProb mu tH k t| + |qAcc - qRej|) (priceLaw k) :=
    (habs.mul_const _).add (integrable_const _)
  rw [contArrivalBonus_apply]
  calc ∫ p, max (p * finProb mu tH k t + qAcc - qRej) 0 ∂(priceLaw k)
      ≤ ∫ p, (|p| * |finProb mu tH k t| + |qAcc - qRej|) ∂(priceLaw k) :=
        integral_mono hi hb fun p ↦ max_le (by
          rw [show p * finProb mu tH k t + qAcc - qRej =
            p * finProb mu tH k t + (qAcc - qRej) by ring]
          exact (le_abs_self _).trans ((abs_add_le _ _).trans_eq (by rw [abs_mul])))
          (by positivity)
    _ = (∫ p : ℝ, |p| ∂(priceLaw k)) * |finProb mu tH k t| + |qAcc - qRej| := by
        rw [integral_add (habs.mul_const _) (integrable_const _),
          integral_mul_const |finProb mu tH k t| (fun p : ℝ ↦ |p|), integral_const,
          probReal_univ, one_smul]

end ArrivalBonus

section HJBDrift

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Decrement the busy-server count for class `k` by `1` (clamped at `0`), preserving the
capacity constraint `sum_le`. -/
def contRemoveOne (n : ServerAllocation κ Nserv) (k : κ) : ServerAllocation κ Nserv :=
  ⟨fun j ↦ if j = k then n.counts j - 1 else n.counts j, by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans n.sum_le
    split_ifs <;> omega⟩

theorem contRemoveOne_def (n : ServerAllocation κ Nserv) (k : κ) :
    contRemoveOne n k =
      ⟨fun j ↦ if j = k then n.counts j - 1 else n.counts j, by
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans n.sum_le
        split_ifs <;> omega⟩ := by rfl

@[simp, grind =]
theorem contRemoveOne_counts (n : ServerAllocation κ Nserv) (k j : κ) :
    (contRemoveOne n k).counts j = if j = k then n.counts j - 1 else n.counts j := by rfl

theorem totalBusy_contRemoveOne_of_pos {n : ServerAllocation κ Nserv} {k : κ}
    (hk : 0 < n.counts k) :
    ServerAllocation.totalBusy (contRemoveOne n k) + 1 = ServerAllocation.totalBusy n := by
  simp only [ServerAllocation.totalBusy_def, contRemoveOne_counts]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = k then n.counts j - 1 else n.counts j)
      (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ n.counts (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase k, (if j = k then n.counts j - 1 else n.counts j) =
      ∑ j ∈ Finset.univ.erase k, n.counts j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [hrest]; omega

theorem totalBusy_contRemoveOne_lt_Nserv {n : ServerAllocation κ Nserv} {k : κ}
    (hk : 0 < n.counts k) :
    ServerAllocation.totalBusy (contRemoveOne n k) < Nserv := by
  have h1 := totalBusy_contRemoveOne_of_pos hk
  have h2 := n.totalBusy_le
  omega

theorem acceptAllocation_contRemoveOne_of_pos {n : ServerAllocation κ Nserv} {k : κ}
    (hk : 0 < n.counts k) :
    ServerAllocation.acceptAllocation (contRemoveOne n k) k = n := by
  ext j
  rw [ServerAllocation.acceptAllocation_counts_of_lt (totalBusy_contRemoveOne_lt_Nserv hk),
    contRemoveOne_counts]
  split_ifs with h <;> [subst h; rfl]; omega

theorem contRemoveOne_acceptAllocation_of_lt {n : ServerAllocation κ Nserv}
    (hn : ServerAllocation.totalBusy n < Nserv) (k : κ) :
    contRemoveOne (ServerAllocation.acceptAllocation n k) k = n := by
  ext j
  rw [contRemoveOne_counts, ServerAllocation.acceptAllocation_counts_of_lt hn]
  split_ifs <;> omega

/-- Arrival component of the continuous-time HJB generator drift at state `n`. -/
def contArrivalDrift (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ)
    (t : ℝ) (v : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) : ℝ :=
  if ServerAllocation.totalBusy n < Nserv then
    ∑ k : κ, lam k t *
      contArrivalBonus mu priceLaw tH k t (v (ServerAllocation.acceptAllocation n k)) (v n)
  else 0

theorem contArrivalDrift_def (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (tH : ℝ) (t : ℝ) (v : ServerAllocation κ Nserv → ℝ) :
    contArrivalDrift lam mu priceLaw tH t v = fun n ↦
      if ServerAllocation.totalBusy n < Nserv then
        ∑ k : κ, lam k t *
          contArrivalBonus mu priceLaw tH k t (v (ServerAllocation.acceptAllocation n k)) (v n)
      else 0 := by rfl

@[simp, grind =]
theorem contArrivalDrift_apply (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (tH : ℝ) (t : ℝ) (v : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) :
    contArrivalDrift lam mu priceLaw tH t v n =
      if ServerAllocation.totalBusy n < Nserv then
        ∑ k : κ, lam k t *
          contArrivalBonus mu priceLaw tH k t (v (ServerAllocation.acceptAllocation n k)) (v n)
      else 0 := by rfl

theorem contArrivalDrift_nonneg {lam : κ → ℝ → ℝ} (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH t : ℝ)
    (v : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) :
    0 ≤ contArrivalDrift lam mu priceLaw tH t v n := by
  rw [contArrivalDrift_apply]
  split_ifs
  · exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hlam k t) (contArrivalBonus_nonneg _ _ _ _ _ _ _)
  · exact le_rfl

/-- Full continuous-time HJB generator drift `F(t, v)(n) = L_dep v(n) + contArrivalDrift(t, v)(n)`
appearing in `-\partial_t \overline{Q}_{rej}(t, n) = F(t, \overline{Q}_{rej}(t))(n)`. -/
def contHJBDrift (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ)
    (t : ℝ) (v : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) : ℝ :=
  (∑ k : κ, (n.counts k : ℝ) * mu k * (v (contRemoveOne n k) - v n)) +
    contArrivalDrift lam mu priceLaw tH t v n

theorem contHJBDrift_def (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ)
    (t : ℝ) (v : ServerAllocation κ Nserv → ℝ) :
    contHJBDrift lam mu priceLaw tH t v = fun n ↦
      (∑ k : κ, (n.counts k : ℝ) * mu k * (v (contRemoveOne n k) - v n)) +
        contArrivalDrift lam mu priceLaw tH t v n := by rfl

@[simp, grind =]
theorem contHJBDrift_apply (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ)
    (t : ℝ) (v : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) :
    contHJBDrift lam mu priceLaw tH t v n =
      (∑ k : κ, (n.counts k : ℝ) * mu k * (v (contRemoveOne n k) - v n)) +
        contArrivalDrift lam mu priceLaw tH t v n := by rfl

theorem norm_contHJBDrift_sub_le (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    (tH t : ℝ) {M_lam : κ → ℝ} (hM : ∀ k, |lam k t| ≤ M_lam k)
    (v₁ v₂ : ServerAllocation κ Nserv → ℝ) :
    ‖contHJBDrift lam mu priceLaw tH t v₁ - contHJBDrift lam mu priceLaw tH t v₂‖ ≤
      (2 * ∑ k : κ, ((Nserv : ℝ) * |mu k| + M_lam k)) * ‖v₁ - v₂‖ := by
  have hM_nn : ∀ k, 0 ≤ M_lam k := fun k ↦ (abs_nonneg _).trans (hM k)
  have hC_nn : 0 ≤ (2 * ∑ k : κ, ((Nserv : ℝ) * |mu k| + M_lam k)) * ‖v₁ - v₂‖ :=
    mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ by
      have := hM_nn k; positivity)) (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hC_nn]
  intro n
  rw [Pi.sub_apply, Real.norm_eq_abs, contHJBDrift_apply, contHJBDrift_apply]
  have h1 : |∑ k : κ, (n.counts k : ℝ) * mu k * (v₁ (contRemoveOne n k) - v₁ n) -
        ∑ k : κ, (n.counts k : ℝ) * mu k * (v₂ (contRemoveOne n k) - v₂ n)| ≤
      ∑ k : κ, (Nserv : ℝ) * |mu k| * (2 * ‖v₁ - v₂‖) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hcnt : (n.counts k : ℝ) ≤ Nserv := by
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans
        n.sum_le
    have ha := norm_le_pi_norm (v₁ - v₂) (contRemoveOne n k)
    have hb := norm_le_pi_norm (v₁ - v₂) n
    rw [Pi.sub_apply, Real.norm_eq_abs] at ha hb
    have hdiff : |(v₁ (contRemoveOne n k) - v₂ (contRemoveOne n k)) - (v₁ n - v₂ n)| ≤
        2 * ‖v₁ - v₂‖ := by
      linarith [abs_sub (v₁ (contRemoveOne n k) - v₂ (contRemoveOne n k)) (v₁ n - v₂ n)]
    have hre : (n.counts k : ℝ) * mu k * (v₁ (contRemoveOne n k) - v₁ n) -
        (n.counts k : ℝ) * mu k * (v₂ (contRemoveOne n k) - v₂ n) =
        (n.counts k : ℝ) * mu k *
          ((v₁ (contRemoveOne n k) - v₂ (contRemoveOne n k)) - (v₁ n - v₂ n)) := by ring
    rw [hre, abs_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcnt (abs_nonneg _)) hdiff
      (abs_nonneg _) (by positivity)
  have h2 : |contArrivalDrift lam mu priceLaw tH t v₁ n -
        contArrivalDrift lam mu priceLaw tH t v₂ n| ≤
      ∑ k : κ, M_lam k * (2 * ‖v₁ - v₂‖) := by
    rw [contArrivalDrift_apply, contArrivalDrift_apply]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      have hbon := abs_contArrivalBonus_sub_le mu priceLaw hint tH k t t
        (v₁ (ServerAllocation.acceptAllocation n k)) (v₂ (ServerAllocation.acceptAllocation n k))
        (v₁ n) (v₂ n)
      simp only [sub_self, abs_zero, mul_zero, zero_add] at hbon
      have ha := norm_le_pi_norm (v₁ - v₂) (ServerAllocation.acceptAllocation n k)
      have hb := norm_le_pi_norm (v₁ - v₂) n
      rw [Pi.sub_apply, Real.norm_eq_abs] at ha hb
      exact mul_le_mul (hM k) (by linarith) (abs_nonneg _) (hM_nn k)
    · rw [sub_self, abs_zero]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM_nn k) (by positivity)
  have htot : ∑ k : κ, (Nserv : ℝ) * |mu k| * (2 * ‖v₁ - v₂‖) +
      ∑ k : κ, M_lam k * (2 * ‖v₁ - v₂‖) =
      (2 * ∑ k : κ, ((Nserv : ℝ) * |mu k| + M_lam k)) * ‖v₁ - v₂‖ := by
    simp_rw [← Finset.sum_add_distrib, ← add_mul, ← Finset.sum_mul]; ring
  have hre : ((∑ k : κ, (n.counts k : ℝ) * mu k * (v₁ (contRemoveOne n k) - v₁ n)) +
        contArrivalDrift lam mu priceLaw tH t v₁ n) -
      ((∑ k : κ, (n.counts k : ℝ) * mu k * (v₂ (contRemoveOne n k) - v₂ n)) +
        contArrivalDrift lam mu priceLaw tH t v₂ n) =
      (∑ k : κ, (n.counts k : ℝ) * mu k * (v₁ (contRemoveOne n k) - v₁ n) -
        ∑ k : κ, (n.counts k : ℝ) * mu k * (v₂ (contRemoveOne n k) - v₂ n)) +
      (contArrivalDrift lam mu priceLaw tH t v₁ n -
        contArrivalDrift lam mu priceLaw tH t v₂ n) := by ring
  rw [hre]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq htot)

omit [Fintype κ] [DecidableEq κ] in
private lemma continuous_contArrivalBonus_comp {α : Type*} [TopologicalSpace α]
    (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (priceLaw j)]
    (hint : ∀ j, Integrable id (priceLaw j)) (tH : ℝ) (k : κ)
    {t : α → ℝ} (ht : Continuous t) {a : α → ℝ} (ha : Continuous a)
    {r : α → ℝ} (hr : Continuous r) :
    Continuous fun x ↦ contArrivalBonus mu priceLaw tH k (t x) (a x) (r x) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  let I : ℝ := ∫ p : ℝ, |p| ∂(priceLaw k)
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hfin_cont : Continuous fun x ↦ finProb mu tH k (t x) := by
    simp_rw [finProb_def]; fun_prop
  have h1 : ∀ᶠ x in 𝓝 x₀,
      |finProb mu tH k (t x) - finProb mu tH k (t x₀)| < ε / (3 * (I + 1)) := by
    have h := Metric.tendsto_nhds.mp (hfin_cont.continuousAt (x := x₀))
      (ε / (3 * (I + 1))) (by positivity)
    filter_upwards [h] with x hx; simpa [Real.dist_eq] using hx
  have h2 : ∀ᶠ x in 𝓝 x₀, |a x - a x₀| < ε / 3 := by
    have h := Metric.tendsto_nhds.mp (ha.continuousAt (x := x₀)) (ε / 3) (by positivity)
    filter_upwards [h] with x hx; simpa [Real.dist_eq] using hx
  have h3 : ∀ᶠ x in 𝓝 x₀, |r x - r x₀| < ε / 3 := by
    have h := Metric.tendsto_nhds.mp (hr.continuousAt (x := x₀)) (ε / 3) (by positivity)
    filter_upwards [h] with x hx; simpa [Real.dist_eq] using hx
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [Real.dist_eq]
  have hbon := abs_contArrivalBonus_sub_le mu priceLaw hint tH k (t x) (t x₀) (a x) (a x₀)
    (r x) (r x₀)
  have hI_lt : I * |finProb mu tH k (t x) - finProb mu tH k (t x₀)| < ε / 3 := by
    calc I * |finProb mu tH k (t x) - finProb mu tH k (t x₀)|
        ≤ I * (ε / (3 * (I + 1))) := mul_le_mul_of_nonneg_left hx1.le hI_nn
      _ < (I + 1) * (ε / (3 * (I + 1))) := by
          have hpos : 0 < ε / (3 * (I + 1)) := by positivity
          nlinarith
      _ = ε / 3 := by field_simp
  linarith

theorem continuous_contHJBDrift_comp {α : Type*} [TopologicalSpace α]
    (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    (tH : ℝ) {t : α → ℝ} (ht : Continuous t)
    (hlam : ∀ k, Continuous fun x ↦ lam k (t x))
    {v : α → ServerAllocation κ Nserv → ℝ} (hv : Continuous v) :
    Continuous fun x ↦ contHJBDrift lam mu priceLaw tH (t x) (v x) := by
  refine continuous_pi fun n ↦ ?_
  simp only [contHJBDrift_apply, contArrivalDrift_apply]
  have hve : ∀ m, Continuous fun x ↦ v x m := fun m ↦ (continuous_apply m).comp hv
  have hsum1 : Continuous fun x ↦
      ∑ k : κ, (n.counts k : ℝ) * mu k * (v x (contRemoveOne n k) - v x n) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((hve _).sub (hve _))
  refine hsum1.add ?_
  split_ifs
  · exact continuous_finsetSum _ fun k _ ↦
      (hlam k).mul (continuous_contArrivalBonus_comp mu priceLaw hint tH k ht (hve _) (hve _))
  · exact continuous_const

end HJBDrift

/-! ### Picard iteration, global existence, uniqueness, and properties of `contQRej` -/

section ContinuousQRej

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

private def clampIcc (tH s : ℝ) : ℝ := min tH (max 0 s)

private lemma clampIcc_mem_Icc {tH : ℝ} (htH : 0 ≤ tH) (s : ℝ) :
    clampIcc tH s ∈ Set.Icc 0 tH := ⟨le_min htH (le_max_left 0 s), min_le_left _ _⟩

private lemma sub_clampIcc_mem_Icc {tH : ℝ} (htH : 0 ≤ tH) (s : ℝ) :
    tH - clampIcc tH s ∈ Set.Icc 0 tH :=
  ⟨sub_nonneg.mpr (clampIcc_mem_Icc htH s).2, sub_le_self tH (clampIcc_mem_Icc htH s).1⟩

private lemma clampIcc_eq_self {tH s : ℝ} (hs : s ∈ Set.Icc 0 tH) :
    clampIcc tH s = s := by rw [clampIcc, max_eq_right hs.1, min_eq_right hs.2]

private lemma continuous_clampIcc (tH : ℝ) : Continuous (clampIcc tH) := by
  unfold clampIcc; fun_prop

private lemma continuous_clamped_drift (lam : κ → ℝ → ℝ) (mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (priceLaw j)]
    (hint : ∀ j, Integrable id (priceLaw j)) {tH : ℝ} (htH : 0 ≤ tH)
    (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH))
    {v : ℝ → ServerAllocation κ Nserv → ℝ} (hv : Continuous v) :
    Continuous fun τ ↦
      contHJBDrift lam mu priceLaw tH (tH - clampIcc tH τ) (v τ) :=
  continuous_contHJBDrift_comp lam mu priceLaw hint tH
    (continuous_const.sub (continuous_clampIcc tH))
    (fun k ↦ (hlam k).comp_continuous (continuous_const.sub (continuous_clampIcc tH))
      fun τ ↦ sub_clampIcc_mem_Icc htH τ) hv

omit [Fintype κ] [DecidableEq κ] in
private lemma exists_lam_bound_on_Icc {lam : κ → ℝ → ℝ} {tH : ℝ}
    (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH)) :
    ∃ M_lam : κ → ℝ, ∀ k, ∀ t ∈ Set.Icc 0 tH, |lam k t| ≤ M_lam k := by
  have hk : ∀ k, ∃ M, ∀ t ∈ Set.Icc 0 tH, |lam k t| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hlam k).norm
    exact ⟨M, fun t ht ↦ hM ⟨t, ht, rfl⟩⟩
  exact ⟨fun k ↦ (hk k).choose, fun k ↦ (hk k).choose_spec⟩

private lemma exists_drift_zero_bound_on_Icc (lam : κ → ℝ → ℝ) (mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (priceLaw j)]
    (hint : ∀ j, Integrable id (priceLaw j)) {tH : ℝ} (htH : 0 ≤ tH)
    (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ,
      ‖contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH s) 0‖ ≤ B := by
  have hcont := continuous_clamped_drift (Nserv := Nserv) lam mu priceLaw hint htH hlam
    (continuous_const (y := (0 : ServerAllocation κ Nserv → ℝ)))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn.norm
  refine ⟨max M 0, le_max_right _ _, fun s ↦ ?_⟩
  have hmem := clampIcc_mem_Icc htH s
  have heq : tH - clampIcc tH s = tH - clampIcc tH (clampIcc tH s) := by
    rw [clampIcc_eq_self hmem]
  calc ‖contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH s) 0‖
      = ‖contHJBDrift (Nserv := Nserv) lam mu priceLaw tH
          (tH - clampIcc tH (clampIcc tH s)) 0‖ := by rw [← heq]
    _ ≤ M := hM ⟨clampIcc tH s, hmem, rfl⟩
    _ ≤ max M 0 := le_max_left _ _

private noncomputable def picardIter (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (tH : ℝ) : ℕ → ℝ → (ServerAllocation κ Nserv → ℝ)
  | 0, _ => 0
  | m + 1, s =>
    ∫ τ in (0 : ℝ)..s,
      contHJBDrift lam mu priceLaw tH (tH - clampIcc tH τ) (picardIter lam mu priceLaw tH m τ)

private lemma picardIter_zero (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (tH : ℝ) (m : ℕ) :
    picardIter (Nserv := Nserv) lam mu priceLaw tH m 0 = 0 := by
  cases m with
  | zero => rfl
  | succ m => simp [picardIter]

private lemma continuous_picardIter (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    {tH : ℝ} (htH : 0 ≤ tH) (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH)) :
    ∀ m : ℕ, Continuous (picardIter (Nserv := Nserv) lam mu priceLaw tH m) := by
  intro m
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have hcont := continuous_clamped_drift lam mu priceLaw hint htH hlam ih
    exact intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0

private lemma picardIter_sub_norm_le (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    {tH : ℝ} (htH : 0 ≤ tH) (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH))
    {B L : ℝ} (hB_bd : ∀ s : ℝ,
      ‖contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH s) 0‖ ≤ B)
    (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc 0 tH, ∀ v₁ v₂ : ServerAllocation κ Nserv → ℝ,
      ‖contHJBDrift lam mu priceLaw tH (tH - clampIcc tH s) v₁ -
        contHJBDrift lam mu priceLaw tH (tH - clampIcc tH s) v₂‖ ≤ L * ‖v₁ - v₂‖) :
    ∀ m : ℕ, ∀ s ∈ Set.Icc 0 tH,
      ‖picardIter (Nserv := Nserv) lam mu priceLaw tH (m + 1) s -
        picardIter lam mu priceLaw tH m s‖ ≤
        B * L ^ m * s ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro s hs
    rw [picardIter, picardIter]
    simp only [sub_zero, pow_zero, mul_one, Nat.zero_add, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hB_bd τ).trans_eq
      (by rw [sub_zero, abs_of_nonneg hs.1])
  | succ m ih =>
    intro s hs
    have hf1 := continuous_clamped_drift (Nserv := Nserv) lam mu priceLaw hint htH hlam
      (continuous_picardIter (Nserv := Nserv) lam mu priceLaw hint htH hlam (m + 1))
    have hf0 := continuous_clamped_drift (Nserv := Nserv) lam mu priceLaw hint htH hlam
      (continuous_picardIter (Nserv := Nserv) lam mu priceLaw hint htH hlam m)
    rw [picardIter, picardIter, ← intervalIntegral.integral_sub
      (hf1.intervalIntegrable (0 : ℝ) s) (hf0.intervalIntegrable (0 : ℝ) s)]
    have hpow : IntervalIntegrable
        (fun τ : ℝ ↦ B * L ^ (m + 1) * τ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
        volume 0 s :=
      ((continuous_pow (m + 1)).const_mul _ |>.div_const _).intervalIntegrable 0 s
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    refine (intervalIntegral.integral_mono_on hs.1
      ((hf1.sub hf0).norm.intervalIntegrable 0 s) hpow fun τ hτ ↦ ?_).trans_eq ?_
    · have hτ_Icc : τ ∈ Set.Icc 0 tH := ⟨hτ.1, hτ.2.trans hs.2⟩
      exact (hLip τ hτ_Icc _ _).trans ((mul_le_mul_of_nonneg_left (ih τ hτ_Icc) hL).trans_eq
        (by rw [pow_succ]; ring))
    · have hrew : (fun τ : ℝ ↦ B * L ^ (m + 1) * τ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) =
          fun τ : ℝ ↦ (B * L ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) * τ ^ (m + 1) := by
        ext τ; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega),
        sub_zero, Nat.factorial_succ (m + 1), Nat.cast_mul]
      push_cast; field_simp

private noncomputable def picardLim (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (tH : ℝ) (s : ℝ) : ServerAllocation κ Nserv → ℝ :=
  ∑' m : ℕ, (picardIter lam mu priceLaw tH (m + 1) (clampIcc tH s) -
    picardIter lam mu priceLaw tH m (clampIcc tH s))

private lemma tendstoUniformly_picardIter (lam : κ → ℝ → ℝ) (mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (priceLaw j)]
    (hint : ∀ j, Integrable id (priceLaw j)) {tH : ℝ} (htH : 0 ≤ tH)
    (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH)) :
    TendstoUniformly
      (fun m s ↦ picardIter (Nserv := Nserv) lam mu priceLaw tH m (clampIcc tH s))
      (picardLim lam mu priceLaw tH) atTop := by
  obtain ⟨M_lam, hM_lam⟩ := exists_lam_bound_on_Icc hlam
  obtain ⟨B, _, hB_bd⟩ := exists_drift_zero_bound_on_Icc (Nserv := Nserv) lam mu priceLaw hint
    htH hlam
  let L : ℝ := 2 * ∑ k : κ, ((Nserv : ℝ) * |mu k| + max (M_lam k) 0) + 1
  have hL_pos : 0 < L := by
    have hs : 0 ≤ ∑ k : κ, ((Nserv : ℝ) * |mu k| + max (M_lam k) 0) :=
      Finset.sum_nonneg fun k _ ↦ by have := le_max_right (M_lam k) 0; positivity
    linarith
  have hLip : ∀ s ∈ Set.Icc 0 tH, ∀ v₁ v₂ : ServerAllocation κ Nserv → ℝ,
      ‖contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH s) v₁ -
        contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH s) v₂‖ ≤
        L * ‖v₁ - v₂‖ := fun s _ v₁ v₂ ↦
    (norm_contHJBDrift_sub_le lam mu priceLaw hint tH (tH - clampIcc tH s)
      (M_lam := fun k ↦ max (M_lam k) 0)
      (fun k ↦ (hM_lam k _ (sub_clampIcc_mem_Icc htH s)).trans (le_max_left _ _)) v₁ v₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hstep := picardIter_sub_norm_le (Nserv := Nserv) lam mu priceLaw hint htH hlam hB_bd
    hL_pos.le hLip
  let u : ℕ → ℝ := fun m ↦ (B / L) * ((L * tH) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
  have hu_sum : Summable u :=
    ((Real.summable_pow_div_factorial (L * tH)).comp_injective Nat.succ_injective).mul_left _
  have htu := tendstoUniformly_tsum_nat (f := fun m s ↦
      picardIter (Nserv := Nserv) lam mu priceLaw tH (m + 1) (clampIcc tH s) -
        picardIter lam mu priceLaw tH m (clampIcc tH s))
    hu_sum fun m s ↦ by
      have hmem := clampIcc_mem_Icc htH s
      calc ‖picardIter (Nserv := Nserv) lam mu priceLaw tH (m + 1) (clampIcc tH s) -
              picardIter lam mu priceLaw tH m (clampIcc tH s)‖
          ≤ B * L ^ m * (clampIcc tH s) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) :=
            hstep m _ hmem
        _ ≤ B * L ^ m * tH ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hmem.1 hmem.2 _) (by positivity)) (by positivity)
        _ = u m := by simp only [u, mul_pow, pow_succ]; field_simp
  have hsum_eq : (fun N s ↦ ∑ m ∈ Finset.range N,
      (picardIter (Nserv := Nserv) lam mu priceLaw tH (m + 1) (clampIcc tH s) -
        picardIter lam mu priceLaw tH m (clampIcc tH s))) =
      fun N s ↦ picardIter (Nserv := Nserv) lam mu priceLaw tH N (clampIcc tH s) := by
    ext N s n
    simp only [Finset.sum_apply, Pi.sub_apply]
    rw [Finset.sum_range_sub (fun m ↦ picardIter lam mu priceLaw tH m (clampIcc tH s) n)]
    simp [picardIter]
  rwa [hsum_eq] at htu

private lemma continuous_picardLim (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    {tH : ℝ} (htH : 0 ≤ tH) (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH)) :
    Continuous (picardLim (Nserv := Nserv) lam mu priceLaw tH) :=
  (tendstoUniformly_picardIter lam mu priceLaw hint htH hlam).continuous
    (Filter.Eventually.of_forall fun m ↦
      (continuous_picardIter lam mu priceLaw hint htH hlam m).comp
        (continuous_clampIcc tH)).frequently

private lemma picardLim_eq_integral (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (priceLaw j)] (hint : ∀ j, Integrable id (priceLaw j))
    {tH : ℝ} (htH : 0 ≤ tH) (hlam : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH))
    {s : ℝ} (hs : s ∈ Set.Icc 0 tH) :
    picardLim (Nserv := Nserv) lam mu priceLaw tH s =
      ∫ τ in (0 : ℝ)..s, contHJBDrift lam mu priceLaw tH
        (tH - clampIcc tH τ) (picardLim lam mu priceLaw tH τ) := by
  obtain ⟨M_lam, hM_lam⟩ := exists_lam_bound_on_Icc hlam
  let L : ℝ := 2 * ∑ k : κ, ((Nserv : ℝ) * |mu k| + max (M_lam k) 0)
  have hL : 0 ≤ L := mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ by
    have := le_max_right (M_lam k) 0; positivity)
  have htu := tendstoUniformly_picardIter (Nserv := Nserv) lam mu priceLaw hint htH hlam
  have hlim_lhs : Tendsto (fun m ↦
      picardIter (Nserv := Nserv) lam mu priceLaw tH (m + 1) s)
      atTop (𝓝 (picardLim lam mu priceLaw tH s)) := by
    have h := (htu.tendsto_at s).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, clampIcc_eq_self hs] using h
  have hlim_rhs : Tendsto (fun m ↦ ∫ τ in (0 : ℝ)..s,
        contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH τ)
          (picardIter lam mu priceLaw tH m τ))
      atTop
      (𝓝 (∫ τ in (0 : ℝ)..s,
        contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH τ)
          (picardLim lam mu priceLaw tH τ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / ((L + 1) * (tH + 1))
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp htu δ hδ_pos] with m hm
    have hm_int : ∀ τ ∈ Set.Icc 0 tH,
        ‖picardIter (Nserv := Nserv) lam mu priceLaw tH m τ -
          picardLim lam mu priceLaw tH τ‖ ≤ δ := fun τ hτ ↦ by
      have h := hm τ
      rw [dist_eq_norm, norm_sub_rev, clampIcc_eq_self hτ] at h
      exact h.le
    have hf_m : IntervalIntegrable (fun τ ↦ contHJBDrift (Nserv := Nserv) lam mu priceLaw tH
        (tH - clampIcc tH τ) (picardIter lam mu priceLaw tH m τ)) volume 0 s :=
      (continuous_clamped_drift (Nserv := Nserv) lam mu priceLaw hint htH hlam
        (continuous_picardIter (Nserv := Nserv) lam mu priceLaw hint htH hlam m))
        |>.intervalIntegrable 0 s
    have hf_lim : IntervalIntegrable (fun τ ↦ contHJBDrift (Nserv := Nserv) lam mu priceLaw tH
        (tH - clampIcc tH τ) (picardLim lam mu priceLaw tH τ)) volume 0 s :=
      (continuous_clamped_drift (Nserv := Nserv) lam mu priceLaw hint htH hlam
        (continuous_picardLim (Nserv := Nserv) lam mu priceLaw hint htH hlam)).intervalIntegrable
        0 s
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hf_m hf_lim]
    have hbd : ∀ τ ∈ Set.uIoc 0 s,
        ‖contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH τ)
            (picardIter lam mu priceLaw tH m τ) -
          contHJBDrift lam mu priceLaw tH (tH - clampIcc tH τ)
            (picardLim lam mu priceLaw tH τ)‖ ≤ L * δ := by
      intro τ hτ
      have hτ' := Set.uIoc_subset_uIcc hτ
      rw [Set.uIcc_of_le hs.1] at hτ'
      have hτ_Icc : τ ∈ Set.Icc 0 tH := ⟨hτ'.1, hτ'.2.trans hs.2⟩
      exact (norm_contHJBDrift_sub_le (Nserv := Nserv) lam mu priceLaw hint tH
        (tH - clampIcc tH τ) (M_lam := fun k ↦ max (M_lam k) 0)
        (fun k ↦ (hM_lam k _ (sub_clampIcc_mem_Icc htH τ)).trans (le_max_left _ _)) _ _).trans
        (mul_le_mul_of_nonneg_left (hm_int τ hτ_Icc) hL)
    calc ‖∫ τ in (0 : ℝ)..s,
            (contHJBDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH τ)
              (picardIter lam mu priceLaw tH m τ) -
            contHJBDrift lam mu priceLaw tH (tH - clampIcc tH τ)
              (picardLim lam mu priceLaw tH τ))‖
        ≤ (L * δ) * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ ≤ (L * δ) * tH := by
          rw [sub_zero, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ < ((L + 1) * δ) * (tH + 1) := by nlinarith [mul_pos hδ_pos (by linarith : 0 < L + 1)]
      _ = ε := by dsimp only [δ]; field_simp
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private noncomputable def contQRejExt (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (tH t : ℝ) : ServerAllocation κ Nserv → ℝ :=
  ∫ τ in (0 : ℝ)..(tH - t),
    contHJBDrift lam mu priceLaw tH (tH - clampIcc tH τ) (picardLim lam mu priceLaw tH τ)

/-- Continuous-time optimal rejection value function `\overline{Q}_{\pi^*}(\mathbf{n},
\mathtt{rej}, t)` on `[0, tH]` (`contQRej ... t n = 0` for `t ≥ tH`), constructed as the unique
Picard fixed point of the HJB terminal-value ODE. -/
def contQRej (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH t : ℝ)
    (n : ServerAllocation κ Nserv) : ℝ :=
  picardLim lam mu priceLaw tH (tH - t) n

section ContQRejAPI

variable (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) {tH : ℝ}

private lemma contQRej_eq_picardLim (t : ℝ) :
    contQRej (Nserv := Nserv) lam mu priceLaw tH t = picardLim lam mu priceLaw tH (tH - t) := by
  rfl

theorem contQRej_of_le (htH : 0 ≤ tH) {t : ℝ} (ht : tH ≤ t) (n : ServerAllocation κ Nserv) :
    contQRej (Nserv := Nserv) lam mu priceLaw tH t n = 0 := by
  have hclamp : clampIcc tH (tH - t) = 0 := by
    rw [clampIcc, max_eq_left (sub_nonpos.mpr ht), min_eq_right htH]
  rw [contQRej_eq_picardLim, picardLim, hclamp]
  simp only [picardIter_zero, sub_self, tsum_zero, Pi.zero_apply]

@[simp, grind =]
theorem contQRej_terminal (htH : 0 ≤ tH) (n : ServerAllocation κ Nserv) :
    contQRej (Nserv := Nserv) lam mu priceLaw tH tH n = 0 :=
  contQRej_of_le lam mu priceLaw htH le_rfl n

variable [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
  (htH : 0 ≤ tH) (hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH))

include hint htH hlam_cont

theorem continuous_contQRej : Continuous (contQRej (Nserv := Nserv) lam mu priceLaw tH) :=
  (continuous_picardLim lam mu priceLaw hint htH hlam_cont).comp
    (continuous_const.sub continuous_id)

private lemma contQRej_eq_contQRejExt {t : ℝ} (ht : t ∈ Set.Icc 0 tH) :
    contQRej (Nserv := Nserv) lam mu priceLaw tH t = contQRejExt lam mu priceLaw tH t :=
  picardLim_eq_integral lam mu priceLaw hint htH hlam_cont
    ⟨sub_nonneg.mpr ht.2, sub_le_self tH ht.1⟩

private lemma hasDerivAt_contQRejExt {t : ℝ} (ht : t ∈ Set.Icc 0 tH) :
    HasDerivAt (contQRejExt (Nserv := Nserv) lam mu priceLaw tH)
      (-contHJBDrift lam mu priceLaw tH t (contQRej lam mu priceLaw tH t)) t := by
  let g : ℝ → ServerAllocation κ Nserv → ℝ := fun τ ↦
    contHJBDrift lam mu priceLaw tH (tH - clampIcc tH τ) (picardLim lam mu priceLaw tH τ)
  have hg_cont : Continuous g :=
    continuous_clamped_drift lam mu priceLaw hint htH hlam_cont
      (continuous_picardLim lam mu priceLaw hint htH hlam_cont)
  have hderiv_prim : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g (tH - t)) (tH - t) :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hcomp := hderiv_prim.scomp t ((hasDerivAt_id' t).const_sub tH)
  have hs : tH - t ∈ Set.Icc 0 tH := ⟨sub_nonneg.mpr ht.2, sub_le_self tH ht.1⟩
  have hg_val : g (tH - t) =
      contHJBDrift (Nserv := Nserv) lam mu priceLaw tH t (contQRej lam mu priceLaw tH t) := by
    simp only [g, clampIcc_eq_self hs, sub_sub_cancel, contQRej_eq_picardLim]
  have hfun : ((fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) ∘ fun x : ℝ ↦ tH - x) =
      contQRejExt (Nserv := Nserv) lam mu priceLaw tH := rfl
  rw [hfun, neg_one_smul, hg_val] at hcomp
  exact hcomp

theorem contQRej_hasDerivWithinAt_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 tH) :
    HasDerivWithinAt (contQRej (Nserv := Nserv) lam mu priceLaw tH)
      (-contHJBDrift lam mu priceLaw tH t (contQRej lam mu priceLaw tH t)) (Set.Icc 0 tH) t :=
  (hasDerivAt_contQRejExt lam mu priceLaw hint htH hlam_cont ht).hasDerivWithinAt.congr
    (fun _ hx ↦ contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont hx)
    (contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont ht)

theorem contQRej_sub_eq_integral {a b : ℝ} (ha : a ∈ Set.Icc 0 tH) (hb : b ∈ Set.Icc 0 tH)
    (hab : a ≤ b) :
    contQRej (Nserv := Nserv) lam mu priceLaw tH a - contQRej lam mu priceLaw tH b =
      ∫ τ in a..b, contHJBDrift lam mu priceLaw tH τ (contQRej lam mu priceLaw tH τ) := by
  have hder : ∀ τ ∈ Set.uIcc a b, HasDerivAt
      (contQRejExt (Nserv := Nserv) lam mu priceLaw tH)
      (-contHJBDrift lam mu priceLaw tH τ (contQRej lam mu priceLaw tH τ)) τ := by
    rw [Set.uIcc_of_le hab]
    exact fun τ hτ ↦ hasDerivAt_contQRejExt lam mu priceLaw hint htH hlam_cont
      ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
  have hint_cont : ContinuousOn (fun τ ↦ contHJBDrift (Nserv := Nserv) lam mu priceLaw tH τ
      (contQRej lam mu priceLaw tH τ)) (Set.uIcc a b) := by
    have hs : Set.uIcc a b ⊆ Set.Icc 0 tH := by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha.1 hb.2
    have hcomp := continuous_contHJBDrift_comp lam mu priceLaw hint tH (continuous_clampIcc tH)
      (fun k ↦ (hlam_cont k).comp_continuous (continuous_clampIcc tH)
        fun τ ↦ clampIcc_mem_Icc htH τ)
      (continuous_contQRej (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont)
    exact (hcomp.continuousOn.mono hs).congr fun τ hτ ↦ by
      dsimp only; rw [clampIcc_eq_self (hs hτ)]
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint_cont.neg.intervalIntegrable)
  rw [intervalIntegral.integral_neg,
    ← contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont ha,
    ← contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont hb] at hftc
  rw [← neg_sub (contQRej lam mu priceLaw tH b) (contQRej lam mu priceLaw tH a), ← hftc,
    neg_neg]

theorem contQRej_eq_integral {t : ℝ} (ht : t ∈ Set.Icc 0 tH) :
    contQRej (Nserv := Nserv) lam mu priceLaw tH t =
      ∫ τ in t..tH, contHJBDrift lam mu priceLaw tH τ (contQRej lam mu priceLaw tH τ) := by
  have hsub := contQRej_sub_eq_integral (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont
    ht ⟨htH, le_rfl⟩ ht.2
  have hterm : contQRej (Nserv := Nserv) lam mu priceLaw tH tH = 0 :=
    funext fun n ↦ contQRej_terminal lam mu priceLaw htH n
  rwa [hterm, sub_zero] at hsub

/-- Uniqueness of the continuous-time HJB solution on `[0, tH]` via Grönwall's inequality. -/
theorem contQRej_unique {w : ℝ → ServerAllocation κ Nserv → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 tH)) (hw_term : w tH = 0)
    (hw_deriv : ∀ t ∈ Set.Icc 0 tH,
      HasDerivWithinAt w (-contHJBDrift lam mu priceLaw tH t (w t)) (Set.Icc 0 tH) t) :
    ∀ t ∈ Set.Icc 0 tH, w t = contQRej (Nserv := Nserv) lam mu priceLaw tH t := by
  obtain ⟨M_lam, hM_lam⟩ := exists_lam_bound_on_Icc hlam_cont
  let L : ℝ := 2 * ∑ k : κ, ((Nserv : ℝ) * |mu k| + max (M_lam k) 0)
  let f : ℝ → ServerAllocation κ Nserv → ℝ :=
    fun s ↦ w (tH - s) - contQRej lam mu priceLaw tH (tH - s)
  let f' : ℝ → ServerAllocation κ Nserv → ℝ :=
    fun s ↦ contHJBDrift lam mu priceLaw tH (tH - s) (w (tH - s)) -
      contHJBDrift lam mu priceLaw tH (tH - s) (contQRej lam mu priceLaw tH (tH - s))
  have hf_cont : ContinuousOn f (Set.Icc 0 tH) := by
    have hmap : Set.MapsTo (fun s : ℝ ↦ tH - s) (Set.Icc 0 tH) (Set.Icc 0 tH) :=
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self tH hs.1⟩
    exact (hw_cont.comp (continuous_const.sub continuous_id).continuousOn hmap).sub
      ((continuous_contQRej lam mu priceLaw hint htH hlam_cont).comp
        (continuous_const.sub continuous_id)).continuousOn
  have hf_deriv : ∀ s ∈ Set.Ico 0 tH, HasDerivWithinAt f (f' s) (Set.Ici s) s := by
    intro s hs
    have hts : tH - s ∈ Set.Icc 0 tH := ⟨sub_nonneg.mpr hs.2.le, sub_le_self tH hs.1⟩
    have hsub_der : HasDerivWithinAt (fun x : ℝ ↦ tH - x) (-1) (Set.Icc s tH) s :=
      ((hasDerivAt_id' s).const_sub tH).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun x : ℝ ↦ tH - x) (Set.Icc s tH) (Set.Icc 0 tH) :=
      fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self tH (hs.1.trans hx.1)⟩
    have hw_c : HasDerivWithinAt (fun x ↦ w (tH - x))
        (contHJBDrift lam mu priceLaw tH (tH - s) (w (tH - s))) (Set.Ici s) s := by
      have hcomp := ((hw_deriv (tH - s) hts).scomp s hsub_der hmaps).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hs.2)
      simpa only [Function.comp_def, neg_one_smul, neg_neg] using hcomp
    have hq_c : HasDerivWithinAt (fun x ↦ contQRej (Nserv := Nserv) lam mu priceLaw tH (tH - x))
        (contHJBDrift lam mu priceLaw tH (tH - s)
          (contQRej lam mu priceLaw tH (tH - s))) (Set.Ici s) s := by
      have hcomp := ((contQRej_hasDerivWithinAt_Icc (Nserv := Nserv) lam mu priceLaw hint htH
        hlam_cont hts).scomp s hsub_der hmaps).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
      simpa only [Function.comp_def, neg_one_smul, neg_neg] using hcomp
    exact hw_c.fun_sub hq_c
  have hf_zero : f 0 = 0 := by ext n; simp [f, hw_term, htH]
  have hf_bd : ∀ s ∈ Set.Ico 0 tH, ‖f' s‖ ≤ L * ‖f s‖ := fun s hs ↦
    norm_contHJBDrift_sub_le lam mu priceLaw hint tH (tH - s)
      (M_lam := fun k ↦ max (M_lam k) 0)
      (fun k ↦ (hM_lam k _ ⟨sub_nonneg.mpr hs.2.le, sub_le_self tH hs.1⟩).trans
        (le_max_left _ _)) _ _
  have hzero :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf_deriv hf_zero hf_bd
  intro t ht
  have hfz := hzero (tH - t) ⟨sub_nonneg.mpr ht.2, sub_le_self tH ht.1⟩
  simpa only [f, sub_sub_cancel, sub_eq_zero] using hfz

end ContQRejAPI

/-- Nonnegativity of `contQRej` on `[0, tH]` proved by strong induction on `totalBusy n` via
an exponential integrating factor. -/
theorem contQRej_nonneg (lam : κ → ℝ → ℝ) (hlam : ∀ k s, 0 ≤ lam k s)
    (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k) (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    {tH : ℝ} (htH : 0 ≤ tH) (hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tH) (n : ServerAllocation κ Nserv) :
    0 ≤ contQRej (Nserv := Nserv) lam mu priceLaw tH t n := by
  let u : ℝ → ServerAllocation κ Nserv → ℝ := fun s ↦ contQRej lam mu priceLaw tH (tH - s)
  suffices h : ∀ m : ℕ, ∀ n : ServerAllocation κ Nserv,
      ServerAllocation.totalBusy n = m → ∀ s ∈ Set.Icc 0 tH, 0 ≤ u s n by
    simpa only [u, sub_sub_cancel] using
      h (ServerAllocation.totalBusy n) n rfl (tH - t) ⟨sub_nonneg.mpr ht.2, sub_le_self tH ht.1⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hmn s hs
    let r : ℝ := ∑ k : κ, (n.counts k : ℝ) * mu k
    let φ : ℝ → ℝ := fun σ ↦ Real.exp (r * σ) *
      contQRejExt (Nserv := Nserv) lam mu priceLaw tH (tH - σ) n
    let ψ : ℝ → ℝ := fun σ ↦ Real.exp (r * σ) *
      ((∑ k : κ, (n.counts k : ℝ) * mu k * u σ (contRemoveOne n k)) +
        contArrivalDrift lam mu priceLaw tH (tH - σ) (u σ) n)
    have hder : ∀ σ ∈ Set.uIcc 0 s, HasDerivAt φ (ψ σ) σ := by
      rw [Set.uIcc_of_le hs.1]
      intro σ hσ
      have hts_Icc : tH - σ ∈ Set.Icc 0 tH :=
        ⟨sub_nonneg.mpr (hσ.2.trans hs.2), sub_le_self tH hσ.1⟩
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (r * x)) (r * Real.exp (r * σ)) σ := by
        simpa [mul_comm] using ((hasDerivAt_id σ).const_mul r).exp
      have hq : HasDerivAt
          (fun x : ℝ ↦ contQRejExt (Nserv := Nserv) lam mu priceLaw tH (tH - x) n)
          (contHJBDrift lam mu priceLaw tH (tH - σ) (u σ) n) σ := by
        have hcomp := (hasDerivAt_contQRejExt (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont
          hts_Icc).scomp σ ((hasDerivAt_id' σ).const_sub tH)
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply, neg_neg, u] using
          (hasDerivAt_pi.mp hcomp) n
      refine (hexp.mul hq).congr_deriv ?_
      have hqeq : contQRejExt (Nserv := Nserv) lam mu priceLaw tH (tH - σ) n = u σ n :=
        (congrFun (contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont hts_Icc) n).symm
      rw [hqeq, contHJBDrift_apply]
      have hsum_eq : r * u σ n +
          ∑ k : κ, (n.counts k : ℝ) * mu k * (u σ (contRemoveOne n k) - u σ n) =
          ∑ k : κ, (n.counts k : ℝ) * mu k * u σ (contRemoveOne n k) := by
        simp only [r, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      dsimp only [ψ]; rw [← hsum_eq]; ring
    have hψ_cont : ContinuousOn ψ (Set.uIcc 0 s) := by
      rw [Set.uIcc_of_le hs.1]
      have hsub : Set.Icc 0 s ⊆ Set.Icc 0 tH := Set.Icc_subset_Icc le_rfl hs.2
      have hu_cont : Continuous u := (continuous_contQRej lam mu priceLaw hint htH hlam_cont).comp
        (continuous_const.sub continuous_id)
      have harr_cont : Continuous fun σ ↦
          contArrivalDrift (Nserv := Nserv) lam mu priceLaw tH (tH - clampIcc tH σ) (u σ) n := by
        simp only [contArrivalDrift_apply]
        split_ifs
        · exact continuous_finsetSum _ fun k _ ↦ ((hlam_cont k).comp_continuous
            (continuous_const.sub (continuous_clampIcc tH)) (sub_clampIcc_mem_Icc htH)).mul
            (continuous_contArrivalBonus_comp mu priceLaw hint tH k
              (continuous_const.sub (continuous_clampIcc tH))
              ((continuous_apply _).comp hu_cont) ((continuous_apply _).comp hu_cont))
        · exact continuous_const
      have hdep_cont : Continuous fun σ ↦
          ∑ k : κ, (n.counts k : ℝ) * mu k * u σ (contRemoveOne n k) :=
        continuous_finsetSum _ fun k _ ↦
          continuous_const.mul ((continuous_apply (contRemoveOne n k)).comp hu_cont)
      have htot : Continuous fun σ ↦ Real.exp (r * σ) *
          ((∑ k : κ, (n.counts k : ℝ) * mu k * u σ (contRemoveOne n k)) +
            contArrivalDrift lam mu priceLaw tH (tH - clampIcc tH σ) (u σ) n) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hdep_cont.add harr_cont)
      exact (htot.continuousOn.mono hsub).congr fun σ hσ ↦ by
        simp only [ψ, clampIcc_eq_self (hsub hσ)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hψ_cont.intervalIntegrable
    have hφ0 : φ 0 = 0 := by
      simp only [φ, mul_zero, Real.exp_zero, one_mul, sub_zero]
      rw [← congrFun (contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont
        ⟨htH, le_rfl⟩) n, contQRej_terminal lam mu priceLaw htH]
    have hψ_nn : 0 ≤ ∫ σ in (0 : ℝ)..s, ψ σ := by
      refine intervalIntegral.integral_nonneg hs.1 fun σ hσ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_)
          (contArrivalDrift_nonneg hlam mu priceLaw tH (tH - σ) (u σ) n))
      rcases Nat.eq_zero_or_pos (n.counts k) with hk0 | hkpos
      · simp [hk0]
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hmu k))
          (ih _ (by have := totalBusy_contRemoveOne_of_pos hkpos; omega)
            (contRemoveOne n k) rfl σ ⟨hσ.1, hσ.2.trans hs.2⟩)
    have hφs : 0 ≤ φ s := by linarith [hftc, hφ0, hψ_nn]
    have hts : tH - s ∈ Set.Icc 0 tH := ⟨sub_nonneg.mpr hs.2, sub_le_self tH hs.1⟩
    rw [show φ s = Real.exp (r * s) * u s n by
      simp only [φ, congrFun (contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont hts) n,
        u]] at hφs
    exact nonneg_of_mul_nonneg_right hφs (Real.exp_pos _)

section ContQRejNorm

variable (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
  [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
  {tH : ℝ} (htH : 0 ≤ tH) (hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH))

include hint htH hlam_cont in
theorem contQRej_norm_le_and_lipschitz :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ t ∈ Set.Icc 0 tH, ‖contQRej (Nserv := Nserv) lam mu priceLaw tH t‖ ≤ M) ∧
      (∀ t₁ ∈ Set.Icc 0 tH, ∀ t₂ ∈ Set.Icc 0 tH,
        ‖contQRej (Nserv := Nserv) lam mu priceLaw tH t₁ -
          contQRej lam mu priceLaw tH t₂‖ ≤ M * |t₁ - t₂|) := by
  have hq_cont := continuous_contQRej (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont
  have hdrift_cont : ContinuousOn (fun τ ↦ contHJBDrift (Nserv := Nserv) lam mu priceLaw tH τ
      (contQRej lam mu priceLaw tH τ)) (Set.Icc 0 tH) := by
    have hcomp := continuous_contHJBDrift_comp lam mu priceLaw hint tH (continuous_clampIcc tH)
      (fun k ↦ (hlam_cont k).comp_continuous (continuous_clampIcc tH)
        fun τ ↦ clampIcc_mem_Icc htH τ) hq_cont
    exact (hcomp.continuousOn.mono Set.Subset.rfl).congr fun τ hτ ↦ by
      dsimp only; rw [clampIcc_eq_self hτ]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hq_cont.continuousOn.norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hdrift_cont.norm
  let M : ℝ := max 0 (max M₁ M₂)
  have hM_ge : M₂ ≤ M := (le_max_right M₁ M₂).trans (le_max_right 0 _)
  refine ⟨M, le_max_left _ _, fun t ht ↦
    (hM₁ ⟨t, ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases le_total t₁ t₂ with h12 | h21
  · rw [contQRej_sub_eq_integral lam mu priceLaw hint htH hlam_cont ht₁ ht₂ h12]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      rw [Set.uIoc_of_le h12] at hτ
      exact (hM₂ ⟨τ, ⟨ht₁.1.trans hτ.1.le, hτ.2.trans ht₂.2⟩, rfl⟩).trans hM_ge).trans_eq
      (by rw [abs_sub_comm])
  · rw [norm_sub_rev, contQRej_sub_eq_integral lam mu priceLaw hint htH hlam_cont ht₂ ht₁ h21]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      rw [Set.uIoc_of_le h21] at hτ
      exact (hM₂ ⟨τ, ⟨ht₂.1.trans hτ.1.le, hτ.2.trans ht₁.2⟩, rfl⟩).trans hM_ge

end ContQRejNorm

end ContinuousQRej

/-! ### Continuous-time critical price, optimal value function, and Lemma 1 -/

section ContinuousValue

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}
  (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (tH : ℝ)

/-- Continuous-time critical admission price `\overline{p}^*_{cr}(\mathbf{n}, k^+, t)`
(, `tex/proof_prop4.tex:26-31`), defined to be `0` when `kPlus = none`
or `tH ≤ t`. -/
def contCritPrice (t : ℝ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) : ℝ :=
  if t < tH then
    match kPlus with
    | none => 0
    | some k =>
      (contQRej lam mu priceLaw tH t n -
        contQRej lam mu priceLaw tH t (ServerAllocation.acceptAllocation n k)) /
        finProb mu tH k t
  else 0

theorem contCritPrice_def (t : ℝ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    contCritPrice lam mu priceLaw tH t n kPlus =
      if t < tH then
        match kPlus with
        | none => 0
        | some k =>
          (contQRej lam mu priceLaw tH t n -
            contQRej lam mu priceLaw tH t (ServerAllocation.acceptAllocation n k)) /
            finProb mu tH k t
      else 0 := by rfl

theorem contCritPrice_of_le {t : ℝ} (ht : tH ≤ t) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) :
    contCritPrice lam mu priceLaw tH t n kPlus = 0 := by
  rw [contCritPrice_def]; simp [not_lt.mpr ht]

@[simp, grind =]
theorem contCritPrice_terminal (n : ServerAllocation κ Nserv) (kPlus : Option κ) :
    contCritPrice lam mu priceLaw tH tH n kPlus = 0 :=
  contCritPrice_of_le lam mu priceLaw tH le_rfl n kPlus

@[simp, grind =]
theorem contCritPrice_none (t : ℝ) (n : ServerAllocation κ Nserv) :
    contCritPrice lam mu priceLaw tH t n none = 0 := by
  rw [contCritPrice_def]; split_ifs <;> rfl

theorem contCritPrice_some_of_lt {t : ℝ} (ht : t < tH) (n : ServerAllocation κ Nserv) (k : κ) :
    contCritPrice lam mu priceLaw tH t n (some k) =
      (contQRej lam mu priceLaw tH t n -
        contQRej lam mu priceLaw tH t (ServerAllocation.acceptAllocation n k)) /
        finProb mu tH k t := by
  rw [contCritPrice_def]; simp [ht]

theorem contCritPrice_full (t : ℝ) {n : ServerAllocation κ Nserv}
    (hn : ¬ ServerAllocation.totalBusy n < Nserv) (kPlus : Option κ) :
    contCritPrice lam mu priceLaw tH t n kPlus = 0 := by
  rw [contCritPrice_def]
  split_ifs
  · cases kPlus <;> simp [ServerAllocation.acceptAllocation_of_not_lt hn]
  · rfl

/-- Continuous-time optimal value function `\overline{V}_{\pi^*}(\mathbf{x}, t)` at time `t`,
post-arrival state `(n, kPlus, p)` (`tex/proof_prop4.tex:12-21`). -/
def contOptVal (t : ℝ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) : ℝ :=
  if t < tH then
    match kPlus with
    | none => contQRej lam mu priceLaw tH t n
    | some k =>
      if ServerAllocation.totalBusy n < Nserv then
        max (contQRej lam mu priceLaw tH t n)
          (p * finProb mu tH k t +
            contQRej lam mu priceLaw tH t (ServerAllocation.acceptAllocation n k))
      else contQRej lam mu priceLaw tH t n
  else 0

theorem contOptVal_def (t : ℝ) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    contOptVal lam mu priceLaw tH t n kPlus p =
      if t < tH then
        match kPlus with
        | none => contQRej lam mu priceLaw tH t n
        | some k =>
          if ServerAllocation.totalBusy n < Nserv then
            max (contQRej lam mu priceLaw tH t n)
              (p * finProb mu tH k t +
                contQRej lam mu priceLaw tH t (ServerAllocation.acceptAllocation n k))
          else contQRej lam mu priceLaw tH t n
      else 0 := by rfl

theorem contOptVal_of_le {t : ℝ} (ht : tH ≤ t) (n : ServerAllocation κ Nserv)
    (kPlus : Option κ) (p : ℝ) :
    contOptVal lam mu priceLaw tH t n kPlus p = 0 := by
  rw [contOptVal_def]; simp [not_lt.mpr ht]

@[simp, grind =]
theorem contOptVal_terminal (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    contOptVal lam mu priceLaw tH tH n kPlus p = 0 :=
  contOptVal_of_le lam mu priceLaw tH le_rfl n kPlus p

@[simp, grind =]
theorem contOptVal_none (htH : 0 ≤ tH) (t : ℝ) (n : ServerAllocation κ Nserv) (p : ℝ) :
    contOptVal lam mu priceLaw tH t n none p = contQRej lam mu priceLaw tH t n := by
  rw [contOptVal_def]
  by_cases ht : t < tH
  · simp [ht]
  · simp [ht, contQRej_of_le lam mu priceLaw htH (not_lt.mp ht) n]

/-- Repaired Lemma 1 (, `tex/proof_prop4.tex:10-22`): for `t < tH`,
`contOptVal` has the exact piecewise-linear representation in `p` guarded by the free-server
condition `totalBusy n < Nserv`. -/
theorem contOptVal_eq_piecewiseLinear (hmu_pos : ∀ k, 0 < mu k) (htH : 0 ≤ tH) {t : ℝ}
    (ht : t < tH) (n : ServerAllocation κ Nserv) (kPlus : Option κ) (p : ℝ) :
    contOptVal lam mu priceLaw tH t n kPlus p =
      match kPlus with
      | none => contQRej lam mu priceLaw tH t n
      | some k =>
        if ServerAllocation.totalBusy n < Nserv ∧
            contCritPrice lam mu priceLaw tH t n (some k) ≤ p then
          finProb mu tH k t * (p - contCritPrice lam mu priceLaw tH t n (some k)) +
            contQRej lam mu priceLaw tH t n
        else contQRej lam mu priceLaw tH t n := by
  cases kPlus with
  | none => exact contOptVal_none lam mu priceLaw tH htH t n p
  | some k =>
    rw [contOptVal_def]; simp only [ht, ↓reduceIte]
    by_cases hn : ServerAllocation.totalBusy n < Nserv
    · have hfin := finProb_pos hmu_pos ht k
      have hqacc : p * finProb mu tH k t +
            contQRej lam mu priceLaw tH t (ServerAllocation.acceptAllocation n k) =
          finProb mu tH k t * (p - contCritPrice lam mu priceLaw tH t n (some k)) +
            contQRej lam mu priceLaw tH t n := by
        rw [contCritPrice_some_of_lt lam mu priceLaw tH ht n k, mul_sub,
          mul_div_cancel₀ _ hfin.ne']
        ring
      simp only [hn, true_and, ↓reduceIte, hqacc]
      split_ifs with hp
      · exact max_eq_right (le_add_of_nonneg_left (mul_nonneg hfin.le (sub_nonneg.mpr hp)))
      · exact max_eq_left (by nlinarith [not_le.mp hp])
    · simp [hn]

end ContinuousValue

/-! ### Kolmogorov differential identity and Duhamel departure-semigroup formula -/

section Duhamel

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

omit [Fintype κ] [DecidableEq κ] in
private lemma serverFinProb_zero_time (mu : κ → ℝ) (k : κ) (nk nk' : ℕ) :
    serverFinProb mu 0 k nk nk' = if nk' = nk then 1 else 0 := by
  rw [serverFinProb_def]
  simp only [mul_zero, Real.exp_zero, sub_self]
  by_cases heq : nk' = nk
  · subst heq; simp
  · by_cases hle : nk' ≤ nk
    · simp [hle, heq, zero_pow (by omega : 0 < nk - nk').ne']
    · simp [hle, heq]

omit [Fintype κ] [DecidableEq κ] in
private lemma hasDerivAt_serverFinProb (mu : κ → ℝ) (k : κ) (nk nk' : ℕ) (s : ℝ) :
    HasDerivAt (fun x ↦ serverFinProb mu x k nk nk')
      (((nk' + 1 : ℕ) : ℝ) * mu k * serverFinProb mu s k nk (nk' + 1) -
        (nk' : ℝ) * mu k * serverFinProb mu s k nk nk') s := by
  by_cases hle : nk' ≤ nk
  · let m : ℕ := nk - nk'
    let p : ℝ → ℝ := fun x ↦ 1 - Real.exp (-mu k * x)
    let q : ℝ → ℝ := fun x ↦ Real.exp (-mu k * x)
    have hq : HasDerivAt q (-mu k * q s) s :=
      ((hasDerivAt_id s).const_mul (-mu k)).exp.congr_deriv (by simp only [q, id_eq]; ring)
    have hp : HasDerivAt p (mu k * q s) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub hq).congr_deriv (by ring)
    have hqn : HasDerivAt (fun x ↦ Real.exp (-mu k * (nk' : ℝ) * x))
        (-(nk' : ℝ) * mu k * Real.exp (-mu k * (nk' : ℝ) * s)) s := by
      have h := ((hasDerivAt_id s).const_mul (-mu k * (nk' : ℝ))).exp
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        simp only [id_eq, mul_assoc])).congr_deriv (by simp only [id_eq]; ring)
    have hprod := ((hp.pow m).const_mul (nk.choose m : ℝ)).fun_mul hqn
    have hder : HasDerivAt (fun x ↦ serverFinProb mu x k nk nk')
        ((nk.choose m : ℝ) * (↑m * p s ^ (m - 1) * (mu k * q s)) *
            Real.exp (-mu k * (nk' : ℝ) * s) +
          (nk.choose m : ℝ) * p s ^ m *
            (-(nk' : ℝ) * mu k * Real.exp (-mu k * (nk' : ℝ) * s))) s :=
      hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [serverFinProb_def]; simp [hle, m, p])
    refine hder.congr_deriv ?_
    have hterm2 : (nk.choose m : ℝ) * p s ^ m *
        (-(nk' : ℝ) * mu k * Real.exp (-mu k * (nk' : ℝ) * s)) =
        -(nk' : ℝ) * mu k * serverFinProb mu s k nk nk' := by
      rw [serverFinProb_def]; simp only [hle, ↓reduceIte, p, m]; ring
    have hterm1 : (nk.choose m : ℝ) * ((m : ℝ) * p s ^ (m - 1) * (mu k * q s)) *
        Real.exp (-mu k * (nk' : ℝ) * s) =
        ((nk' + 1 : ℕ) : ℝ) * mu k * serverFinProb mu s k nk (nk' + 1) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hnle : ¬ nk' + 1 ≤ nk := by omega
        rw [serverFinProb_def]; simp [hm0, hnle]
      · have hle1 : nk' + 1 ≤ nk := by omega
        rw [serverFinProb_def]; simp only [hle1, ↓reduceIte]
        have hm1 : nk - (nk' + 1) = m - 1 := by omega
        have hexp : q s * Real.exp (-mu k * (nk' : ℝ) * s) =
            Real.exp (-mu k * ((nk' + 1 : ℕ) : ℝ) * s) := by
          simp only [q, ← Real.exp_add]; congr 1; push_cast; ring
        have hbin : (nk.choose m : ℝ) * (m : ℝ) =
            ((nk' + 1 : ℕ) : ℝ) * (nk.choose (nk - (nk' + 1)) : ℝ) := by
          have h1 : nk.choose m = nk.choose nk' := by simpa only [m] using Nat.choose_symm hle
          have h2 : nk.choose (nk' + 1) = nk.choose (nk - (nk' + 1)) :=
            (Nat.choose_symm hle1).symm
          have h3 : (nk.choose (nk' + 1) : ℝ) * ((nk' + 1 : ℕ) : ℝ) =
              (nk.choose nk' : ℝ) * (m : ℝ) := by
            exact_mod_cast Nat.choose_succ_right_eq nk nk'
          rw [h1, ← h2]; linarith
        rw [show (nk.choose m : ℝ) * ((m : ℝ) * p s ^ (m - 1) * (mu k * q s)) *
            Real.exp (-mu k * (nk' : ℝ) * s) =
            ((nk.choose m : ℝ) * (m : ℝ)) * mu k * p s ^ (m - 1) *
              (q s * Real.exp (-mu k * (nk' : ℝ) * s)) by ring, hbin, hm1, hexp]
        ring
    linarith
  · have hnle1 : ¬ nk' + 1 ≤ nk := by omega
    have h0 : (fun x ↦ serverFinProb mu x k nk nk') = fun _ ↦ 0 :=
      funext fun x ↦ by rw [serverFinProb_def]; simp [hle]
    rw [h0, serverFinProb_def, serverFinProb_def]
    simp only [hnle1, hle, ↓reduceIte, mul_zero, sub_self]
    exact hasDerivAt_const s (0 : ℝ)

private lemma serverFinProb_sum_shift (mu : κ → ℝ) (n : ServerAllocation κ Nserv)
    (g : ServerAllocation κ Nserv → ℝ) (k : κ) (s : ℝ) :
    ∑ n' : ServerAllocation κ Nserv,
      ((n'.counts k + 1 : ℕ) : ℝ) * mu k *
        serverFinProb mu s k (n.counts k) (n'.counts k + 1) *
        (∏ j ∈ Finset.univ.erase k, serverFinProb mu s j (n.counts j) (n'.counts j)) * g n' =
    ∑ n'' : ServerAllocation κ Nserv,
      (n''.counts k : ℝ) * mu k *
        (∏ j : κ, serverFinProb mu s j (n.counts j) (n''.counts j)) *
        g (contRemoveOne n'' k) := by
  let S₁ : Finset (ServerAllocation κ Nserv) :=
    Finset.univ.filter fun n' ↦ ServerAllocation.totalBusy n' < Nserv
  let S₂ : Finset (ServerAllocation κ Nserv) := Finset.univ.filter fun n'' ↦ 0 < n''.counts k
  have h1 : ∑ n' : ServerAllocation κ Nserv,
      ((n'.counts k + 1 : ℕ) : ℝ) * mu k *
        serverFinProb mu s k (n.counts k) (n'.counts k + 1) *
        (∏ j ∈ Finset.univ.erase k, serverFinProb mu s j (n.counts j) (n'.counts j)) * g n' =
      ∑ n' ∈ S₁, ((n'.counts k + 1 : ℕ) : ℝ) * mu k *
        serverFinProb mu s k (n.counts k) (n'.counts k + 1) *
        (∏ j ∈ Finset.univ.erase k, serverFinProb mu s j (n.counts j) (n'.counts j)) * g n' := by
    refine (Finset.sum_subset (Finset.subset_univ S₁) fun n' _ hnS₁ ↦ ?_).symm
    have hge : Nserv ≤ ServerAllocation.totalBusy n' := not_lt.mp (by simpa [S₁] using hnS₁)
    by_cases hk : n'.counts k + 1 ≤ n.counts k
    · have hex : ∃ j ∈ Finset.univ.erase k, n.counts j < n'.counts j := by
        by_contra hall; push Not at hall
        have hsum_er := Finset.sum_le_sum fun j hj ↦ hall j hj
        have h1 := Finset.add_sum_erase Finset.univ n'.counts (Finset.mem_univ k)
        have h2 := Finset.add_sum_erase Finset.univ n.counts (Finset.mem_univ k)
        have hn_le := n.totalBusy_le
        rw [ServerAllocation.totalBusy_def] at hge hn_le; omega
      obtain ⟨j, hj_mem, hj_lt⟩ := hex
      have hp0 := Finset.prod_eq_zero
        (f := fun j ↦ serverFinProb mu s j (n.counts j) (n'.counts j)) hj_mem (by
        rw [serverFinProb_def]; simp [not_le.mpr hj_lt])
      simp [hp0]
    · simp [serverFinProb_def, hk]
  have h2 : ∑ n'' : ServerAllocation κ Nserv, (n''.counts k : ℝ) * mu k *
        (∏ j : κ, serverFinProb mu s j (n.counts j) (n''.counts j)) *
        g (contRemoveOne n'' k) =
      ∑ n'' ∈ S₂, (n''.counts k : ℝ) * mu k *
        (∏ j : κ, serverFinProb mu s j (n.counts j) (n''.counts j)) *
        g (contRemoveOne n'' k) :=
    (Finset.sum_subset (Finset.subset_univ S₂) fun n'' _ hnS₂ ↦ by
      have hk0 : n''.counts k = 0 := by simpa [S₂] using hnS₂
      simp [hk0]).symm
  rw [h1, h2]
  refine Finset.sum_bij (fun n' _ ↦ ServerAllocation.acceptAllocation n' k)
    (fun n' hn' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [ServerAllocation.acceptAllocation_counts_of_lt (Finset.mem_filter.mp hn').2]; simp⟩)
    (fun n₁ hn₁ n₂ hn₂ heq ↦ by
      rw [← contRemoveOne_acceptAllocation_of_lt (Finset.mem_filter.mp hn₁).2 k,
        ← contRemoveOne_acceptAllocation_of_lt (Finset.mem_filter.mp hn₂).2 k, heq])
    (fun n'' hn'' ↦ ⟨contRemoveOne n'' k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      totalBusy_contRemoveOne_lt_Nserv (Finset.mem_filter.mp hn'').2⟩,
      acceptAllocation_contRemoveOne_of_pos (Finset.mem_filter.mp hn'').2⟩)
    (fun n' hn' ↦ ?_)
  have hlt := (Finset.mem_filter.mp hn').2
  have hcnt : (ServerAllocation.acceptAllocation n' k).counts k = n'.counts k + 1 := by
    rw [ServerAllocation.acceptAllocation_counts_of_lt hlt]; simp
  have hprod : ∏ j : κ, serverFinProb mu s j (n.counts j)
      ((ServerAllocation.acceptAllocation n' k).counts j) =
      serverFinProb mu s k (n.counts k) (n'.counts k + 1) *
        ∏ j ∈ Finset.univ.erase k, serverFinProb mu s j (n.counts j) (n'.counts j) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ serverFinProb mu s j (n.counts j)
        ((ServerAllocation.acceptAllocation n' k).counts j)) (Finset.mem_univ k), hcnt]
    exact congr_arg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [ServerAllocation.acceptAllocation_counts_of_lt hlt,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1])
  rw [hcnt, hprod, contRemoveOne_acceptAllocation_of_lt hlt k]; ring

/-- Kolmogorov forward differential identity for the multiclass binomial departure kernel. -/
theorem hasDerivAt_sum_departure_mul (mu : κ → ℝ) (n : ServerAllocation κ Nserv)
    (g : ServerAllocation κ Nserv → ℝ) (s : ℝ) :
    HasDerivAt
      (fun x ↦ ∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu x k (n.counts k) (n'.counts k)) * g n')
      (∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu s k (n.counts k) (n'.counts k)) *
          ∑ k : κ, (n'.counts k : ℝ) * mu k * (g (contRemoveOne n' k) - g n')) s := by
  have hterm : ∀ n' : ServerAllocation κ Nserv, HasDerivAt
      (fun x ↦ (∏ k : κ, serverFinProb mu x k (n.counts k) (n'.counts k)) * g n')
      ((∑ k : κ, (∏ j ∈ Finset.univ.erase k, serverFinProb mu s j (n.counts j) (n'.counts j)) *
        (((n'.counts k + 1 : ℕ) : ℝ) * mu k *
            serverFinProb mu s k (n.counts k) (n'.counts k + 1) -
          (n'.counts k : ℝ) * mu k * serverFinProb mu s k (n.counts k) (n'.counts k))) *
        g n') s :=
    fun n' ↦ ((HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun k x ↦ serverFinProb mu x k (n.counts k) (n'.counts k))
      fun k _ ↦ hasDerivAt_serverFinProb mu k (n.counts k) (n'.counts k) s).mul_const
      (g n')).congr_deriv (by simp only [smul_eq_mul])
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun n' _ ↦ hterm n').congr_deriv ?_
  have hswap : ∑ n' : ServerAllocation κ Nserv,
      (∑ k : κ, (∏ j ∈ Finset.univ.erase k, serverFinProb mu s j (n.counts j) (n'.counts j)) *
        (((n'.counts k + 1 : ℕ) : ℝ) * mu k *
            serverFinProb mu s k (n.counts k) (n'.counts k + 1) -
          (n'.counts k : ℝ) * mu k * serverFinProb mu s k (n.counts k) (n'.counts k))) * g n' =
      ∑ k : κ, (∑ n' : ServerAllocation κ Nserv,
        ((n'.counts k + 1 : ℕ) : ℝ) * mu k *
          serverFinProb mu s k (n.counts k) (n'.counts k + 1) *
          (∏ j ∈ Finset.univ.erase k, serverFinProb mu s j (n.counts j) (n'.counts j)) * g n' -
        ∑ n' : ServerAllocation κ Nserv,
          (n'.counts k : ℝ) * mu k *
            (∏ j : κ, serverFinProb mu s j (n.counts j) (n'.counts j)) * g n') := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ serverFinProb mu s j (n.counts j) (n'.counts j)) (Finset.mem_univ k)]; ring
  rw [hswap]; simp_rw [serverFinProb_sum_shift, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n' _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact Duhamel departure-semigroup identity on `[a, b] ⊆ [0, tH]` for `contQRej`. -/
theorem contQRej_duhamel (lam : κ → ℝ → ℝ) (mu : κ → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {tH : ℝ} (htH : 0 ≤ tH)
    (hlam_cont : ∀ k, ContinuousOn (lam k) (Set.Icc 0 tH))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ tH) (n : ServerAllocation κ Nserv) :
    contQRej (Nserv := Nserv) lam mu priceLaw tH a n =
      ∑ n' : ServerAllocation κ Nserv,
        (departurePMF mu hmu (sub_nonneg.mpr hab) n n').toReal *
          contQRej lam mu priceLaw tH b n' +
      ∫ τ in a..b, ∑ n' : ServerAllocation κ Nserv,
        (∏ k : κ, serverFinProb mu (τ - a) k (n.counts k) (n'.counts k)) *
          contArrivalDrift lam mu priceLaw tH τ (contQRej lam mu priceLaw tH τ) n' := by
  let P : ℝ → ServerAllocation κ Nserv → ℝ := fun τ n' ↦
    ∏ k : κ, serverFinProb mu (τ - a) k (n.counts k) (n'.counts k)
  let Qext : ℝ → ServerAllocation κ Nserv → ℝ := contQRejExt lam mu priceLaw tH
  let Ψ : ℝ → ℝ := fun τ ↦ ∑ n' : ServerAllocation κ Nserv, P τ n' * Qext τ n'
  have hP_der_n' : ∀ n' τ, HasDerivAt (fun x ↦ P x n') (deriv (fun x ↦ P x n') τ) τ :=
    fun n' τ ↦ by
      have h1 := HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun k s ↦ serverFinProb mu s k (n.counts k) (n'.counts k))
        fun k _ ↦ hasDerivAt_serverFinProb mu k (n.counts k) (n'.counts k) (τ - a)
      exact (h1.comp τ ((hasDerivAt_id τ).sub_const a)).differentiableAt.hasDerivAt
  have hΨ_deriv : ∀ τ ∈ Set.uIcc a b, HasDerivAt Ψ (-∑ n' : ServerAllocation κ Nserv, P τ n' *
      contArrivalDrift lam mu priceLaw tH τ (contQRej lam mu priceLaw tH τ) n') τ := by
    rw [Set.uIcc_of_le hab]; intro τ hτ
    have hτ_Icc : τ ∈ Set.Icc 0 tH := ⟨ha.trans hτ.1, hτ.2.trans hb⟩
    have hq_der : ∀ n', HasDerivAt (fun x ↦ Qext x n') (-contHJBDrift lam mu priceLaw tH τ
        (contQRej lam mu priceLaw tH τ) n') τ := fun n' ↦
      (hasDerivAt_pi.mp (hasDerivAt_contQRejExt lam mu priceLaw hint htH hlam_cont hτ_Icc)) n'
    have hP_der : HasDerivAt (fun x ↦ ∑ n', P x n' * Qext τ n')
        (∑ n', P τ n' * ∑ k : κ, (n'.counts k : ℝ) * mu k *
          (Qext τ (contRemoveOne n' k) - Qext τ n')) τ := by
      have h := (hasDerivAt_sum_departure_mul mu n (Qext τ) (τ - a)).comp τ
        ((hasDerivAt_id τ).sub_const a)
      simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using h
    refine (HasDerivAt.fun_sum fun n' _ ↦ (hP_der_n' n' τ).mul (hq_der n')).congr_deriv ?_
    have hP_val : ∑ n', deriv (fun x ↦ P x n') τ * Qext τ n' = ∑ n', P τ n' *
        ∑ k : κ, (n'.counts k : ℝ) * mu k * (Qext τ (contRemoveOne n' k) - Qext τ n') :=
      (HasDerivAt.fun_sum fun n' _ ↦ (hP_der_n' n' τ).mul_const (Qext τ n')).unique hP_der
    have hQ_eq : Qext τ = contQRej (Nserv := Nserv) lam mu priceLaw tH τ :=
      (contQRej_eq_contQRejExt (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont hτ_Icc).symm
    rw [Finset.sum_add_distrib, hP_val, hQ_eq, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n' _ ↦ by rw [contHJBDrift_apply]; ring
  have hcont_rhs : ContinuousOn (fun τ ↦ -∑ n' : ServerAllocation κ Nserv, P τ n' *
      contArrivalDrift lam mu priceLaw tH τ
        (contQRej lam mu priceLaw tH τ) n') (Set.uIcc a b) := by
    have hsub : Set.uIcc a b ⊆ Set.Icc 0 tH := by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb
    have hP_cont : ∀ n', Continuous fun τ ↦ P τ n' := fun n' ↦
      continuous_finsetProd _ fun k _ ↦ Differentiable.continuous fun x ↦
        (hasDerivAt_serverFinProb mu k (n.counts k) (n'.counts k) (x - a) |>.comp x
          ((hasDerivAt_id x).sub_const a)).differentiableAt
    have hq_cont := continuous_contQRej (Nserv := Nserv) lam mu priceLaw hint htH hlam_cont
    have harr_cont : Continuous fun τ ↦ ∑ n' : ServerAllocation κ Nserv, P τ n' *
        contArrivalDrift lam mu priceLaw tH (clampIcc tH τ)
          (contQRej lam mu priceLaw tH τ) n' := by
      refine continuous_finsetSum _ fun n' _ ↦ (hP_cont n').mul ?_
      simp only [contArrivalDrift_apply]; split_ifs
      · exact continuous_finsetSum _ fun k _ ↦ ((hlam_cont k).comp_continuous
          (continuous_clampIcc tH) (clampIcc_mem_Icc htH)).mul
          (continuous_contArrivalBonus_comp mu priceLaw hint tH k (continuous_clampIcc tH)
            ((continuous_apply _).comp hq_cont) ((continuous_apply _).comp hq_cont))
      · exact continuous_const
    exact (harr_cont.neg.continuousOn.mono hsub).congr fun τ hτ ↦ by
      simp only [Pi.neg_apply, clampIcc_eq_self (hsub hτ)]
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hcont_rhs.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  have hΨa : Ψ a = contQRej (Nserv := Nserv) lam mu priceLaw tH a n := by
    simp only [Ψ, P, sub_self, serverFinProb_zero_time]
    have hif : ∀ n' : ServerAllocation κ Nserv,
        (∏ k : κ, if n'.counts k = n.counts k then (1 : ℝ) else 0) =
          if n' = n then 1 else 0 := fun n' ↦ by
      by_cases hn' : n' = n
      · subst hn'; simp
      · have hex : ∃ k, n'.counts k ≠ n.counts k := by
          by_contra hall; push Not at hall; exact hn' (ServerAllocation.ext (funext hall))
        obtain ⟨k, hk⟩ := hex
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn']
        exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr fun h ↦ absurd h hk)
    simp only [hif, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (congrFun (contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont
      ⟨ha, hab.trans hb⟩) n).symm
  have hΨb : Ψ b = ∑ n' : ServerAllocation κ Nserv,
      (departurePMF mu hmu (sub_nonneg.mpr hab) n n').toReal *
        contQRej lam mu priceLaw tH b n' := by
    simp only [Ψ, P, departurePMF_toReal]
    exact Finset.sum_congr rfl fun n' _ ↦
      by rw [congrFun (contQRej_eq_contQRejExt lam mu priceLaw hint htH hlam_cont
        ⟨ha.trans hab, hb⟩) n']
  dsimp only [P] at hftc
  linarith [hftc, hΨa, hΨb]

end Duhamel

end Papers.arxiv_2203_08019

end
