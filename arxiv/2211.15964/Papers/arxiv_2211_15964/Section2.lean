module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. L. S. Prakasa Rao, "Remarks on some conditional generalized Borel-Cantelli lemmas",
arXiv:2211.15964 (2022-11-29), https://arxiv.org/abs/2211.15964.
Original paper copyright (c) 2022 B. L. S. Prakasa Rao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.BorelCantelli.Subsigma

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Conditional Power-Independence and Second Borel–Cantelli (`arXiv:2211.15964`, Section 2)

Lean 4 formalization of Section 2 of B. L. S. Prakasa Rao, *Remarks on some conditional
generalized Borel-Cantelli lemmas* (`arXiv:2211.15964`, 2022-11-29), built over
`MeasureTheory.condSetProb` from `PaperLib.Probability.BorelCantelli.Subsigma`.

## Main declarations

- Power conditional independence coefficient and tail-complement events:
  - `Papers.arxiv_2211_15964.IsPowerCondIndepCoeff`,
    `Papers.arxiv_2211_15964.isPowerCondIndepCoeff_def`,
    `Papers.arxiv_2211_15964.isPowerCondIndepCoeff_iff`,
    `Papers.arxiv_2211_15964.isPowerCondIndepCoeff_one_of_condIndep`
  - `Papers.arxiv_2211_15964.tailComplInter`,
    `Papers.arxiv_2211_15964.tailComplInter_def`,
    `Papers.arxiv_2211_15964.mem_tailComplInter`
- Conditional Balakrishnan–Stepanov second Borel–Cantelli theorem, Markov coefficient formula, and
  witnesses:
  - `Papers.arxiv_2211_15964.theorem_2_1_forward`,
    `Papers.arxiv_2211_15964.theorem_2_1_converse_counterexample`
  - `Papers.arxiv_2211_15964.powerCondIndepCoeff_markov_formula`,
    `Papers.arxiv_2211_15964.powerCondIndepCoeff_markov_formula_of_measurable`,
    `Papers.arxiv_2211_15964.witness_powerCondIndepCoeff_markov_formula`
  - `Papers.arxiv_2211_15964.witness_theorem_2_1_forward`

## Source correspondence

- `main.tex` (Section 2, lines 327–364):
  - Power-$A$ conditional independence coefficient (`main.tex:329–331`):
    `IsPowerCondIndepCoeff`, `isPowerCondIndepCoeff_one_of_condIndep`.
  - Tail complement event $A^*_n$ (`main.tex:333`): `tailComplInter`.
  - Theorem 2.1, `(2.2) → (2.1)` direction (`main.tex:335–360`): `theorem_2_1_forward`.
  - Conditional Markov coefficient formula (`main.tex:362–363`, repaired):
    `powerCondIndepCoeff_markov_formula`, `powerCondIndepCoeff_markov_formula_of_measurable`.

## Formalization Notes

- In `main.tex:335–360` (Theorem 2.1), the proof establishes the contrapositive of `(2.2) → (2.1)`
  and then concludes `(2.1) → (2.2)` without justification; in fact, `(2.1) → (2.2)` does not
  hold under the stated definition of `A*_n` alone, since `P(limsup A_n | ℱ) = 1` a.s. implies
  `P(A*_n | ℱ) = 0` a.s. for every `n`, leaving `α_n` unconstrained
  (`theorem_2_1_converse_counterexample`).
- In `main.tex:362–363`, the formula for the power-$A_n^c$ coefficient between $A_n^c$ and
  $A_{n+1}^c$ writes $A_{n+1}$ in place of $A_{n+1}^c$; `powerCondIndepCoeff_markov_formula`
  formalizes the repaired identity with `(A (n + 1))ᶜ`. Both items are documented in
  `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2211_15964

section PowerCondIndepDefs

/-- Power-`A` conditional independence coefficient between events `A` and `B` given `ℱ`:
`α ≥ 0` and
`condSetProb ℱ P (A ∩ B) =ᵐ[P] fun ω ↦ (condSetProb ℱ P A ω) ^ α * condSetProb ℱ P B ω`. -/
@[expose] def IsPowerCondIndepCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (A B : Set Ω) (α : ℝ) : Prop :=
  0 ≤ α ∧
    condSetProb ℱ P (A ∩ B) =ᵐ[P] fun ω ↦ (condSetProb ℱ P A ω) ^ α * condSetProb ℱ P B ω

/-- Definitional equality unfolding `IsPowerCondIndepCoeff`. -/
theorem isPowerCondIndepCoeff_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) (A B : Set Ω) (α : ℝ) :
    IsPowerCondIndepCoeff ℱ P A B α =
      (0 ≤ α ∧ condSetProb ℱ P (A ∩ B) =ᵐ[P]
        fun ω ↦ (condSetProb ℱ P A ω) ^ α * condSetProb ℱ P B ω) := rfl

@[simp, grind =]
theorem isPowerCondIndepCoeff_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {A B : Set Ω} {α : ℝ} :
    IsPowerCondIndepCoeff ℱ P A B α ↔
      0 ≤ α ∧ condSetProb ℱ P (A ∩ B) =ᵐ[P]
        fun ω ↦ (condSetProb ℱ P A ω) ^ α * condSetProb ℱ P B ω := Iff.rfl

/-- Conditional independence of `A` and `B` given `ℱ` yields `IsPowerCondIndepCoeff`
with `α = 1`. -/
theorem isPowerCondIndepCoeff_one_of_condIndep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {A B : Set Ω}
    (h : condSetProb ℱ P (A ∩ B) =ᵐ[P] condSetProb ℱ P A * condSetProb ℱ P B) :
    IsPowerCondIndepCoeff ℱ P A B 1 := by
  refine isPowerCondIndepCoeff_iff.mpr ⟨zero_le_one, h.mono fun ω hω ↦ ?_⟩
  simpa only [Pi.mul_apply, Real.rpow_one] using hω

/-- Tail complement intersection `⋂ k ≥ n, (A k)ᶜ` of a sequence of sets `A : ℕ → Set Ω`. -/
@[expose] def tailComplInter {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  ⋂ k ≥ n, (A k)ᶜ

/-- Definitional equality unfolding `tailComplInter`. -/
theorem tailComplInter_def {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) :
    tailComplInter A n = ⋂ k ≥ n, (A k)ᶜ := rfl

@[simp, grind =]
theorem mem_tailComplInter {Ω : Type*} {A : ℕ → Set Ω} {n : ℕ} {ω : Ω} :
    ω ∈ tailComplInter A n ↔ ∀ k ≥ n, ω ∉ A k := by
  simp [tailComplInter_def]

end PowerCondIndepDefs

section BalakrishnanStepanov

private lemma tailComplInter_succ_inter {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) :
    (A n)ᶜ ∩ tailComplInter A (n + 1) = tailComplInter A n := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_tailComplInter]
  refine ⟨fun ⟨hn, hsucc⟩ k hk ↦ ?_, fun h ↦ ⟨h n le_rfl, fun k hk ↦ h k (by omega)⟩⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact hn
  · exact hsucc k hlt

private lemma monotone_tailComplInter {Ω : Type*} (A : ℕ → Set Ω) :
    Monotone (tailComplInter A) := by
  intro m n hmn ω hω
  simp only [mem_tailComplInter] at hω ⊢
  exact fun k hk ↦ hω k (hmn.trans hk)

private lemma iUnion_tailComplInter_succ_eq_compl_limsup {Ω : Type*} (A : ℕ → Set Ω) :
    (⋃ m : ℕ, tailComplInter A (m + 1)) = (limsup A atTop)ᶜ := by
  ext ω
  rw [Set.mem_compl_iff, Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion, Set.mem_iUnion, mem_tailComplInter, Set.mem_iInter,
    not_forall, not_exists]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun k hk ↦ hm k (by omega)⟩⟩

private lemma measurableSet_tailComplInter {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n)) {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet (tailComplInter A n) := by
  rw [tailComplInter_def]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun (hk : n ≤ k) ↦
    (hA k (hn.trans hk)).compl

private lemma measurableSet_limsup_ge_one {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n)) : MeasurableSet (limsup A atTop) := by
  rw [← compl_compl (limsup A atTop), ← iUnion_tailComplInter_succ_eq_compl_limsup A]
  exact (MeasurableSet.iUnion fun m ↦ measurableSet_tailComplInter hA (Nat.le_add_left 1 m)).compl

private lemma one_sub_rpow_le_exp_neg_mul {p a : ℝ} (hp1 : p ≤ 1) (ha : 0 ≤ a) :
    (1 - p) ^ a ≤ Real.exp (-(a * p)) := by
  calc (1 - p) ^ a ≤ (Real.exp (-p)) ^ a :=
        Real.rpow_le_rpow (sub_nonneg.mpr hp1) (Real.one_sub_le_exp_neg p) ha
    _ = Real.exp (-p * a) := (Real.exp_mul (-p) a).symm
    _ = Real.exp (-(a * p)) := by ring_nf

/-- Conditional Balakrishnan–Stepanov second Borel–Cantelli theorem (`(2.2) → (2.1)` direction):
if `ℱ ≤ mΩ`, `A n` is measurable for `n ≥ 1`, `α n` is the power-`(A n)ᶜ` conditional independence
coefficient between `(A n)ᶜ` and `tailComplInter A (n + 1)` given `ℱ`, and
`∑ n ∈ Icc 1 N, α n * condSetProb ℱ P (A n) ω → +∞` almost surely, then
`condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1` and `P (limsup A atTop) = 1`. -/
theorem theorem_2_1_forward {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hℱ : ℱ ≤ mΩ) {A : ℕ → Set Ω}
    (hA : ∀ n ≥ 1, MeasurableSet (A n)) {α : ℕ → ℝ}
    (hcoeff : ∀ n ≥ 1, IsPowerCondIndepCoeff ℱ P (A n)ᶜ (tailComplInter A (n + 1)) (α n))
    (hdiv : ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, α n * condSetProb ℱ P (A n) ω) atTop atTop) :
    condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1 ∧ P (limsup A atTop) = 1 := by
  have h_alpha_nn : ∀ n ≥ 1, 0 ≤ α n := fun n hn ↦ (isPowerCondIndepCoeff_iff.mp (hcoeff n hn)).1
  have h_step : ∀ n ≥ 1, condSetProb ℱ P (tailComplInter A n) =ᵐ[P]
      fun ω ↦ (1 - condSetProb ℱ P (A n) ω) ^ α n *
        condSetProb ℱ P (tailComplInter A (n + 1)) ω := fun n hn ↦ by
    have h_eq := (isPowerCondIndepCoeff_iff.mp (hcoeff n hn)).2
    rw [tailComplInter_succ_inter] at h_eq
    filter_upwards [h_eq, condSetProb_compl_ae hℱ (hA n hn)] with ω hω hcω
    simp only [Pi.sub_apply, Pi.one_apply] at hcω
    rw [hω, hcω]
  have h_all : ∀ᵐ ω ∂P,
      (∀ n ≥ 1, condSetProb ℱ P (tailComplInter A n) ω =
        (1 - condSetProb ℱ P (A n) ω) ^ α n *
          condSetProb ℱ P (tailComplInter A (n + 1)) ω) ∧
      (∀ n ≥ 1, 0 ≤ condSetProb ℱ P (A n) ω ∧ condSetProb ℱ P (A n) ω ≤ 1) ∧
      (∀ n ≥ 1, 0 ≤ condSetProb ℱ P (tailComplInter A n) ω ∧
        condSetProb ℱ P (tailComplInter A n) ω ≤ 1) := by
    have h1 : ∀ᵐ ω ∂P, ∀ n ≥ 1, condSetProb ℱ P (tailComplInter A n) ω =
        (1 - condSetProb ℱ P (A n) ω) ^ α n * condSetProb ℱ P (tailComplInter A (n + 1)) ω :=
      ae_all_iff.mpr fun n ↦
        if hn : 1 ≤ n then (h_step n hn).mono fun _ h _ ↦ h
        else ae_of_all _ fun _ h ↦ absurd h hn
    have h2 : ∀ᵐ ω ∂P, ∀ n ≥ 1, 0 ≤ condSetProb ℱ P (A n) ω ∧ condSetProb ℱ P (A n) ω ≤ 1 :=
      ae_all_iff.mpr fun n ↦ (condSetProb_nonneg_ae ℱ P (A n)).and
        (condSetProb_le_one_ae ℱ P (A n)) |>.mono fun ω hω _ ↦ hω
    have h3 : ∀ᵐ ω ∂P, ∀ n ≥ 1, 0 ≤ condSetProb ℱ P (tailComplInter A n) ω ∧
        condSetProb ℱ P (tailComplInter A n) ω ≤ 1 :=
      ae_all_iff.mpr fun n ↦ (condSetProb_nonneg_ae ℱ P (tailComplInter A n)).and
        (condSetProb_le_one_ae ℱ P (tailComplInter A n)) |>.mono fun ω hω _ ↦ hω
    filter_upwards [h1, h2, h3] with ω a b c
    exact ⟨a, b, c⟩
  have h_tail_zero : ∀ n ≥ 1, condSetProb ℱ P (tailComplInter A n) =ᵐ[P] 0 := fun n hn ↦ by
    filter_upwards [hdiv, h_all] with ω hω_div ⟨hω_rec, hω_A, hω_T⟩
    have h_iter : ∀ k : ℕ,
        condSetProb ℱ P (tailComplInter A n) ω ≤
          Real.exp (-∑ i ∈ Finset.Ico n (n + k), α i * condSetProb ℱ P (A i) ω) *
            condSetProb ℱ P (tailComplInter A (n + k)) ω := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hnk : 1 ≤ n + k := by omega
        have h_one_step :
            condSetProb ℱ P (tailComplInter A (n + k)) ω ≤
              Real.exp (-(α (n + k) * condSetProb ℱ P (A (n + k)) ω)) *
                condSetProb ℱ P (tailComplInter A (n + k + 1)) ω := by
          rw [hω_rec (n + k) hnk]
          exact mul_le_mul_of_nonneg_right
            (one_sub_rpow_le_exp_neg_mul (hω_A (n + k) hnk).2 (h_alpha_nn (n + k) hnk))
            (hω_T (n + k + 1) (by omega)).1
        have h_mul := ih.trans (mul_le_mul_of_nonneg_left h_one_step (Real.exp_nonneg _))
        rw [← mul_assoc, ← Real.exp_add] at h_mul
        have h_ico :
            -∑ i ∈ Finset.Ico n (n + k), α i * condSetProb ℱ P (A i) ω +
                -(α (n + k) * condSetProb ℱ P (A (n + k)) ω) =
              -∑ i ∈ Finset.Ico n (n + (k + 1)), α i * condSetProb ℱ P (A i) ω := by
          rw [show n + (k + 1) = (n + k) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega)]
          ring
        rw [h_ico] at h_mul
        simpa only [add_assoc] using h_mul
    have h_exp_le : ∀ k : ℕ,
        condSetProb ℱ P (tailComplInter A n) ω ≤
          Real.exp (-∑ i ∈ Finset.Ico n (n + k), α i * condSetProb ℱ P (A i) ω) := fun k ↦
      (h_iter k).trans (mul_le_of_le_one_right (Real.exp_nonneg _)
        (hω_T (n + k) (by omega)).2)
    have h_tail_div :
        Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Ico n (n + k), α i * condSetProb ℱ P (A i) ω)
          atTop atTop := by
      have h_split : ∀ᶠ k : ℕ in atTop,
          ∑ i ∈ Finset.Ico n (n + k), α i * condSetProb ℱ P (A i) ω =
            (∑ i ∈ Finset.Icc 1 (n + k - 1), α i * condSetProb ℱ P (A i) ω) -
              ∑ i ∈ Finset.Ico 1 n, α i * condSetProb ℱ P (A i) ω := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have h_icc : Finset.Icc 1 (n + k - 1) = Finset.Ico 1 (n + k) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [h_icc, ← Finset.sum_Ico_consecutive (fun i ↦ α i * condSetProb ℱ P (A i) ω) hn
          (by omega)]
        ring
      have h_idx : Tendsto (fun k : ℕ ↦ n + k - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 1, fun k hk ↦ by omega⟩
      have h_comp : Tendsto (fun k : ℕ ↦
          (∑ i ∈ Finset.Icc 1 (n + k - 1), α i * condSetProb ℱ P (A i) ω) -
            ∑ i ∈ Finset.Ico 1 n, α i * condSetProb ℱ P (A i) ω) atTop atTop := by
        simpa only [Function.comp_def, sub_eq_add_neg] using
          (hω_div.comp h_idx).atTop_add tendsto_const_nhds
      exact h_comp.congr' (h_split.mono fun k hk ↦ hk.symm)
    have h_exp_zero : Tendsto (fun k : ℕ ↦
        Real.exp (-∑ i ∈ Finset.Ico n (n + k), α i * condSetProb ℱ P (A i) ω)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_tail_div)
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds h_exp_zero
      (Eventually.of_forall h_exp_le)) (hω_T n hn).1
  have h_compl_zero : condSetProb ℱ P (limsup A atTop)ᶜ =ᵐ[P] 0 := by
    have h_mono := ae_tendsto_condSetProb_iUnion_of_monotone P hℱ
      (fun m ↦ measurableSet_tailComplInter hA (Nat.le_add_left 1 m))
      (fun _ _ hab ↦ monotone_tailComplInter A (Nat.add_le_add_right hab 1))
    rw [iUnion_tailComplInter_succ_eq_compl_limsup A] at h_mono
    have h_ae_seq : ∀ᵐ ω ∂P, ∀ m : ℕ, condSetProb ℱ P (tailComplInter A (m + 1)) ω = 0 :=
      ae_all_iff.mpr fun m ↦ h_tail_zero (m + 1) (Nat.le_add_left 1 m)
    filter_upwards [h_mono, h_ae_seq] with ω hω_lim hω_seq
    have h_const : Tendsto (fun m : ℕ ↦ condSetProb ℱ P (tailComplInter A (m + 1)) ω) atTop
        (𝓝 0) := (tendsto_const_nhds (x := (0 : ℝ))).congr fun m ↦ (hω_seq m).symm
    exact tendsto_nhds_unique hω_lim h_const
  have h_lim_meas := measurableSet_limsup_ge_one hA
  have h_ce_one : condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1 := by
    filter_upwards [condSetProb_compl_ae hℱ h_lim_meas, h_compl_zero] with ω hc hz
    simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at hc hz ⊢
    linarith
  have h_compl_meas0 : P (limsup A atTop)ᶜ = 0 :=
    measure_compl_eq_zero_of_condSetProb_eq_one hℱ h_lim_meas h_ce_one
  exact ⟨h_ce_one, (prob_compl_eq_zero_iff h_lim_meas).mp h_compl_meas0⟩

/-- Counterexample showing that the converse `(2.1) → (2.2)` stated in `main.tex:335–360` fails
without additional non-degeneracy hypotheses on `tailComplInter A (n + 1)`: on `Bool` with fair
Bernoulli measure and `ℱ = ⊥`, alternating `A n = {true}` / `{false}` with `α n = (1 / 2) ^ n > 0`
satisfies `P (limsup A atTop) = 1` and `condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1`, as well as
`IsPowerCondIndepCoeff` for all `n ≥ 1`, while the weighted series converges everywhere instead of
diverging. -/
theorem theorem_2_1_converse_counterexample :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (A : ℕ → Set Bool) (α : ℕ → ℝ),
      (∀ n ≥ 1, MeasurableSet (A n)) ∧
      (∀ n ≥ 1, 0 < α n) ∧
      ∃ (ℱ : MeasurableSpace Bool), ℱ ≤ (inferInstance : MeasurableSpace Bool) ∧
        (∀ n ≥ 1, IsPowerCondIndepCoeff ℱ P (A n)ᶜ (tailComplInter A (n + 1)) (α n)) ∧
        condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1 ∧
        P (limsup A atTop) = 1 ∧
        ∀ ω : Bool, ¬ Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, α n * condSetProb ℱ P (A n) ω)
          atTop atTop := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let A : ℕ → Set Bool := fun n ↦ if n % 2 = 0 then {true} else {false}
  let α : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hA_meas : ∀ n ≥ 1, MeasurableSet (A n) := fun n _ ↦ by
    dsimp only [A]; split_ifs <;> exact measurableSet_singleton _
  have h_empty : ∀ n : ℕ, tailComplInter A (n + 1) = ∅ := fun n ↦ by
    ext b
    simp only [mem_tailComplInter, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    by_cases hb : b = true
    · subst hb
      by_cases hpar : (n + 1) % 2 = 0
      · exact ⟨n + 1, le_rfl, by simp [A, hpar]⟩
      · exact ⟨n + 2, by omega, by simp [A, show (n + 2) % 2 = 0 by omega]⟩
    · have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      by_cases hpar : (n + 1) % 2 = 0
      · refine ⟨n + 2, by omega, ?_⟩
        have hn2 : ¬ n % 2 = 0 := by omega
        simp [A, hn2]
      · exact ⟨n + 1, le_rfl, by simp [A, hpar]⟩
  have hcoeff : ∀ n ≥ 1, IsPowerCondIndepCoeff (⊥ : MeasurableSpace Bool) P (A n)ᶜ
      (tailComplInter A (n + 1)) (α n) := fun n _ ↦ by
    rw [isPowerCondIndepCoeff_iff, h_empty n, Set.inter_empty, condSetProb_empty]
    exact ⟨pow_nonneg (by norm_num) _, ae_of_all _ fun ω ↦ by simp⟩
  have h_limsup : limsup A atTop = Set.univ := by
    ext b
    simp only [mem_limsup_iff_frequently_mem, Filter.frequently_atTop, Set.mem_univ, iff_true]
    intro N
    by_cases hb : b = true
    · subst hb; exact ⟨2 * (N + 1), by omega, by simp [A]⟩
    · have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf; exact ⟨2 * (N + 1) + 1, by omega, by simp [A]⟩
  have h_ce_one : condSetProb (⊥ : MeasurableSpace Bool) P (limsup A atTop) =ᵐ[P] 1 := by
    rw [h_limsup, condSetProb_univ bot_le]
  have h_P_one : P (limsup A atTop) = 1 := by
    rw [h_limsup, measure_univ]
  have h_not_div : ∀ ω : Bool,
      ¬ Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N,
        α n * condSetProb (⊥ : MeasurableSpace Bool) P (A n) ω) atTop atTop := by
    intro ω h_lim
    have h_le : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N,
        α n * condSetProb (⊥ : MeasurableSpace Bool) P (A n) ω ≤ 1 := fun N ↦ by
      have h_pt : ∀ n : ℕ,
          α n * condSetProb (⊥ : MeasurableSpace Bool) P (A n) ω ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
        have h_prob : condSetProb (⊥ : MeasurableSpace Bool) P (A n) ω ≤ 1 := by
          have hm : MeasurableSet (A n) := by
            dsimp only [A]; split_ifs <;> exact measurableSet_singleton _
          rw [condSetProb_apply, condExp_bot]
          dsimp only
          rw [integral_indicator_one hm]
          exact measureReal_le_one
        exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) h_prob
      calc ∑ n ∈ Finset.Icc 1 N, α n * condSetProb (⊥ : MeasurableSpace Bool) P (A n) ω
          ≤ ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n := Finset.sum_le_sum fun n _ ↦ h_pt n
        _ ≤ ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n - 1 := by
            have h_sub : Finset.Icc 1 N = (Finset.range (N + 1)).erase 0 := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
            rw [h_sub, Finset.sum_erase_eq_sub (by simp), pow_zero]
        _ ≤ (∑' n : ℕ, (1 / 2 : ℝ) ^ n) - 1 := by
            gcongr
            exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
              (Finset.range (N + 1)) fun k _ ↦ pow_nonneg (by norm_num) _
        _ = 1 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
    obtain ⟨N, hN⟩ := (h_lim.eventually_gt_atTop 1).exists
    exact absurd (hN.trans_le (h_le N)) (lt_irrefl 1)
  exact ⟨P, inferInstance, A, α, hA_meas, fun n _ ↦ pow_pos (by norm_num) _,
    ⊥, bot_le, hcoeff, h_ce_one, h_P_one, h_not_div⟩

/-- Repaired conditional Markov power-coefficient formula: if
`IsPowerCondIndepCoeff ℱ P (A n)ᶜ (A (n + 1))ᶜ (β n)` and almost surely
`0 < condSetProb ℱ P ((A n)ᶜ ∩ (A (n + 1))ᶜ) ω`, `0 < condSetProb ℱ P (A (n + 1))ᶜ ω`, and
`condSetProb ℱ P (A n)ᶜ ω < 1`, then almost surely
`(Real.log (condSetProb ℱ P ((A n)ᶜ ∩ (A (n + 1))ᶜ) ω) -`
`Real.log (condSetProb ℱ P (A (n + 1))ᶜ ω)) / Real.log (condSetProb ℱ P (A n)ᶜ ω)` equals `β n`. -/
theorem powerCondIndepCoeff_markov_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {A : ℕ → Set Ω} {β : ℕ → ℝ} {n : ℕ}
    (hcoeff : IsPowerCondIndepCoeff ℱ P (A n)ᶜ (A (n + 1))ᶜ (β n))
    (hinter_pos : ∀ᵐ ω ∂P, 0 < condSetProb ℱ P ((A n)ᶜ ∩ (A (n + 1))ᶜ) ω)
    (hnext_pos : ∀ᵐ ω ∂P, 0 < condSetProb ℱ P (A (n + 1))ᶜ ω)
    (hlt_one : ∀ᵐ ω ∂P, condSetProb ℱ P (A n)ᶜ ω < 1) :
    ∀ᵐ ω ∂P, β n =
      (Real.log (condSetProb ℱ P ((A n)ᶜ ∩ (A (n + 1))ᶜ) ω) -
        Real.log (condSetProb ℱ P (A (n + 1))ᶜ ω)) /
        Real.log (condSetProb ℱ P (A n)ᶜ ω) := by
  obtain ⟨hβ0, h_eq⟩ := isPowerCondIndepCoeff_iff.mp hcoeff
  filter_upwards [h_eq, hinter_pos, hnext_pos, hlt_one,
    condSetProb_nonneg_ae ℱ P (A n)ᶜ] with ω hω h_int_pos h_nxt_pos h_lt1 h_nn
  simp only [Pi.zero_apply] at h_nn
  rcases eq_or_lt_of_le h_nn with h0 | ha_pos
  · have hβ_zero : β n = 0 := by
      by_contra hβ_ne
      have hr0 : (condSetProb ℱ P (A n)ᶜ ω) ^ β n = 0 := by
        rw [← h0, Real.zero_rpow hβ_ne]
      rw [hr0, zero_mul] at hω
      exact h_int_pos.ne' hω
    rw [hβ_zero, ← h0, Real.log_zero, div_zero]
  · have hlog_neg : Real.log (condSetProb ℱ P (A n)ᶜ ω) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one ha_pos h_lt1.ne
    have hrpow_pos : 0 < (condSetProb ℱ P (A n)ᶜ ω) ^ β n := Real.rpow_pos_of_pos ha_pos _
    rw [hω, Real.log_mul hrpow_pos.ne' h_nxt_pos.ne', Real.log_rpow ha_pos, add_sub_cancel_right,
      mul_div_cancel_right₀ _ hlog_neg]

/-- Measurable-event variant of the conditional Markov power-coefficient formula: when `A n` and
`A (n + 1)` are measurable on a probability space, positivity of
`condSetProb ℱ P ((A n)ᶜ ∩ (A (n + 1))ᶜ) ω` implies positivity of `condSetProb ℱ P (A (n + 1))ᶜ ω`
almost surely. -/
theorem powerCondIndepCoeff_markov_formula_of_measurable {Ω : Type*} {ℱ : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} {β : ℕ → ℝ}
    {n : ℕ} (hAn : MeasurableSet (A n)) (hAn1 : MeasurableSet (A (n + 1)))
    (hcoeff : IsPowerCondIndepCoeff ℱ P (A n)ᶜ (A (n + 1))ᶜ (β n))
    (hinter_pos : ∀ᵐ ω ∂P, 0 < condSetProb ℱ P ((A n)ᶜ ∩ (A (n + 1))ᶜ) ω)
    (hlt_one : ∀ᵐ ω ∂P, condSetProb ℱ P (A n)ᶜ ω < 1) :
    ∀ᵐ ω ∂P, β n =
      (Real.log (condSetProb ℱ P ((A n)ᶜ ∩ (A (n + 1))ᶜ) ω) -
        Real.log (condSetProb ℱ P (A (n + 1))ᶜ ω)) /
        Real.log (condSetProb ℱ P (A n)ᶜ ω) := by
  have hnext_pos : ∀ᵐ ω ∂P, 0 < condSetProb ℱ P (A (n + 1))ᶜ ω := by
    have hmono := condSetProb_mono_ae ℱ P (hAn.compl.inter hAn1.compl) hAn1.compl
      Set.inter_subset_right
    filter_upwards [hinter_pos, hmono] with ω hpos hle
    exact hpos.trans_le hle
  exact powerCondIndepCoeff_markov_formula hcoeff hinter_pos hnext_pos hlt_one

end BalakrishnanStepanov

section ProductBernoulliWitness

private lemma condSetProb_comap_fst_prod_singleton {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    (b : Bool) {T : Set β} (hT : MeasurableSet T) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      (({b} : Set Bool) ×ˢ T) =ᵐ[μ₁.prod μ₂] fun ω ↦ if ω.1 = b then μ₂.real T else 0 := by
  let instProd : MeasurableSpace (Bool × β) := Prod.instMeasurableSpace
  let m : MeasurableSpace (Bool × β) := MeasurableSpace.comap Prod.fst inferInstance
  let E : Set (Bool × β) := ({b} : Set Bool) ×ˢ T
  let g : Bool × β → ℝ := fun ω ↦ if ω.1 = b then μ₂.real T else 0
  have hE : @MeasurableSet (Bool × β) instProd E := (measurableSet_singleton b).prod hT
  have hm : m ≤ instProd := measurable_fst.comap_le
  have hg_sm : StronglyMeasurable[m] g := (Measurable.comp (f := Prod.fst)
    (g := fun x : Bool ↦ if x = b then μ₂.real T else 0) measurable_from_top
    (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable g (μ₁.prod μ₂) := Integrable.of_mem_Icc (min 0 (μ₂.real T))
    (max 0 (μ₂.real T)) (hg_sm.mono hm).aestronglyMeasurable.aemeasurable
    (ae_of_all _ fun ω ↦ by by_cases h : ω.1 = b <;> simp [g, h])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hS with ⟨B, hB, rfl⟩
  have hg_ind : Set.indicator (B ×ˢ Set.univ) g =
      Set.indicator ((B ∩ {b}) ×ˢ Set.univ) (fun _ ↦ μ₂.real T) := by
    ext ω; dsimp only [Set.indicator, g]; split_ifs <;> simp_all
  have hlhs : ∫ ω in B ×ˢ Set.univ, g ω ∂μ₁.prod μ₂ = μ₁.real (B ∩ {b}) * μ₂.real T := by
    rw [← integral_indicator (hB.prod MeasurableSet.univ), hg_ind,
      integral_indicator ((hB.inter (measurableSet_singleton b)).prod MeasurableSet.univ),
      setIntegral_const, smul_eq_mul, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  have hrhs : ∫ ω in B ×ˢ Set.univ, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂ =
      μ₁.real (B ∩ {b}) * μ₂.real T := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      show (B ×ˢ Set.univ) ∩ E = (B ∩ {b}) ×ˢ T by ext ω; simp [E, and_assoc, and_left_comm],
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change ∫ ω in Prod.fst ⁻¹' B, g ω ∂μ₁.prod μ₂ =
    ∫ ω in Prod.fst ⁻¹' B, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂
  rw [show (Prod.fst : Bool × β → Bool) ⁻¹' B = B ×ˢ Set.univ by ext ω; simp, hlhs, hrhs]

private lemma condSetProb_comap_fst_prod_union {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    {T₁ T₂ : Set β} (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      (({true} : Set Bool) ×ˢ T₁ ∪ ({false} : Set Bool) ×ˢ T₂) =ᵐ[μ₁.prod μ₂]
        fun ω ↦ if ω.1 then μ₂.real T₁ else μ₂.real T₂ := by
  have h_disj : Disjoint (({true} : Set Bool) ×ˢ T₁) (({false} : Set Bool) ×ˢ T₂) :=
    Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by simp_all
  have hadd := condSetProb_add_ae (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
    ((measurableSet_singleton true).prod hT₁) ((measurableSet_singleton false).prod hT₂) h_disj
  filter_upwards [hadd, condSetProb_comap_fst_prod_singleton μ₁ μ₂ true hT₁,
    condSetProb_comap_fst_prod_singleton μ₁ μ₂ false hT₂] with ω ha ht hf
  simp only [Pi.add_apply] at ha
  rw [ha, ht, hf]
  cases ω.1 <;> simp

private lemma bernoulli_half_measure_true (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {b} = ENNReal.ofReal (1 / 2 : ℝ) := by
  cases b
  · rw [← ofReal_measureReal (h := measure_ne_top _ _),
      bernoulliMeasure_real_apply_of_notMem_of_mem ⟨1 / 2, by norm_num⟩
        (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
    norm_num
  · rw [← ofReal_measureReal (h := measure_ne_top _ _),
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
        (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]

private lemma infinitePi_half_pair_measure (i j : ℕ) (hij : i ≠ j) :
    (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩))
      ({x : ℕ → Bool | x i = true} ∩ {x : ℕ → Bool | x j = true}) =
        ENNReal.ofReal (1 / 4 : ℝ) := by
  let μ_snd := Measure.infinitePi
    (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
  have h_eq : ({x : ℕ → Bool | x i = true} ∩ {x : ℕ → Bool | x j = true}) =
      Set.pi (({i, j} : Finset ℕ) : Set ℕ) fun _ ↦ ({true} : Set Bool) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hi, hj⟩ k hk ↦ by rcases hk with rfl | rfl <;> assumption,
      fun h ↦ ⟨h i (Or.inl rfl), h j (Or.inr rfl)⟩⟩
  rw [h_eq, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true,
    Finset.prod_pair hij, bernoulli_half_measure_true true, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Non-vacuity witness for the conditional Markov power-coefficient formula with a genuinely
non-unit exponent `β = 2` on `Bool × (ℕ → Bool)` with `ℱ = MeasurableSpace.comap Prod.fst`. -/
theorem witness_powerCondIndepCoeff_markov_formula :
    let μ₁ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let μ₂ : Measure (ℕ → Bool) :=
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
    let P : Measure (Bool × (ℕ → Bool)) := μ₁.prod μ₂
    let U : Set (ℕ → Bool) := {x | x 0 = true}
    let V : Set (ℕ → Bool) :=
      {x | (x 0 = true ∧ x 1 = true ∧ x 2 = true) ∨
        (x 0 = false ∧ (x 1 = true ∨ x 2 = true))}
    let A : ℕ → Set (Bool × (ℕ → Bool)) := fun n ↦
      if n = 0 then (Set.univ ×ˢ U)ᶜ else (Set.univ ×ˢ V)ᶜ
    IsProbabilityMeasure P ∧
      MeasurableSet (A 0) ∧ MeasurableSet (A 1) ∧
      IsPowerCondIndepCoeff (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance) P (A 0)ᶜ (A 1)ᶜ 2 ∧
      (∀ᵐ ω ∂P, 0 < condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance) P ((A 0)ᶜ ∩ (A 1)ᶜ) ω) ∧
      (∀ᵐ ω ∂P, 0 < condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance) P (A 1)ᶜ ω) ∧
      (∀ᵐ ω ∂P, condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance) P (A 0)ᶜ ω < 1) ∧
      (∀ᵐ ω ∂P, (2 : ℝ) =
        (Real.log (condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
          inferInstance) P ((A 0)ᶜ ∩ (A 1)ᶜ) ω) -
          Real.log (condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
            inferInstance) P (A 1)ᶜ ω)) /
        Real.log (condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
          inferInstance) P (A 0)ᶜ ω)) := by
  intro μ₁ μ₂ P U V A
  have h_mU : MeasurableSet U := (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have h_mV : MeasurableSet V := by
    have hm0 : MeasurableSet {x : ℕ → Bool | x 0 = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply 0)
    have hm0f : MeasurableSet {x : ℕ → Bool | x 0 = false} :=
      (measurableSet_singleton false).preimage (measurable_pi_apply 0)
    have hm1 : MeasurableSet {x : ℕ → Bool | x 1 = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply 1)
    have hm2 : MeasurableSet {x : ℕ → Bool | x 2 = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply 2)
    have hV_eq : V = ({x : ℕ → Bool | x 0 = true} ∩
          ({x : ℕ → Bool | x 1 = true} ∩ {x : ℕ → Bool | x 2 = true})) ∪
        ({x : ℕ → Bool | x 0 = false} ∩
          ({x : ℕ → Bool | x 1 = true} ∪ {x : ℕ → Bool | x 2 = true})) := by
      ext x; simp [V, Set.mem_inter_iff, Set.mem_union]
    rw [hV_eq]
    exact (hm0.inter (hm1.inter hm2)).union (hm0f.inter (hm1.union hm2))
  have hA0_m : MeasurableSet (A 0) := (MeasurableSet.univ.prod h_mU).compl
  have hA1_m : MeasurableSet (A 1) := (MeasurableSet.univ.prod h_mV).compl
  have h_pi3 : ∀ b₀ b₁ b₂ : Bool,
      μ₂ {x : ℕ → Bool | x 0 = b₀ ∧ x 1 = b₁ ∧ x 2 = b₂} = ENNReal.ofReal (1 / 8 : ℝ) := by
    intro b₀ b₁ b₂
    let f : ℕ → Set Bool := fun i ↦ if i = 0 then {b₀} else if i = 1 then {b₁} else {b₂}
    have h_eq : {x : ℕ → Bool | x 0 = b₀ ∧ x 1 = b₁ ∧ x 2 = b₂} =
        Set.pi (({0, 1, 2} : Finset ℕ) : Set ℕ) f := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨h0, h1, h2⟩ i hi ↦ by
          rcases hi with rfl | rfl | rfl <;> simp [f, h0, h1, h2],
        fun h ↦ ⟨by simpa [f] using h 0 (Or.inl rfl),
          by simpa [f] using h 1 (Or.inr (Or.inl rfl)),
          by simpa [f] using h 2 (Or.inr (Or.inr rfl))⟩⟩
    rw [h_eq, Measure.infinitePi_pi _ (fun i _ ↦ by
        dsimp only [f]; split_ifs <;> exact measurableSet_singleton _)]
    have h_prod : (∏ i ∈ ({0, 1, 2} : Finset ℕ),
        bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ (f i)) =
        ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [f, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide]
      rw [bernoulli_half_measure_true b₀, bernoulli_half_measure_true b₁,
        bernoulli_half_measure_true b₂]
    rw [h_prod, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h_U_eval : μ₂.real U = 1 / 2 := by
    rw [measureReal_def, show U = (fun x : ℕ → Bool ↦ x 0) ⁻¹' {true} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, bernoulli_half_measure_true true,
      ENNReal.toReal_ofReal (by norm_num)]
  have h_UV_eval : μ₂.real (U ∩ V) = 1 / 8 := by
    have h_eq : U ∩ V = {x : ℕ → Bool | x 0 = true ∧ x 1 = true ∧ x 2 = true} := by
      ext x; cases hx0 : x 0 <;> simp [U, V, hx0]
    rw [h_eq, measureReal_def, h_pi3 true true true, ENNReal.toReal_ofReal (by norm_num)]
  have h_V_eval : μ₂.real V = 1 / 2 := by
    have h_disj1 : Disjoint {x : ℕ → Bool | x 0 = true ∧ x 1 = true ∧ x 2 = true}
        ({x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = true} ∪
         {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = false} ∪
         {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ x 2 = true}) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; rcases hx2 with (h | h) | h <;> simp_all
    have h_eq : V =
        {x : ℕ → Bool | x 0 = true ∧ x 1 = true ∧ x 2 = true} ∪
        ({x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = true} ∪
         {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = false} ∪
         {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ x 2 = true}) := by
      ext x
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp [V, hx0, hx1, hx2]
    have h_meas3 : ∀ b₀ b₁ b₂ : Bool,
        MeasurableSet {x : ℕ → Bool | x 0 = b₀ ∧ x 1 = b₁ ∧ x 2 = b₂} := fun b₀ b₁ b₂ ↦
      ((measurableSet_singleton b₀).preimage (measurable_pi_apply 0)).inter
        (((measurableSet_singleton b₁).preimage (measurable_pi_apply 1)).inter
          ((measurableSet_singleton b₂).preimage (measurable_pi_apply 2)))
    have h_m1 := h_meas3 true true true
    have h_m2 := h_meas3 false true true
    have h_m3 := h_meas3 false true false
    have h_m4 := h_meas3 false false true
    have h_disj23 : Disjoint {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = true}
        {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = false} :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by simp_all
    have h_disj234 : Disjoint ({x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = true} ∪
        {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ x 2 = false})
        {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ x 2 = true} :=
      Set.disjoint_left.mpr fun _ hx ⟨_, h2, _⟩ ↦ by
        rcases hx with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> simp_all
    rw [h_eq, measureReal_def, measure_union h_disj1 ((h_m2.union h_m3).union h_m4),
      measure_union h_disj234 h_m4, measure_union h_disj23 h_m3,
      h_pi3 true true true, h_pi3 false true true, h_pi3 false true false, h_pi3 false false true,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h_ce_0 : condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
      inferInstance) P (A 0)ᶜ =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
    have h_eq0 : (A 0)ᶜ = ({true} : Set Bool) ×ˢ U ∪ ({false} : Set Bool) ×ˢ U := by
      ext ⟨b, x⟩; cases b <;> simp [A]
    rw [h_eq0]
    filter_upwards [condSetProb_comap_fst_prod_union μ₁ μ₂ h_mU h_mU] with ω hω
    simpa [h_U_eval] using hω
  have h_ce_1 : condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
      inferInstance) P (A 1)ᶜ =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := by
    have h_eq1 : (A 1)ᶜ = ({true} : Set Bool) ×ˢ V ∪ ({false} : Set Bool) ×ˢ V := by
      ext ⟨b, x⟩; cases b <;> simp [A]
    rw [h_eq1]
    filter_upwards [condSetProb_comap_fst_prod_union μ₁ μ₂ h_mV h_mV] with ω hω
    simpa [h_V_eval] using hω
  have h_ce_01 : condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
      inferInstance) P ((A 0)ᶜ ∩ (A 1)ᶜ) =ᵐ[P] fun _ ↦ (1 / 8 : ℝ) := by
    have h_eq01 : (A 0)ᶜ ∩ (A 1)ᶜ =
        ({true} : Set Bool) ×ˢ (U ∩ V) ∪ ({false} : Set Bool) ×ˢ (U ∩ V) := by
      ext ⟨b, x⟩; cases b <;> simp [A]
    rw [h_eq01]
    filter_upwards [condSetProb_comap_fst_prod_union μ₁ μ₂ (h_mU.inter h_mV) (h_mU.inter h_mV)]
      with ω hω
    simpa [h_UV_eval] using hω
  have hcoeff : IsPowerCondIndepCoeff (MeasurableSpace.comap
      (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P (A 0)ᶜ (A 1)ᶜ 2 := by
    rw [isPowerCondIndepCoeff_iff]
    refine ⟨by norm_num, ?_⟩
    filter_upwards [h_ce_01, h_ce_0, h_ce_1] with ω h01 h0 h1
    rw [h01, h0, h1]
    norm_num
  have h_int_pos : ∀ᵐ ω ∂P, 0 < condSetProb (MeasurableSpace.comap
      (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P ((A 0)ᶜ ∩ (A 1)ᶜ) ω :=
    h_ce_01.mono fun _ h ↦ by rw [h]; norm_num
  have h_nxt_pos : ∀ᵐ ω ∂P, 0 < condSetProb (MeasurableSpace.comap
      (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P (A 1)ᶜ ω :=
    h_ce_1.mono fun _ h ↦ by rw [h]; norm_num
  have h_lt1 : ∀ᵐ ω ∂P, condSetProb (MeasurableSpace.comap
      (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P (A 0)ᶜ ω < 1 :=
    h_ce_0.mono fun _ h ↦ by rw [h]; norm_num
  exact ⟨inferInstance, hA0_m, hA1_m, hcoeff, h_int_pos, h_nxt_pos, h_lt1,
    powerCondIndepCoeff_markov_formula (β := fun _ ↦ (2 : ℝ)) (n := 0)
      hcoeff h_int_pos h_nxt_pos h_lt1⟩

/-- Joint non-vacuity and separation witness for the conditional Balakrishnan–Stepanov second
Borel–Cantelli theorem on `Bool × (ℕ → Bool)` with `ℱ = MeasurableSpace.comap Prod.fst`:
the events `A n` have non-constant conditional probabilities (`1 / 2` when `ω.1 = true`, `1 / 4`
when `ω.1 = false`), fail unconditional independence (`¬ IndepSet (A 1) (A 2) P`), satisfy
`IsPowerCondIndepCoeff ℱ P (A n)ᶜ (tailComplInter A (n + 1)) 1` and almost-sure divergence
`Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, 1 * condSetProb ℱ P (A n) ω) atTop atTop`, and yield
`condSetProb ℱ P (limsup A atTop) =ᵐ[P] 1` and `P (limsup A atTop) = 1`. -/
private lemma infinitePi_half_pair_compl_iInter_measure (n N : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩))
      (⋂ r ∈ Finset.range N,
        ({x : ℕ → Bool | x (2 * (n + 1 + r)) = true ∧
          x (2 * (n + 1 + r) + 1) = true})ᶜ) = (ENNReal.ofReal (3 / 4 : ℝ)) ^ N := by
  let μ₂ := Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
  let E : ℕ → Set (ℕ → Bool) :=
    fun k ↦ ({x : ℕ → Bool | x (2 * k) = true ∧ x (2 * k + 1) = true})ᶜ
  have h_ind_coord :
      iIndep (fun i ↦ MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance) μ₂ :=
    (iIndepFun_iff_iIndep (fun _ ↦ inferInstance) (fun i (x : ℕ → Bool) ↦ x i) μ₂).mp
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id))
  have hm_ev : ∀ i : ℕ, MeasurableSet {x : ℕ → Bool | x i = true} := fun i ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have hE_prob : ∀ k : ℕ, μ₂ (E k) = ENNReal.ofReal (3 / 4 : ℝ) := fun k ↦ by
    have h_comp : ({x : ℕ → Bool | x (2 * k) = true ∧ x (2 * k + 1) = true}) =
        ({x : ℕ → Bool | x (2 * k) = true} ∩ {x : ℕ → Bool | x (2 * k + 1) = true}) := rfl
    have h_meas_pair : MeasurableSet (E k)ᶜ := by
      simpa [E, h_comp] using (hm_ev (2 * k)).inter (hm_ev (2 * k + 1))
    dsimp only [E]
    rw [prob_compl_eq_one_sub (by simpa [E] using h_meas_pair), h_comp,
      infinitePi_half_pair_measure (2 * k) (2 * k + 1) (by omega),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  induction N with
  | zero => simp
  | @succ N ih =>
    have h_inter : (⋂ r ∈ Finset.range (N + 1), E (n + 1 + r)) =
        E (n + 1 + N) ∩ ⋂ r ∈ Finset.range N, E (n + 1 + r) := by
      rw [Finset.range_add_one, Finset.set_biInter_insert]
    let S_hi : Set ℕ := {i | 2 * (n + 1 + N) ≤ i}
    let S_lo : Set ℕ := {i | i < 2 * (n + 1 + N)}
    have h_disj : Disjoint S_hi S_lo :=
      Set.disjoint_left.mpr fun i hhi hlo ↦ by
        change 2 * (n + 1 + N) ≤ i at hhi
        change i < 2 * (n + 1 + N) at hlo
        omega
    have h_ind_split :
        Indep (⨆ i ∈ S_hi, MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance)
          (⨆ i ∈ S_lo, MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance) μ₂ :=
      indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) h_ind_coord h_disj
    have h_m_hi : MeasurableSet[⨆ i ∈ S_hi,
        MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance] (E (n + 1 + N)) := by
      have h1 : MeasurableSet[⨆ i ∈ S_hi,
          MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance]
          {x : ℕ → Bool | x (2 * (n + 1 + N)) = true} :=
        (le_biSup (fun i ↦ MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance)
          (show 2 * (n + 1 + N) ∈ S_hi by change 2 * (n + 1 + N) ≤ _; exact le_rfl)) _
          ⟨{true}, measurableSet_singleton true, rfl⟩
      have h2 : MeasurableSet[⨆ i ∈ S_hi,
          MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance]
          {x : ℕ → Bool | x (2 * (n + 1 + N) + 1) = true} :=
        (le_biSup (fun i ↦ MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance)
          (show 2 * (n + 1 + N) + 1 ∈ S_hi by change 2 * (n + 1 + N) ≤ _; omega)) _
          ⟨{true}, measurableSet_singleton true, rfl⟩
      exact (h1.inter h2).compl
    have h_m_lo : MeasurableSet[⨆ i ∈ S_lo,
        MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance]
        (⋂ r ∈ Finset.range N, E (n + 1 + r)) := by
      refine Finset.measurableSet_biInter _ fun r hr ↦ ?_
      have hrN : r < N := Finset.mem_range.mp hr
      have h1 : MeasurableSet[⨆ i ∈ S_lo,
          MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance]
          {x : ℕ → Bool | x (2 * (n + 1 + r)) = true} :=
        (le_biSup (fun i ↦ MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance)
          (show 2 * (n + 1 + r) ∈ S_lo by change _ < 2 * (n + 1 + N); omega)) _
          ⟨{true}, measurableSet_singleton true, rfl⟩
      have h2 : MeasurableSet[⨆ i ∈ S_lo,
          MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance]
          {x : ℕ → Bool | x (2 * (n + 1 + r) + 1) = true} :=
        (le_biSup (fun i ↦ MeasurableSpace.comap (fun x : ℕ → Bool ↦ x i) inferInstance)
          (show 2 * (n + 1 + r) + 1 ∈ S_lo by change _ < 2 * (n + 1 + N); omega)) _
          ⟨{true}, measurableSet_singleton true, rfl⟩
      exact (h1.inter h2).compl
    change μ₂ (⋂ r ∈ Finset.range (N + 1), E (n + 1 + r)) = _
    rw [h_inter, (Indep_iff _ _ μ₂).mp h_ind_split _ _ h_m_hi h_m_lo, ih,
      hE_prob (n + 1 + N), pow_succ']

theorem witness_theorem_2_1_forward :
    let μ₁ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let μ₂ : Measure (ℕ → Bool) :=
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
    let P : Measure (Bool × (ℕ → Bool)) := μ₁.prod μ₂
    let A : ℕ → Set (Bool × (ℕ → Bool)) := fun n ↦
      ({true} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * n) = true} ∪
      ({false} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * n) = true ∧ x (2 * n + 1) = true}
    let α : ℕ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧
      ⊥ < MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance ∧
      MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace ∧
      (∀ n ≥ 1, MeasurableSet (A n)) ∧
      (∀ n ≥ 1, condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance) P (A n) =ᵐ[P] fun ω ↦ if ω.1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) ∧
      ¬ IndepSet (A 1) (A 2) P ∧
      (∀ n ≥ 1, IsPowerCondIndepCoeff (MeasurableSpace.comap
        (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P (A n)ᶜ
        (tailComplInter A (n + 1)) (α n)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, α n * condSetProb
        (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
        (A n) ω) atTop atTop) ∧
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
        (limsup A atTop) =ᵐ[P] 1 ∧
      P (limsup A atTop) = 1 := by
  intro μ₁ μ₂ P A α
  have h_bot_lt :
      ⊥ < MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance := by
    refine lt_of_le_of_ne bot_le fun h_eq ↦ ?_
    have h_m : MeasurableSet[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance] (({true} : Set Bool) ×ˢ Set.univ) :=
      ⟨{true}, measurableSet_singleton true, by ext ω; simp⟩
    rw [← h_eq] at h_m
    rcases MeasurableSpace.measurableSet_bot_iff.mp h_m with h0 | h1
    · have : (true, fun _ : ℕ ↦ true) ∈ (({true} : Set Bool) ×ˢ (Set.univ : Set (ℕ → Bool))) := by
        simp
      rw [h0] at this; exact this
    · have : (false, fun _ : ℕ ↦ true) ∈ (Set.univ : Set (Bool × (ℕ → Bool))) := trivial
      rw [← h1] at this; simp at this
  have h_lt_top :
      MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace := by
    refine lt_of_le_of_ne measurable_fst.comap_le fun h_eq ↦ ?_
    have h_m : MeasurableSet ((Set.univ : Set Bool) ×ˢ {x : ℕ → Bool | x 0 = true}) :=
      MeasurableSet.univ.prod ((measurableSet_singleton true).preimage (measurable_pi_apply 0))
    rw [← h_eq] at h_m
    rcases h_m with ⟨B, _, hB⟩
    have ht1 : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp
    have ht2 : (true, fun _ : ℕ ↦ false) ∈ Prod.fst ⁻¹' B := ht1
    rw [hB] at ht2; simp at ht2
  have hm_ev : ∀ i : ℕ, MeasurableSet {x : ℕ → Bool | x i = true} := fun i ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have hT₁_m : ∀ n : ℕ, MeasurableSet {x : ℕ → Bool | x (2 * n) = true} := fun n ↦ hm_ev (2 * n)
  have hT₂_m : ∀ n : ℕ, MeasurableSet {x : ℕ → Bool | x (2 * n) = true ∧ x (2 * n + 1) = true} :=
    fun n ↦ by
      rw [show {x : ℕ → Bool | x (2 * n) = true ∧ x (2 * n + 1) = true} =
        {x : ℕ → Bool | x (2 * n) = true} ∩ {x : ℕ → Bool | x (2 * n + 1) = true} from rfl]
      exact (hm_ev (2 * n)).inter (hm_ev (2 * n + 1))
  have hA_meas : ∀ n ≥ 1, MeasurableSet (A n) := fun n _ ↦
    ((measurableSet_singleton true).prod (hT₁_m n)).union
      ((measurableSet_singleton false).prod (hT₂_m n))
  have h_snd_one : ∀ i : ℕ, μ₂.real {x : ℕ → Bool | x i = true} = 1 / 2 := fun i ↦ by
    rw [measureReal_def, show {x : ℕ → Bool | x i = true} = (fun x : ℕ → Bool ↦ x i) ⁻¹' {true}
      from rfl, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, bernoulli_half_measure_true true,
      ENNReal.toReal_ofReal (by norm_num)]
  have h_snd_pair : ∀ i j : ℕ, i ≠ j →
      μ₂.real ({x : ℕ → Bool | x i = true} ∩ {x : ℕ → Bool | x j = true}) = 1 / 4 :=
    fun i j hij ↦ by
      rw [measureReal_def, infinitePi_half_pair_measure i j hij,
        ENNReal.toReal_ofReal (by norm_num)]
  have h_ce_An : ∀ n ≥ 1,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
        (A n) =ᵐ[P] fun ω ↦ if ω.1 then (1 / 2 : ℝ) else (1 / 4 : ℝ) :=
    fun n _ ↦ by
      filter_upwards [condSetProb_comap_fst_prod_union μ₁ μ₂ (hT₁_m n) (hT₂_m n)] with ω hω
      change condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
        (({true} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * n) = true} ∪
        ({false} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * n) = true ∧ x (2 * n + 1) = true}) ω = _
      simpa only [h_snd_one (2 * n),
        show {x : ℕ → Bool | x (2 * n) = true ∧ x (2 * n + 1) = true} =
          {x : ℕ → Bool | x (2 * n) = true} ∩ {x : ℕ → Bool | x (2 * n + 1) = true} from rfl,
        h_snd_pair (2 * n) (2 * n + 1) (by omega)] using hω
  have h_not_indep : ¬ IndepSet (A 1) (A 2) P := fun h_ind ↦ by
    have hre := congrArg ENNReal.toReal ((IndepSet_iff (A 1) (A 2) P).mp h_ind (A 1) (A 2)
      (MeasurableSpace.measurableSet_generateFrom rfl)
      (MeasurableSpace.measurableSet_generateFrom rfl))
    have h_pr_union : ∀ {S₁ S₂ : Set (ℕ → Bool)}, MeasurableSet S₁ → MeasurableSet S₂ →
        P.real (({true} : Set Bool) ×ˢ S₁ ∪ ({false} : Set Bool) ×ˢ S₂) =
          1 / 2 * μ₂.real S₁ + 1 / 2 * μ₂.real S₂ := fun {S₁ S₂} _ hS₂ ↦ by
      have h_disj : Disjoint (({true} : Set Bool) ×ˢ S₁) (({false} : Set Bool) ×ˢ S₂) :=
        Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ by simp_all
      have hμ₁t : μ₁.real {true} = 1 / 2 := by
        rw [measureReal_def, bernoulli_half_measure_true true, ENNReal.toReal_ofReal (by norm_num)]
      have hμ₁f : μ₁.real {false} = 1 / 2 := by
        rw [measureReal_def, bernoulli_half_measure_true false, ENNReal.toReal_ofReal (by norm_num)]
      rw [measureReal_union h_disj ((measurableSet_singleton false).prod hS₂)]
      dsimp only [P]
      simp only [measureReal_def]
      rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
        hμ₁t, hμ₁f]
    have hA1_r : P.real (A 1) = 3 / 8 := by
      have h1 := h_pr_union (hT₁_m 1) (hT₂_m 1)
      have hT2_1 : μ₂.real {x : ℕ → Bool | x (2 * 1) = true ∧ x (2 * 1 + 1) = true} = 1 / 4 :=
        h_snd_pair (2 * 1) (2 * 1 + 1) (by omega)
      rw [h_snd_one (2 * 1), hT2_1] at h1
      change P.real (({true} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * 1) = true} ∪
        ({false} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * 1) = true ∧ x (2 * 1 + 1) = true}) = _
      linarith
    have hA2_r : P.real (A 2) = 3 / 8 := by
      have h2 := h_pr_union (hT₁_m 2) (hT₂_m 2)
      have hT2_2 : μ₂.real {x : ℕ → Bool | x (2 * 2) = true ∧ x (2 * 2 + 1) = true} = 1 / 4 :=
        h_snd_pair (2 * 2) (2 * 2 + 1) (by omega)
      rw [h_snd_one (2 * 2), hT2_2] at h2
      change P.real (({true} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * 2) = true} ∪
        ({false} : Set Bool) ×ˢ {x : ℕ → Bool | x (2 * 2) = true ∧ x (2 * 2 + 1) = true}) = _
      linarith
    have hA12_eq : A 1 ∩ A 2 =
        ({true} : Set Bool) ×ˢ ({x : ℕ → Bool | x 2 = true} ∩ {x : ℕ → Bool | x 4 = true}) ∪
        ({false} : Set Bool) ×ˢ
          ({x : ℕ → Bool | x 2 = true ∧ x 3 = true} ∩
            {x : ℕ → Bool | x 4 = true ∧ x 5 = true}) := by
      ext ω
      cases h1 : ω.1 <;> simp [A, h1]
    have h_pi4 :
        μ₂.real ({x : ℕ → Bool | x 2 = true ∧ x 3 = true} ∩
          {x : ℕ → Bool | x 4 = true ∧ x 5 = true}) = 1 / 16 := by
      have h_eq : {x : ℕ → Bool | x 2 = true ∧ x 3 = true} ∩
          {x : ℕ → Bool | x 4 = true ∧ x 5 = true} =
          Set.pi (({2, 3, 4, 5} : Finset ℕ) : Set ℕ) fun _ ↦ ({true} : Set Bool) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨⟨h2, h3⟩, h4, h5⟩ i hi ↦ by
            rcases hi with rfl | rfl | rfl | rfl <;> assumption,
          fun h ↦ ⟨⟨h 2 (by simp), h 3 (by simp)⟩, h 4 (by simp), h 5 (by simp)⟩⟩
      rw [measureReal_def, h_eq, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true]
      have h_card : ({2, 3, 4, 5} : Finset ℕ).card = 4 := by decide
      rw [Finset.prod_const, h_card, bernoulli_half_measure_true true,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hA12_r : P.real (A 1 ∩ A 2) = 5 / 32 := by
      rw [hA12_eq, h_pr_union ((hm_ev 2).inter (hm_ev 4)) ((hT₂_m 1).inter (hT₂_m 2)),
        h_snd_pair 2 4 (by decide), h_pi4]
      norm_num
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      hA12_r, hA1_r, hA2_r] at hre
    norm_num at hre
  have h_tail_null : ∀ n : ℕ, P (tailComplInter A (n + 1)) = 0 := by
    intro n
    let T_true : Set (ℕ → Bool) := ⋂ k ≥ n + 1, ({x : ℕ → Bool | x (2 * k) = true})ᶜ
    let T_false : Set (ℕ → Bool) :=
      ⋂ k ≥ n + 1, ({x : ℕ → Bool | x (2 * k) = true ∧ x (2 * k + 1) = true})ᶜ
    have h_eq : tailComplInter A (n + 1) =
        ({true} : Set Bool) ×ˢ T_true ∪ ({false} : Set Bool) ×ˢ T_false := by
      ext ω
      simp only [mem_tailComplInter, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, T_true, T_false]
      cases h1 : ω.1
      · simp [A, h1]
      · simp [A, h1]
    have hT_true0 : μ₂ T_true = 0 := by
      have h_le : ∀ N : ℕ, μ₂ T_true ≤ (ENNReal.ofReal (1 / 2 : ℝ)) ^ N := fun N ↦ by
        let S : Finset ℕ := (Finset.range N).image (fun r ↦ 2 * (n + 1 + r))
        have h_sub : T_true ⊆ Set.pi (S : Set ℕ) fun _ ↦ ({false} : Set Bool) := fun x hx i hi ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hi) with ⟨r, _, rfl⟩
          have hnot := Set.mem_iInter₂.mp hx (n + 1 + r) (by omega)
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
          exact Set.mem_singleton_iff.mpr (Bool.eq_false_iff.mpr hnot)
        have h_card : S.card = N := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
        calc μ₂ T_true ≤ μ₂ (Set.pi (S : Set ℕ) fun _ ↦ ({false} : Set Bool)) := measure_mono h_sub
          _ = ∏ _ ∈ S, bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {false} :=
              Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton false
          _ = (ENNReal.ofReal (1 / 2 : ℝ)) ^ N := by
              rw [Finset.prod_const, h_card, bernoulli_half_measure_true false]
      have h_tend : Tendsto (fun N : ℕ ↦ (ENNReal.ofReal (1 / 2 : ℝ)) ^ N) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num))
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds h_tend
        (Eventually.of_forall h_le)) (zero_le)
    have hT_false0 : μ₂ T_false = 0 := by
      have h_le : ∀ N : ℕ, μ₂ T_false ≤ (ENNReal.ofReal (3 / 4 : ℝ)) ^ N := fun N ↦ by
        have h_sub : T_false ⊆ ⋂ r ∈ Finset.range N,
            ({x : ℕ → Bool | x (2 * (n + 1 + r)) = true ∧
              x (2 * (n + 1 + r) + 1) = true})ᶜ := fun x hx ↦
          Set.mem_iInter₂.mpr fun r _ ↦ Set.mem_iInter₂.mp hx (n + 1 + r) (by omega)
        exact (measure_mono h_sub).trans_eq (infinitePi_half_pair_compl_iInter_measure n N)
      have h_tend : Tendsto (fun N : ℕ ↦ (ENNReal.ofReal (3 / 4 : ℝ)) ^ N) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num))
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds h_tend
        (Eventually.of_forall h_le)) (zero_le)
    rw [h_eq]
    have h_zero_add :
        P (({true} : Set Bool) ×ˢ T_true ∪ ({false} : Set Bool) ×ˢ T_false) ≤
          P (({true} : Set Bool) ×ˢ T_true) + P (({false} : Set Bool) ×ˢ T_false) :=
      measure_union_le _ _
    have h1 : P (({true} : Set Bool) ×ˢ T_true) = 0 := by
      rw [Measure.prod_prod, hT_true0, mul_zero]
    have h2 : P (({false} : Set Bool) ×ˢ T_false) = 0 := by
      rw [Measure.prod_prod, hT_false0, mul_zero]
    rw [h1, h2, add_zero] at h_zero_add
    exact le_antisymm h_zero_add (zero_le)
  have hcoeff : ∀ n ≥ 1, IsPowerCondIndepCoeff (MeasurableSpace.comap
      (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P (A n)ᶜ
      (tailComplInter A (n + 1)) (α n) :=
    fun n _ ↦ by
      rw [isPowerCondIndepCoeff_iff]
      refine ⟨by norm_num, ?_⟩
      have h_null_inter : P ((A n)ᶜ ∩ tailComplInter A (n + 1)) = 0 :=
        measure_mono_null Set.inter_subset_right (h_tail_null n)
      filter_upwards [condSetProb_eq_zero_of_measure_eq_zero
          (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
          h_null_inter,
        condSetProb_eq_zero_of_measure_eq_zero
          (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
          (h_tail_null n)] with ω h1 h2
      simp only [Pi.zero_apply] at h1 h2
      rw [h1, h2, mul_zero]
  have hdiv : ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, α n * condSetProb
        (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
        (A n) ω) atTop atTop := by
    have h_ae : ∀ᵐ ω ∂P, ∀ n ≥ 1,
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
          (A n) ω = if ω.1 then (1 / 2 : ℝ) else (1 / 4 : ℝ) :=
      ae_all_iff.mpr fun n ↦
        if hn : 1 ≤ n then (h_ce_An n hn).mono fun _ h _ ↦ h
        else ae_of_all _ fun _ h ↦ absurd h hn
    filter_upwards [h_ae] with ω hω
    have h_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, α n * condSetProb
        (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
        (A n) ω) =
        fun N : ℕ ↦ (N : ℝ) * (if ω.1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) := by
      ext N
      have h_sum : ∑ n ∈ Finset.Icc 1 N, α n * condSetProb
          (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
          (A n) ω =
          ∑ _ ∈ Finset.Icc 1 N, (if ω.1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) :=
        Finset.sum_congr rfl fun n hn ↦ by
          simp only [α, one_mul]
          exact hω n (Finset.mem_Icc.mp hn).1
      rw [h_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    rw [h_eq]
    refine Filter.Tendsto.atTop_mul_const ?_ tendsto_natCast_atTop_atTop
    cases ω.1 <;> norm_num
  obtain ⟨h_ce1, h_P1⟩ := theorem_2_1_forward measurable_fst.comap_le hA_meas hcoeff hdiv
  exact ⟨inferInstance, h_bot_lt, h_lt_top, hA_meas, h_ce_An, h_not_indep, hcoeff, hdiv,
    h_ce1, h_P1⟩

end ProductBernoulliWitness

end Papers.arxiv_2211_15964

end
