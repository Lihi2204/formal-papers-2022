module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Papers.arxiv_2212_12500.Defs
public import Papers.arxiv_2212_12500.UpperBound

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2212_12500.Coupling
import Papers.arxiv_2212_12500.FamilyVerification
import Papers.arxiv_2212_12500.QInterval
import Papers.arxiv_2212_12500.Quantization
import Papers.arxiv_2212_12500.RangeVerification
import Papers.arxiv_2212_12500.ThreePointReduction

/-!
# Main Theorems: Sawin's Inequality and Improved Union-Closed Constant (`arxiv-2212.12500`)

Combines the variational three-point support reduction (`ThreePointReduction`), the verified
three-point boundary certificates (`FamilyVerification`, `RangeVerification`), uniform mesh
quantization (`Quantization`), the dependent element-wise coupling (`Coupling`), and the sharpness
analysis (`UpperBound`) to answer Sawin's Question 2 (`ques:Sawin`, `eq:Sawin`) both at the
stated rational constants `(alpha₀, c₀)` and at the exact transcendental optimum
`(alphaOpt b₂, cOfRoot b₂)` (`IsGreatest`), and to prove the improved union-closed constant
(`sec:proof` of Cambie 2022, `arXiv:2212.12500v2`), under standard Lean axioms.

## Main declarations

* `discreteSawinInequality_alpha₀_c₀`, `sawinInequalityLe_alpha₀_c₀`, `sawinInequality_alpha₀_c₀`:
  positive Question 2 bounds at `(alpha₀, c₀) = (0.0356069, 0.3823455)`.
* `discreteSawinInequality_at_root`, `sawinInequalityLe_at_root`, `sawinInequality_at_root`:
  positive Question 2 bounds at the exact transcendental optimum `(alphaOpt b₂, cOfRoot b₂)`.
* `isGreatest_sawinInequality_cOfRoot`, `question2_sawinInequality_isGreatest` (and `Le`/discrete
  analogues): exact resolution of Question 2 showing `cOfRoot b₂ ∈ (0.38234553, 0.38234554)` is
  the maximum constant `c` for which there exists `α ∈ [0, 1]` satisfying Sawin's inequality.
* `exists_mem_freq_ge_c₀`, `exists_mem_freq_ge_c₀_type` (and `exists_mem_freq_ge_cOfRoot`,
  `exists_mem_freq_ge_cOfRoot_type`): sharp repaired Theorem 3 (`thr:improvement`): every
  union-closed family `ℱ` containing at least one nonempty set admits an element appearing in at
  least `c₀ * ℱ.card` (and `cOfRoot b₂ * ℱ.card`) sets of `ℱ`.
* `unionClosedSetsConjecture_implies_exists_mem_freq_ge_c₀`: consistency with Frankl's conjecture
  `Finset.FranklUnionClosedConjecture` (`conj:UC`).
* `counterexample_thr_improvement_singleton_empty`: counterexample showing `ℱ = {∅}` violates the
  unrepaired statement of `thr:improvement` when `∃ A ∈ ℱ, A.Nonempty` (`ℱ ≠ {∅}`) is omitted.

## Source correspondence

* `main.tex:85-87`: `unionClosedSetsConjecture_implies_exists_mem_freq_ge_c₀`.
* `main.tex:111-119, 122, 269`:
  `discreteSawinInequality_alpha₀_c₀`, `sawinInequalityLe_alpha₀_c₀`, `sawinInequality_alpha₀_c₀`,
  `discreteSawinInequality_at_root`, `sawinInequalityLe_at_root`, `sawinInequality_at_root`,
  `isGreatest_sawinInequality_cOfRoot`, `question2_sawinInequality_isGreatest`.
* `main.tex:141-144, 634-676`:
  `exists_mem_freq_ge_c₀`, `exists_mem_freq_ge_c₀_type`,
  `exists_mem_freq_ge_cOfRoot`, `exists_mem_freq_ge_cOfRoot_type`,
  `counterexample_thr_improvement_singleton_empty`.

## Formalization Notes

* `thr:improvement` (`main.tex:141-144`, `main.tex:635`) states "Let `\F \subset 2^{[n]}` be
  a nonempty union-closed family" without excluding `\F = {\emptyset}`; see
  `counterexample_thr_improvement_singleton_empty` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory ProbabilityTheory InformationTheory PaperLib.Finset

section SawinAlpha0C0

/-- Discrete Sawin entropy inequality at Cambie's rational parameters `(alpha₀, c₀)` across any
finite sample space universe `u`. -/
theorem discreteSawinInequality_alpha₀_c₀.{u} :
    DiscreteSawinInequality.{u} (alpha₀ : ℝ) (c₀ : ℝ) := by
  have hαw : (1 - (alpha₀ : ℝ))⁻¹ ≤ 1044 / 1000 := by
    have h1m : 0 < 1 - (alpha₀ : ℝ) := sub_pos.2 alpha₀_lt_one
    rw [inv_le_comm₀ h1m (by norm_num), alpha₀_eq]
    norm_num
  have hc₁ : (c₀ : ℝ) ≤ 39 / 100 := by
    rw [c₀_eq]
    norm_num
  exact discreteSawinInequality_of_threePoint.{u} alpha₀_pos.le alpha₀_lt_one hαw c₀_pos.le hc₁
    threePointSawinBound_alpha₀_c₀

/-- Weak-expectation Sawin entropy inequality (`E[p] ≤ c₀`) on arbitrary Borel probability spaces
at `alpha₀ = 0.0356069` and `c₀ = 0.3823455`. -/
theorem sawinInequalityLe_alpha₀_c₀.{u} : SawinInequalityLe.{u} (alpha₀ : ℝ) (c₀ : ℝ) :=
  sawinInequalityLe_of_discrete.{u} discreteSawinInequality_alpha₀_c₀.{0}

/-- Sawin's entropy inequality (`ques:Sawin`, `eq:Sawin`) at `alpha₀ = 0.0356069` and
`c₀ = 0.3823455`. -/
theorem sawinInequality_alpha₀_c₀.{u} : SawinInequality.{u} (alpha₀ : ℝ) (c₀ : ℝ) :=
  sawinInequality_of_discrete.{u} discreteSawinInequality_alpha₀_c₀.{0}

end SawinAlpha0C0

section SawinOptimum

/-- Three-point Sawin entropy bound at the exact optimal parameters `(alphaOpt b₂, cOfRoot b₂)`
for any root `b₂ ∈ (0.3294547, 0.3294548)` of `cambieRootFn`. -/
theorem threePointSawinBound_at_root {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    ThreePointSawinBound (alphaOpt b₂) (cOfRoot b₂) := by
  have hα := alphaOpt_mem_Icc hb₂ hroot
  have hc_lo := (cOfRoot_gt_c₀ hb₂ hroot).le
  rw [c₀_eq] at hc_lo
  have hc_hi := (cOfRoot_lt_38234554 hb₂ hroot).le
  have hu0 : 1 - b₂ ∈ Set.Icc (617 / 1000 : ℝ) (3 / 4) :=
    ⟨by linarith [hb₂.2], by linarith [hb₂.1]⟩
  exact threePointSawinBound_of_zero_slope hα ⟨hc_lo, hc_hi⟩ hu0
    (alphaOpt_k_eq_zero hb₂ hroot (alphaOpt b₂)) (alphaOpt_k_deriv_eq_zero hb₂ hroot)

/-- Discrete Sawin entropy inequality at the exact optimal pair `(alphaOpt b₂, cOfRoot b₂)`
across any finite sample space universe `u`. -/
theorem discreteSawinInequality_at_root.{u} {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    DiscreteSawinInequality.{u} (alphaOpt b₂) (cOfRoot b₂) := by
  have hα := alphaOpt_mem_Icc hb₂ hroot
  have hα0 : 0 ≤ alphaOpt b₂ := by linarith [hα.1]
  have hα1 : alphaOpt b₂ < 1 := by linarith [hα.2]
  have hαw : (1 - alphaOpt b₂)⁻¹ ≤ 1044 / 1000 := by
    rw [inv_le_comm₀ (sub_pos.2 hα1) (by norm_num)]
    linarith [hα.2]
  have hc0 : 0 ≤ cOfRoot b₂ := by linarith [cOfRoot_gt_38234553 hb₂ hroot]
  have hc1 : cOfRoot b₂ ≤ 39 / 100 := by linarith [cOfRoot_lt_38234554 hb₂ hroot]
  exact discreteSawinInequality_of_threePoint.{u} hα0 hα1 hαw hc0 hc1
    (threePointSawinBound_at_root hb₂ hroot)

/-- Weak-expectation Sawin entropy inequality (`E[p] ≤ cOfRoot b₂`) on arbitrary Borel
probability spaces at `alphaOpt b₂`. -/
theorem sawinInequalityLe_at_root.{u} {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    SawinInequalityLe.{u} (alphaOpt b₂) (cOfRoot b₂) :=
  sawinInequalityLe_of_discrete.{u} (discreteSawinInequality_at_root.{0} hb₂ hroot)

/-- Sawin's entropy inequality (`ques:Sawin`, `eq:Sawin`) at the exact transcendental optimum
`(alphaOpt b₂, cOfRoot b₂)`. -/
theorem sawinInequality_at_root.{u} {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    SawinInequality.{u} (alphaOpt b₂) (cOfRoot b₂) :=
  sawinInequality_of_discrete.{u} (discreteSawinInequality_at_root.{0} hb₂ hroot)

/-- Exact resolution of the discrete form of Question 2 (`ques:Sawin`): `cOfRoot b₂` is the
greatest `c` for which there exists `α ∈ [0, 1]` satisfying `DiscreteSawinInequality.{u} α c`. -/
theorem isGreatest_discreteSawinInequality_cOfRoot.{u} {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    IsGreatest {c : ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, DiscreteSawinInequality.{u} α c}
      (cOfRoot b₂) := by
  have hα := alphaOpt_mem_Icc hb₂ hroot
  refine ⟨⟨alphaOpt b₂, ⟨by linarith [hα.1], by linarith [hα.2]⟩,
    discreteSawinInequality_at_root.{u} hb₂ hroot⟩, ?_⟩
  rintro c ⟨α, hα_mem, hc⟩
  by_contra! hlt
  exact not_discreteSawinInequality_of_gt_cOpt.{u} hb₂ hroot hlt hα_mem hc

/-- Exact resolution of the weak-expectation (`E[p] ≤ c`) form of Question 2 (`ques:Sawin`). -/
theorem isGreatest_sawinInequalityLe_cOfRoot.{u} {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    IsGreatest {c : ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, SawinInequalityLe.{u} α c} (cOfRoot b₂) := by
  have hα := alphaOpt_mem_Icc hb₂ hroot
  refine ⟨⟨alphaOpt b₂, ⟨by linarith [hα.1], by linarith [hα.2]⟩,
    sawinInequalityLe_at_root.{u} hb₂ hroot⟩, ?_⟩
  rintro c ⟨α, hα_mem, hc⟩
  by_contra! hlt
  exact not_sawinInequalityLe_of_gt_cOpt.{u} hb₂ hroot hlt hα_mem hc

/-- Exact resolution of Sawin's Question 2 (`ques:Sawin`, `eq:Sawin`, `main.tex:113-119, 122`):
`cOfRoot b₂` is the greatest `c` for which there exists `α ∈ [0, 1]` satisfying
`SawinInequality.{u} α c`. -/
theorem isGreatest_sawinInequality_cOfRoot.{u} {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0) :
    IsGreatest {c : ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, SawinInequality.{u} α c} (cOfRoot b₂) := by
  have hα := alphaOpt_mem_Icc hb₂ hroot
  refine ⟨⟨alphaOpt b₂, ⟨by linarith [hα.1], by linarith [hα.2]⟩,
    sawinInequality_at_root.{u} hb₂ hroot⟩, ?_⟩
  rintro c ⟨α, hα_mem, hc⟩
  by_contra! hlt
  exact not_sawinInequality_of_gt_cOpt.{u} hb₂ hroot hlt hα_mem hc

/-- Existential form of the exact discrete Question 2 resolution: the maximum threshold lies in
`(0.38234553, 0.38234554)`. -/
theorem question2_discreteSawinInequality_isGreatest.{u} :
    ∃ cOpt ∈ Set.Ioo (38234553 / 100000000 : ℝ) (38234554 / 100000000),
      IsGreatest {c : ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, DiscreteSawinInequality.{u} α c} cOpt := by
  obtain ⟨b₂, hb₂, hroot⟩ := exists_root_b₂
  exact ⟨cOfRoot b₂, ⟨cOfRoot_gt_38234553 hb₂ hroot, cOfRoot_lt_38234554 hb₂ hroot⟩,
    isGreatest_discreteSawinInequality_cOfRoot.{u} hb₂ hroot⟩

/-- Existential form of the exact weak-expectation Question 2 resolution. -/
theorem question2_sawinInequalityLe_isGreatest.{u} :
    ∃ cOpt ∈ Set.Ioo (38234553 / 100000000 : ℝ) (38234554 / 100000000),
      IsGreatest {c : ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, SawinInequalityLe.{u} α c} cOpt := by
  obtain ⟨b₂, hb₂, hroot⟩ := exists_root_b₂
  exact ⟨cOfRoot b₂, ⟨cOfRoot_gt_38234553 hb₂ hroot, cOfRoot_lt_38234554 hb₂ hroot⟩,
    isGreatest_sawinInequalityLe_cOfRoot.{u} hb₂ hroot⟩

/-- Exact resolution of Sawin's Question 2 (`ques:Sawin`, `eq:Sawin`, `main.tex:113-119, 122`):
there exists a maximum constant `cOpt ∈ (0.38234553, 0.38234554)` attaining
`IsGreatest {c | ∃ α ∈ [0, 1], SawinInequality.{u} α c} cOpt`. -/
theorem question2_sawinInequality_isGreatest.{u} :
    ∃ cOpt ∈ Set.Ioo (38234553 / 100000000 : ℝ) (38234554 / 100000000),
      IsGreatest {c : ℝ | ∃ α ∈ Set.Icc (0 : ℝ) 1, SawinInequality.{u} α c} cOpt := by
  obtain ⟨b₂, hb₂, hroot⟩ := exists_root_b₂
  exact ⟨cOfRoot b₂, ⟨cOfRoot_gt_38234553 hb₂ hroot, cOfRoot_lt_38234554 hb₂ hroot⟩,
    isGreatest_sawinInequality_cOfRoot.{u} hb₂ hroot⟩

end SawinOptimum

section UnionClosedBounds

private theorem exists_mem_freq_ge_of_zero_pos {α c : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_hi : c ≤ 38234554 / 100000000)
    (hdisc : DiscreteSawinInequality.{0} α c)
    {n : ℕ} (hn : 0 < n) (ℱ : Finset (Finset (Fin n)))
    (huc : IsUnionClosed ℱ) (hℱ : ℱ.Nonempty) (h0 : 0 < memberFreq ℱ ⟨0, hn⟩) :
    ∃ k : Fin n, c * (ℱ.card : ℝ) ≤ (memberFreq ℱ k : ℝ) := by
  by_contra hnot
  push Not at hnot
  have hα0 : 0 ≤ α := by linarith [hα.1]
  have hα1 : α ≤ 1 := by linarith [hα.2]
  have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hℱ)
  let P := couplingMeasure ℱ
  have hEntA : shannonEntropyRVReal (couplingA n) P = Real.log ℱ.card :=
    shannonEntropyRVReal_couplingA hℱ
  have hEntAB : shannonEntropyRVReal (couplingUnionAB n) P ≤ Real.log ℱ.card :=
    shannonEntropyRVReal_couplingUnionAB_le huc hℱ
  have hEntAC : shannonEntropyRVReal (couplingUnionAC n) P ≤ Real.log ℱ.card :=
    shannonEntropyRVReal_couplingUnionAC_le huc hℱ
  have hcomb_le : (1 - α) * shannonEntropyRVReal (couplingUnionAB n) P +
      α * shannonEntropyRVReal (couplingUnionAC n) P -
      shannonEntropyRVReal (couplingA n) P ≤ 0 := by
    nlinarith [hα0, hα1]
  have hchainA : shannonEntropyRVReal (couplingA n) P = ∑ k : Fin n,
      condEntropyRVReal (fun ω ↦ couplingA n ω k)
        (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩) P :=
    shannonEntropyRVReal_pi_fin fun _ ↦ Measurable.of_discrete.aemeasurable
  have hchainAB : shannonEntropyRVReal (couplingUnionAB n) P = ∑ k : Fin n,
      condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩) P :=
    shannonEntropyRVReal_pi_fin fun _ ↦ Measurable.of_discrete.aemeasurable
  have hchainAC : shannonEntropyRVReal (couplingUnionAC n) P = ∑ k : Fin n,
      condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩) P :=
    shannonEntropyRVReal_pi_fin fun _ ↦ Measurable.of_discrete.aemeasurable
  let Δ : Fin n → ℝ := fun k ↦
    (1 - α) * condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
      (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩) P +
    α * condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
      (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩) P -
    condEntropyRVReal (fun ω ↦ couplingA n ω k)
      (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩) P
  have hΔ₀_pos : 0 < Δ ⟨0, hn⟩ := by
    let p₀ : ℝ := (memberFreq ℱ ⟨0, hn⟩ : ℝ) / (ℱ.card : ℝ)
    have hp₀_pos : 0 < p₀ := div_pos (Nat.cast_pos.2 h0) hcard_pos
    have hp₀_lt : p₀ < c := (div_lt_iff₀ hcard_pos).2 (hnot ⟨0, hn⟩)
    have hgap₀ : 0 < sawinGap α P (fun _ ↦ p₀) (fun _ ↦ p₀) (fun _ ↦ p₀) :=
      strict_const_sawin_bound_of_range P hα hc_hi hp₀_pos hp₀_lt.le
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hΔ₀_eq := coupling_zero_step_eq hn hℱ α
    dsimp only [Δ, P]
    rw [← hΔ₀_eq]
    exact mul_pos hgap₀ (Real.log_pos one_lt_two)
  have hΔ_nn : ∀ k : Fin n, 0 ≤ Δ k := fun k ↦ by
    have hfeas := coupling_step_feasible hℱ k
    have hexp : ∑ uv, couplingWeight ℱ k uv * couplingProb ℱ k uv ≤ c := by
      rw [hfeas.2.2.2.2.2]
      exact ((div_lt_iff₀ hcard_pos).2 (hnot k)).le
    have hgap := (discreteSawinInequality_iff.{0} α c).1 hdisc
      (couplingWeight ℱ k) (couplingProb ℱ k) (couplingProbR ℱ k)
      hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1 hfeas.2.2.2.2.1 hexp
    have hstep_le := coupling_step_gap_le hℱ hα0 hα1 k
    exact (mul_nonneg hgap (Real.log_pos one_lt_two).le).trans hstep_le
  have hsum_pos : 0 < ∑ k : Fin n, Δ k := by
    rw [← Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ ⟨0, hn⟩)]
    exact add_pos_of_pos_of_nonneg hΔ₀_pos (Finset.sum_nonneg fun k _ ↦ hΔ_nn k)
  have hsum_eq : ∑ k : Fin n, Δ k =
      (1 - α) * shannonEntropyRVReal (couplingUnionAB n) P +
        α * shannonEntropyRVReal (couplingUnionAC n) P -
        shannonEntropyRVReal (couplingA n) P := by
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hchainA, ← hchainAB, ← hchainAC]
  linarith

private theorem exists_mem_freq_ge_of_bound {α c : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_pos : 0 < c) (hc_hi : c ≤ 38234554 / 100000000)
    (hdisc : DiscreteSawinInequality.{0} α c)
    {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ i ∈ ℱ.biUnion id, c * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  obtain ⟨A₀, hA₀, i₀, hi₀⟩ := hne
  have hn : 0 < n := Fin.pos i₀
  let e := Equiv.swap (⟨0, hn⟩ : Fin n) i₀
  let ℱ' := ℱ.image (Finset.map e.toEmbedding)
  have huc' : IsUnionClosed ℱ' := (isUnionClosed_image_map_iff e.toEmbedding).2 huc
  have hℱ' : ℱ'.Nonempty := ⟨A₀.map e.toEmbedding, Finset.mem_image_of_mem _ hA₀⟩
  have h0_pos : 0 < memberFreq ℱ' ⟨0, hn⟩ := by
    have heq : memberFreq ℱ' ⟨0, hn⟩ = memberFreq ℱ i₀ := by
      have : (⟨0, hn⟩ : Fin n) = e i₀ := by simp [e, Equiv.swap_apply_right]
      rw [this]
      exact memberFreq_image_map ℱ e.toEmbedding i₀
    rw [heq]
    exact Finset.card_pos.2 ⟨A₀, Finset.mem_filter.2 ⟨hA₀, hi₀⟩⟩
  obtain ⟨j, hj⟩ := exists_mem_freq_ge_of_zero_pos hα hc_hi hdisc hn ℱ' huc' hℱ' h0_pos
  have hcard : ℱ'.card = ℱ.card :=
    Finset.card_image_of_injective ℱ (Finset.map_injective e.toEmbedding)
  have hfreq : memberFreq ℱ' j = memberFreq ℱ (e j) := by
    have hj' : j = e (e j) := by simp [e]
    conv_lhs => rw [hj']
    exact memberFreq_image_map ℱ e.toEmbedding (e j)
  rw [hcard, hfreq] at hj
  have hpos_freq : 0 < memberFreq ℱ (e j) := by
    have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨A₀, hA₀⟩)
    have hreal : (0 : ℝ) < (memberFreq ℱ (e j) : ℝ) := lt_of_lt_of_le (mul_pos hc_pos hcard_pos) hj
    exact_mod_cast hreal
  exact ⟨e j, mem_biUnion_of_memberFreq_pos hpos_freq, hj⟩

/-- **Improved Union-Closed Constant (`thr:improvement`, sharp repaired form)**:
every union-closed family `ℱ` on `Fin n` containing at least one nonempty set admits an element
`i ∈ ℱ.biUnion id` appearing in at least `c₀ * ℱ.card` sets of `ℱ` (`c₀ = 0.3823455`). -/
theorem exists_mem_freq_ge_c₀ {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ i ∈ ℱ.biUnion id, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  have hα : (alpha₀ : ℝ) ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000) := by
    rw [alpha₀_eq]; norm_num
  have hc_hi : (c₀ : ℝ) ≤ 38234554 / 100000000 := by rw [c₀_eq]; norm_num
  exact exists_mem_freq_ge_of_bound hα c₀_pos hc_hi discreteSawinInequality_alpha₀_c₀.{0} huc hne

/-- **Improved Union-Closed Constant at exact `cOfRoot b₂`** (`thr:improvement`, sharp repaired
form): every union-closed family `ℱ` on `Fin n` containing at least one nonempty set admits an
element appearing in at least `cOfRoot b₂ * ℱ.card` sets of `ℱ`. -/
theorem exists_mem_freq_ge_cOfRoot {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0)
    {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ i ∈ ℱ.biUnion id, cOfRoot b₂ * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) :=
  exists_mem_freq_ge_of_bound (alphaOpt_mem_Icc hb₂ hroot)
    (by linarith [cOfRoot_gt_38234553 hb₂ hroot]) (cOfRoot_lt_38234554 hb₂ hroot).le
    (discreteSawinInequality_at_root.{0} hb₂ hroot) huc hne

private theorem exists_mem_freq_ge_type_of_fin.{u} {c : ℝ}
    (hfin : ∀ {n : ℕ} {ℱ : Finset (Finset (Fin n))},
      IsUnionClosed ℱ → (∃ A ∈ ℱ, A.Nonempty) →
        ∃ i ∈ ℱ.biUnion id, c * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ))
    {α : Type u} [DecidableEq α] {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ x ∈ ℱ.biUnion id, c * (ℱ.card : ℝ) ≤ (memberFreq ℱ x : ℝ) := by
  let U : Finset α := ℱ.biUnion id
  let e : ↥U ≃ Fin (Fintype.card ↥U) := Fintype.equivFin ↥U
  let j : Fin (Fintype.card ↥U) ↪ α :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let g : Finset α → Finset (Fin (Fintype.card ↥U)) := fun A ↦ Finset.univ.filter fun i ↦ j i ∈ A
  let ℱ' : Finset (Finset (Fin (Fintype.card ↥U))) := ℱ.image g
  have hmap : ∀ A ∈ ℱ, (g A).map j = A := fun A hA ↦ by
    ext x
    simp only [g, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hxA ↦ ⟨e ⟨x, Finset.mem_biUnion.2 ⟨A, hA, hxA⟩⟩, ?_, ?_⟩⟩
    · rintro ⟨_, hi, rfl⟩; exact hi
    · simp [j, hxA]
    · simp [j]
  have himg : ℱ'.image (Finset.map j) = ℱ := by
    ext A
    simp only [ℱ', Finset.mem_image]
    refine ⟨?_, fun hA ↦ ⟨g A, ⟨A, hA, rfl⟩, hmap A hA⟩⟩
    rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    rwa [hmap B hB]
  have huc' : IsUnionClosed ℱ' := (isUnionClosed_image_map_iff j).1 (himg ▸ huc)
  obtain ⟨A₀, hA₀, x₀, hx₀⟩ := hne
  have hne' : ∃ B ∈ ℱ', B.Nonempty := by
    refine ⟨g A₀, Finset.mem_image_of_mem _ hA₀, ⟨e ⟨x₀, Finset.mem_biUnion.2 ⟨A₀, hA₀, hx₀⟩⟩, ?_⟩⟩
    simp [g, j, hx₀]
  obtain ⟨i, _, hi⟩ := hfin huc' hne'
  have hcard : ℱ'.card = ℱ.card := by
    rw [← himg, Finset.card_image_of_injective _ (Finset.map_injective j)]
  have hfreq : memberFreq ℱ' i = memberFreq ℱ (j i) := by
    rw [← himg, memberFreq_image_map]
  rw [hcard, hfreq] at hi
  refine ⟨j i, ?_, hi⟩
  exact (e.symm i).2

/-- Universe-polymorphic form of `exists_mem_freq_ge_c₀` over an arbitrary ground type `α`. -/
theorem exists_mem_freq_ge_c₀_type.{u} {α : Type u} [DecidableEq α]
    {ℱ : Finset (Finset α)} (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ x ∈ ℱ.biUnion id, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ x : ℝ) :=
  exists_mem_freq_ge_type_of_fin exists_mem_freq_ge_c₀ huc hne

/-- Universe-polymorphic form of `exists_mem_freq_ge_cOfRoot` over an arbitrary ground type `α`. -/
theorem exists_mem_freq_ge_cOfRoot_type.{u} {b₂ : ℝ}
    (hb₂ : b₂ ∈ Set.Ioo (3294547 / 10000000 : ℝ) (3294548 / 10000000))
    (hroot : cambieRootFn b₂ = 0)
    {α : Type u} [DecidableEq α] {ℱ : Finset (Finset α)}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ x ∈ ℱ.biUnion id, cOfRoot b₂ * (ℱ.card : ℝ) ≤ (memberFreq ℱ x : ℝ) :=
  exists_mem_freq_ge_type_of_fin (exists_mem_freq_ge_cOfRoot hb₂ hroot) huc hne

/-- Consistency check: Frankl's union-closed sets conjecture (`conj:UC`) implies the lower bound
`exists_mem_freq_ge_c₀` immediately since `c₀ < 1 / 2`. -/
theorem unionClosedSetsConjecture_implies_exists_mem_freq_ge_c₀
    (hconj : FranklUnionClosedConjecture) {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hne : ∃ A ∈ ℱ, A.Nonempty) :
    ∃ i ∈ ℱ.biUnion id, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  obtain ⟨i, hi, hfreq⟩ := (hasAbundantElement_iff_real).1 (hconj.hasAbundantElement huc hne)
  refine ⟨i, hi, ?_⟩
  have hhalf : (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (ℱ.card : ℝ) / 2 := by
    nlinarith [c₀_lt_half, (Nat.cast_nonneg ℱ.card : (0 : ℝ) ≤ (ℱ.card : ℝ))]
  exact hhalf.trans hfreq

/-- Counterexample to the literal unrepaired wording of Theorem 3 (`thr:improvement`,
`main.tex:141-144`), showing that omitting `∃ A ∈ ℱ, A.Nonempty` (`ℱ ≠ {∅}`) fails for the
nonempty union-closed family `ℱ = {∅}` on `Fin 1`. -/
theorem counterexample_thr_improvement_singleton_empty :
    let ℱ : Finset (Finset (Fin 1)) := {∅}
    ℱ.Nonempty ∧ IsUnionClosed ℱ ∧
      ¬ ∃ i : Fin 1, (c₀ : ℝ) * (ℱ.card : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  refine ⟨⟨∅, Finset.mem_singleton_self ∅⟩, isUnionClosed_singleton ∅, ?_⟩
  rintro ⟨i, hi⟩
  have hfreq0 : memberFreq ({∅} : Finset (Finset (Fin 1))) i = 0 := by
    simp [memberFreq_def]
  rw [hfreq0, Finset.card_singleton] at hi
  exact absurd (by simpa using hi : (c₀ : ℝ) ≤ 0) c₀_pos.not_ge

end UnionClosedBounds

end Papers.arxiv_2212_12500
