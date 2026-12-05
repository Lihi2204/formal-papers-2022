module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Kamali, Shayan Shabihi, Mohammad Taha
   Fakharian, Alireza Arbabi, Pouriya Tajmehrabi, Mohammad Saadati, Behnam Bahrak, "RPoA:
   Redefined Proof of Activity", arXiv:2210.08923 (v1), https://arxiv.org/abs/2210.08923.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08923.ActivitySystem
public import Papers.arxiv_2210_08923.MiningSystem
public import Papers.arxiv_2210_08923.SecurityAndFees

import Mathlib.Data.Fin.VecNotation

/-!
# RPoA: Redefined Proof of Activity (`arXiv:2210.08923v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Redefined Proof of Activity (RPoA) consensus protocol from Sina Kamali, Shayan Shabihi, Mohammad
Taha Fakharian, Alireza Arbabi, Pouriya Tajmehrabi, Mohammad Saadati, and Behnam Bahrak,
*RPoA: Redefined Proof of Activity*, `arXiv:2210.08923v1`.

## Main declarations

* `Papers.arxiv_2210_08923.ActivitySystem`: time factor `timeFactor`, worth factor `worthFactor`,
  single service-transaction activity `txActivity`, cumulative user activity `userActivity`, and
  their monotonicity, limit, convexity/concavity, and upper-bound properties.
* `Papers.arxiv_2210_08923.MiningSystem`: mining threshold `miningThreshold`, hash puzzle
  acceptance predicate `satisfiesMining`, uniform `β`-bit acceptance count `miningAcceptCount` and
  linear probability bounds `miningAcceptProb_bounds`, difficulty factor `difficultyFactor`,
  expected activity upper bounds `integral_excessActivityBound` and `integral_totalActivityBound`
  under Gaussian transaction counts, and discrepancy counterexamples
  `theorem1_miner_count_counterexample`, `theorem1_alpha_chi_dependence_counterexample`, and
  `theorem1_base_activity_offset_counterexample`.
* `Papers.arxiv_2210_08923.SecurityAndFees`: raw and activity-normalized user power
  `userPowerRaw` and `userPower`, $> 50\%$ coalition characterization
  `coalition_majority_power_iff`, raw normalization counterexample
  `userPowerRaw_sum_ne_one_counterexample`, Sybil entrance fee `entranceFee` and multi-identity
  penalty `entranceFee_sybil_penalty`, base service fee `baseServiceFee`, and net payable upload
  fee `uploadFee`.
* `Papers.arxiv_2210_08923.rpoa_intended_domain_witness`: joint non-vacuity verification across
  all protocol subsystems on a concrete three-user network with 256-bit hashes and Gaussian
  transaction counts.

## Source correspondence

Covers every mathematical definition (Definitions 1–11, Equations (1)–(12)), figure behavior
(Figure 1), and theorem (Theorem 1 and Appendix 1) in `arXiv:2210.08923v1`.

## Formalization Notes

Two statement discrepancies in `arXiv:2210.08923v1` are documented in
`README.md#formalization-notes` and accompanied by compiling counterexamples and repaired
theorems:
1. In Section III.C (Theorem 1) and Appendix 1, the expected activity bound
   `(α * χ * c') * (n_b / n_u)` scales inversely with user count `n_u` rather than miner count
   `n_m`, depends linearly on `(α, χ)` while being independent of `(T, r, L)`, and requires the
   `+ 1` base activity offset from Definition 4 to bound `userActivity`.
2. In Section IV (Equation (7)), the denominator writes `w(u')` in place of `ψ(u')`; replacing
   `w(u')` with `ψ(u')` ensures user powers sum to `1`.
-/

@[expose] public section

namespace Papers.arxiv_2210_08923

/-- Joint non-vacuity witness verifying that the activity system, mining puzzle, difficulty factor,
Gaussian expected activity bound, coalition power normalization, Sybil entrance fee, and dynamic
upload fee are simultaneously inhabited and non-degenerate on a concrete three-user network with
256-bit hashes. -/
theorem rpoa_intended_domain_witness :
    let α : ℝ := 2
    let T : ℝ := 10
    let r : ℝ := 2
    let χ : ℝ := 5
    let L : ℝ := 4
    let S₀ : Finset ℕ := {0, 1}
    let S₁ : Finset ℕ := {0}
    let S₂ : Finset ℕ := ∅
    let p : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let w : ℕ → ℝ := fun k ↦ 4 * ((k : ℝ) + 1)
    let ψ : Fin 3 → ℝ := ![
      userActivity α T r χ L S₀ p w,
      userActivity α T r χ L S₁ p w,
      userActivity α T r χ L S₂ p w
    ]
    let g : Fin 3 → ℝ := ![10, 20, 30]
    let h : ByteArray → BitVec 256 := fun _ ↦ BitVec.ofNat 256 (2 ^ 255 + 1)
    let bh : ByteArray := ByteArray.mk #[1, 2, 3, 4]
    let P : MeasureTheory.Measure ℝ := ProbabilityTheory.gaussianReal (2 * (6 / 3)) 1
    (1 < ψ 0 ∧ ψ 0 < 1 + (S₀.card : ℝ) * (α * χ)) ∧
    (1 < ψ 1 ∧ ψ 1 < 1 + (S₁.card : ℝ) * (α * χ)) ∧
    (ψ 2 = 1) ∧
    (¬ satisfiesMining h bh (difficultyFactor 10 10) (ψ 2) ∧
      satisfiesMining h bh (difficultyFactor 10 10) (ψ 0)) ∧
    (∑ u : Fin 3, userPower Finset.univ g ψ u = 1) ∧
    (entranceFee 3 9 < (2 : ℕ) * entranceFee 3 9) ∧
    (uploadFee 3 2 100 25 (ψ 2) < uploadFee 3 2 100 25 (ψ 0)) ∧
    (∫ ω, totalActivityBound α χ (fun x : ℝ ↦ x) ω ∂P = 1 + (α * χ * 2) * (6 / 3)) := by
  intro α T r χ L S₀ S₁ S₂ p w ψ g h bh P
  have hS₀ : S₀.Nonempty := ⟨0, by simp [S₀]⟩
  have hS₁ : S₁.Nonempty := ⟨0, by simp [S₁]⟩
  have hp : ∀ k : ℕ, 0 ≤ p k := fun k ↦ by positivity
  have hw : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by positivity
  have htx0 : 2 < txActivity α T r χ L (p 0) (w 0) := by
    rw [txActivity_def, timeFactor_def, worthFactor_def]
    norm_num [α, T, r, χ, L, p, w]
  have htx1 : 0 ≤ txActivity α T r χ L (p 1) (w 1) :=
    txActivity_nonneg (by norm_num [α]) (by norm_num [T]) (by norm_num [χ]) (by norm_num [L])
      (hp 1) (hw 1)
  have h0_gt2 : 3 < ψ 0 := by
    change 3 < userActivity α T r χ L S₀ p w
    rw [userActivity_def, Finset.sum_pair (by decide)]
    linarith
  have h0_lt : ψ 0 < 1 + (S₀.card : ℝ) * (α * χ) :=
    userActivity_lt_bound hS₀ (by norm_num [α]) (by norm_num [T]) (by norm_num [r])
      (by norm_num [χ]) (by norm_num [L]) (fun i _ ↦ hp i) (fun i _ ↦ hw i)
  have h1_gt : 1 < ψ 1 := by
    change 1 < userActivity α T r χ L S₁ p w
    rw [userActivity_def, Finset.sum_singleton]
    linarith
  have h1_lt : ψ 1 < 1 + (S₁.card : ℝ) * (α * χ) :=
    userActivity_lt_bound hS₁ (by norm_num [α]) (by norm_num [T]) (by norm_num [r])
      (by norm_num [χ]) (by norm_num [L]) (fun i _ ↦ hp i) (fun i _ ↦ hw i)
  have h2_eq : ψ 2 = 1 := by
    change userActivity α T r χ L ∅ p w = 1
    exact userActivity_empty α T r χ L p w
  have hhash : ((h bh).toNat : ℝ) = ((2 ^ 255 : ℕ) : ℝ) + 1 := by
    simp only [h, BitVec.toNat_ofNat]
    have hlt : 2 ^ 255 + 1 < 2 ^ 256 := by norm_num
    rw [Nat.mod_eq_of_lt hlt]
    norm_num
  have hthresh2 : miningThreshold 256 (difficultyFactor 10 10) (ψ 2) =
      ((2 ^ 255 : ℕ) : ℝ) := by
    rw [difficultyFactor_self (by norm_num), h2_eq]
    exact miningThreshold_initial (by norm_num)
  have hnotmine : ¬ satisfiesMining h bh (difficultyFactor 10 10) (ψ 2) := by
    rw [satisfiesMining_def, hhash, hthresh2]
    linarith
  have hmine : satisfiesMining h bh (difficultyFactor 10 10) (ψ 0) := by
    rw [satisfiesMining_def, hhash, difficultyFactor_self (by norm_num)]
    have h1 := miningThreshold_initial (β := 256) (by norm_num)
    rw [miningThreshold_def, mul_one, mul_one] at h1
    rw [miningThreshold_def, mul_one, h1]
    have h255 : (1 : ℝ) ≤ ((2 ^ 255 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  have htot : ∑ u' ∈ (Finset.univ : Finset (Fin 3)), g u' * ψ u' ≠ 0 := by
    have hpos : 0 < ∑ u' ∈ (Finset.univ : Finset (Fin 3)), g u' * ψ u' := by
      rw [Fin.sum_univ_three]
      have hg0 : 0 < g 0 := by norm_num [g]
      have hg1 : 0 ≤ g 1 := by norm_num [g]
      have hg2 : 0 ≤ g 2 := by norm_num [g]
      have hψ1 : 0 ≤ ψ 1 := by linarith
      have hψ2 : 0 ≤ ψ 2 := by linarith
      nlinarith
    exact hpos.ne'
  refine ⟨⟨by linarith, h0_lt⟩, ⟨h1_gt, h1_lt⟩, h2_eq, ⟨hnotmine, hmine⟩,
    sum_userPower_eq_one Finset.univ g ψ htot,
    entranceFee_sybil_penalty (by norm_num) (by norm_num) (le_refl 2),
    uploadFee_strictMono_activity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith),
    integral_totalActivityBound ProbabilityTheory.HasLaw.id⟩

end Papers.arxiv_2210_08923
