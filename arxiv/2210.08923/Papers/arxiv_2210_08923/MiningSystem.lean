module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Kamali, Shayan Shabihi, Mohammad Taha
   Fakharian, Alireza Arbabi, Pouriya Tajmehrabi, Mohammad Saadati, Behnam Bahrak, "RPoA:
   Redefined Proof of Activity", arXiv:2210.08923 (v3), https://arxiv.org/abs/2210.08923.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08923.ActivitySystem
public import Mathlib.Data.FinEnum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Data.Finset.Card

/-!
# RPoA Mining System

Formalization of the mining subsystem and expected activity upper bound of Redefined Proof of
Activity (RPoA) from Section III.C and Appendix 1 of Kamali, Shabihi, Fakharian, Arbabi,
Tajmehrabi, Saadati, and Bahrak, *RPoA: Redefined Proof of Activity*, `arXiv:2210.08923v3`.

## Main declarations

* `Papers.arxiv_2210_08923.miningThreshold`: mining acceptance threshold
  `2 ^ (β - 1) * η * ψ` for hash width `β`, difficulty factor `η`, and user activity `ψ`.
* `Papers.arxiv_2210_08923.satisfiesMining`: hash puzzle acceptance predicate
  `(h bh).toNat ≤ miningThreshold β η ψ`, with `miningThreshold_initial`,
  `miningThreshold_add_activity`, `miningThreshold_smul_activity`,
  `satisfiesMining_mono_activity`, `satisfiesMining_mono_difficulty`, and
  `satisfiesMining_of_userActivity`.
* `Papers.arxiv_2210_08923.miningAcceptCount`: cardinality of `β`-bit hash outputs below a
  real threshold `τ`, with `miningAcceptCount_eq` and `miningAcceptProb_bounds`.
* `Papers.arxiv_2210_08923.difficultyFactor`: network difficulty factor `υ / CT`, with
  `difficultyFactor_self`, `difficultyFactor_eq_one_iff`, `difficultyFactor_lt_one_iff`,
  `one_lt_difficultyFactor_iff`, and `miningThreshold_difficultyFactor`.
* `Papers.arxiv_2210_08923.excessActivityBound` and
  `Papers.arxiv_2210_08923.totalActivityBound`: per-user excess and total activity upper
  bounds under transaction count `ζᵤ`, with Gaussian expectation identities
  `integral_excessActivityBound`, `integral_excessActivityBound_unit_rate`,
  `integral_totalActivityBound`, `integral_excessActivityBound_of_blockSize`, monotonicity
  `integral_excessActivityBound_strictMono_blocks` and
  `integral_excessActivityBound_strictAnti_users`, and expectation bound
  `integral_userActivity_le_bound`.
* `Papers.arxiv_2210_08923.theorem1_miner_count_counterexample`,
  `Papers.arxiv_2210_08923.theorem1_alpha_chi_dependence_counterexample`, and
  `Papers.arxiv_2210_08923.theorem1_base_activity_offset_counterexample`: explicit
  counterexamples on Gaussian probability spaces and transaction histories to the unamended
  wording of the expected activity bound statement.

## Source correspondence

Formalizes Section III.C (hash function, mining puzzle inequality, difficulty factor, and expected
activity bound) and Appendix 1 (expected bound computation under normal transaction counts) of
`arXiv:2210.08923v3`.

## Formalization Notes

In `arXiv:2210.08923v3`, the unamended wording of the expected activity bound theorem in Section
III.C exhibits three discrepancies relative to the definitions and Appendix 1 calculation:
1. The expectation `(α * χ * c') * (n_b / n_u)` depends inversely on the user count `n_u` and is
   invariant with respect to the miner count `n_m` (counterexample:
   `theorem1_miner_count_counterexample`).
2. While independent of the time-decay and worth-scale parameters `T`, `r`, and `L`, the
   expectation depends linearly on the activity parameters `α` and `χ` (counterexample:
   `theorem1_alpha_chi_dependence_counterexample`).
3. Because total user activity `userActivity` includes a base offset of `1`, the tight per-user
   upper bound is `1 + ζᵤ * (α * χ)` rather than `ζᵤ * (α * χ)` (counterexample:
   `theorem1_base_activity_offset_counterexample`).

See `README.md#formalization-notes` for details.
-/

@[expose] public section

namespace Papers.arxiv_2210_08923

/-- Mining acceptance threshold `2 ^ (β - 1) * η * ψ` for hash bit-length `β`, difficulty
factor `η`, and user activity `ψ`. -/
noncomputable def miningThreshold (β : ℕ) (η ψ : ℝ) : ℝ :=
  (2 : ℝ) ^ ((β : ℤ) - 1) * η * ψ

/-- Definitional unfolding of `miningThreshold`. -/
theorem miningThreshold_def (β : ℕ) (η ψ : ℝ) :
    miningThreshold β η ψ = (2 : ℝ) ^ ((β : ℤ) - 1) * η * ψ := rfl

/-- Hash puzzle acceptance condition requiring the `β`-bit digest of block header `bh` under `h`
to be at most `miningThreshold β η ψ`. -/
def satisfiesMining {β : ℕ} (h : ByteArray → BitVec β) (bh : ByteArray) (η ψ : ℝ) : Prop :=
  ((h bh).toNat : ℝ) ≤ miningThreshold β η ψ

/-- Definitional unfolding of `satisfiesMining`. -/
theorem satisfiesMining_def {β : ℕ} (h : ByteArray → BitVec β) (bh : ByteArray) (η ψ : ℝ) :
    satisfiesMining h bh η ψ ↔ ((h bh).toNat : ℝ) ≤ miningThreshold β η ψ := Iff.rfl

/-- At unit difficulty `η = 1` and base activity `ψ = 1`, `miningThreshold β 1 1` equals
`2 ^ (β - 1)` for any bit-length `1 ≤ β`. -/
theorem miningThreshold_initial {β : ℕ} (hβ : 1 ≤ β) :
    miningThreshold β 1 1 = ((2 ^ (β - 1) : ℕ) : ℝ) := by
  have hsub : (β : ℤ) - 1 = ((β - 1 : ℕ) : ℤ) := by omega
  rw [miningThreshold_def, mul_one, mul_one, hsub, zpow_natCast]
  push_cast
  rfl

/-- `miningThreshold β η` is additive in the user activity parameter `ψ`. -/
theorem miningThreshold_add_activity (β : ℕ) (η ψ₁ ψ₂ : ℝ) :
    miningThreshold β η (ψ₁ + ψ₂) = miningThreshold β η ψ₁ + miningThreshold β η ψ₂ := by
  simp only [miningThreshold_def, mul_add]

/-- `miningThreshold β η` is homogeneous in the user activity parameter `ψ`. -/
theorem miningThreshold_smul_activity (β : ℕ) (η c ψ : ℝ) :
    miningThreshold β η (c * ψ) = c * miningThreshold β η ψ := by
  simp only [miningThreshold_def]
  ring

/-- Higher user activity `ψ₁ ≤ ψ₂` relaxes the mining puzzle when `0 ≤ η`. -/
theorem satisfiesMining_mono_activity {β : ℕ} {h : ByteArray → BitVec β} {bh : ByteArray}
    {η ψ₁ ψ₂ : ℝ} (hη : 0 ≤ η) (hψ : ψ₁ ≤ ψ₂) (hm : satisfiesMining h bh η ψ₁) :
    satisfiesMining h bh η ψ₂ := by
  rw [satisfiesMining_def, miningThreshold_def] at hm ⊢
  exact hm.trans (by gcongr)

/-- Higher difficulty factor `η₁ ≤ η₂` relaxes the mining puzzle when `0 ≤ ψ`. -/
theorem satisfiesMining_mono_difficulty {β : ℕ} {h : ByteArray → BitVec β} {bh : ByteArray}
    {η₁ η₂ ψ : ℝ} (hψ : 0 ≤ ψ) (hη : η₁ ≤ η₂) (hm : satisfiesMining h bh η₁ ψ) :
    satisfiesMining h bh η₂ ψ := by
  rw [satisfiesMining_def, miningThreshold_def] at hm ⊢
  exact hm.trans (by gcongr)

/-- Any block header accepted at base activity `ψ = 1` is also accepted at the user's cumulative
activity `userActivity α T r χ L S p w` under nonnegative parameters and transaction history. -/
theorem satisfiesMining_of_userActivity {β : ℕ} {h : ByteArray → BitVec β} {bh : ByteArray}
    {η : ℝ} {ι : Type*} {α T r χ L : ℝ} {S : Finset ι} {p w : ι → ℝ}
    (hη : 0 ≤ η) (hα : 0 ≤ α) (hT : 0 < T) (hχ : 0 < χ) (hL : 0 < L)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hm : satisfiesMining h bh η 1) :
    satisfiesMining h bh η (userActivity α T r χ L S p w) :=
  satisfiesMining_mono_activity hη (one_le_userActivity hα hT hχ hL hp hw) hm

/-- Number of `β`-bit digests whose unsigned integer value is at most `τ`. -/
noncomputable def miningAcceptCount (β : ℕ) (τ : ℝ) : ℕ :=
  (Finset.univ.filter fun x : BitVec β ↦ (x.toNat : ℝ) ≤ τ).card

/-- Definitional unfolding of `miningAcceptCount`. -/
theorem miningAcceptCount_def (β : ℕ) (τ : ℝ) :
    miningAcceptCount β τ = (Finset.univ.filter fun x : BitVec β ↦ (x.toNat : ℝ) ≤ τ).card := rfl

/-- When `0 ≤ τ` and `Nat.floor τ + 1 ≤ 2 ^ β`, the number of `β`-bit digests at most `τ`
equals `Nat.floor τ + 1`. -/
theorem miningAcceptCount_eq {β : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : Nat.floor τ + 1 ≤ 2 ^ β) :
    miningAcceptCount β τ = Nat.floor τ + 1 := by
  rw [miningAcceptCount_def, ← Finset.card_range (Nat.floor τ + 1)]
  refine Finset.card_bij (fun x _ ↦ x.toNat) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.le_floor_iff hτ0).mpr hx
  · intro x₁ _ x₂ _ h
    exact BitVec.eq_of_toNat_eq h
  · intro b hb
    rw [Finset.mem_range, Nat.lt_succ_iff] at hb
    refine ⟨BitVec.ofFin ⟨b, lt_of_le_of_lt hb hτ1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofFin]
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le hτ0)

/-- For `1 ≤ β`, `0 ≤ η`, `0 ≤ ψ`, and `miningThreshold β η ψ + 1 ≤ 2 ^ β`, the uniform
acceptance fraction lies in `((1 / 2) * η * ψ, (1 / 2) * η * ψ + 2 ^ (-β)]`. -/
theorem miningAcceptProb_bounds {β : ℕ} {η ψ : ℝ} (hβ : 1 ≤ β) (hη : 0 ≤ η) (hψ : 0 ≤ ψ)
    (hbound : miningThreshold β η ψ + 1 ≤ (2 ^ β : ℕ)) :
    (1 / 2 : ℝ) * η * ψ < (miningAcceptCount β (miningThreshold β η ψ) : ℝ) / (2 ^ β : ℕ) ∧
      (miningAcceptCount β (miningThreshold β η ψ) : ℝ) / (2 ^ β : ℕ) ≤
        (1 / 2 : ℝ) * η * ψ + (2 : ℝ) ^ (-(β : ℤ)) := by
  let τ := miningThreshold β η ψ
  have hτ0 : 0 ≤ τ := by
    dsimp only [τ]
    rw [miningThreshold_def]
    positivity
  have hτ1 : Nat.floor τ + 1 ≤ 2 ^ β := by
    rw [← Nat.cast_le (α := ℝ)]
    have hbound' : τ + 1 ≤ ((2 ^ β : ℕ) : ℝ) := hbound
    push_cast at hbound' ⊢
    linarith [Nat.floor_le hτ0, hbound']
  have hcount : (miningAcceptCount β τ : ℝ) = (Nat.floor τ : ℝ) + 1 := by
    rw [miningAcceptCount_eq hτ0 hτ1]
    push_cast
    rfl
  have hpow : τ / ((2 ^ β : ℕ) : ℝ) = (1 / 2 : ℝ) * η * ψ := by
    have hthresh : τ = ((2 ^ (β - 1) : ℕ) : ℝ) * (η * ψ) := by
      have h1 := miningThreshold_initial hβ
      rw [miningThreshold_def, mul_one, mul_one] at h1
      dsimp only [τ]
      rw [miningThreshold_def, h1, mul_assoc]
    have hden : (2 ^ β : ℕ) = 2 ^ (β - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hβ, pow_succ]
    have hne : ((2 ^ (β - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hthresh, hden]
    push_cast
    field_simp
  have hpos : (0 : ℝ) < ((2 ^ β : ℕ) : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hcount, ← hpow]
    exact div_lt_div_of_pos_right (Nat.lt_floor_add_one τ) hpos
  · rw [hcount]
    calc
      ((Nat.floor τ : ℝ) + 1) / ((2 ^ β : ℕ) : ℝ)
        ≤ (τ + 1) / ((2 ^ β : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [Nat.floor_le hτ0]) hpos.le
      _ = τ / ((2 ^ β : ℕ) : ℝ) + 1 / ((2 ^ β : ℕ) : ℝ) := add_div τ 1 _
      _ = (1 / 2 : ℝ) * η * ψ + (2 : ℝ) ^ (-(β : ℤ)) := by
          rw [hpow]
          congr 1
          push_cast
          rw [← zpow_natCast (2 : ℝ) β, zpow_neg, one_div]

/-- Difficulty factor `υ / CT` comparing average block generation time `υ` against target
block interval `CT`. -/
noncomputable def difficultyFactor (υ CT : ℝ) : ℝ :=
  υ / CT

/-- Definitional unfolding of `difficultyFactor`. -/
theorem difficultyFactor_def (υ CT : ℝ) : difficultyFactor υ CT = υ / CT := rfl

/-- When the average block generation time equals the target interval `CT ≠ 0`, the difficulty
factor equals `1`. -/
@[simp]
theorem difficultyFactor_self {CT : ℝ} (hCT : CT ≠ 0) : difficultyFactor CT CT = 1 := by
  rw [difficultyFactor_def, div_self hCT]

/-- For `CT ≠ 0`, `difficultyFactor υ CT = 1` if and only if `υ = CT`. -/
theorem difficultyFactor_eq_one_iff {υ CT : ℝ} (hCT : CT ≠ 0) :
    difficultyFactor υ CT = 1 ↔ υ = CT := by
  rw [difficultyFactor_def, div_eq_one_iff_eq hCT]

/-- For `0 < CT`, `difficultyFactor υ CT < 1` (harder puzzle) if and only if `υ < CT`. -/
theorem difficultyFactor_lt_one_iff {υ CT : ℝ} (hCT : 0 < CT) :
    difficultyFactor υ CT < 1 ↔ υ < CT := by
  rw [difficultyFactor_def, div_lt_one hCT]

/-- For `0 < CT`, `1 < difficultyFactor υ CT` (easier puzzle) if and only if `CT < υ`. -/
theorem one_lt_difficultyFactor_iff {υ CT : ℝ} (hCT : 0 < CT) :
    1 < difficultyFactor υ CT ↔ CT < υ := by
  rw [difficultyFactor_def, one_lt_div hCT]

/-- Mining acceptance threshold expressed in terms of average block time `υ` and target interval
`CT`. -/
theorem miningThreshold_difficultyFactor (β : ℕ) (υ CT ψ : ℝ) :
    miningThreshold β (difficultyFactor υ CT) ψ = (2 : ℝ) ^ ((β : ℤ) - 1) * (υ / CT) * ψ := by
  rw [miningThreshold_def, difficultyFactor_def]

/-- Per-user excess activity upper bound `ζᵤ ω * (α * χ)` above the base activity `1`,
corresponding to `ζᵤ` service transactions each attaining the ceiling activity `α * χ`. -/
def excessActivityBound {Ωₚ : Type*} (α χ : ℝ) (ζᵤ : Ωₚ → ℝ) (ω : Ωₚ) : ℝ :=
  ζᵤ ω * (α * χ)

/-- Definitional unfolding of `excessActivityBound`. -/
theorem excessActivityBound_def {Ωₚ : Type*} (α χ : ℝ) (ζᵤ : Ωₚ → ℝ) (ω : Ωₚ) :
    excessActivityBound α χ ζᵤ ω = ζᵤ ω * (α * χ) := rfl

/-- Per-user total activity upper bound `1 + ζᵤ ω * (α * χ)`, accounting for the base
activity `1` together with `ζᵤ` service transactions capped at `α * χ` each. -/
def totalActivityBound {Ωₚ : Type*} (α χ : ℝ) (ζᵤ : Ωₚ → ℝ) (ω : Ωₚ) : ℝ :=
  1 + ζᵤ ω * (α * χ)

/-- Definitional unfolding of `totalActivityBound`. -/
theorem totalActivityBound_def {Ωₚ : Type*} (α χ : ℝ) (ζᵤ : Ωₚ → ℝ) (ω : Ωₚ) :
    totalActivityBound α χ ζᵤ ω = 1 + ζᵤ ω * (α * χ) := rfl

/-- When the per-user transaction count `ζᵤ` has Gaussian distribution with mean
`c' * (n_b / n_u)`, the expected excess activity bound equals `(α * χ * c') * (n_b / n_u)`. -/
theorem integral_excessActivityBound {Ωₚ : Type*} [MeasurableSpace Ωₚ]
    {P : MeasureTheory.Measure Ωₚ} {ζᵤ : Ωₚ → ℝ} {c' n_b n_u α χ : ℝ} {v : NNReal}
    (hζ : ProbabilityTheory.HasLaw ζᵤ
      (ProbabilityTheory.gaussianReal (c' * (n_b / n_u)) v) P) :
    ∫ ω, excessActivityBound α χ ζᵤ ω ∂P = (α * χ * c') * (n_b / n_u) := by
  simp_rw [excessActivityBound_def]
  rw [MeasureTheory.integral_mul_const, hζ.integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  ring

/-- Unit-rate specialization (`c' = 1`) of `integral_excessActivityBound` when `ζᵤ` has Gaussian
distribution with mean `n_b / n_u`. -/
theorem integral_excessActivityBound_unit_rate {Ωₚ : Type*} [MeasurableSpace Ωₚ]
    {P : MeasureTheory.Measure Ωₚ} {ζᵤ : Ωₚ → ℝ} {n_b n_u α χ : ℝ} {v : NNReal}
    (hζ : ProbabilityTheory.HasLaw ζᵤ (ProbabilityTheory.gaussianReal (n_b / n_u) v) P) :
    ∫ ω, excessActivityBound α χ ζᵤ ω ∂P = (α * χ) * (n_b / n_u) := by
  have hζ' : ProbabilityTheory.HasLaw ζᵤ
      (ProbabilityTheory.gaussianReal (1 * (n_b / n_u)) v) P := by
    simpa only [one_mul] using hζ
  simpa only [mul_one] using integral_excessActivityBound hζ'

/-- When `ζᵤ` has Gaussian distribution with mean `c' * (n_b / n_u)`, the expected total
activity bound (including the base activity `1`) equals `1 + (α * χ * c') * (n_b / n_u)`. -/
theorem integral_totalActivityBound {Ωₚ : Type*} [MeasurableSpace Ωₚ]
    {P : MeasureTheory.Measure Ωₚ} {ζᵤ : Ωₚ → ℝ} {c' n_b n_u α χ : ℝ} {v : NNReal}
    (hζ : ProbabilityTheory.HasLaw ζᵤ
      (ProbabilityTheory.gaussianReal (c' * (n_b / n_u)) v) P) :
    ∫ ω, totalActivityBound α χ ζᵤ ω ∂P = 1 + (α * χ * c') * (n_b / n_u) := by
  have hprob : MeasureTheory.IsProbabilityMeasure P := hζ.isProbabilityMeasure
  have hintζ : MeasureTheory.Integrable ζᵤ P :=
    hζ.integrable (MeasureTheory.memLp_one_iff_integrable.mp
      (ProbabilityTheory.memLp_id_gaussianReal 1))
  have hint1 : MeasureTheory.Integrable (fun _ : Ωₚ ↦ (1 : ℝ)) P :=
    MeasureTheory.integrable_const (1 : ℝ)
  have hint2 : MeasureTheory.Integrable (fun ω ↦ excessActivityBound α χ ζᵤ ω) P := by
    simpa only [excessActivityBound_def] using hintζ.mul_const (α * χ)
  simp_rw [totalActivityBound_def, ← excessActivityBound_def]
  rw [MeasureTheory.integral_add hint1 hint2, integral_excessActivityBound hζ]
  simp

/-- Block-size parameterization (`c' = c * Γ`) of `integral_excessActivityBound` when `ζᵤ` has
Gaussian distribution with mean `(c * n_b * Γ) / n_u`. -/
theorem integral_excessActivityBound_of_blockSize {Ωₚ : Type*} [MeasurableSpace Ωₚ]
    {P : MeasureTheory.Measure Ωₚ} {ζᵤ : Ωₚ → ℝ} {c Γ n_b n_u α χ : ℝ} {v : NNReal}
    (hζ : ProbabilityTheory.HasLaw ζᵤ
      (ProbabilityTheory.gaussianReal ((c * n_b * Γ) / n_u) v) P) :
    ∫ ω, excessActivityBound α χ ζᵤ ω ∂P = (α * χ * (c * Γ)) * (n_b / n_u) := by
  have hζ' : ProbabilityTheory.HasLaw ζᵤ
      (ProbabilityTheory.gaussianReal ((c * Γ) * (n_b / n_u)) v) P := by
    convert hζ using 2
    ring
  exact integral_excessActivityBound hζ'

/-- For positive `α`, `χ`, `c'`, and `n_u`, the expected excess activity bound
`(α * χ * c') * (n_b / n_u)` is strictly increasing in the block count `n_b`. -/
theorem integral_excessActivityBound_strictMono_blocks {c' n_u α χ : ℝ}
    (hα : 0 < α) (hχ : 0 < χ) (hc : 0 < c') (hu : 0 < n_u) :
    StrictMono (fun n_b : ℝ ↦ (α * χ * c') * (n_b / n_u)) :=
  fun _ _ hn ↦ mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hn hu) (by positivity)

/-- For positive `α`, `χ`, `c'`, and `n_b`, the expected excess activity bound
`(α * χ * c') * (n_b / n_u)` is strictly decreasing in the user count `n_u` on `(0, +∞)`. -/
theorem integral_excessActivityBound_strictAnti_users {c' n_b α χ : ℝ}
    (hα : 0 < α) (hχ : 0 < χ) (hc : 0 < c') (hb : 0 < n_b) :
    StrictAntiOn (fun n_u : ℝ ↦ (α * χ * c') * (n_b / n_u)) (Set.Ioi 0) :=
  fun _ hu₁ _ _ hu ↦ mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hb hu₁ hu) (by positivity)

/-- On any probability space, if `userActivity` and the transaction count `(S ω).card` are
integrable and the parameters and transaction attributes are nonnegative, then the expected user
activity is bounded above by `1 + (α * χ) * ∫ ω, ((S ω).card : ℝ) ∂P`. -/
theorem integral_userActivity_le_bound {Ωₚ : Type*} [MeasurableSpace Ωₚ]
    {P : MeasureTheory.Measure Ωₚ} [MeasureTheory.IsProbabilityMeasure P] {ι : Type*}
    {α T r χ L : ℝ} {S : Ωₚ → Finset ι} {p w : Ωₚ → ι → ℝ}
    (hα : 0 ≤ α) (hT : 0 < T) (hr : 0 ≤ r) (hχ : 0 < χ) (hL : 0 < L)
    (hp : ∀ ω, ∀ i ∈ S ω, 0 ≤ p ω i) (hw : ∀ ω, ∀ i ∈ S ω, 0 ≤ w ω i)
    (hintU : MeasureTheory.Integrable (fun ω ↦ userActivity α T r χ L (S ω) (p ω) (w ω)) P)
    (hintC : MeasureTheory.Integrable (fun ω ↦ ((S ω).card : ℝ)) P) :
    ∫ ω, userActivity α T r χ L (S ω) (p ω) (w ω) ∂P ≤ 1 + (α * χ) * ∫ ω, ((S ω).card : ℝ) ∂P := by
  have hle : ∀ ω, userActivity α T r χ L (S ω) (p ω) (w ω) ≤
      1 + (α * χ) * ((S ω).card : ℝ) := fun ω ↦ by
    simpa only [mul_comm] using userActivity_le_bound hα hT hr hχ hL (hp ω) (hw ω)
  have hintR : MeasureTheory.Integrable (fun ω ↦ 1 + (α * χ) * ((S ω).card : ℝ)) P :=
    (MeasureTheory.integrable_const (1 : ℝ)).add (hintC.const_mul (α * χ))
  calc
    ∫ ω, userActivity α T r χ L (S ω) (p ω) (w ω) ∂P
      ≤ ∫ ω, (1 + (α * χ) * ((S ω).card : ℝ)) ∂P :=
        MeasureTheory.integral_mono hintU hintR hle
    _ = (∫ _ : Ωₚ, (1 : ℝ) ∂P) + ∫ ω, (α * χ) * ((S ω).card : ℝ) ∂P :=
        MeasureTheory.integral_add (MeasureTheory.integrable_const (1 : ℝ))
          (hintC.const_mul (α * χ))
    _ = 1 + (α * χ) * ∫ ω, ((S ω).card : ℝ) ∂P := by
        rw [MeasureTheory.integral_const_mul]
        simp

/-- Witness on a Gaussian probability space showing that the expected excess activity bound equals
`1 / 2` independently of the miner count `n_m` and cannot scale inversely with distinct positive
miner counts `n_m₁ ≠ n_m₂`. -/
theorem theorem1_miner_count_counterexample :
    ∃ (P : MeasureTheory.Measure ℝ) (ζᵤ : ℝ → ℝ),
      ProbabilityTheory.HasLaw ζᵤ (ProbabilityTheory.gaussianReal (1 * (5 / 10)) 1) P ∧
        ∫ ω, excessActivityBound 1 1 ζᵤ ω ∂P = 1 / 2 ∧
        ∀ (n_m₁ n_m₂ : ℝ), 0 < n_m₁ → 0 < n_m₂ → n_m₁ ≠ n_m₂ →
          (∫ ω, excessActivityBound 1 1 ζᵤ ω ∂P) / n_m₁ ≠
            (∫ ω, excessActivityBound 1 1 ζᵤ ω ∂P) / n_m₂ := by
  refine ⟨ProbabilityTheory.gaussianReal (1 * (5 / 10)) 1, id, ProbabilityTheory.HasLaw.id, ?_, ?_⟩
  · rw [integral_excessActivityBound ProbabilityTheory.HasLaw.id]
    norm_num
  · intro n_m₁ n_m₂ hm₁ hm₂ hne hdiv
    rw [integral_excessActivityBound ProbabilityTheory.HasLaw.id] at hdiv
    have hval : (1 * 1 * 1) * (5 / 10 : ℝ) = 1 / 2 := by norm_num
    rw [hval, div_eq_div_iff hm₁.ne' hm₂.ne'] at hdiv
    exact hne (by linarith)

/-- Witness on a Gaussian probability space showing that the expected excess activity bound depends
strictly on the transaction-activity scale parameter `α` (changing from `α = 1` to `α = 2` alters
the expectation from `2` to `4`). -/
theorem theorem1_alpha_chi_dependence_counterexample :
    ∃ (P : MeasureTheory.Measure ℝ) (ζᵤ : ℝ → ℝ),
      ProbabilityTheory.HasLaw ζᵤ (ProbabilityTheory.gaussianReal (1 * (4 / 2)) 1) P ∧
        ∫ ω, excessActivityBound 1 1 ζᵤ ω ∂P ≠ ∫ ω, excessActivityBound 2 1 ζᵤ ω ∂P := by
  refine ⟨ProbabilityTheory.gaussianReal (1 * (4 / 2)) 1, id, ProbabilityTheory.HasLaw.id, ?_⟩
  rw [integral_excessActivityBound ProbabilityTheory.HasLaw.id,
    integral_excessActivityBound ProbabilityTheory.HasLaw.id]
  norm_num

/-- Counterexample showing that a user with an empty service-transaction set `∅` has cumulative
activity `1` rather than `0 * (α * χ)` because `userActivity` includes the base offset `1`. -/
theorem theorem1_base_activity_offset_counterexample :
    userActivity 1 1 1 1 1 (∅ : Finset ℕ) (fun _ ↦ 0) (fun _ ↦ 0) ≠ (0 : ℝ) * (1 * 1) := by
  rw [userActivity_empty]
  norm_num

end Papers.arxiv_2210_08923
