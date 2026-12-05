module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Nunes, Mike Heddes, Tony Givargis,
   Alexandru Nicolau, "An Extension to Basis-Hypervectors for Learning from Circular Data in
   Hyperdimensional Computing", arXiv:2205.07920 (v1), https://arxiv.org/abs/2205.07920.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07920.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Level-Hypervector Generation, Absorption-Time Recurrence, and Expected Distance

This module formalizes Section 4 of Nunes, Heddes, Givargis, and Nicolau (`arXiv:2205.07920v1`),
covering target expected distances for level-hypervectors, the classical deterministic disjoint-flip
construction, the bit-flipping Markov chain absorption-time recurrence, Algorithm 1 (interpolation
filters), and Proposition 1 proving that Algorithm 1 achieves the exact target expected normalized
Hamming distance `Δ^{i,j}`.

## Main declarations

* `Papers.arxiv_2205_07920.targetLevelDist`,
  `Papers.arxiv_2205_07920.targetLevelSymmDist`: desired expected normalized Hamming distance
  `Δ^{i,j} = (j - i) / (2(m - 1))` between level hypervectors.
* `Papers.arxiv_2205_07920.deterministicLevel`,
  `Papers.arxiv_2205_07920.normalizedHammingDist_deterministicLevel`: classical exact-step
  level-hypervector construction and its deterministic Hamming distance.
* `Papers.arxiv_2205_07920.flipAwayProb`, `Papers.arxiv_2205_07920.flipBackProb`,
  `Papers.arxiv_2205_07920.IsAbsorptionTimeRecurrence`,
  `Papers.arxiv_2205_07920.absorptionExpectedTime`: bit-flipping Markov chain transition
  probabilities and unique closed-form solution to the tridiagonal absorption-time recurrence.
* `Papers.arxiv_2205_07920.CoordSample`, `Papers.arxiv_2205_07920.coordMeasure`,
  `Papers.arxiv_2205_07920.levelSampleMeasure`: canonical product probability space for
  Algorithm 1.
* `Papers.arxiv_2205_07920.levelThreshold`, `Papers.arxiv_2205_07920.algorithm1Level`,
  `Papers.arxiv_2205_07920.expected_normalizedHammingDist_algorithm1`: Algorithm 1 interpolation
  filter construction and Proposition 1 (`𝔼[δ(L_i, L_j)] = Δ^{i,j}`).

## Source correspondence

*  (`content/levelHVs.tex`): `targetLevelDist`,
  `deterministicLevel`, `normalizedHammingDist_deterministicLevel`, `flipAwayProb`,
  `IsAbsorptionTimeRecurrence`, `absorptionExpectedTime_isRecurrence`,
  `absorptionExpectedTime_unique`.
*  (`content/images/mc.tex`): `flipAwayProb`, `flipBackProb`,
  `IsAbsorptionTimeRecurrence`.
* ,  (`content/levelHVs.tex`): `levelThreshold`,
  `algorithm1Level`.
* ,  (`content/levelHVs.tex`):
  `expected_normalizedHammingDist_algorithm1`, `expected_normalizedHammingDist_algorithm1_symm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07920

open Finset MeasureTheory

/-! ### 1. Target expected distance and deterministic disjoint-flip level hypervectors -/

/-- Target expected normalized Hamming distance `Δ^{i,j} = (j - i) / (2(m - 1))` between level
hypervectors `L_i` and `L_j` (0-indexed `i, j : Fin m`) for `i ≤ j`. -/
noncomputable def targetLevelDist (m : ℕ) (i j : Fin m) : ℝ :=
  ((j.val : ℝ) - (i.val : ℝ)) / (2 * ((m - 1 : ℕ) : ℝ))

/-- Symmetric target expected normalized Hamming distance `|j - i| / (2(m - 1))` for arbitrary
`i, j : Fin m`. -/
noncomputable def targetLevelSymmDist (m : ℕ) (i j : Fin m) : ℝ :=
  |(j.val : ℝ) - (i.val : ℝ)| / (2 * ((m - 1 : ℕ) : ℝ))

/-- Definitional expansion of `targetLevelDist`. -/
theorem targetLevelDist_def (m : ℕ) (i j : Fin m) :
    targetLevelDist m i j = ((j.val : ℝ) - (i.val : ℝ)) / (2 * ((m - 1 : ℕ) : ℝ)) := rfl

/-- Definitional expansion of `targetLevelSymmDist`. -/
theorem targetLevelSymmDist_def (m : ℕ) (i j : Fin m) :
    targetLevelSymmDist m i j = |(j.val : ℝ) - (i.val : ℝ)| / (2 * ((m - 1 : ℕ) : ℝ)) := rfl

/-- Target distance from a level to itself is `0`. -/
@[simp, grind =]
theorem targetLevelDist_self (m : ℕ) (i : Fin m) :
    targetLevelDist m i i = 0 := by
  simp [targetLevelDist_def]

/-- For `i ≤ j`, symmetric and directed target distances coincide. -/
theorem targetLevelSymmDist_of_le {m : ℕ} {i j : Fin m} (hij : i ≤ j) :
    targetLevelSymmDist m i j = targetLevelDist m i j := by
  have hle : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
  simp [targetLevelSymmDist, targetLevelDist_def, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Target expected distance between the first and last levels equals `1 / 2` for `m ≥ 2`. -/
theorem targetLevelDist_endpoints {m : ℕ} (hm : 2 ≤ m) :
    targetLevelDist m ⟨0, by omega⟩ ⟨m - 1, by omega⟩ = 1 / 2 := by
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [targetLevelDist_def]
  field_simp [hm1]

/-- Target expected distance is nonnegative when `i ≤ j`. -/
theorem targetLevelDist_nonneg {m : ℕ} {i j : Fin m} (hij : i ≤ j) :
    0 ≤ targetLevelDist m i j := by
  rw [targetLevelDist_def]
  refine div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) ?_
  positivity

/-- Target expected distance is at most `1 / 2` when `m ≥ 2`. -/
theorem targetLevelDist_le_half {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    targetLevelDist m i j ≤ 1 / 2 := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : (j.val : ℝ) - (i.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have hj : j.val ≤ m - 1 := by omega
    have hjr : (j.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj
    linarith [show (0 : ℝ) ≤ (i.val : ℝ) from Nat.cast_nonneg i.val]
  rw [targetLevelDist_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Classical deterministic level-hypervector construction: starting from `L₀`, each step flips
`s` fresh disjoint coordinates so `L_i` differs from `L₀` on the first `i * s` coordinates. -/
def deterministicLevel {d m : ℕ} (L₀ : Hypervector d) (s : ℕ) (i : Fin m) : Hypervector d :=
  fun k ↦ if k.val < i.val * s then !(L₀ k) else L₀ k

/-- For `i ≤ j` with `j * s ≤ d`, classical deterministic level hypervectors have exact
normalized Hamming distance `((j - i) * s) / d`. -/
theorem normalizedHammingDist_deterministicLevel {d m : ℕ} (L₀ : Hypervector d) (s : ℕ)
    {i j : Fin m} (hij : i ≤ j) (hbound : j.val * s ≤ d) :
    normalizedHammingDist (deterministicLevel L₀ s i) (deterministicLevel L₀ s j) =
      (((j.val - i.val) * s : ℕ) : ℝ) / (d : ℝ) := by
  have his_le : i.val * s ≤ j.val * s := Nat.mul_le_mul_right s hij
  have hdiff : ∀ k : Fin d,
      (deterministicLevel L₀ s i k ≠ deterministicLevel L₀ s j k) ↔
        k.val ∈ Finset.Ico (i.val * s) (j.val * s) := by
    intro k
    simp only [deterministicLevel, Finset.mem_Ico]
    split_ifs with h1 h2 h2
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
  have hcard : hammingDist (deterministicLevel L₀ s i) (deterministicLevel L₀ s j) =
      (j.val - i.val) * s := by
    simp only [hammingDist, hdiff]
    have hbij :
        (Finset.univ.filter fun k : Fin d ↦ k.val ∈ Finset.Ico (i.val * s) (j.val * s)).card =
          (Finset.Ico (i.val * s) (j.val * s)).card := by
      refine Finset.card_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hk ⊢
        exact hk
      · simp only [Finset.mem_Ico] at hn
        refine ⟨⟨n, by omega⟩, ?_, rfl⟩
        simp [hn]
    rw [hbij, Nat.card_Ico, Nat.sub_mul]
  simp [normalizedHammingDist_def, hcard]

/-- When `d = 2 * (m - 1) * s` and `m ≥ 2`, deterministic level hypervectors achieve the exact
target distance `Δ^{i,j}` with zero variance. -/
theorem normalizedHammingDist_deterministicLevel_eq_target {d m s : ℕ} (hm : 2 ≤ m)
    (hs : 0 < s) (hd : d = 2 * (m - 1) * s) (L₀ : Hypervector d) {i j : Fin m} (hij : i ≤ j) :
    normalizedHammingDist (deterministicLevel L₀ s i) (deterministicLevel L₀ s j) =
      targetLevelDist m i j := by
  have hbound : j.val * s ≤ d := by
    have hj : j.val ≤ m - 1 := by omega
    calc j.val * s ≤ (m - 1) * s := Nat.mul_le_mul_right s hj
      _ = 1 * ((m - 1) * s) := (one_mul _).symm
      _ ≤ 2 * ((m - 1) * s) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (m - 1) * s := (mul_assoc _ _ _).symm
      _ = d := hd.symm
  rw [normalizedHammingDist_deterministicLevel L₀ s hij hbound, hd, targetLevelDist_def]
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hsub : ((j.val - i.val : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) := Nat.cast_sub hij
  push_cast
  rw [hsub]
  field_simp [hm1_ne, hs_ne]

/-! ### 2. Bit-flipping Markov chain and tridiagonal absorption-time recurrence -/

/-- Forward transition probability `ℙ[S(t + 1) = S(t) + 1] = (d - k) / d` in the random
bit-flipping Markov chain at Hamming distance `k`. -/
noncomputable def flipAwayProb (d k : ℕ) : ℝ :=
  ((d - k : ℕ) : ℝ) / (d : ℝ)

/-- Backward transition probability `ℙ[S(t + 1) = S(t) - 1] = k / d` in the random
bit-flipping Markov chain at Hamming distance `k`. -/
noncomputable def flipBackProb (d k : ℕ) : ℝ :=
  (k : ℝ) / (d : ℝ)

/-- Forward and backward transition probabilities sum to `1` for every state `k ≤ d` when
`0 < d`. -/
theorem flipAwayProb_add_flipBackProb {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    flipAwayProb d k + flipBackProb d k = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [flipAwayProb, flipBackProb, Nat.cast_sub hk]
  field_simp [hd_ne]
  ring

/-- Tridiagonal linear recurrence for the expected absorption time `u(k)` starting at Hamming
distance `k` until reaching target distance `K`:
`u(0) = 1 + u(1)` (for `0 < K`), `u(k) = 1 + ((d - k) u(k + 1) + k u(k - 1)) / d` for
`0 < k < K`, and `u(k) = 0` for `k ≥ K`. -/
def IsAbsorptionTimeRecurrence (d K : ℕ) (u : ℕ → ℝ) : Prop :=
  (0 < K → u 0 = 1 + u 1) ∧
  (∀ k : ℕ, 0 < k → k < K →
    u k = 1 + (flipAwayProb d k * u (k + 1) + flipBackProb d k * u (k - 1))) ∧
  (∀ k : ℕ, K ≤ k → u k = 0)

/-- Closed-form step difference `δ_k = u(k) - u(k + 1) = (∑_{r=0}^k C(d, r)) / C(d - 1, k)`. -/
noncomputable def absorptionStepDiff (d k : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (k + 1), (Nat.choose d r : ℝ)) / (Nat.choose (d - 1) k : ℝ)

/-- Closed-form expected absorption time `u(k) = ∑_{s=k}^{K-1} δ_s` for the bit-flipping Markov
chain. -/
noncomputable def absorptionExpectedTime (d K k : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ico k K, absorptionStepDiff d s

private lemma absorptionStepDiff_step {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    ((d - k : ℕ) : ℝ) * absorptionStepDiff d k -
      (k : ℝ) * absorptionStepDiff d (k - 1) = (d : ℝ) := by
  have hc1_pos : (0 : ℝ) < (Nat.choose (d - 1) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc0_pos : (0 : ℝ) < (Nat.choose (d - 1) (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrel1 : ((d - k : ℕ) : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ) =
      (k : ℝ) * (Nat.choose (d - 1) k : ℝ) := by
    have hnat : (d - 1).choose ((k - 1) + 1) * ((k - 1) + 1) =
        (d - 1).choose (k - 1) * ((d - 1) - (k - 1)) :=
      Nat.choose_succ_right_eq (d - 1) (k - 1)
    have hk_eq : (k - 1) + 1 = k := by omega
    have hdk_eq : (d - 1) - (k - 1) = d - k := by omega
    rw [hk_eq, hdk_eq] at hnat
    have hcast : ((Nat.choose (d - 1) k * k : ℕ) : ℝ) =
        ((Nat.choose (d - 1) (k - 1) * (d - k) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hrel2 : ((d - k : ℕ) : ℝ) * (Nat.choose d k : ℝ) =
      (d : ℝ) * (Nat.choose (d - 1) k : ℝ) := by
    have h1 : d.choose (k + 1) * (k + 1) = d.choose k * (d - k) :=
      Nat.choose_succ_right_eq d k
    have hd_eq : (d - 1) + 1 = d := by omega
    have hpascal : d.choose (k + 1) = (d - 1).choose k + (d - 1).choose (k + 1) := by
      conv_lhs => rw [← hd_eq]
      exact Nat.choose_succ_succ (d - 1) k
    have h3 : (d - 1).choose (k + 1) * (k + 1) = (d - 1).choose k * ((d - 1) - k) :=
      Nat.choose_succ_right_eq (d - 1) k
    have hnat : d.choose k * (d - k) = d * (d - 1).choose k := by
      calc d.choose k * (d - k) = d.choose (k + 1) * (k + 1) := h1.symm
        _ = ((d - 1).choose k + (d - 1).choose (k + 1)) * (k + 1) := by rw [hpascal]
        _ = (d - 1).choose k * (k + 1) + (d - 1).choose (k + 1) * (k + 1) := Nat.add_mul _ _ _
        _ = (d - 1).choose k * (k + 1) + (d - 1).choose k * ((d - 1) - k) := by rw [h3]
        _ = (d - 1).choose k * ((k + 1) + ((d - 1) - k)) := (Nat.mul_add _ _ _).symm
        _ = (d - 1).choose k * d := by congr 1; omega
        _ = d * (d - 1).choose k := Nat.mul_comm _ _
    have hcast : ((Nat.choose d k * (d - k) : ℕ) : ℝ) =
        ((d * Nat.choose (d - 1) k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hsum : (∑ r ∈ Finset.range (k + 1), (Nat.choose d r : ℝ)) =
      (∑ r ∈ Finset.range ((k - 1) + 1), (Nat.choose d r : ℝ)) + (Nat.choose d k : ℝ) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    rw [hk_eq, Finset.sum_range_succ]
  simp only [absorptionStepDiff]
  rw [← mul_div_assoc, ← mul_div_assoc]
  have hterm2 : (k : ℝ) * (∑ r ∈ Finset.range ((k - 1) + 1), (Nat.choose d r : ℝ)) /
      (Nat.choose (d - 1) (k - 1) : ℝ) =
      ((d - k : ℕ) : ℝ) * (∑ r ∈ Finset.range ((k - 1) + 1), (Nat.choose d r : ℝ)) /
      (Nat.choose (d - 1) k : ℝ) := by
    rw [div_eq_div_iff hc0_pos.ne' hc1_pos.ne']
    calc (k : ℝ) * (∑ r ∈ Finset.range ((k - 1) + 1), (Nat.choose d r : ℝ)) *
          (Nat.choose (d - 1) k : ℝ)
        = (∑ r ∈ Finset.range ((k - 1) + 1), (Nat.choose d r : ℝ)) *
            ((k : ℝ) * (Nat.choose (d - 1) k : ℝ)) := by ring
      _ = (∑ r ∈ Finset.range ((k - 1) + 1), (Nat.choose d r : ℝ)) *
            (((d - k : ℕ) : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ)) := by rw [hrel1]
      _ = ((d - k : ℕ) : ℝ) * (∑ r ∈ Finset.range ((k - 1) + 1), (Nat.choose d r : ℝ)) *
            (Nat.choose (d - 1) (k - 1) : ℝ) := by ring
  rw [hterm2, ← sub_div, hsum, mul_add, add_sub_cancel_left, hrel2,
    mul_div_cancel_right₀ _ hc1_pos.ne']

/-- The closed-form expression `absorptionExpectedTime d K` solves the bit-flipping Markov chain
absorption-time recurrence for every `K ≤ d`. -/
theorem absorptionExpectedTime_isRecurrence {d K : ℕ} (hKd : K ≤ d) :
    IsAbsorptionTimeRecurrence d K (absorptionExpectedTime d K) := by
  refine ⟨fun hK ↦ ?_, fun k hk0 hkK ↦ ?_, fun k hkK ↦ ?_⟩
  · have hsplit : Finset.Ico 0 K = insert 0 (Finset.Ico 1 K) :=
      (Finset.insert_Ico_succ_left_eq_Ico hK).symm
    have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
    have hdiff0 : absorptionStepDiff d 0 = 1 := by simp [absorptionStepDiff]
    simp only [absorptionExpectedTime, hsplit, Finset.sum_insert h0_not_mem, hdiff0]
  · have hd : 0 < d := by omega
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hsplit_k : absorptionExpectedTime d K k =
        absorptionStepDiff d k + absorptionExpectedTime d K (k + 1) := by
      have hico : Finset.Ico k K = insert k (Finset.Ico (k + 1) K) :=
        (Finset.insert_Ico_succ_left_eq_Ico hkK).symm
      have hnot : k ∉ Finset.Ico (k + 1) K := by simp
      simp only [absorptionExpectedTime, hico, Finset.sum_insert hnot]
    have hsplit_km1 : absorptionExpectedTime d K (k - 1) =
        absorptionStepDiff d (k - 1) + absorptionExpectedTime d K k := by
      have hk1K : k - 1 < K := by omega
      have hk_succ : (k - 1) + 1 = k := by omega
      have hico : Finset.Ico (k - 1) K = insert (k - 1) (Finset.Ico k K) := by
        simpa [hk_succ] using (Finset.insert_Ico_succ_left_eq_Ico hk1K).symm
      have hnot : (k - 1) ∉ Finset.Ico k K := by simp; omega
      simp only [absorptionExpectedTime, hico, Finset.sum_insert hnot]
    have hstep := absorptionStepDiff_step hk0 (by omega : k < d)
    have hcast_dk : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    rw [hcast_dk] at hstep
    simp only [flipAwayProb, flipBackProb, hcast_dk]
    rw [hsplit_km1, hsplit_k]
    field_simp [hd_ne]
    linarith [hstep]
  · simp [absorptionExpectedTime, Finset.Ico_eq_empty_of_le hkK]

/-- Uniqueness of the solution to the tridiagonal absorption-time recurrence for `K ≤ d`. -/
theorem absorptionExpectedTime_unique {d K : ℕ} (hKd : K ≤ d) {u : ℕ → ℝ}
    (hu : IsAbsorptionTimeRecurrence d K u) :
    u = absorptionExpectedTime d K := by
  ext k
  by_cases hkK : K ≤ k
  · rw [hu.2.2 k hkK, (absorptionExpectedTime_isRecurrence hKd).2.2 k hkK]
  · push Not at hkK
    set v := absorptionExpectedTime d K
    have hv : IsAbsorptionTimeRecurrence d K v := absorptionExpectedTime_isRecurrence hKd
    have hdiff_zero : ∀ j : ℕ, j < K → u j - u (j + 1) = v j - v (j + 1) := by
      intro j hjK
      induction j with
      | zero =>
        have h0u := hu.1 hjK
        have h0v := hv.1 hjK
        linarith
      | succ j ih =>
        have hd : 0 < d := by omega
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have h1u := hu.2.1 (j + 1) (by omega) hjK
        have h1v := hv.2.1 (j + 1) (by omega) hjK
        have hih := ih (by omega)
        have hdk_ne : ((d - (j + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast_dk : ((d - (j + 1) : ℕ) : ℝ) = (d : ℝ) - ((j + 1 : ℕ) : ℝ) :=
          Nat.cast_sub (by omega)
        simp only [flipAwayProb, flipBackProb, Nat.add_sub_cancel] at h1u h1v
        field_simp [hd_ne] at h1u h1v
        have hrel : ((d - (j + 1) : ℕ) : ℝ) *
            ((u (j + 1) - u (j + 2)) - (v (j + 1) - v (j + 2))) = 0 := by
          rw [hcast_dk] at h1u h1v ⊢
          linear_combination h1u - h1v + ((j + 1 : ℕ) : ℝ) * hih
        have hzero : (u (j + 1) - u (j + 2)) - (v (j + 1) - v (j + 2)) = 0 :=
          (mul_eq_zero.mp hrel).resolve_left hdk_ne
        linarith
    have htail : ∀ m : ℕ, m ≤ K → u (K - m) = v (K - m) := by
      intro m hmK
      induction m with
      | zero =>
        simp only [Nat.sub_zero]
        rw [hu.2.2 K le_rfl, hv.2.2 K le_rfl]
      | succ m ih =>
        have hlt : K - (m + 1) < K := by omega
        have hsucc : K - (m + 1) + 1 = K - m := by omega
        have hd : u (K - (m + 1)) - u (K - m) = v (K - (m + 1)) - v (K - m) := by
          simpa [hsucc] using hdiff_zero (K - (m + 1)) hlt
        linarith [ih (by omega)]
    have hK_sub : K - (K - k) = k := by omega
    simpa [hK_sub] using htail (K - k) (by omega)

/-- Expected absorption time `u(0)` is strictly positive whenever `1 ≤ K ≤ d`. -/
theorem absorptionExpectedTime_zero_pos {d K : ℕ} (hK : 1 ≤ K) (hKd : K ≤ d) :
    0 < absorptionExpectedTime d K 0 := by
  have h0 := (absorptionExpectedTime_isRecurrence hKd).1 (by omega)
  have h1_nonneg : 0 ≤ absorptionExpectedTime d K 1 := by
    refine Finset.sum_nonneg fun s _ ↦ ?_
    simp only [absorptionStepDiff]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

/-! ### 3. Product probability space and Algorithm 1 (interpolation filters) -/

/-- Per-coordinate random sample `(L_1^k, L_m^k, Φ^k) ∈ {0, 1} × {0, 1} × ℝ` in Algorithm 1. -/
abbrev CoordSample : Type := Bool × Bool × ℝ

/-- Uniform probability measure on `Bool`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.count

/-- Definitional expansion of `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_def :
    uniformBoolMeasure = (1 / 2 : ENNReal) • Measure.count := rfl

/-- Uniform probability measure on `[0, 1] ⊆ ℝ`. -/
noncomputable def uniformUnitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `uniformUnitIntervalMeasure`. -/
theorem uniformUnitIntervalMeasure_def :
    uniformUnitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- Single-coordinate product probability measure on `CoordSample`. -/
noncomputable def coordMeasure : Measure CoordSample :=
  uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformUnitIntervalMeasure)

/-- Definitional expansion of `coordMeasure`. -/
theorem coordMeasure_def :
    coordMeasure =
      uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformUnitIntervalMeasure) := rfl

/-- Full `d`-dimensional product probability measure on `Fin d → CoordSample` for Algorithm 1. -/
noncomputable def levelSampleMeasure (d : ℕ) : Measure (Fin d → CoordSample) :=
  Measure.pi (fun _ : Fin d ↦ coordMeasure)

/-- `uniformBoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformBool : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set Bool) = ({false} : Set Bool) ∪ ({true} : Set Bool) := by
    ext b; cases b <;> simp
  simp only [uniformBoolMeasure, smul_apply, smul_eq_mul, huniv]
  rw [measure_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),
    Measure.count_singleton, Measure.count_singleton]
  simp only [one_div]
  rw [← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- `uniformUnitIntervalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformUnitInterval :
    IsProbabilityMeasure uniformUnitIntervalMeasure := by
  refine ⟨?_⟩
  simp [uniformUnitIntervalMeasure]

/-- `coordMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCoord : IsProbabilityMeasure coordMeasure := by
  unfold coordMeasure
  infer_instance

/-- `levelSampleMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureLevelSample (d : ℕ) :
    IsProbabilityMeasure (levelSampleMeasure d) := by
  unfold levelSampleMeasure
  infer_instance

/-- Definitional expansion of `levelSampleMeasure`. -/
theorem levelSampleMeasure_def (d : ℕ) :
    levelSampleMeasure d = Measure.pi (fun _ : Fin d ↦ coordMeasure) := rfl

/-- Interpolation threshold `τ_l = (m - 1 - l) / (m - 1)` (0-indexed `l : Fin m`) in Algorithm 1. -/
noncomputable def levelThreshold (m : ℕ) (l : Fin m) : ℝ :=
  ((m - 1 - l.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)

/-- Definitional expansion of `levelThreshold`. -/
theorem levelThreshold_def (m : ℕ) (l : Fin m) :
    levelThreshold m l = ((m - 1 - l.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := rfl

/-- Per-coordinate selection rule in Algorithm 1: endpoints `l = 0` and `l = m - 1` return `L_1`
and `L_m`, while interior levels select `L_1` if `Φ < τ_l` and `L_m` otherwise. -/
noncomputable def algoCoord (m : ℕ) (l : Fin m) (c : CoordSample) : Bool :=
  if l.val = 0 then c.1
  else if l.val = m - 1 then c.2.1
  else if c.2.2 < levelThreshold m l then c.1
  else c.2.1

/-- Definitional expansion of `algoCoord`. -/
theorem algoCoord_def (m : ℕ) (l : Fin m) (c : CoordSample) :
    algoCoord m l c =
      if l.val = 0 then c.1
      else if l.val = m - 1 then c.2.1
      else if c.2.2 < levelThreshold m l then c.1
      else c.2.1 := rfl

/-- Level-hypervectors `L_1, …, L_m` generated by Algorithm 1 from sample
`ω : Fin d → CoordSample`. -/
noncomputable def algorithm1Level (m : ℕ) {d : ℕ} (ω : Fin d → CoordSample) (l : Fin m) :
    Hypervector d :=
  fun k ↦ algoCoord m l (ω k)

/-- Pointwise evaluation of `algorithm1Level`. -/
@[simp, grind =]
theorem algorithm1Level_apply (m : ℕ) {d : ℕ} (ω : Fin d → CoordSample) (l : Fin m) (k : Fin d) :
    algorithm1Level m ω l k = algoCoord m l (ω k) := rfl

private lemma uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = (1 / 2 : ENNReal) := by
  simp [uniformBoolMeasure]

private lemma uniformUnitInterval_Ico_measure {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniformUnitIntervalMeasure (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  have hinter : Set.Ico a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ico a b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    constructor
    · exact fun h ↦ h.1
    · intro h
      exact ⟨h, le_trans ha h.1, le_trans h.2.le hb⟩
  rw [uniformUnitIntervalMeasure, Measure.restrict_apply measurableSet_Ico, hinter,
    Real.volume_Ico]

private lemma coordMeasure_singleton_Ico (b₁ b₂ : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    coordMeasure (({b₁} : Set Bool) ×ˢ (({b₂} : Set Bool) ×ˢ Set.Ico a b)) =
      (1 / 4 : ENNReal) * ENNReal.ofReal (b - a) := by
  rw [coordMeasure, Measure.prod_prod, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, uniformUnitInterval_Ico_measure ha hb, ← mul_assoc]
  congr 1
  simp only [one_div]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma coordMeasure_union_null_right {s t : Set CoordSample} (ht : coordMeasure t = 0) :
    coordMeasure (s ∪ t) = coordMeasure s :=
  le_antisymm ((measure_union_le s t).trans (by simp [ht])) (measure_mono Set.subset_union_left)

private lemma coordMeasure_real_boolNe_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    coordMeasure.real {c : CoordSample | c.1 ≠ c.2.1 ∧ a ≤ c.2.2 ∧ c.2.2 < b} =
      (1 / 2) * (b - a) := by
  have hset : {c : CoordSample | c.1 ≠ c.2.1 ∧ a ≤ c.2.2 ∧ c.2.2 < b} =
      (({true} : Set Bool) ×ˢ (({false} : Set Bool) ×ˢ Set.Ico a b)) ∪
      (({false} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ Set.Ico a b)) := by
    ext ⟨b₁, b₂, u⟩
    cases b₁ <;> cases b₂ <;> simp [Set.mem_Ico]
  have hdisj : Disjoint
      (({true} : Set Bool) ×ˢ (({false} : Set Bool) ×ˢ Set.Ico a b))
      (({false} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ Set.Ico a b)) := by
    rw [Set.disjoint_left]
    intro ⟨b₁, b₂, u⟩ h1 h2
    simp_all
  have hmeas : MeasurableSet
      (({false} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ Set.Ico a b)) :=
    MeasurableSet.prod (measurableSet_singleton _)
      (MeasurableSet.prod (measurableSet_singleton _) measurableSet_Ico)
  rw [hset, measureReal_def, measure_union hdisj hmeas, coordMeasure_singleton_Ico true false ha hb,
    coordMeasure_singleton_Ico false true ha hb, ← two_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  norm_num
  ring

private lemma coordMeasure_real_boolNe_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    coordMeasure.real {c : CoordSample | c.1 ≠ c.2.1 ∧ a ≤ c.2.2 ∧ c.2.2 ≤ b} =
      (1 / 2) * (b - a) := by
  have heq : {c : CoordSample | c.1 ≠ c.2.1 ∧ a ≤ c.2.2 ∧ c.2.2 ≤ b} =
      {c : CoordSample | c.1 ≠ c.2.1 ∧ a ≤ c.2.2 ∧ c.2.2 < b} ∪
      {c : CoordSample | c.1 ≠ c.2.1 ∧ c.2.2 = b} := by
    ext ⟨b₁, b₂, u⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_eq_of_le h3 with hlt | rfl
      · exact Or.inl ⟨h1, h2, hlt⟩
      · exact Or.inr ⟨h1, rfl⟩
    · rintro (⟨h1, h2, hlt⟩ | ⟨h1, rfl⟩)
      · exact ⟨h1, h2, hlt.le⟩
      · exact ⟨h1, hab, le_rfl⟩
  have hzero : coordMeasure {c : CoordSample | c.1 ≠ c.2.1 ∧ c.2.2 = b} = 0 := by
    have hsub : {c : CoordSample | c.1 ≠ c.2.1 ∧ c.2.2 = b} ⊆
        Set.univ ×ˢ (Set.univ ×ˢ ({b} : Set ℝ)) := by
      intro ⟨b₁, b₂, u⟩ h
      simp only [Set.mem_ofPred_eq] at h
      simp [h.2]
    refine measure_mono_null hsub ?_
    simp [coordMeasure, uniformUnitIntervalMeasure]
  rw [heq, measureReal_def, coordMeasure_union_null_right hzero, ← measureReal_def,
    coordMeasure_real_boolNe_Ico ha hab hb]

private lemma algoCoord_zero {m : ℕ} {i : Fin m} (hi : i.val = 0) (c : CoordSample) :
    algoCoord m i c = c.1 := by
  simp [algoCoord, hi]

private lemma algoCoord_last {m : ℕ} (hm : 2 ≤ m) {i : Fin m} (hi : i.val = m - 1)
    (c : CoordSample) :
    algoCoord m i c = c.2.1 := by
  simp [algoCoord, hi, show m - 1 ≠ 0 by omega]

private lemma algoCoord_interior {m : ℕ} {i : Fin m} (hi0 : i.val ≠ 0) (him : i.val ≠ m - 1)
    (c : CoordSample) :
    algoCoord m i c = if c.2.2 < levelThreshold m i then c.1 else c.2.1 := by
  simp [algoCoord, hi0, him]

/-- Single-coordinate disagreement probability in Algorithm 1 equals `Δ^{i,j}` for `i ≤ j`. -/
theorem coordMeasure_real_algoCoord_ne {m : ℕ} (hm : 2 ≤ m) {i j : Fin m} (hij : i ≤ j) :
    coordMeasure.real {c : CoordSample | algoCoord m i c ≠ algoCoord m j c} =
      targetLevelDist m i j := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [targetLevelDist_self]
  · by_cases hi0 : i.val = 0
    · by_cases hjm : j.val = m - 1
      · have hset : {c : CoordSample | algoCoord m i c ≠ algoCoord m j c} =
            {c : CoordSample | c.1 ≠ c.2.1 ∧ (0 : ℝ) ≤ c.2.2 ∧ c.2.2 ≤ 1} ∪
            {c : CoordSample | c.1 ≠ c.2.1 ∧ ¬((0 : ℝ) ≤ c.2.2 ∧ c.2.2 ≤ 1)} := by
          ext c
          simp only [Set.mem_ofPred_eq, Set.mem_union, algoCoord_zero hi0, algoCoord_last hm hjm]
          tauto
        have hzero : coordMeasure
            {c : CoordSample | c.1 ≠ c.2.1 ∧ ¬((0 : ℝ) ≤ c.2.2 ∧ c.2.2 ≤ 1)} = 0 := by
          have hsub : {c : CoordSample | c.1 ≠ c.2.1 ∧ ¬((0 : ℝ) ≤ c.2.2 ∧ c.2.2 ≤ 1)} ⊆
              Set.univ ×ˢ (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) := by
            intro c h
            simp only [Set.mem_ofPred_eq] at h
            simp [Set.mem_Icc, h.2]
          refine measure_mono_null hsub ?_
          simp [coordMeasure, uniformUnitIntervalMeasure]
        rw [hset, measureReal_def, coordMeasure_union_null_right hzero, ← measureReal_def,
          coordMeasure_real_boolNe_Icc le_rfl zero_le_one le_rfl]
        have heq : targetLevelDist m i j = 1 / 2 := by
          rw [targetLevelDist_def, hi0, hjm]
          simp only [Nat.cast_zero, sub_zero]
          field_simp [hm1_pos.ne']
        linarith
      · have hj0 : j.val ≠ 0 := by
          have : i.val < j.val := hlt
          omega
        set τj := levelThreshold m j
        have hτj0 : 0 ≤ τj := div_nonneg (Nat.cast_nonneg _) hm1_pos.le
        have hτj1 : τj ≤ 1 := by
          simp only [τj, levelThreshold, div_le_one hm1_pos]
          exact_mod_cast (show m - 1 - j.val ≤ m - 1 by omega)
        have hset : {c : CoordSample | algoCoord m i c ≠ algoCoord m j c} =
            {c : CoordSample | c.1 ≠ c.2.1 ∧ τj ≤ c.2.2 ∧ c.2.2 ≤ 1} ∪
            {c : CoordSample | c.1 ≠ c.2.1 ∧ 1 < c.2.2} := by
          ext ⟨b₁, b₂, u⟩
          simp only [Set.mem_ofPred_eq, Set.mem_union, algoCoord_zero hi0,
            algoCoord_interior hj0 hjm]
          change (b₁ ≠ if u < τj then b₁ else b₂) ↔
            (b₁ ≠ b₂ ∧ τj ≤ u ∧ u ≤ 1) ∨ (b₁ ≠ b₂ ∧ 1 < u)
          split_ifs with hu
          · simp [not_le.mpr hu, show ¬(1 < u) by linarith]
          · push Not at hu
            rcases le_or_gt u 1 with hu1 | hu1
            · simp [hu, hu1]
            · simp [hu, hu1, not_le.mpr hu1]
        have hzero : coordMeasure {c : CoordSample | c.1 ≠ c.2.1 ∧ 1 < c.2.2} = 0 := by
          have hsub : {c : CoordSample | c.1 ≠ c.2.1 ∧ 1 < c.2.2} ⊆
              Set.univ ×ˢ (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) := by
            intro c h
            simp only [Set.mem_ofPred_eq] at h
            simp only [Set.mem_prod, Set.mem_univ, Set.mem_compl_iff, Set.mem_Icc, true_and]
            intro _
            linarith [h.2]
          refine measure_mono_null hsub ?_
          simp [coordMeasure, uniformUnitIntervalMeasure]
        rw [hset, measureReal_def, coordMeasure_union_null_right hzero, ← measureReal_def,
          coordMeasure_real_boolNe_Icc hτj0 hτj1 le_rfl]
        rw [targetLevelDist_def, hi0]
        simp only [τj, levelThreshold, Nat.cast_zero, sub_zero]
        have hsub : ((m - 1 - j.val : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (j.val : ℝ) :=
          Nat.cast_sub (by omega)
        rw [hsub]
        field_simp [hm1_pos.ne']
        ring
    · by_cases hjm : j.val = m - 1
      · have him : i.val ≠ m - 1 := by
          have : i.val < j.val := hlt
          omega
        set τi := levelThreshold m i
        have hτi0 : 0 ≤ τi := div_nonneg (Nat.cast_nonneg _) hm1_pos.le
        have hτi1 : τi ≤ 1 := by
          simp only [τi, levelThreshold, div_le_one hm1_pos]
          exact_mod_cast (show m - 1 - i.val ≤ m - 1 by omega)
        have hset : {c : CoordSample | algoCoord m i c ≠ algoCoord m j c} =
            {c : CoordSample | c.1 ≠ c.2.1 ∧ (0 : ℝ) ≤ c.2.2 ∧ c.2.2 < τi} ∪
            {c : CoordSample | c.1 ≠ c.2.1 ∧ c.2.2 < 0} := by
          ext ⟨b₁, b₂, u⟩
          simp only [Set.mem_ofPred_eq, Set.mem_union, algoCoord_interior hi0 him,
            algoCoord_last hm hjm]
          change ((if u < τi then b₁ else b₂) ≠ b₂) ↔
            (b₁ ≠ b₂ ∧ 0 ≤ u ∧ u < τi) ∨ (b₁ ≠ b₂ ∧ u < 0)
          split_ifs with hu
          · rcases le_or_gt 0 u with hu0 | hu0
            · simp [hu, hu0]
            · simp [hu, hu0, not_le.mpr hu0]
          · simp [hu, show ¬(u < 0) by linarith]
        have hzero : coordMeasure {c : CoordSample | c.1 ≠ c.2.1 ∧ c.2.2 < 0} = 0 := by
          have hsub : {c : CoordSample | c.1 ≠ c.2.1 ∧ c.2.2 < 0} ⊆
              Set.univ ×ˢ (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) := by
            intro c h
            simp only [Set.mem_ofPred_eq] at h
            simp only [Set.mem_prod, Set.mem_univ, Set.mem_compl_iff, Set.mem_Icc, true_and]
            intro h0
            linarith [h.2]
          refine measure_mono_null hsub ?_
          simp [coordMeasure, uniformUnitIntervalMeasure]
        rw [hset, measureReal_def, coordMeasure_union_null_right hzero, ← measureReal_def,
          coordMeasure_real_boolNe_Ico le_rfl hτi0 hτi1]
        rw [targetLevelDist_def, hjm]
        simp only [τi, levelThreshold, sub_zero]
        have hsub : ((m - 1 - i.val : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (i.val : ℝ) :=
          Nat.cast_sub (by omega)
        rw [hsub]
        field_simp [hm1_pos.ne']
      · have him : i.val ≠ m - 1 := by
          have : i.val < j.val := hlt
          omega
        have hj0 : j.val ≠ 0 := by
          have : i.val < j.val := hlt
          omega
        set τi := levelThreshold m i
        set τj := levelThreshold m j
        have hτj0 : 0 ≤ τj := div_nonneg (Nat.cast_nonneg _) hm1_pos.le
        have hτi1 : τi ≤ 1 := by
          simp only [τi, levelThreshold, div_le_one hm1_pos]
          exact_mod_cast (show m - 1 - i.val ≤ m - 1 by omega)
        have hτji : τj ≤ τi := by
          refine div_le_div_of_nonneg_right ?_ hm1_pos.le
          exact_mod_cast (show m - 1 - j.val ≤ m - 1 - i.val by omega)
        have hset : {c : CoordSample | algoCoord m i c ≠ algoCoord m j c} =
            {c : CoordSample | c.1 ≠ c.2.1 ∧ τj ≤ c.2.2 ∧ c.2.2 < τi} := by
          ext ⟨b₁, b₂, u⟩
          simp only [Set.mem_ofPred_eq, algoCoord_interior hi0 him, algoCoord_interior hj0 hjm]
          change ((if u < τi then b₁ else b₂) ≠ (if u < τj then b₁ else b₂)) ↔
            b₁ ≠ b₂ ∧ τj ≤ u ∧ u < τi
          split_ifs with hui huj huj
          · simp [not_le.mpr huj]
          · push Not at huj
            simp [hui, huj]
          · exfalso; linarith
          · push Not at hui
            simp [not_lt.mpr hui]
        rw [hset, coordMeasure_real_boolNe_Ico hτj0 hτji hτi1, targetLevelDist_def]
        simp only [τi, τj, levelThreshold]
        have hsubi : ((m - 1 - i.val : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (i.val : ℝ) :=
          Nat.cast_sub (by omega)
        have hsubj : ((m - 1 - j.val : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (j.val : ℝ) :=
          Nat.cast_sub (by omega)
        rw [hsubi, hsubj]
        field_simp [hm1_pos.ne']
        ring

private lemma measurable_algoCoord (m : ℕ) (l : Fin m) :
    Measurable (algoCoord m l) := by
  unfold algoCoord
  split_ifs
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact Measurable.ite (measurableSet_Iio.preimage (measurable_snd.comp measurable_snd))
      measurable_fst (measurable_fst.comp measurable_snd)

/-- **Proposition 1**: For any `d ≥ 1`, `m ≥ 2`, and `i ≤ j` in
`Fin m`, the expected normalized Hamming distance between `L_i` and `L_j` generated by
Algorithm 1 equals `Δ^{i,j} = (j - i) / (2(m - 1))`. -/
theorem expected_normalizedHammingDist_algorithm1 {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    {i j : Fin m} (hij : i ≤ j) :
    ∫ ω, normalizedHammingDist (algorithm1Level m ω i) (algorithm1Level m ω j)
      ∂levelSampleMeasure d = targetLevelDist m i j := by
  have hpoint : ∀ ω : Fin d → CoordSample,
      normalizedHammingDist (algorithm1Level m ω i) (algorithm1Level m ω j) =
        (∑ k : Fin d, ({c : CoordSample | algoCoord m i c ≠ algoCoord m j c}.indicator
          (fun _ ↦ (1 : ℝ)) (ω k))) / (d : ℝ) := by
    intro ω
    rw [normalizedHammingDist_def, hammingDist, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : algoCoord m i (ω k) = algoCoord m j (ω k) <;>
      simp [Set.mem_ofPred_eq, h]
  simp_rw [hpoint]
  rw [integral_div]
  have hmeas_set : MeasurableSet {c : CoordSample | algoCoord m i c ≠ algoCoord m j c} :=
    (measurableSet_eq_fun (measurable_algoCoord m i) (measurable_algoCoord m j)).compl
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω : Fin d → CoordSample ↦
        ({c : CoordSample | algoCoord m i c ≠ algoCoord m j c}.indicator (fun _ ↦ (1 : ℝ)) (ω k)))
        (levelSampleMeasure d) := by
    intro k _
    have hint_coord : Integrable
        ({c : CoordSample | algoCoord m i c ≠ algoCoord m j c}.indicator (fun _ ↦ (1 : ℝ)))
        coordMeasure :=
      (integrable_const (1 : ℝ)).indicator hmeas_set
    exact (measurePreserving_eval (fun _ : Fin d ↦ coordMeasure) k).integrable_comp_of_integrable
      hint_coord
  rw [integral_finsetSum _ hint]
  have hterm : ∀ k : Fin d,
      (∫ ω : Fin d → CoordSample,
        {c : CoordSample | algoCoord m i c ≠ algoCoord m j c}.indicator (fun _ ↦ (1 : ℝ)) (ω k)
        ∂levelSampleMeasure d) = targetLevelDist m i j := by
    intro k
    have hmp : MeasurePreserving (fun ω : Fin d → CoordSample ↦ ω k)
        (levelSampleMeasure d) coordMeasure :=
      measurePreserving_eval (fun _ : Fin d ↦ coordMeasure) k
    have hpre :
        (fun ω : Fin d → CoordSample ↦
          {c : CoordSample | algoCoord m i c ≠ algoCoord m j c}.indicator (fun _ ↦ (1 : ℝ)) (ω k)) =
        ((fun ω : Fin d → CoordSample ↦ ω k) ⁻¹'
          {c : CoordSample | algoCoord m i c ≠ algoCoord m j c}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [Set.indicator_apply]
    rw [hpre, MeasureTheory.integral_indicator (hmp.measurable hmeas_set),
      MeasureTheory.setIntegral_const, hmp.measureReal_preimage hmeas_set.nullMeasurableSet]
    simp [coordMeasure_real_algoCoord_ne hm hij]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd_ne]

/-- Symmetric version of Proposition 1 for arbitrary `i, j : Fin m`. -/
theorem expected_normalizedHammingDist_algorithm1_symm {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (i j : Fin m) :
    ∫ ω, normalizedHammingDist (algorithm1Level m ω i) (algorithm1Level m ω j)
      ∂levelSampleMeasure d = targetLevelSymmDist m i j := by
  rcases le_total i j with hij | hji
  · rw [expected_normalizedHammingDist_algorithm1 hd hm hij, targetLevelSymmDist_of_le hij]
  · have hcomm : ∀ ω : Fin d → CoordSample,
        normalizedHammingDist (algorithm1Level m ω i) (algorithm1Level m ω j) =
          normalizedHammingDist (algorithm1Level m ω j) (algorithm1Level m ω i) :=
      fun ω ↦ normalizedHammingDist_comm _ _
    simp_rw [hcomm]
    rw [expected_normalizedHammingDist_algorithm1 hd hm hji]
    have hle : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
    simp [targetLevelSymmDist, targetLevelDist_def, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Endpoints `L_0` and `L_{m-1}` generated by Algorithm 1 are quasi-orthogonal in expectation
(`𝔼[δ(L_0, L_{m-1})] = 1 / 2`) for any `d ≥ 1` and `m ≥ 2`. -/
theorem expected_normalizedHammingDist_algorithm1_endpoints {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    ∫ ω, normalizedHammingDist (algorithm1Level m ω ⟨0, by omega⟩)
      (algorithm1Level m ω ⟨m - 1, by omega⟩) ∂levelSampleMeasure d = 1 / 2 := by
  have hle : (⟨0, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ := by simp
  rw [expected_normalizedHammingDist_algorithm1 hd hm hle]
  exact targetLevelDist_endpoints hm

end Papers.arxiv_2205_07920
