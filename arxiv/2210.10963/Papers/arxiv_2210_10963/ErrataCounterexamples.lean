module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Yong Zhou, Yuanming Shi, Chunxiao
   Jiang, Wei Zhang, "UAV-Assisted Multi-Cluster Over-the-Air Computation", arXiv:2210.10963
   (v1), https://arxiv.org/abs/2210.10963. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10963.Defs
public import Papers.arxiv_2210_10963.PowerAndNormFactor
public import Papers.arxiv_2210_10963.ProblemReformulation
public import Papers.arxiv_2210_10963.SchedulingDuality
public import Papers.arxiv_2210_10963.TrajectorySCA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Paper Errata

Concrete genuine-carrier counterexamples on valid `AirCompNetwork` instances satisfying all
standing assumptions of `arXiv:2210.10963v1` (`numUAVs ≤ numClusters`, `0 < mseThreshold l < 1`,
`2 ≤ pathLossExp`, positive `altitude`, `refChannelGain`, `noiseVar`, `missionDuration`, and nonneg
`powerBudget`, `maxSpeed`, `minSep`) for all 10 verified source discrepancies under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2210_10963

open Finset

local instance instNeZeroNumUAVs (P : AirCompNetwork) : NeZero P.numUAVs :=
  ⟨P.numUAVs_pos.ne'⟩
local instance instNeZeroNumClusters (P : AirCompNetwork) : NeZero P.numClusters :=
  ⟨P.numClusters_pos.ne'⟩
local instance instNeZeroNumSlots (P : AirCompNetwork) : NeZero P.numSlots :=
  ⟨P.numSlots_pos.ne'⟩
local instance instNeZeroClusterSize (P : AirCompNetwork) (l : Fin P.numClusters) :
    NeZero (P.clusterSize l) :=
  ⟨(P.clusterSize_pos l).ne'⟩

section Helpers

/-- Standing assumptions of `arXiv:2210.10963v1` beyond `AirCompNetwork`:
`M ≤ L` (Section II.A) and `ε_l < 1` (Section II.B). -/
def SatisfiesPaperAssumptions (P : AirCompNetwork) : Prop :=
  P.numUAVs ≤ P.numClusters ∧ ∀ l, P.mseThreshold l < 1

lemma satisfiesPaperAssumptions_def (P : AirCompNetwork) :
    SatisfiesPaperAssumptions P =
      (P.numUAVs ≤ P.numClusters ∧ ∀ l, P.mseThreshold l < 1) := by rfl

private noncomputable def mkUniformNet (M L N K : ℕ) (hM : 0 < M) (hL : 0 < L)
    (hN : 0 < N) (hK : 0 < K) (eps Pbud dMin : ℝ) (heps : 0 < eps) (hP : 0 ≤ Pbud)
    (hd : 0 ≤ dMin) : AirCompNetwork :=
  { numUAVs := M, numClusters := L, numSlots := N, clusterSize := fun _ ↦ K,
    numUAVs_pos := hM, numClusters_pos := hL, numSlots_pos := hN,
    clusterSize_pos := fun _ ↦ hK, altitude := 100, altitude_pos := by norm_num,
    pathLossExp := 2, pathLossExp_ge_two := le_rfl,
    refChannelGain := 1, refChannelGain_pos := by norm_num,
    noiseVar := 1, noiseVar_pos := by norm_num,
    missionDuration := 10, missionDuration_pos := by norm_num,
    mseThreshold := fun _ ↦ eps, mseThreshold_pos := fun _ ↦ heps,
    powerBudget := fun _ _ ↦ Pbud, powerBudget_nonneg := fun _ _ ↦ hP,
    maxSpeed := 30, maxSpeed_nonneg := by norm_num, minSep := dMin, minSep_nonneg := hd,
    devicePos := fun l k ↦ !₂[(l : ℝ) * 200 + (k : ℝ) * 10, 0],
    phaseShift := fun _ _ _ _ ↦ 0 }

private lemma mkUniformNet_paperAssumptions {M L N K : ℕ} {hM : 0 < M} {hL : 0 < L}
    {hN : 0 < N} {hK : 0 < K} {eps Pbud dMin : ℝ} {heps : 0 < eps} {hP : 0 ≤ Pbud}
    {hd : 0 ≤ dMin} (hML : M ≤ L) (heps1 : eps < 1) :
    SatisfiesPaperAssumptions (mkUniformNet M L N K hM hL hN hK eps Pbud dMin heps hP hd) :=
  (satisfiesPaperAssumptions_def _).mpr ⟨hML, fun _ ↦ heps1⟩

private lemma fin_eq_zero_of_eq_one {n : ℕ} (hn : n = 1) (x : Fin n) : x = ⟨0, by omega⟩ :=
  Fin.ext (by have := x.2; omega)

private lemma sum_fin_one {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ :=
  sum_eq_single ⟨0, by omega⟩ (fun i _ hi ↦ absurd (fin_eq_zero_of_eq_one hn i) hi)
    (fun hm ↦ absurd (mem_univ _) hm)

private lemma sum_fin_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr hn).symm f, Fin.sum_univ_two]; rfl

private lemma sum_fin_three {n : ℕ} (hn : n = 3) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr hn).symm f, Fin.sum_univ_three]; rfl

private lemma withinPowerBudget_zero (P : AirCompNetwork) : WithinPowerBudget P 0 :=
  (withinPowerBudget_iff P).mpr
    ⟨fun _ _ _ ↦ le_rfl, fun l k ↦ by simpa using P.powerBudget_nonneg l k⟩

private lemma isBinarySchedule_const_one {P : AirCompNetwork}
    (hL : P.numClusters = 1) (hM : P.numUAVs = 1) : IsBinarySchedule P (fun _ _ _ ↦ 1) :=
  (isBinarySchedule_iff P).mpr
    ⟨fun _ _ ↦ by rw [sum_fin_one hM], fun _ _ ↦ by rw [sum_fin_one hL], fun _ _ _ ↦ Or.inr rfl⟩

private lemma clusterSlotMse_const_one_zero {P : AirCompNetwork} (hM : P.numUAVs = 1)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    clusterSlotMse P (fun _ _ _ ↦ 1) 0 0 q l n = 1 / (P.clusterSize l : ℝ) := by
  rw [clusterSlotMse_def, sum_fin_one hM, one_mul, alignedSlotMse_zero_zero]

private lemma norm_vec2_x0 (c : ℝ) : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = |c| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_sq_vec2_x0 (c : ℝ) : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 := by
  rw [norm_vec2_x0, sq_abs]

end Helpers

/-! ### Erratum 1: Missing modulus bars in `\eqref{Eq:instant MSE-m}` -/

/-- Literal un-barred complex MSE formula from `\eqref{Eq:instant MSE-m}` using complex squaring
`(·)^2` instead of squared moduli `‖·‖^2`. -/
noncomputable def literalComplexSlotMse (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℂ :=
  ((∑ k : Fin (P.clusterSize l), (etaC l m n * b l k n * channelCoeff P q l k m n - 1) ^ 2) +
    etaC l m n ^ 2 * ((activeInterference P a b q l m n + P.noiseVar : ℝ) : ℂ)) /
      ((P.clusterSize l : ℂ) ^ 2)

lemma literalComplexSlotMse_def (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    literalComplexSlotMse P a b etaC q l m n =
      ((∑ k : Fin (P.clusterSize l), (etaC l m n * b l k n * channelCoeff P q l k m n - 1) ^ 2) +
        etaC l m n ^ 2 * ((activeInterference P a b q l m n + P.noiseVar : ℝ) : ℂ)) /
          ((P.clusterSize l : ℂ) ^ 2) := by rfl

/-- Concrete `1`-UAV, `1`-cluster, `1`-slot, `1`-device network (`ε_0 = 1/2 < 1`, `σ² = 1`). -/
noncomputable def singleUnitNet : AirCompNetwork :=
  mkUniformNet 1 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos Nat.one_pos
    (1 / 2) 1 100 (by norm_num) zero_le_one (by norm_num)

lemma singleUnitNet_paperAssumptions : SatisfiesPaperAssumptions singleUnitNet :=
  mkUniformNet_paperAssumptions le_rfl (by norm_num)

/-- Counterexample to `\eqref{Eq:instant MSE-m}`: with `η = i` and `b = 0`, `complexSlotMse = 2`
whereas `literalComplexSlotMse = 0 ≠ 2`. -/
theorem erratum1_complexSlotMse_vs_literal :
    let l₀ : Fin singleUnitNet.numClusters := ⟨0, singleUnitNet.numClusters_pos⟩
    let m₀ : Fin singleUnitNet.numUAVs := ⟨0, singleUnitNet.numUAVs_pos⟩
    let n₀ : Fin singleUnitNet.numSlots := ⟨0, singleUnitNet.numSlots_pos⟩
    let a : Fin singleUnitNet.numClusters → Fin singleUnitNet.numUAVs →
      Fin singleUnitNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let b : (l : Fin singleUnitNet.numClusters) → Fin (singleUnitNet.clusterSize l) →
      Fin singleUnitNet.numSlots → ℂ := fun _ _ _ ↦ 0
    let etaC : Fin singleUnitNet.numClusters → Fin singleUnitNet.numUAVs →
      Fin singleUnitNet.numSlots → ℂ := fun _ _ _ ↦ Complex.I
    let q := spacedHoverTrajectory singleUnitNet singleUnitNet.minSep
    complexSlotMse singleUnitNet a b etaC q l₀ m₀ n₀ = 2 ∧
      literalComplexSlotMse singleUnitNet a b etaC q l₀ m₀ n₀ = 0 ∧
      literalComplexSlotMse singleUnitNet a b etaC q l₀ m₀ n₀ ≠
        (complexSlotMse singleUnitNet a b etaC q l₀ m₀ n₀ : ℂ) := by
  intro l₀ m₀ n₀ a b etaC q
  have hK : singleUnitNet.clusterSize l₀ = 1 := rfl
  have hI : activeInterference singleUnitNet a b q l₀ m₀ n₀ = 0 := by
    rw [activeInterference_def]
    exact sum_eq_zero fun j hj ↦ ((mem_filter.mp hj).2.2 (by
      rw [fin_eq_zero_of_eq_one (rfl : singleUnitNet.numClusters = 1) j,
        fin_eq_zero_of_eq_one (rfl : singleUnitNet.numClusters = 1) l₀])).elim
  have hnoise : singleUnitNet.noiseVar = 1 := rfl
  have hb0 : b l₀ ⟨0, singleUnitNet.clusterSize_pos l₀⟩ n₀ = 0 := rfl
  have heta : etaC l₀ m₀ n₀ = Complex.I := rfl
  have htrue : complexSlotMse singleUnitNet a b etaC q l₀ m₀ n₀ = 2 := by
    rw [complexSlotMse_def, hI, hnoise, sum_fin_one (rfl : singleUnitNet.clusterSize l₀ = 1),
      hb0, heta, mul_zero, zero_mul, hK]
    norm_num [Complex.norm_I]
  have hlit : literalComplexSlotMse singleUnitNet a b etaC q l₀ m₀ n₀ = 0 := by
    rw [literalComplexSlotMse_def, hI, hnoise,
      sum_fin_one (rfl : singleUnitNet.clusterSize l₀ = 1), hb0, heta, mul_zero, zero_mul, hK]
    norm_num [Complex.I_sq]
  refine ⟨htrue, hlit, ?_⟩; rw [htrue, hlit]; norm_num

/-! ### Erratum 2: Equality claim in Remark 2 (`Remark:original problem`) -/

/-- Concrete `1`-UAV, `1`-cluster, `2`-slot network (`K_0 = 2`, `ε_0 = 3/4 < 1`, `P_k = 0`). -/
noncomputable def twoSlotZeroPowerNet : AirCompNetwork :=
  mkUniformNet 1 1 2 2 Nat.one_pos Nat.one_pos (by norm_num) (by norm_num)
    (3 / 4) 0 100 (by norm_num) le_rfl (by norm_num)

lemma twoSlotZeroPowerNet_paperAssumptions : SatisfiesPaperAssumptions twoSlotZeroPowerNet :=
  mkUniformNet_paperAssumptions le_rfl (by norm_num)

private lemma twoSlotZeroPowerNet_gamma_ge {Γ' : ℝ}
    {a' : Fin twoSlotZeroPowerNet.numClusters → Fin twoSlotZeroPowerNet.numUAVs →
      Fin twoSlotZeroPowerNet.numSlots → ℝ}
    {p' : (l : Fin twoSlotZeroPowerNet.numClusters) →
      Fin (twoSlotZeroPowerNet.clusterSize l) → Fin twoSlotZeroPowerNet.numSlots → ℝ}
    {eta' : Fin twoSlotZeroPowerNet.numClusters → Fin twoSlotZeroPowerNet.numUAVs →
      Fin twoSlotZeroPowerNet.numSlots → ℝ}
    {q' : Fin twoSlotZeroPowerNet.numUAVs → Fin (twoSlotZeroPowerNet.numSlots + 1) →
      EuclideanSpace ℝ (Fin 2)}
    (hfeas : IsFeasibleP1 twoSlotZeroPowerNet 1 Γ' a' p' eta' q') : (2 : ℝ) / 3 ≤ Γ' := by
  let l₀ : Fin twoSlotZeroPowerNet.numClusters := ⟨0, twoSlotZeroPowerNet.numClusters_pos⟩
  let m₀ : Fin twoSlotZeroPowerNet.numUAVs := ⟨0, twoSlotZeroPowerNet.numUAVs_pos⟩
  rw [isFeasibleP1_iff, withinPowerBudget_iff, meetsMinTasks_iff, isBinarySchedule_iff] at hfeas
  rcases hfeas with ⟨hmse, hmin, hpow, _, _, hbin⟩
  have hp0 : ∀ l k n, p' l k n = 0 := fun l k n ↦
    (sum_eq_zero_iff_of_nonneg fun n' _ ↦ hpow.1 l k n').mp (le_antisymm
      (by simpa [twoSlotZeroPowerNet, mkUniformNet] using hpow.2 l k)
      (sum_nonneg fun n' _ ↦ hpow.1 l k n')) n (mem_univ n)
  have hslot_lb : ∀ n, (1 : ℝ) / 2 ≤ alignedSlotMse twoSlotZeroPowerNet p' eta' q' l₀ m₀ n := by
    intro n; rw [alignedSlotMse_def]
    have hK : twoSlotZeroPowerNet.clusterSize l₀ = 2 := rfl
    have hterm : ∑ k : Fin (twoSlotZeroPowerNet.clusterSize l₀), (eta' l₀ m₀ n *
        Real.sqrt (p' l₀ k n) * ‖channelCoeff twoSlotZeroPowerNet q' l₀ k m₀ n‖ - 1) ^ 2 = 2 := by
      simp_rw [hp0, Real.sqrt_zero, mul_zero, zero_mul, zero_sub]; simp [hK]
    have hint : 0 ≤ eta' l₀ m₀ n ^ 2 *
        (interferencePower twoSlotZeroPowerNet p' q' l₀ m₀ n + twoSlotZeroPowerNet.noiseVar) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (interferencePower_nonneg _ hpow.1 q' l₀ m₀ n)
        twoSlotZeroPowerNet.noiseVar_pos.le)
    rw [hterm, hK]; norm_num at *; linarith
  have hex : ∃ n₀ : Fin twoSlotZeroPowerNet.numSlots, a' l₀ m₀ n₀ = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ n, ∑ m, a' l₀ m n = 0 := sum_eq_zero fun n _ ↦ sum_eq_zero fun m _ ↦ by
      rw [fin_eq_zero_of_eq_one (rfl : twoSlotZeroPowerNet.numUAVs = 1) m]
      exact (hbin.2.2 l₀ m₀ n).resolve_right (hnone n)
    linarith [hmin l₀]
  obtain ⟨n₀, hn₀⟩ := hex
  have hbound := hmse l₀ n₀
  rw [clusterSlotMse_def, sum_fin_one (rfl : twoSlotZeroPowerNet.numUAVs = 1), hn₀, one_mul,
    (by dsimp [twoSlotZeroPowerNet, mkUniformNet] :
      twoSlotZeroPowerNet.mseThreshold l₀ = 3 / 4)] at hbound
  linarith [hslot_lb n₀]

/-- Counterexample to Remark 2 (`\ref{Remark:original problem}`): for `D = 1` on
`twoSlotZeroPowerNet`, both `a₂ ≡ 1` (task count `2 ≠ 1`) and `a₁` (`(1, 0)`, task count `1`)
achieve `IsOptimalP1` at `Γ⋆ = 2/3`. -/
theorem erratum2_remark2_equality_false :
    let l₀ : Fin twoSlotZeroPowerNet.numClusters := ⟨0, twoSlotZeroPowerNet.numClusters_pos⟩
    let q := spacedHoverTrajectory twoSlotZeroPowerNet twoSlotZeroPowerNet.minSep
    let a₂ : Fin twoSlotZeroPowerNet.numClusters → Fin twoSlotZeroPowerNet.numUAVs →
      Fin twoSlotZeroPowerNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let a₁ : Fin twoSlotZeroPowerNet.numClusters → Fin twoSlotZeroPowerNet.numUAVs →
      Fin twoSlotZeroPowerNet.numSlots → ℝ := fun _ _ n ↦ if n.1 = 0 then 1 else 0
    IsOptimalP1 twoSlotZeroPowerNet 1 ((2 : ℝ) / 3) a₂ 0 0 q ∧
      (∑ n, ∑ m, a₂ l₀ m n) = 2 ∧ (∑ n, ∑ m, a₂ l₀ m n) ≠ 1 ∧
      IsOptimalP1 twoSlotZeroPowerNet 1 ((2 : ℝ) / 3) a₁ 0 0 q ∧
      (∑ n, ∑ m, a₁ l₀ m n) = 1 := by
  intro l₀ q a₂ a₁
  have htraj := spacedHoverTrajectory_isFeasible twoSlotZeroPowerNet le_rfl
  have heta0 : IsNonnegNormFactor twoSlotZeroPowerNet 0 :=
    (isNonnegNormFactor_iff _).mpr fun _ _ _ ↦ le_rfl
  have hsum₂ : (∑ n, ∑ m, a₂ l₀ m n) = 2 := by
    simp_rw [sum_fin_one (rfl : twoSlotZeroPowerNet.numUAVs = 1),
      sum_fin_two (rfl : twoSlotZeroPowerNet.numSlots = 2)]; norm_num [a₂]
  have hsum₁ : (∑ n, ∑ m, a₁ l₀ m n) = 1 := by
    simp_rw [sum_fin_one (rfl : twoSlotZeroPowerNet.numUAVs = 1),
      sum_fin_two (rfl : twoSlotZeroPowerNet.numSlots = 2)]; norm_num [a₁]
  have hK : (twoSlotZeroPowerNet.clusterSize l₀ : ℝ) = 2 := rfl
  have heps : ∀ l, twoSlotZeroPowerNet.mseThreshold l = 3 / 4 := fun _ ↦ by
    dsimp [twoSlotZeroPowerNet, mkUniformNet]
  refine ⟨?_, hsum₂, by linarith, ?_, hsum₁⟩
  · rw [isOptimalP1_iff, isFeasibleP1_iff]
    refine ⟨⟨fun l n ↦ ?_, (meetsMinTasks_iff _).mpr fun l ↦ ?_, withinPowerBudget_zero _,
        htraj, heta0, isBinarySchedule_const_one (rfl : twoSlotZeroPowerNet.numClusters = 1)
          (rfl : twoSlotZeroPowerNet.numUAVs = 1)⟩,
      fun _ _ _ _ _ h' ↦ twoSlotZeroPowerNet_gamma_ge h'⟩
    · rw [clusterSlotMse_const_one_zero (rfl : twoSlotZeroPowerNet.numUAVs = 1),
        fin_eq_zero_of_eq_one (rfl : twoSlotZeroPowerNet.numClusters = 1) l, hK, heps]; norm_num
    · rw [fin_eq_zero_of_eq_one (rfl : twoSlotZeroPowerNet.numClusters = 1) l]; linarith
  · rw [isOptimalP1_iff, isFeasibleP1_iff]
    refine ⟨⟨fun l n ↦ ?_, (meetsMinTasks_iff _).mpr fun l ↦ ?_, withinPowerBudget_zero _,
        htraj, heta0, (isBinarySchedule_iff _).mpr ⟨fun _ n ↦ by
          rw [sum_fin_one (rfl : twoSlotZeroPowerNet.numUAVs = 1)]
          dsimp [a₁]; split_ifs <;> norm_num,
         fun _ n ↦ by
          rw [sum_fin_one (rfl : twoSlotZeroPowerNet.numClusters = 1)]
          dsimp [a₁]; split_ifs <;> norm_num,
         fun _ _ n ↦ by dsimp [a₁]; split_ifs <;> simp⟩⟩,
      fun _ _ _ _ _ h' ↦ twoSlotZeroPowerNet_gamma_ge h'⟩
    · rw [clusterSlotMse_def, sum_fin_one (rfl : twoSlotZeroPowerNet.numUAVs = 1),
        alignedSlotMse_zero_zero,
        fin_eq_zero_of_eq_one (rfl : twoSlotZeroPowerNet.numClusters = 1) l, hK, heps]
      dsimp [a₁]; split_ifs <;> norm_num
    · rw [fin_eq_zero_of_eq_one (rfl : twoSlotZeroPowerNet.numClusters = 1) l]; linarith

/-! ### Erratum 3: Missing `λ ⪰ 0` in `\eqref{Subproblem:A dual problem}` breaks Theorem 1 -/

/-- Concrete `1`-UAV, `1`-cluster, `3`-slot network (`ε_0 = 1/2 < 1`). -/
noncomputable def threeSlotNet : AirCompNetwork :=
  mkUniformNet 1 1 3 1 Nat.one_pos Nat.one_pos (by norm_num) Nat.one_pos
    (1 / 2) 1 100 (by norm_num) zero_le_one (by norm_num)

lemma threeSlotNet_paperAssumptions : SatisfiesPaperAssumptions threeSlotNet :=
  mkUniformNet_paperAssumptions le_rfl (by norm_num)

/-- Counterexample to Theorem 1 (`\ref{theorem:A-solution}`) under
`\eqref{Subproblem:A dual problem}` (which omits `λ ⪰ 0`): `lam 0 = (2, -1/2, -1/2)`, `beta = 0`,
`nu = 0` gives `optClusterAssoc` cost `≥ -1/2`, whereas `aAlt 0 0 = (0, 1, 1)` lies in `dualDomA`
with cost `-1 < -1/2`. -/
theorem erratum3_missing_lambda_nonneg_breaks_thm1 :
    let l₀ : Fin threeSlotNet.numClusters := ⟨0, threeSlotNet.numClusters_pos⟩
    let mseRatios : Fin threeSlotNet.numClusters → Fin threeSlotNet.numUAVs →
      Fin threeSlotNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let lam : Fin threeSlotNet.numClusters → Fin threeSlotNet.numSlots → ℝ :=
      fun _ n ↦ if n.1 = 0 then (2 : ℝ) else -(1 : ℝ) / 2
    let beta : Fin threeSlotNet.numClusters → Fin threeSlotNet.numSlots → ℝ := 0
    let nu : Fin threeSlotNet.numUAVs → Fin threeSlotNet.numSlots → ℝ := 0
    let x := dualAssocCost threeSlotNet mseRatios lam beta nu
    let aStar := optClusterAssoc threeSlotNet x 1
    let aAlt : Fin threeSlotNet.numClusters → Fin threeSlotNet.numUAVs →
      Fin threeSlotNet.numSlots → ℝ := fun _ _ n ↦ if n.1 = 0 then (0 : ℝ) else 1
    (∑ l, ∑ n, lam l n) = 1 ∧ (∀ l n, 0 ≤ beta l n) ∧ (∀ m n, 0 ≤ nu m n) ∧
      aAlt ∈ dualDomA threeSlotNet 1 ∧ (∑ n, ∑ m, aAlt l₀ m n * x l₀ m n) = -1 ∧
      -(1 : ℝ) / 2 ≤ (∑ n, ∑ m, aStar l₀ m n * x l₀ m n) ∧
      (∑ n, ∑ m, aAlt l₀ m n * x l₀ m n) < (∑ n, ∑ m, aStar l₀ m n * x l₀ m n) ∧
      dualFunA threeSlotNet mseRatios 1 lam beta nu ≤ -1 ∧
      ∀ Γ : ℝ, dualFunA threeSlotNet mseRatios 1 lam beta nu <
        partialLagrangian threeSlotNet mseRatios Γ aStar lam beta nu := by
  intro l₀ mseRatios lam beta nu x aStar aAlt
  have hsum_lam : (∑ l, ∑ n, lam l n) = 1 := by
    rw [sum_fin_one (rfl : threeSlotNet.numClusters = 1),
      sum_fin_three (rfl : threeSlotNet.numSlots = 3)]; norm_num [lam]
  have hD : (1 : ℕ) ≤ threeSlotNet.numUAVs * threeSlotNet.numSlots := by
    dsimp [threeSlotNet, mkUniformNet]; norm_num
  have haStar_lb : -(1 : ℝ) / 2 ≤ ∑ n, ∑ m, aStar l₀ m n * x l₀ m n := by
    have hsum1 : (∑ n, ∑ m, aStar l₀ m n) = 1 := by
      simpa using optClusterAssoc_sum_eq threeSlotNet x hD l₀
    have hcost : ∀ n, -(1 : ℝ) / 2 ≤ x l₀ ⟨0, threeSlotNet.numUAVs_pos⟩ n := fun n ↦ by
      dsimp [x]; rw [dualAssocCost_apply]; dsimp [lam, mseRatios, beta, nu]; split_ifs <;> norm_num
    calc -(1 : ℝ) / 2 = ∑ n, ∑ m, aStar l₀ m n * (-(1 : ℝ) / 2) := by
          simp_rw [← sum_mul, hsum1, one_mul]
      _ ≤ ∑ n, ∑ m, aStar l₀ m n * x l₀ m n := sum_le_sum fun n _ ↦ sum_le_sum fun m _ ↦ by
          rw [fin_eq_zero_of_eq_one (rfl : threeSlotNet.numUAVs = 1) m]
          exact mul_le_mul_of_nonneg_left (hcost n)
            (optClusterAssoc_bounds threeSlotNet x 1 l₀ ⟨0, threeSlotNet.numUAVs_pos⟩ n).1
  have haAlt_dom : aAlt ∈ dualDomA threeSlotNet 1 := (mem_dualDomA_iff _).mpr
    ⟨fun _ _ n ↦ by dsimp [aAlt]; split_ifs <;> norm_num, fun l ↦ by
      rw [fin_eq_zero_of_eq_one (rfl : threeSlotNet.numClusters = 1) l,
        sum_fin_three (rfl : threeSlotNet.numSlots = 3)]
      simp_rw [sum_fin_one (rfl : threeSlotNet.numUAVs = 1)]; norm_num [aAlt]⟩
  have haAlt_cost : (∑ n, ∑ m, aAlt l₀ m n * x l₀ m n) = -1 := by
    simp_rw [sum_fin_one (rfl : threeSlotNet.numUAVs = 1),
      sum_fin_three (rfl : threeSlotNet.numSlots = 3)]
    dsimp [x, aAlt, lam, mseRatios, beta, nu]; norm_num [dualAssocCost_apply]
  have hLag : ∀ Γ a, partialLagrangian threeSlotNet mseRatios Γ a lam beta nu =
      ∑ n, ∑ m, a l₀ m n * x l₀ m n := fun Γ a ↦ by
    rw [partialLagrangian_eq_sum_clusterCost_of_sum_lambda_eq_one _ _ _ _ _ _ _ hsum_lam,
      sum_fin_one (rfl : threeSlotNet.numClusters = 1)]
    change (∑ n, ∑ m, a l₀ m n * x l₀ m n) - (∑ l, ∑ n, beta l n) - (∑ m, ∑ n, nu m n) = _
    simp [beta, nu]
  have hdual_le : dualFunA threeSlotNet mseRatios 1 lam beta nu ≤ -1 := by
    have hbdd : BddBelow {v | ∃ Γ, ∃ a ∈ dualDomA threeSlotNet 1,
        v = partialLagrangian threeSlotNet mseRatios Γ a lam beta nu} := by
      rw [← partialLagrangian_image_eq,
        bddBelow_partialLagrangian_iff_sum_lambda_eq_one threeSlotNet mseRatios hD]
      exact sub_eq_zero.mpr hsum_lam.symm
    have hle := csInf_le hbdd ⟨0, aAlt, haAlt_dom, rfl⟩
    rw [← dualFunA_def, hLag, haAlt_cost] at hle; exact hle
  refine ⟨hsum_lam, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, haAlt_dom, haAlt_cost, haStar_lb,
    by linarith, hdual_le, fun Γ ↦ ?_⟩
  rw [hLag]; linarith

/-! ### Erratum 4: LP relaxation integrality gap and dual primal recovery failure -/

/-- Concrete `1`-UAV, `2`-cluster, `2`-slot network (`M = 1 ≤ 2 = L`, `ε_l = 1/2 < 1`). -/
noncomputable def twoClusterNet : AirCompNetwork :=
  mkUniformNet 1 2 2 1 Nat.one_pos (by norm_num) (by norm_num) Nat.one_pos
    (1 / 2) 1 100 (by norm_num) zero_le_one (by norm_num)

lemma twoClusterNet_paperAssumptions : SatisfiesPaperAssumptions twoClusterNet :=
  mkUniformNet_paperAssumptions (by norm_num) (by norm_num)

/-- Strict LP integrality gap on `twoClusterNet` (`L = 2, M = 1, N = 2, D = 1`, `mseRatios ≡ 1`):
every binary feasible `a` has `1 ≤ Γ`, whereas `aRel ≡ 1/2` is relaxed-feasible at `1/2 < 1`. -/
theorem erratum4_integrality_gap :
    let mseRatios : Fin twoClusterNet.numClusters → Fin twoClusterNet.numUAVs →
      Fin twoClusterNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let aRel : Fin twoClusterNet.numClusters → Fin twoClusterNet.numUAVs →
      Fin twoClusterNet.numSlots → ℝ := fun _ _ _ ↦ 1 / 2
    let aBin : Fin twoClusterNet.numClusters → Fin twoClusterNet.numUAVs →
      Fin twoClusterNet.numSlots → ℝ := fun l _ n ↦ if l.1 = n.1 then 1 else 0
    (∀ Γ a, IsFeasibleSubA twoClusterNet mseRatios 1 Γ a → 1 ≤ Γ) ∧
      IsFeasibleSubA twoClusterNet mseRatios 1 1 aBin ∧
      IsFeasibleSubARelaxed twoClusterNet mseRatios 1 (1 / 2) aRel ∧ ((1 : ℝ) / 2 < 1) := by
  intro mseRatios aRel aBin
  let l₀ : Fin twoClusterNet.numClusters := ⟨0, twoClusterNet.numClusters_pos⟩
  let m₀ : Fin twoClusterNet.numUAVs := ⟨0, twoClusterNet.numUAVs_pos⟩
  refine ⟨fun Γ a ha ↦ ?_, ?_, ?_, by norm_num⟩
  · rw [isFeasibleSubA_iff, isBinarySchedule_iff, meetsMinTasks_iff] at ha
    rcases ha with ⟨hbin, hmin, hmse⟩
    have hex : ∃ n₀ : Fin twoClusterNet.numSlots, a l₀ m₀ n₀ = 1 := by
      by_contra hnone; push Not at hnone
      have hzero : ∑ n, ∑ m, a l₀ m n = 0 := sum_eq_zero fun n _ ↦ sum_eq_zero fun m _ ↦ by
        rw [fin_eq_zero_of_eq_one (rfl : twoClusterNet.numUAVs = 1) m]
        exact (hbin.2.2 l₀ m₀ n).resolve_right (hnone n)
      linarith [show (1 : ℝ) ≤ ∑ n, ∑ m, a l₀ m n from by simpa using hmin l₀]
    obtain ⟨n₀, hn₀⟩ := hex
    have hbound := hmse l₀ n₀
    rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1), hn₀, one_mul] at hbound
    simpa [mseRatios] using hbound
  · rw [isFeasibleSubA_iff, isBinarySchedule_iff, meetsMinTasks_iff]
    refine ⟨⟨fun _ n ↦ by
        rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1)]; dsimp [aBin]; split_ifs <;> norm_num,
      fun _ n ↦ by
        rw [sum_fin_two (rfl : twoClusterNet.numClusters = 2)]; dsimp [aBin]
        have hn : n.1 < 2 := n.2; rcases (by omega : n.1 = 0 ∨ n.1 = 1) with h | h <;> simp [h],
      fun l _ n ↦ by dsimp [aBin]; split_ifs <;> simp⟩,
      fun l ↦ by
        simp_rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1),
          sum_fin_two (rfl : twoClusterNet.numSlots = 2)]
        dsimp [aBin]; have hl : l.1 < 2 := l.2
        rcases (by omega : l.1 = 0 ∨ l.1 = 1) with h | h <;> simp [h],
      fun l n ↦ by
        rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1)]
        dsimp [aBin, mseRatios]; split_ifs <;> norm_num⟩
  · rw [isFeasibleSubARelaxed_iff, isRelaxedSchedule_iff, meetsMinTasks_iff]
    refine ⟨⟨fun _ _ ↦ by rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1)]; norm_num [aRel],
      fun _ _ ↦ by rw [sum_fin_two (rfl : twoClusterNet.numClusters = 2)]; norm_num [aRel],
      fun _ _ _ ↦ by dsimp [aRel]; norm_num⟩,
      fun _ ↦ by
        simp_rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1),
          sum_fin_two (rfl : twoClusterNet.numSlots = 2)]; norm_num [aRel],
      fun _ _ ↦ by
        rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1)]; norm_num [aRel, mseRatios]⟩

/-- Failure of dual primal recovery (`\eqref{Eq:A-solution}`) at an actual dual optimum: with
`lamStar ≡ 1/4`, `betaStar ≡ 0`, `nuStar ≡ 1/4`, `dualFunA = 1/2` achieves zero duality gap, yet
`optClusterAssoc` violates `\eqref{Cons:A cluster}` (`¬ IsBinarySchedule`). -/
theorem erratum4_dual_primal_recovery_failure :
    let mseRatios : Fin twoClusterNet.numClusters → Fin twoClusterNet.numUAVs →
      Fin twoClusterNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let lamStar : Fin twoClusterNet.numClusters → Fin twoClusterNet.numSlots → ℝ :=
      fun _ _ ↦ 1 / 4
    let betaStar : Fin twoClusterNet.numClusters → Fin twoClusterNet.numSlots → ℝ := 0
    let nuStar : Fin twoClusterNet.numUAVs → Fin twoClusterNet.numSlots → ℝ :=
      fun _ _ ↦ 1 / 4
    let aStar := optClusterAssoc twoClusterNet
      (dualAssocCost twoClusterNet mseRatios lamStar betaStar nuStar) 1
    (∑ l, ∑ n, lamStar l n) = 1 ∧ (∀ l n, 0 ≤ lamStar l n) ∧
      (∀ l n, 0 ≤ betaStar l n) ∧ (∀ m n, 0 ≤ nuStar m n) ∧
      dualFunA twoClusterNet mseRatios 1 lamStar betaStar nuStar = 1 / 2 ∧
      (∀ lam beta nu, (∀ l n, 0 ≤ lam l n) → (∀ l n, 0 ≤ beta l n) →
        (∀ m n, 0 ≤ nu m n) → (∑ l, ∑ n, lam l n) = 1 →
        dualFunA twoClusterNet mseRatios 1 lam beta nu ≤
          dualFunA twoClusterNet mseRatios 1 lamStar betaStar nuStar) ∧
      ¬ IsBinarySchedule twoClusterNet aStar ∧
      ∀ Γ, ¬ IsFeasibleSubA twoClusterNet mseRatios 1 Γ aStar := by
  intro mseRatios lamStar betaStar nuStar aStar
  have hsum_lam : (∑ l, ∑ n, lamStar l n) = 1 := by
    simp_rw [sum_fin_two (rfl : twoClusterNet.numSlots = 2),
      sum_fin_two (rfl : twoClusterNet.numClusters = 2)]; norm_num [lamStar]
  have hcost_eq : ∀ l m n,
      dualAssocCost twoClusterNet mseRatios lamStar betaStar nuStar l m n = 1 / 2 := fun l m n ↦ by
    rw [dualAssocCost_apply]; dsimp [mseRatios, lamStar, betaStar, nuStar]; norm_num
  have hD : (1 : ℕ) ≤ twoClusterNet.numUAVs * twoClusterNet.numSlots := by
    dsimp [twoClusterNet, mkUniformNet]; norm_num
  have hdual_val : dualFunA twoClusterNet mseRatios 1 lamStar betaStar nuStar = 1 / 2 := by
    rw [optClusterAssoc_achieves_dualFunA twoClusterNet mseRatios hD 0 lamStar betaStar nuStar
      hsum_lam (fun l m n ↦ by rw [hcost_eq]; norm_num),
      partialLagrangian_eq_sum_clusterCost_of_sum_lambda_eq_one _ _ _ _ _ _ _ hsum_lam]
    have hsum_a : ∀ l, (∑ n, ∑ m, aStar l m n) = 1 := fun l ↦ by
      simpa using optClusterAssoc_sum_eq twoClusterNet _ hD l
    have h1 : (∑ l, ∑ n, ∑ m, aStar l m n *
        dualAssocCost twoClusterNet mseRatios lamStar betaStar nuStar l m n) = 1 := by
      simp_rw [hcost_eq, ← sum_mul, hsum_a, sum_fin_two (rfl : twoClusterNet.numClusters = 2)]
      norm_num
    have hn : (∑ m, ∑ n, nuStar m n) = 1 / 2 := by
      rw [sum_fin_one (rfl : twoClusterNet.numUAVs = 1),
        sum_fin_two (rfl : twoClusterNet.numSlots = 2)]; norm_num [nuStar]
    have hb : (∑ l, ∑ n, betaStar l n) = 0 := by simp [betaStar]
    change (∑ l, ∑ n, ∑ m, aStar l m n *
        dualAssocCost twoClusterNet mseRatios lamStar betaStar nuStar l m n) -
      (∑ l, ∑ n, betaStar l n) - (∑ m, ∑ n, nuStar m n) = 1 / 2
    rw [h1, hb, hn]; norm_num
  have hmax : ∀ lam beta nu, (∀ l n, 0 ≤ lam l n) → (∀ l n, 0 ≤ beta l n) →
      (∀ m n, 0 ≤ nu m n) → (∑ l, ∑ n, lam l n) = 1 →
      dualFunA twoClusterNet mseRatios 1 lam beta nu ≤
        dualFunA twoClusterNet mseRatios 1 lamStar betaStar nuStar :=
    fun lam beta nu h1 h2 h3 h4 ↦ by
    have hrel := erratum4_integrality_gap.2.2.1
    have hle := dualFunA_le_sInf_subARelaxed twoClusterNet mseRatios h1 h2 h3 h4 ⟨1 / 2, _, hrel⟩
    have hsInf := csInf_le (bddBelow_feasibleSubARelaxed twoClusterNet mseRatios 1) ⟨_, hrel⟩
    linarith
  have hnot_bin : ¬ IsBinarySchedule twoClusterNet aStar := by
    intro hbin; rw [isBinarySchedule_iff] at hbin
    let l₀ : Fin twoClusterNet.numClusters := ⟨0, twoClusterNet.numClusters_pos⟩
    let l₁ : Fin twoClusterNet.numClusters :=
      ⟨1, by dsimp [twoClusterNet, mkUniformNet]; norm_num⟩
    let m₀ : Fin twoClusterNet.numUAVs := ⟨0, twoClusterNet.numUAVs_pos⟩
    have hsame : ∀ m n, aStar l₀ m n = aStar l₁ m n := fun m n ↦ by
      have hc : (fun i ↦ dualAssocCost twoClusterNet mseRatios lamStar betaStar nuStar l₀
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
          (fun i ↦ dualAssocCost twoClusterNet mseRatios lamStar betaStar nuStar l₁
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
        ext i; simp_rw [hcost_eq]
      simp only [aStar, optClusterAssoc_def, hc]
    have hsum0 : (∑ n, ∑ m, aStar l₀ m n) = 1 := by
      simpa using optClusterAssoc_sum_eq twoClusterNet _ hD l₀
    have hex : ∃ n₀ : Fin twoClusterNet.numSlots, aStar l₀ m₀ n₀ = 1 := by
      by_contra hnone; push Not at hnone
      have hzero : ∑ n, ∑ m, aStar l₀ m n = 0 := sum_eq_zero fun n _ ↦ sum_eq_zero fun m _ ↦ by
        rw [fin_eq_zero_of_eq_one (rfl : twoClusterNet.numUAVs = 1) m]
        exact (optClusterAssoc_binary twoClusterNet _ 1 l₀ m₀ n).resolve_right (hnone n)
      linarith
    obtain ⟨n₀, hn₀⟩ := hex
    have hcol := hbin.2.1 m₀ n₀
    rw [sum_fin_two (rfl : twoClusterNet.numClusters = 2)] at hcol
    have hcol' : aStar l₀ m₀ n₀ + aStar l₁ m₀ n₀ ≤ 1 := hcol
    rw [← hsame m₀ n₀, hn₀] at hcol'; norm_num at hcol'
  exact ⟨hsum_lam, fun _ _ ↦ by dsimp [lamStar]; norm_num, fun _ _ ↦ le_rfl,
    fun _ _ ↦ by dsimp [nuStar]; norm_num, hdual_val, hmax, hnot_bin,
    fun Γ hfeas ↦ hnot_bin ((isFeasibleSubA_iff twoClusterNet).mp hfeas).1⟩

/-! ### Erratum 5: Subgradient `\eqref{Eq:lambda}` and Algorithm 1 `1/(KN)` initialization -/

/-- Literal subgradient formula for `λ_{l,n}` from `\eqref{Eq:lambda}` multiplying `-Γ` by
`∑_m a_{l,m}[n]` instead of subtracting `Γ` outside the sum. -/
noncomputable def literalSubgradientLambda (P : AirCompNetwork)
    (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (n : Fin P.numSlots) : ℝ :=
  ∑ m : Fin P.numUAVs, a l m n * (mseRatios l m n - Γ)

lemma literalSubgradientLambda_def (P : AirCompNetwork)
    (mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ : ℝ)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    literalSubgradientLambda P mseRatios Γ a l n =
      ∑ m : Fin P.numUAVs, a l m n * (mseRatios l m n - Γ) := by rfl

/-- Literal Algorithm 1 step 2 initialization `λ_{l,n} = 1 / (K N)` using total device count
`K = ∑ l', K_{l'}` instead of cluster count `L`. -/
noncomputable def literalInitDualLambda (P : AirCompNetwork)
    (_l : Fin P.numClusters) (_n : Fin P.numSlots) : ℝ :=
  1 / ((∑ l' : Fin P.numClusters, (P.clusterSize l' : ℝ)) * (P.numSlots : ℝ))

lemma literalInitDualLambda_def (P : AirCompNetwork) :
    literalInitDualLambda P = fun _ _ ↦
      1 / ((∑ l' : Fin P.numClusters, (P.clusterSize l' : ℝ)) * (P.numSlots : ℝ)) := by rfl

/-- Concrete `1`-UAV, `1`-cluster, `1`-slot network with `K_0 = 2` and `ε_0 = 1/4 < 1`. -/
noncomputable def twoDeviceSingleSlotNet : AirCompNetwork :=
  mkUniformNet 1 1 1 2 Nat.one_pos Nat.one_pos Nat.one_pos (by norm_num)
    (1 / 4) 1 100 (by norm_num) zero_le_one (by norm_num)

lemma twoDeviceSingleSlotNet_paperAssumptions :
    SatisfiesPaperAssumptions twoDeviceSingleSlotNet :=
  mkUniformNet_paperAssumptions le_rfl (by norm_num)

/-- Counterexample to `\eqref{Eq:lambda}`: when `a = 0`, `Γ = 1`, `mseRatios ≡ 1`,
`dualSubgradientLambda = -1` whereas `literalSubgradientLambda = 0 ≠ -1`. -/
theorem erratum5_subgradient_lambda_vs_literal (P : AirCompNetwork)
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    let mseRatios : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ := fun _ _ _ ↦ 1
    dualSubgradientLambda P mseRatios 1 0 l n = -1 ∧
      literalSubgradientLambda P mseRatios 1 0 l n = 0 ∧
      literalSubgradientLambda P mseRatios 1 0 l n ≠ dualSubgradientLambda P mseRatios 1 0 l n := by
  intro mseRatios
  have htrue : dualSubgradientLambda P mseRatios 1 0 l n = -1 := by
    rw [dualSubgradientLambda_apply]; simp
  have hlit : literalSubgradientLambda P mseRatios 1 0 l n = 0 := by
    rw [literalSubgradientLambda_def]; simp
  refine ⟨htrue, hlit, ?_⟩; rw [htrue, hlit]; norm_num

/-- Counterexample to Algorithm 1 step 2 initialization `1 / (K N)`: at `K = 2, L = 1, N = 1`,
`∑_{l,n} literalInitDualLambda = 1/2 ≠ 1`, violating Lemma 1 (`\ref{Lemma:A-Gamma feature}`). -/
theorem erratum5_init_lambda_unbounded :
    let mseRatios : Fin twoDeviceSingleSlotNet.numClusters →
      Fin twoDeviceSingleSlotNet.numUAVs → Fin twoDeviceSingleSlotNet.numSlots → ℝ :=
      fun _ _ _ ↦ 1
    (∑ l, ∑ n, literalInitDualLambda twoDeviceSingleSlotNet l n) = 1 / 2 ∧
      (∑ l, ∑ n, literalInitDualLambda twoDeviceSingleSlotNet l n) ≠ 1 ∧
      (∑ l, ∑ n, initDualLambda twoDeviceSingleSlotNet l n) = 1 ∧
      ¬ BddBelow ((fun p : ℝ × (Fin twoDeviceSingleSlotNet.numClusters →
          Fin twoDeviceSingleSlotNet.numUAVs → Fin twoDeviceSingleSlotNet.numSlots → ℝ) ↦
        partialLagrangian twoDeviceSingleSlotNet mseRatios p.1 p.2
          (literalInitDualLambda twoDeviceSingleSlotNet) 0 0) ''
          (Set.univ ×ˢ dualDomA twoDeviceSingleSlotNet 1)) := by
  intro mseRatios
  have hsum_lit : (∑ l, ∑ n, literalInitDualLambda twoDeviceSingleSlotNet l n) = 1 / 2 := by
    rw [sum_fin_one (rfl : twoDeviceSingleSlotNet.numClusters = 1),
      sum_fin_one (rfl : twoDeviceSingleSlotNet.numSlots = 1), literalInitDualLambda_def]
    dsimp only; rw [sum_fin_one (rfl : twoDeviceSingleSlotNet.numClusters = 1)]
    have hK :
        twoDeviceSingleSlotNet.clusterSize ⟨0, twoDeviceSingleSlotNet.numClusters_pos⟩ = 2 := rfl
    have hN : twoDeviceSingleSlotNet.numSlots = 1 := rfl
    rw [hK, hN]; norm_num
  have hD : (1 : ℕ) ≤ twoDeviceSingleSlotNet.numUAVs * twoDeviceSingleSlotNet.numSlots := by
    dsimp [twoDeviceSingleSlotNet, mkUniformNet]; norm_num
  have hnot : ¬ BddBelow ((fun p : ℝ × _ ↦ partialLagrangian twoDeviceSingleSlotNet mseRatios p.1
        p.2 (literalInitDualLambda twoDeviceSingleSlotNet) 0 0) ''
        (Set.univ ×ˢ dualDomA twoDeviceSingleSlotNet 1)) := by
    rw [bddBelow_partialLagrangian_iff_sum_lambda_eq_one twoDeviceSingleSlotNet mseRatios hD,
      hsum_lit]; norm_num
  exact ⟨hsum_lit, by linarith, sum_initDualLambda_eq_one twoDeviceSingleSlotNet, hnot⟩

/-! ### Erratum 6: `\eqref{Cons:target MSE-eta}` and `\eqref{Solution:eta-Gamma}` -/

/-- Literal normalizing-factor MSE constraint from `\eqref{Cons:target MSE-eta}`, omitting
`\sum_{k ∈ \mathcal{K}_l}`, omitting outer brackets on `η^2(I + σ²)`, and keeping `K_l^2` on
the RHS. -/
noncomputable def literalEtaConstraint (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) : Prop :=
  ∀ l n (k : Fin (P.clusterSize l)), (∑ m : Fin P.numUAVs,
    ((a l m n / (P.clusterSize l : ℝ) ^ 2) *
      (eta l m n * (‖channelCoeff P q l k m n‖ * Real.sqrt (p l k n)) - 1) ^ 2 +
    eta l m n ^ 2 * (interferencePower P p q l m n + P.noiseVar))) ≤
    Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2

lemma literalEtaConstraint_def (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) :
    literalEtaConstraint P a p eta q Γ = ∀ l n (k : Fin (P.clusterSize l)), (∑ m : Fin P.numUAVs,
      ((a l m n / (P.clusterSize l : ℝ) ^ 2) *
        (eta l m n * (‖channelCoeff P q l k m n‖ * Real.sqrt (p l k n)) - 1) ^ 2 +
      eta l m n ^ 2 * (interferencePower P p q l m n + P.noiseVar))) ≤
      Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 := by rfl

/-- Literal unscaled optimal `Γ` from `\eqref{Solution:eta-Gamma}` omitting division by `ε_l`. -/
noncomputable def literalOptGammaEta (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (univ : Finset (Fin P.numClusters × Fin P.numSlots)).sup'
    (univ_nonempty_iff.mpr ⟨⟨⟨0, P.numClusters_pos⟩, ⟨0, P.numSlots_pos⟩⟩⟩)
    fun ln ↦ clusterSlotMse P a p (optNormFactor P a p q) q ln.1 ln.2

lemma literalOptGammaEta_def (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    literalOptGammaEta P a p q = (univ : Finset (Fin P.numClusters × Fin P.numSlots)).sup'
      (univ_nonempty_iff.mpr ⟨⟨⟨0, P.numClusters_pos⟩, ⟨0, P.numSlots_pos⟩⟩⟩)
      fun ln ↦ clusterSlotMse P a p (optNormFactor P a p q) q ln.1 ln.2 := by rfl

/-- Counterexample to `\eqref{Cons:target MSE-eta}`: on `twoDeviceSingleSlotNet` (`K_0 = 2`,
`ε_0 = 1/4`), at `a = 1, p = 0, η = 0, Γ = 1`, `literalEtaConstraint` holds even though
`clusterSlotMse = 1/2 > 1/4` (`¬ IsFeasibleSubEta`). -/
theorem erratum6_eta_constraint_vs_literal :
    let l₀ : Fin twoDeviceSingleSlotNet.numClusters := ⟨0, twoDeviceSingleSlotNet.numClusters_pos⟩
    let n₀ : Fin twoDeviceSingleSlotNet.numSlots := ⟨0, twoDeviceSingleSlotNet.numSlots_pos⟩
    let a : Fin twoDeviceSingleSlotNet.numClusters → Fin twoDeviceSingleSlotNet.numUAVs →
      Fin twoDeviceSingleSlotNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let q := spacedHoverTrajectory twoDeviceSingleSlotNet twoDeviceSingleSlotNet.minSep
    literalEtaConstraint twoDeviceSingleSlotNet a 0 0 q 1 ∧
      clusterSlotMse twoDeviceSingleSlotNet a 0 0 q l₀ n₀ = 1 / 2 ∧
      ¬ IsFeasibleSubEta twoDeviceSingleSlotNet a 0 q 1 0 := by
  intro l₀ n₀ a q
  have heps : twoDeviceSingleSlotNet.mseThreshold l₀ = 1 / 4 := by
    dsimp [twoDeviceSingleSlotNet, mkUniformNet]
  have hlit : literalEtaConstraint twoDeviceSingleSlotNet a 0 0 q 1 := by
    rw [literalEtaConstraint_def]; intro l n k
    rw [sum_fin_one (rfl : twoDeviceSingleSlotNet.numUAVs = 1)]
    have hKl : (twoDeviceSingleSlotNet.clusterSize l : ℝ) = 2 := rfl
    have hepsl : twoDeviceSingleSlotNet.mseThreshold l = 1 / 4 := by
      dsimp [twoDeviceSingleSlotNet, mkUniformNet]
    have ha : a l ⟨0, twoDeviceSingleSlotNet.numUAVs_pos⟩ n = 1 := rfl
    rw [ha, hKl, hepsl]; simp; norm_num
  have hmse : clusterSlotMse twoDeviceSingleSlotNet a 0 0 q l₀ n₀ = 1 / 2 := by
    have hK : twoDeviceSingleSlotNet.clusterSize l₀ = 2 := rfl
    rw [clusterSlotMse_const_one_zero (rfl : twoDeviceSingleSlotNet.numUAVs = 1), hK]; norm_num
  refine ⟨hlit, hmse, fun hfeas ↦ ?_⟩
  have hle := ((isFeasibleSubEta_iff twoDeviceSingleSlotNet).mp hfeas).2 l₀ n₀
  rw [hmse, heps] at hle; norm_num at hle

/-- Counterexample to `\eqref{Solution:eta-Gamma}`: on `singleUnitNet` (`K_0 = 1`, `ε_0 = 1/2`),
at `a = 1, p = 0`, `literalOptGammaEta = 1` violates `clusterSlotMse ≤ Γ * ε_0`, whereas
`optGammaOfNormFactor = 2` is feasible and optimal. -/
theorem erratum6_eta_gamma_unscaled :
    let l₀ : Fin singleUnitNet.numClusters := ⟨0, singleUnitNet.numClusters_pos⟩
    let n₀ : Fin singleUnitNet.numSlots := ⟨0, singleUnitNet.numSlots_pos⟩
    let a : Fin singleUnitNet.numClusters → Fin singleUnitNet.numUAVs →
      Fin singleUnitNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let q := spacedHoverTrajectory singleUnitNet singleUnitNet.minSep
    optNormFactor singleUnitNet a 0 q = 0 ∧
      clusterSlotMse singleUnitNet a 0 (optNormFactor singleUnitNet a 0 q) q l₀ n₀ = 1 ∧
      literalOptGammaEta singleUnitNet a 0 q = 1 ∧ optGammaOfNormFactor singleUnitNet a 0 q = 2 ∧
      ¬ IsFeasibleSubEta singleUnitNet a 0 q (literalOptGammaEta singleUnitNet a 0 q)
        (optNormFactor singleUnitNet a 0 q) ∧
      IsFeasibleSubEta singleUnitNet a 0 q (optGammaOfNormFactor singleUnitNet a 0 q)
        (optNormFactor singleUnitNet a 0 q) := by
  intro l₀ n₀ a q
  have heta : optNormFactor singleUnitNet a 0 q = 0 := by
    ext l m n; rw [optNormFactor_apply]; split_ifs
    · rw [normFactorNum_def]; simp [zero_div]
    · rfl
  have heps : singleUnitNet.mseThreshold l₀ = 1 / 2 := by dsimp [singleUnitNet, mkUniformNet]
  have hmse :
      clusterSlotMse singleUnitNet a 0 (optNormFactor singleUnitNet a 0 q) q l₀ n₀ = 1 := by
    have hK : singleUnitNet.clusterSize l₀ = 1 := rfl
    rw [heta, clusterSlotMse_const_one_zero (rfl : singleUnitNet.numUAVs = 1), hK]; norm_num
  have hlit : literalOptGammaEta singleUnitNet a 0 q = 1 := by
    rw [literalOptGammaEta_def]
    refine le_antisymm (sup'_le _ _ fun ⟨l, n⟩ _ ↦ ?_) (hmse.symm.le.trans (le_sup'
      (fun ln ↦ clusterSlotMse singleUnitNet a 0 (optNormFactor singleUnitNet a 0 q) q ln.1 ln.2)
      (mem_univ (l₀, n₀))))
    rw [fin_eq_zero_of_eq_one (rfl : singleUnitNet.numClusters = 1) l,
      fin_eq_zero_of_eq_one (rfl : singleUnitNet.numSlots = 1) n]
    exact hmse.le
  have hopt_eq : optGammaOfNormFactor singleUnitNet a 0 q = 2 := by
    rw [optGammaOfNormFactor_def]
    refine le_antisymm (sup'_le _ _ fun ⟨l, n⟩ _ ↦ ?_) (le_trans (by rw [hmse, heps]; norm_num)
      (le_sup' (fun ln ↦ clusterSlotMse singleUnitNet a 0 (optNormFactor singleUnitNet a 0 q) q
        ln.1 ln.2 / singleUnitNet.mseThreshold ln.1) (mem_univ (l₀, n₀))))
    rw [fin_eq_zero_of_eq_one (rfl : singleUnitNet.numClusters = 1) l,
      fin_eq_zero_of_eq_one (rfl : singleUnitNet.numSlots = 1) n]
    change clusterSlotMse singleUnitNet a 0 (optNormFactor singleUnitNet a 0 q) q l₀ n₀ /
      singleUnitNet.mseThreshold l₀ ≤ 2
    rw [hmse, heps]; norm_num
  refine ⟨heta, hmse, hlit, hopt_eq, fun hfeas ↦ ?_, (optNormFactor_isOptimal_subEta singleUnitNet
    (isBinarySchedule_const_one (rfl : singleUnitNet.numClusters = 1)
      (rfl : singleUnitNet.numUAVs = 1)) (fun _ _ _ ↦ le_rfl) q).1⟩
  have hle := ((isFeasibleSubEta_iff singleUnitNet).mp hfeas).2 l₀ n₀
  rw [hmse, hlit, heps] at hle; norm_num at hle

/-! ### Erratum 7: `C_{l,m}[n]`, `\eqref{Cons:target MSE-QS}`, and `\eqref{Cons:target MSE SCA}` -/

/-- Concrete `1`-UAV, `1`-cluster, `1`-slot network with `K_0 = 2`, `ε_0 = 3/4 < 1`. -/
noncomputable def subQScaleNet : AirCompNetwork :=
  mkUniformNet 1 1 1 2 Nat.one_pos Nat.one_pos Nat.one_pos (by norm_num)
    (3 / 4) 1 100 (by norm_num) zero_le_one (by norm_num)

lemma subQScaleNet_paperAssumptions : SatisfiesPaperAssumptions subQScaleNet :=
  mkUniformNet_paperAssumptions le_rfl (by norm_num)

/-- Literal `C_{l,m}[n]` (Section III.D) using total `K = ∑ l', K_{l'}` instead of `K_l`. -/
noncomputable def literalCTerm (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  if a l m n = 1 then
    (∑ l' : Fin P.numClusters, (P.clusterSize l' : ℝ)) + eta l m n ^ 2 * P.noiseVar
  else 0

lemma literalCTerm_def (P : AirCompNetwork)
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    literalCTerm P a eta l m n = if a l m n = 1 then
      (∑ l' : Fin P.numClusters, (P.clusterSize l' : ℝ)) + eta l m n ^ 2 * P.noiseVar
    else 0 := by rfl

/-- Counterexample to `\eqref{Cons:target MSE-QS}` and `\eqref{Cons:target MSE SCA}` omitting
`K_l^2`: on `subQScaleNet` (`K_0 = 2, ε_0 = 3/4`), `(a = 1, p = 0, η = 0, Γ = 1)` is feasible for
`\eqref{Subproblem:Q original}`, whereas `gHatTerm + cTerm - fTermLowerBound ≤ ε_0 * Γ` fails
(`2 ≤ 3/4` false). -/
theorem erratum7_subQ_missing_K_sq :
    let l₀ : Fin subQScaleNet.numClusters := ⟨0, subQScaleNet.numClusters_pos⟩
    let m₀ : Fin subQScaleNet.numUAVs := ⟨0, subQScaleNet.numUAVs_pos⟩
    let n₀ : Fin subQScaleNet.numSlots := ⟨0, subQScaleNet.numSlots_pos⟩
    let a : Fin subQScaleNet.numClusters → Fin subQScaleNet.numUAVs →
      Fin subQScaleNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let q := spacedHoverTrajectory subQScaleNet subQScaleNet.minSep
    let s := uavDistSq subQScaleNet q
    IsFeasibleSubQ subQScaleNet a 0 0 1 q ∧ IsFeasibleSubQSCA subQScaleNet a 0 0 q 1 q s ∧
      gHatTerm subQScaleNet 0 0 s l₀ m₀ n₀ + cTerm subQScaleNet 0 l₀ m₀ n₀ -
        fTerm subQScaleNet 0 0 q l₀ m₀ n₀ = 2 ∧
      gHatTerm subQScaleNet 0 0 s l₀ m₀ n₀ + cTerm subQScaleNet 0 l₀ m₀ n₀ -
        fTermLowerBound subQScaleNet 0 0 q q l₀ m₀ n₀ = 2 ∧
      ¬ (gHatTerm subQScaleNet 0 0 s l₀ m₀ n₀ + cTerm subQScaleNet 0 l₀ m₀ n₀ -
          fTermLowerBound subQScaleNet 0 0 q q l₀ m₀ n₀ ≤ subQScaleNet.mseThreshold l₀ * 1) := by
  intro l₀ m₀ n₀ a q s
  have hQ : IsFeasibleSubQ subQScaleNet a 0 0 1 q := by
    rw [isFeasibleSubQ_iff]
    refine ⟨spacedHoverTrajectory_isFeasible subQScaleNet le_rfl, fun l n ↦ ?_⟩
    have hK : subQScaleNet.clusterSize l = 2 := rfl
    have heps : subQScaleNet.mseThreshold l = 3 / 4 := by dsimp [subQScaleNet, mkUniformNet]
    rw [clusterSlotMse_const_one_zero (rfl : subQScaleNet.numUAVs = 1), hK, heps]; norm_num
  have hSCA : IsFeasibleSubQSCA subQScaleNet a 0 0 q 1 q s :=
    feasibleSubQ_self_to_feasibleSubQSCA subQScaleNet
      (isBinarySchedule_const_one (rfl : subQScaleNet.numClusters = 1)
        (rfl : subQScaleNet.numUAVs = 1)) (fun _ _ _ ↦ le_rfl) hQ
  have hg : gHatTerm subQScaleNet 0 0 s l₀ m₀ n₀ = 0 := by rw [gHatTerm_def]; simp
  have hc : cTerm subQScaleNet 0 l₀ m₀ n₀ = 2 := by
    rw [cTerm_def]; have hK : (subQScaleNet.clusterSize l₀ : ℝ) = 2 := rfl; simp [hK]
  have hf : fTerm subQScaleNet 0 0 q l₀ m₀ n₀ = 0 := by rw [fTerm_def]; simp
  have hflb : fTermLowerBound subQScaleNet 0 0 q q l₀ m₀ n₀ = 0 := by
    rw [fTermLowerBound_self, hf]
  have heps0 : subQScaleNet.mseThreshold l₀ = 3 / 4 := by dsimp [subQScaleNet, mkUniformNet]
  refine ⟨hQ, hSCA, by linarith, by linarith, fun h ↦ ?_⟩
  rw [hg, hc, hflb, heps0] at h; norm_num at h

/-- Counterexample to `C_{l,m}[n]` using total `K` instead of `K_l`: on `twoClusterNet`
(`L = 2, K_l ≡ 1`), `K_0^2 * alignedSlotMse = 1`, whereas `gTerm + literalCTerm - fTerm = 2 ≠ 1`.
-/
theorem erratum7_cTerm_total_K :
    let l₀ : Fin twoClusterNet.numClusters := ⟨0, twoClusterNet.numClusters_pos⟩
    let m₀ : Fin twoClusterNet.numUAVs := ⟨0, twoClusterNet.numUAVs_pos⟩
    let n₀ : Fin twoClusterNet.numSlots := ⟨0, twoClusterNet.numSlots_pos⟩
    let a : Fin twoClusterNet.numClusters → Fin twoClusterNet.numUAVs →
      Fin twoClusterNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let q := spacedHoverTrajectory twoClusterNet twoClusterNet.minSep
    (twoClusterNet.clusterSize l₀ : ℝ) ^ 2 * alignedSlotMse twoClusterNet 0 0 q l₀ m₀ n₀ = 1 ∧
      gTerm twoClusterNet 0 0 q l₀ m₀ n₀ + literalCTerm twoClusterNet a 0 l₀ m₀ n₀ -
        fTerm twoClusterNet 0 0 q l₀ m₀ n₀ = 2 ∧
      (twoClusterNet.clusterSize l₀ : ℝ) ^ 2 * alignedSlotMse twoClusterNet 0 0 q l₀ m₀ n₀ ≠
        gTerm twoClusterNet 0 0 q l₀ m₀ n₀ + literalCTerm twoClusterNet a 0 l₀ m₀ n₀ -
          fTerm twoClusterNet 0 0 q l₀ m₀ n₀ := by
  intro l₀ m₀ n₀ a q
  have hlhs : (twoClusterNet.clusterSize l₀ : ℝ) ^ 2 *
      alignedSlotMse twoClusterNet 0 0 q l₀ m₀ n₀ = 1 := by
    have hK : twoClusterNet.clusterSize l₀ = 1 := rfl
    rw [alignedSlotMse_zero_zero, hK]; norm_num
  have hrhs : gTerm twoClusterNet 0 0 q l₀ m₀ n₀ + literalCTerm twoClusterNet a 0 l₀ m₀ n₀ -
      fTerm twoClusterNet 0 0 q l₀ m₀ n₀ = 2 := by
    rw [gTerm_def, literalCTerm_def, fTerm_def, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, add_zero, sub_zero, sum_fin_two (rfl : twoClusterNet.numClusters = 2)]
    have hK : ∀ l, twoClusterNet.clusterSize l = 1 := fun _ ↦ rfl
    simp_rw [hK]; norm_num
  exact ⟨hlhs, hrhs, fun h ↦ by rw [hlhs, hrhs] at h; norm_num at h⟩

/-! ### Erratum 8: Unsquared `d_min` in `\eqref{Cons:Q collision SCA}` -/

/-- Concrete `2`-UAV, `2`-cluster, `1`-slot network (`M = 2 ≤ 2 = L`, `d_min = 100`). -/
noncomputable def twoUavCollisionNet : AirCompNetwork :=
  mkUniformNet 2 2 1 1 (by norm_num) (by norm_num) Nat.one_pos Nat.one_pos
    (1 / 4) 1 100 (by norm_num) zero_le_one (by norm_num)

lemma twoUavCollisionNet_paperAssumptions : SatisfiesPaperAssumptions twoUavCollisionNet :=
  mkUniformNet_paperAssumptions le_rfl (by norm_num)

/-- Counterexample to `\eqref{Cons:Q collision SCA}` using unsquared `d_min`: placing the two UAVs
`10` m apart gives `collisionLowerBound = 100 ≥ 100 = d_min` while true separation is
`10 < 100 = d_min` (`¬ IsFeasibleTrajectory`). -/
theorem erratum8_collision_unsquared_dmin :
    let m₀ : Fin twoUavCollisionNet.numUAVs := ⟨0, twoUavCollisionNet.numUAVs_pos⟩
    let m₁ : Fin twoUavCollisionNet.numUAVs :=
      ⟨1, by dsimp [twoUavCollisionNet, mkUniformNet]; norm_num⟩
    let n₀ : Fin twoUavCollisionNet.numSlots := ⟨0, twoUavCollisionNet.numSlots_pos⟩
    let qRef : Fin twoUavCollisionNet.numUAVs → Fin (twoUavCollisionNet.numSlots + 1) →
      EuclideanSpace ℝ (Fin 2) := fun m _ ↦ if m.1 = 0 then 0 else !₂[(10 : ℝ), 0]
    let q := qRef
    (∀ m i, m ≠ i → ∀ n, twoUavCollisionNet.minSep ≤
        collisionLowerBound twoUavCollisionNet qRef q m i n) ∧
      ‖q m₀ (slotIdx twoUavCollisionNet n₀) - q m₁ (slotIdx twoUavCollisionNet n₀)‖ = 10 ∧
      ‖q m₀ (slotIdx twoUavCollisionNet n₀) - q m₁ (slotIdx twoUavCollisionNet n₀)‖ <
        twoUavCollisionNet.minSep ∧ ¬ IsFeasibleTrajectory twoUavCollisionNet q := by
  intro m₀ m₁ n₀ qRef q
  have hnorm_sq : ‖(!₂[(10 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 100 := by
    rw [norm_sq_vec2_x0]; norm_num
  have hnorm : ‖(!₂[(10 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 10 := by
    rw [norm_vec2_x0]; norm_num
  have hd : twoUavCollisionNet.minSep = 100 := rfl
  have hlb : ∀ m i, m ≠ i → ∀ n, twoUavCollisionNet.minSep ≤
      collisionLowerBound twoUavCollisionNet qRef q m i n := by
    intro m i hne n
    change twoUavCollisionNet.minSep ≤ collisionLowerBound twoUavCollisionNet qRef qRef m i n
    rw [collisionLowerBound_self, hd]
    have hm : m.1 < 2 := m.2
    have hi : i.1 < 2 := i.2
    rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm0 | hm1 <;>
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
    · exact absurd (Fin.ext (hm0.trans hi0.symm)) hne
    · simp only [qRef, slotIdx_apply, hm0, hi1, ↓reduceIte, Nat.one_ne_zero, zero_sub, norm_neg]
      rw [hnorm_sq]
    · simp only [qRef, slotIdx_apply, hm1, hi0, ↓reduceIte, Nat.one_ne_zero, sub_zero]
      rw [hnorm_sq]
    · exact absurd (Fin.ext (hm1.trans hi1.symm)) hne
  have hdist : ‖q m₀ (slotIdx twoUavCollisionNet n₀) -
      q m₁ (slotIdx twoUavCollisionNet n₀)‖ = 10 := by
    simpa [q, qRef, m₀, m₁] using hnorm
  refine ⟨hlb, hdist, by rw [hd]; linarith, fun htraj ↦ ?_⟩
  have hne : m₀ ≠ m₁ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [m₀, m₁] at this; omega
  have hsep := ((isFeasibleTrajectory_iff twoUavCollisionNet).mp htraj).2.2 m₀ m₁ hne n₀
  rw [hd] at hsep; linarith

/-! ### Erratum 9: Algorithm 3 bisection premature stop & power initialization `P_k / D` -/

/-- Literal one-step update of Algorithm 3 (`\ref{Algo:main}`): sets `d = (l + u + 1) / 2` and
returns `(d, u)` if `P_test d` holds, else `(l, d)`. -/
def paperBisectionStep (P_test : ℕ → Bool) (lu : ℕ × ℕ) : ℕ × ℕ :=
  let d := (lu.1 + lu.2 + 1) / 2
  if P_test d then (d, lu.2) else (lu.1, d)

lemma paperBisectionStep_def (P_test : ℕ → Bool) (lu : ℕ × ℕ) :
    paperBisectionStep P_test lu =
      let d := (lu.1 + lu.2 + 1) / 2
      if P_test d then (d, lu.2) else (lu.1, d) := by rfl

/-- Literal equal-power initialization `p_k[n] = P_k / D` by task target `D` instead of slot count
`N` (Section III.E). -/
noncomputable def initEqualPowerByTask (P : AirCompNetwork) (D : ℕ)
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l)) (_n : Fin P.numSlots) : ℝ :=
  P.powerBudget l k / (D : ℝ)

lemma initEqualPowerByTask_def (P : AirCompNetwork) (D : ℕ) :
    initEqualPowerByTask P D = fun l k _ ↦ P.powerBudget l k / (D : ℝ) := by rfl

/-- Concrete `1`-UAV, `1`-cluster, `2`-slot network with `P_k = 1`, `K_0 = 2`, `ε_0 = 3/4 < 1`. -/
noncomputable def twoSlotPosPowerNet : AirCompNetwork :=
  mkUniformNet 1 1 2 2 Nat.one_pos Nat.one_pos (by norm_num) (by norm_num)
    (3 / 4) 1 100 (by norm_num) zero_le_one (by norm_num)

lemma twoSlotPosPowerNet_paperAssumptions : SatisfiesPaperAssumptions twoSlotPosPowerNet :=
  mkUniformNet_paperAssumptions le_rfl (by norm_num)

/-- For any `l, u : ℕ` with `2 ≤ u - l` and feasible midpoint `P_test ((l + u + 1) / 2) = true`,
`paperBisectionStep` sets `D_min' = (l + u + 1) / 2 < u`, never testing `u`. -/
theorem erratum9_bisection_midpoint_lt_upper {l u : ℕ} (hgap : 2 ≤ u - l)
    (P_test : ℕ → Bool) (ht : P_test ((l + u + 1) / 2) = true) :
    (paperBisectionStep P_test (l, u)).1 < u ∧ (l + u + 1) / 2 < u := by
  rw [paperBisectionStep_def]; simp [ht]; omega

/-- Counterexample to Algorithm 3 (`\ref{Algo:main}`) termination at `D_max`: on
`twoSlotPosPowerNet` (`N = 2`), `D = 2` is feasible (`gammaOpt ≤ 1`), yet starting at `(0, 2)`,
step 1 lands on `(1, 2)`, hits `D_max - D_min ≤ 1`, and stops at `1 < 2`. -/
theorem erratum9_bisection_premature_stop :
    let aMax : Fin twoSlotPosPowerNet.numClusters → Fin twoSlotPosPowerNet.numUAVs →
      Fin twoSlotPosPowerNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let q := spacedHoverTrajectory twoSlotPosPowerNet twoSlotPosPowerNet.minSep
    let P_test : ℕ → Bool := fun d ↦ decide (d ≤ 2)
    IsFeasibleP twoSlotPosPowerNet aMax 0 0 q ∧ MeetsMinTasks twoSlotPosPowerNet aMax 2 ∧
      (∀ d : ℕ, d ≤ 2 → gammaOpt twoSlotPosPowerNet d ≤ 1) ∧
      paperBisectionStep P_test (0, 2) = (1, 2) ∧
      (paperBisectionStep P_test (0, 2)).2 - (paperBisectionStep P_test (0, 2)).1 ≤ 1 ∧
      (paperBisectionStep P_test (0, 2)).1 < 2 := by
  intro aMax q P_test
  have hP : IsFeasibleP twoSlotPosPowerNet aMax 0 0 q := by
    rw [isFeasibleP_iff]
    refine ⟨fun l n ↦ ?_, withinPowerBudget_zero _,
      spacedHoverTrajectory_isFeasible _ le_rfl,
      (isNonnegNormFactor_iff _).mpr fun _ _ _ ↦ le_rfl,
      isBinarySchedule_const_one (rfl : twoSlotPosPowerNet.numClusters = 1)
        (rfl : twoSlotPosPowerNet.numUAVs = 1)⟩
    have hK : twoSlotPosPowerNet.clusterSize l = 2 := rfl
    have heps : twoSlotPosPowerNet.mseThreshold l = 3 / 4 := by
      dsimp [twoSlotPosPowerNet, mkUniformNet]
    rw [clusterSlotMse_const_one_zero (rfl : twoSlotPosPowerNet.numUAVs = 1), hK, heps]; norm_num
  have hmin2 : MeetsMinTasks twoSlotPosPowerNet aMax 2 := (meetsMinTasks_iff _).mpr fun l ↦ by
    simp_rw [sum_fin_one (rfl : twoSlotPosPowerNet.numUAVs = 1),
      sum_fin_two (rfl : twoSlotPosPowerNet.numSlots = 2)]; norm_num [aMax]
  have hstep : paperBisectionStep P_test (0, 2) = (1, 2) := by
    rw [paperBisectionStep_def]; simp [P_test]
  refine ⟨hP, hmin2, fun d hd ↦ gammaOpt_le_one_of_feasibleP twoSlotPosPowerNet hP
      ((meetsMinTasks_iff _).mpr fun l ↦
        le_trans (by exact_mod_cast hd) ((meetsMinTasks_iff _).mp hmin2 l)),
    hstep, by rw [hstep]; norm_num, by rw [hstep]; norm_num⟩

/-- General budget-violation theorem for `initEqualPowerByTask`: whenever `0 < D < P.numSlots`
and some device has `0 < P.powerBudget l₀ k₀`, `p_k[n] = P_k / D` violates `WithinPowerBudget`.
-/
theorem erratum9_power_init_exceeds_budget_of_lt (P : AirCompNetwork) {D : ℕ}
    (hD_pos : 0 < D) (hD_lt : D < P.numSlots)
    {l₀ : Fin P.numClusters} {k₀ : Fin (P.clusterSize l₀)} (hP : 0 < P.powerBudget l₀ k₀) :
    ¬ WithinPowerBudget P (initEqualPowerByTask P D) := by
  intro hwb
  have hle := ((withinPowerBudget_iff P).mp hwb).2 l₀ k₀
  rw [initEqualPowerByTask_def] at hle; simp only [sum_const, card_fin, nsmul_eq_mul] at hle
  have hD_pos_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hmul := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hD_lt) (div_pos hP hD_pos_r)
  rw [mul_div_cancel₀ _ hD_pos_r.ne'] at hmul; linarith

/-- Concrete counterexample to `p_k[n] = P_k / D`: on `twoSlotPosPowerNet` (`N = 2`, `P_k = 1`),
initializing at `D = 1` gives total transmit power `2 > 1` (`¬ WithinPowerBudget`). -/
theorem erratum9_power_init_exceeds_budget :
    let l₀ : Fin twoSlotPosPowerNet.numClusters := ⟨0, twoSlotPosPowerNet.numClusters_pos⟩
    let k₀ : Fin (twoSlotPosPowerNet.clusterSize l₀) := ⟨0, twoSlotPosPowerNet.clusterSize_pos l₀⟩
    (∑ n : Fin twoSlotPosPowerNet.numSlots,
      initEqualPowerByTask twoSlotPosPowerNet 1 l₀ k₀ n) = 2 ∧
      ¬ WithinPowerBudget twoSlotPosPowerNet (initEqualPowerByTask twoSlotPosPowerNet 1) := by
  intro l₀ k₀
  have hsum : (∑ n : Fin twoSlotPosPowerNet.numSlots,
      initEqualPowerByTask twoSlotPosPowerNet 1 l₀ k₀ n) = 2 := by
    rw [sum_fin_two (rfl : twoSlotPosPowerNet.numSlots = 2), initEqualPowerByTask_def]
    have hP : twoSlotPosPowerNet.powerBudget l₀ k₀ = 1 := rfl
    dsimp only; rw [hP]; norm_num
  exact ⟨hsum, erratum9_power_init_exceeds_budget_of_lt twoSlotPosPowerNet Nat.one_pos
    (by dsimp [twoSlotPosPowerNet, mkUniformNet]; norm_num) (l₀ := l₀) (k₀ := k₀)
    (by dsimp [twoSlotPosPowerNet, mkUniformNet]; norm_num)⟩

/-! ### Erratum 10: Unbound index and factored sum in `\eqref{Geq:F}` -/

/-- Concrete `1`-UAV, `1`-cluster, `1`-slot, `2`-device network (`H = 1`, `γ = 4`, `β₀ = 1`,
`ε₀ = 1/2 < 1`, devices at `w₀ = (0, 0)` and `w₁ = (1, 0)`). -/
noncomputable def fTermNet : AirCompNetwork where
  numUAVs := 1
  numClusters := 1
  numSlots := 1
  clusterSize := fun _ ↦ 2
  numUAVs_pos := Nat.one_pos
  numClusters_pos := Nat.one_pos
  numSlots_pos := Nat.one_pos
  clusterSize_pos := fun _ ↦ by norm_num
  altitude := 1
  altitude_pos := by norm_num
  pathLossExp := 4
  pathLossExp_ge_two := by norm_num
  refChannelGain := 1
  refChannelGain_pos := by norm_num
  noiseVar := 1
  noiseVar_pos := by norm_num
  missionDuration := 10
  missionDuration_pos := by norm_num
  mseThreshold := fun _ ↦ 1 / 2
  mseThreshold_pos := fun _ ↦ by norm_num
  powerBudget := fun _ _ ↦ 1
  powerBudget_nonneg := fun _ _ ↦ zero_le_one
  maxSpeed := 30
  maxSpeed_nonneg := by norm_num
  minSep := 0
  minSep_nonneg := le_rfl
  devicePos := fun _ k ↦ if k.1 = 0 then 0 else !₂[(1 : ℝ), 0]
  phaseShift := fun _ _ _ _ ↦ 0

lemma fTermNet_paperAssumptions : SatisfiesPaperAssumptions fTermNet :=
  (satisfiesPaperAssumptions_def _).mpr ⟨le_rfl, fun _ ↦ by dsimp [fTermNet]; norm_num⟩

/-- Summed derivative coefficient `∑_{k ∈ K_l} d_k` appearing in `\eqref{Geq:F}`
(`multiUAV_draft.tex:731-732`). -/
noncomputable def literalFTermGradSum (P : AirCompNetwork)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  ∑ k : Fin (P.clusterSize l),
    -(eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
      (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4)))

lemma literalFTermGradSum_def (P : AirCompNetwork)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    literalFTermGradSum P p eta qRef l m n =
      ∑ k : Fin (P.clusterSize l),
        -(eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
          (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4))) := by rfl

/-- Literal reading A of `\eqref{Geq:F}` (`multiUAV_draft.tex:725-732`) evaluating the
unquantified difference at a fixed device `k₀`. -/
noncomputable def literalFTermLowerBoundAt (P : AirCompNetwork)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k₀ : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  fTerm P p eta qRef l m n +
    literalFTermGradSum P p eta qRef l m n *
      (uavDistSq P q l k₀ m n - uavDistSq P qRef l k₀ m n)

lemma literalFTermLowerBoundAt_def (P : AirCompNetwork)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k₀ : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    literalFTermLowerBoundAt P p eta qRef q l k₀ m n =
      fTerm P p eta qRef l m n +
        literalFTermGradSum P p eta qRef l m n *
          (uavDistSq P q l k₀ m n - uavDistSq P qRef l k₀ m n) := by rfl

/-- Literal reading B of `\eqref{Geq:F}` (`multiUAV_draft.tex:725-732`) multiplying the summed
derivative factor by the sum of all squared-distance differences. -/
noncomputable def literalFTermLowerBoundSum (P : AirCompNetwork)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  fTerm P p eta qRef l m n +
    literalFTermGradSum P p eta qRef l m n *
      ∑ k : Fin (P.clusterSize l), (uavDistSq P q l k m n - uavDistSq P qRef l k m n)

lemma literalFTermLowerBoundSum_def (P : AirCompNetwork)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    literalFTermLowerBoundSum P p eta qRef q l m n =
      fTerm P p eta qRef l m n +
        literalFTermGradSum P p eta qRef l m n *
          ∑ k : Fin (P.clusterSize l), (uavDistSq P q l k m n - uavDistSq P qRef l k m n) := by
  rfl

/-- Counterexample to `\eqref{Geq:F}` (`multiUAV_draft.tex:724-733`): on `fTermNet`, `fTerm = 1`
and repaired `fTermLowerBound = 1 ≤ 1`, whereas both factored literal forms evaluate to `3 > 1`. -/
theorem erratum10_fTerm_factored_sum_false :
    let l₀ : Fin fTermNet.numClusters := ⟨0, fTermNet.numClusters_pos⟩
    let k₀ : Fin (fTermNet.clusterSize l₀) := ⟨0, fTermNet.clusterSize_pos l₀⟩
    let m₀ : Fin fTermNet.numUAVs := ⟨0, fTermNet.numUAVs_pos⟩
    let n₀ : Fin fTermNet.numSlots := ⟨0, fTermNet.numSlots_pos⟩
    let p : (l : Fin fTermNet.numClusters) → Fin (fTermNet.clusterSize l) →
      Fin fTermNet.numSlots → ℝ := fun _ k _ ↦ if k.1 = 0 then 0 else 1
    let eta : Fin fTermNet.numClusters → Fin fTermNet.numUAVs →
      Fin fTermNet.numSlots → ℝ := fun _ _ _ ↦ 1
    let qRef : Fin fTermNet.numUAVs → Fin (fTermNet.numSlots + 1) →
      EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[(2 : ℝ), 0]
    let q : Fin fTermNet.numUAVs → Fin (fTermNet.numSlots + 1) →
      EuclideanSpace ℝ (Fin 2) := 0
    fTerm fTermNet p eta q l₀ m₀ n₀ = 1 ∧
      fTermLowerBound fTermNet p eta qRef q l₀ m₀ n₀ = 1 ∧
      literalFTermLowerBoundAt fTermNet p eta qRef q l₀ k₀ m₀ n₀ = 3 ∧
      literalFTermLowerBoundSum fTermNet p eta qRef q l₀ m₀ n₀ = 3 ∧
      fTerm fTermNet p eta q l₀ m₀ n₀ <
        literalFTermLowerBoundAt fTermNet p eta qRef q l₀ k₀ m₀ n₀ ∧
      fTerm fTermNet p eta q l₀ m₀ n₀ <
        literalFTermLowerBoundSum fTermNet p eta qRef q l₀ m₀ n₀ := by
  intro l₀ k₀ m₀ n₀ p eta qRef q
  have hK : fTermNet.clusterSize l₀ = 2 := rfl
  have hk₁ : (1 : ℕ) < fTermNet.clusterSize l₀ := by rw [hK]; norm_num
  let k₁ : Fin (fTermNet.clusterSize l₀) := ⟨1, hk₁⟩
  have hd_ref0 : uavDistSq fTermNet qRef l₀ k₀ m₀ n₀ = 4 := by
    rw [uavDistSq_def]; dsimp [qRef, fTermNet, k₀]
    rw [sub_zero, norm_sq_vec2_x0]; norm_num
  have hd_ref1 : uavDistSq fTermNet qRef l₀ k₁ m₀ n₀ = 1 := by
    rw [uavDistSq_def]; dsimp [qRef, fTermNet, k₁]
    have hdiff : !₂[(2 : ℝ), 0] - !₂[(1 : ℝ), 0] = !₂[(1 : ℝ), 0] := by
      ext j; fin_cases j <;> norm_num
    rw [hdiff, norm_sq_vec2_x0]; norm_num
  have hd_q0 : uavDistSq fTermNet q l₀ k₀ m₀ n₀ = 0 := by
    rw [uavDistSq_def]
    change ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 = 0
    simp
  have hd_q1 : uavDistSq fTermNet q l₀ k₁ m₀ n₀ = 1 := by
    rw [uavDistSq_def]
    change ‖(0 : EuclideanSpace ℝ (Fin 2)) - !₂[(1 : ℝ), 0]‖ ^ 2 = 1
    rw [zero_sub, norm_neg, norm_sq_vec2_x0]; norm_num
  have hpow1 : ((1 : ℝ) + 1) ^ (-(4 : ℝ) / 4) = 1 / 2 := by
    norm_num [Real.rpow_neg_one]
  have hf_ref : fTerm fTermNet p eta qRef l₀ m₀ n₀ = 1 := by
    rw [fTerm_def, sum_fin_two hK]
    change 2 * eta l₀ m₀ n₀ * (Real.sqrt (fTermNet.refChannelGain * p l₀ k₀ n₀) *
        (fTermNet.altitude ^ 2 + uavDistSq fTermNet qRef l₀ k₀ m₀ n₀) ^
          (-fTermNet.pathLossExp / 4) +
      Real.sqrt (fTermNet.refChannelGain * p l₀ k₁ n₀) *
        (fTermNet.altitude ^ 2 + uavDistSq fTermNet qRef l₀ k₁ m₀ n₀) ^
          (-fTermNet.pathLossExp / 4)) = 1
    have hH : fTermNet.altitude = 1 := rfl
    have hg : fTermNet.pathLossExp = 4 := rfl
    have hb : fTermNet.refChannelGain = 1 := rfl
    have hp0 : p l₀ k₀ n₀ = 0 := rfl
    have hp1 : p l₀ k₁ n₀ = 1 := rfl
    have he1 : eta l₀ m₀ n₀ = 1 := rfl
    rw [hH, hg, hb, hp0, hp1, he1, hd_ref1]
    norm_num [hpow1]
  have hf_q : fTerm fTermNet p eta q l₀ m₀ n₀ = 1 := by
    rw [fTerm_def, sum_fin_two hK]
    change 2 * eta l₀ m₀ n₀ * (Real.sqrt (fTermNet.refChannelGain * p l₀ k₀ n₀) *
        (fTermNet.altitude ^ 2 + uavDistSq fTermNet q l₀ k₀ m₀ n₀) ^
          (-fTermNet.pathLossExp / 4) +
      Real.sqrt (fTermNet.refChannelGain * p l₀ k₁ n₀) *
        (fTermNet.altitude ^ 2 + uavDistSq fTermNet q l₀ k₁ m₀ n₀) ^
          (-fTermNet.pathLossExp / 4)) = 1
    have hH : fTermNet.altitude = 1 := rfl
    have hg : fTermNet.pathLossExp = 4 := rfl
    have hb : fTermNet.refChannelGain = 1 := rfl
    have hp0 : p l₀ k₀ n₀ = 0 := rfl
    have hp1 : p l₀ k₁ n₀ = 1 := rfl
    have he1 : eta l₀ m₀ n₀ = 1 := rfl
    rw [hH, hg, hb, hp0, hp1, he1, hd_q1]
    norm_num [hpow1]
  have hflb : fTermLowerBound fTermNet p eta qRef q l₀ m₀ n₀ = 1 := by
    rw [fTermLowerBound_def, hf_ref, sum_fin_two hK]
    change 1 - ((eta l₀ m₀ n₀ * fTermNet.pathLossExp *
          Real.sqrt (p l₀ k₀ n₀ * fTermNet.refChannelGain) /
          (2 * (fTermNet.altitude ^ 2 + uavDistSq fTermNet qRef l₀ k₀ m₀ n₀) ^
            ((fTermNet.pathLossExp + 4) / 4))) *
          (uavDistSq fTermNet q l₀ k₀ m₀ n₀ - uavDistSq fTermNet qRef l₀ k₀ m₀ n₀) +
        (eta l₀ m₀ n₀ * fTermNet.pathLossExp *
          Real.sqrt (p l₀ k₁ n₀ * fTermNet.refChannelGain) /
          (2 * (fTermNet.altitude ^ 2 + uavDistSq fTermNet qRef l₀ k₁ m₀ n₀) ^
            ((fTermNet.pathLossExp + 4) / 4))) *
          (uavDistSq fTermNet q l₀ k₁ m₀ n₀ - uavDistSq fTermNet qRef l₀ k₁ m₀ n₀)) = 1
    have hp0 : p l₀ k₀ n₀ = 0 := rfl
    rw [hp0, hd_ref1, hd_q1]; norm_num
  have hgsum : literalFTermGradSum fTermNet p eta qRef l₀ m₀ n₀ = -(1 : ℝ) / 2 := by
    rw [literalFTermGradSum_def, sum_fin_two hK]
    change -(eta l₀ m₀ n₀ * fTermNet.pathLossExp *
          Real.sqrt (p l₀ k₀ n₀ * fTermNet.refChannelGain) /
          (2 * (fTermNet.altitude ^ 2 + uavDistSq fTermNet qRef l₀ k₀ m₀ n₀) ^
            ((fTermNet.pathLossExp + 4) / 4))) +
        -(eta l₀ m₀ n₀ * fTermNet.pathLossExp *
          Real.sqrt (p l₀ k₁ n₀ * fTermNet.refChannelGain) /
          (2 * (fTermNet.altitude ^ 2 + uavDistSq fTermNet qRef l₀ k₁ m₀ n₀) ^
            ((fTermNet.pathLossExp + 4) / 4))) = -(1 : ℝ) / 2
    have hH : fTermNet.altitude = 1 := rfl
    have hg : fTermNet.pathLossExp = 4 := rfl
    have hb : fTermNet.refChannelGain = 1 := rfl
    have hp0 : p l₀ k₀ n₀ = 0 := rfl
    have hp1 : p l₀ k₁ n₀ = 1 := rfl
    have he1 : eta l₀ m₀ n₀ = 1 := rfl
    rw [hH, hg, hb, hp0, hp1, he1, hd_ref1]
    norm_num
  have hlitA : literalFTermLowerBoundAt fTermNet p eta qRef q l₀ k₀ m₀ n₀ = 3 := by
    rw [literalFTermLowerBoundAt_def, hf_ref, hgsum, hd_q0, hd_ref0]; norm_num
  have hlitB : literalFTermLowerBoundSum fTermNet p eta qRef q l₀ m₀ n₀ = 3 := by
    rw [literalFTermLowerBoundSum_def, hf_ref, hgsum, sum_fin_two hK]
    change 1 + -(1 : ℝ) / 2 *
        ((uavDistSq fTermNet q l₀ k₀ m₀ n₀ - uavDistSq fTermNet qRef l₀ k₀ m₀ n₀) +
         (uavDistSq fTermNet q l₀ k₁ m₀ n₀ - uavDistSq fTermNet qRef l₀ k₁ m₀ n₀)) = 3
    rw [hd_q0, hd_ref0, hd_q1, hd_ref1]; norm_num
  exact ⟨hf_q, hflb, hlitA, hlitB, by linarith, by linarith⟩

end Papers.arxiv_2210_10963
