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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transmit Power and Normalizing Factor Optimization

Formalization of Sections III.B–III.C (`Subproblem:P solved` through `eta remark`) of
`multiUAV_draft.tex` (`arXiv:2210.10963v1`).

## Main declarations

- `activePair`, `powerTheta`, `powerPhi`, `powerMseLHS`, `powerMseLHS_eq`,
  `mseConstraint_iff_activePairs`, `IsFeasibleSubP`: Active-pair reformulation of the transmit
  power subproblem (`\eqref{Subproblem:P solved}`, `\eqref{Cons:target MSE-P}`).
- `convexOn_powerMseLHS`, `convex_feasibleSubP`, `amplitudeMse`, `convexOn_amplitudeMse`:
  Convexity in transmit powers `p` and quadratic convexity in signal amplitudes `u = √p`.
- `zeroUnscheduledPower`, `zeroUnscheduledPower_withinBudget`, `alignedSlotMse_zeroUnscheduled_le`,
  `alignedSlotMse_zeroUnscheduled_lt`, `clusterSlotMse_zeroUnscheduled_le`,
  `feasibleSubP_zeroUnscheduled`: Unscheduled-power elimination (`Remark \ref{power remark}`).
- `IsFeasibleSubEta`, `normFactorQuadObj`, `optNormFactor`, `optGammaOfNormFactor`,
  `normFactorQuadObj_completing_square`, `optNormFactor_minimizes_quad`,
  `optNormFactor_isOptimal_subEta`: Normalizing-factor subproblem and Proposition 2
  (`\eqref{Subproblem:eta original}`, `\eqref{Subproblem:eta solved}`, `\eqref{Solution:eta}`,
  `\eqref{Solution:eta-Gamma}`).
- `normFactorFormula`, `normFactorFormula_antitone`, `interferenceNoiseError_monotoneOn`,
  `misalignmentQuad_antitoneOn`: Tradeoff analysis (`Remark \ref{eta remark}`).

## Source correspondence

- `\eqref{Eq:instant MSE_A}`, `\eqref{Subproblem:P solved}`, `\eqref{Cons:target MSE-P}`:
  `activePair`, `powerTheta`, `powerPhi`, `powerMseLHS`, `mseConstraint_iff_activePairs`.
- `Remark \ref{power remark}`: `zeroUnscheduledPower` and accompanying lemmas.
- `\eqref{Subproblem:eta original}`, `\eqref{Subproblem:eta solved}`, Proposition 2
  (`\eqref{Solution:eta}`, `\eqref{Solution:eta-Gamma}`): `IsFeasibleSubEta`,
  `normFactorQuadObj`, `optNormFactor`, `optGammaOfNormFactor`,
  `optNormFactor_isOptimal_subEta`.
- `Remark \ref{eta remark}`: `normFactorFormula_antitone`, `interferenceNoiseError_monotoneOn`,
  `misalignmentQuad_antitoneOn`.

## Formalization Notes

- `\eqref{Cons:target MSE-eta}` omits `\sum_{k \in \mathcal{K}_l}` and outer brackets and has a
  spurious `K_l^2` factor on the right-hand side; `IsFeasibleSubEta` uses the consistent ratio
  bound `clusterSlotMse ≤ Γ * mseThreshold`.
- `\eqref{Solution:eta-Gamma}` omits division by `\varepsilon_l` inside the maximum and writes
  `\eta_{l,m}[n]` instead of `\eta_{l,m}^{\star}[n]`; `optGammaOfNormFactor` applies the
  corrected threshold-normalized maximum at `optNormFactor`.
-/

public section

namespace Papers.arxiv_2210_10963

open Finset

section ConvexHelpers

private lemma convexOn_sum {ι E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc
    ∑ i ∈ t, f i (a • x + b • y) ≤ ∑ i ∈ t, (a * f i x + b * f i y) :=
      Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab
    _ = a * (∑ i ∈ t, f i x) + b * (∑ i ∈ t, f i y) := by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

private lemma convexOn_sq_sub {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : E → ℝ) (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hg_smul : ∀ r x, g (r • x) = r * g x) (d : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ (g x - d) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h : g (a • x + b • y) = a * g x + b * g y := by rw [hg_add, hg_smul, hg_smul]
  dsimp only
  rw [h]
  have hd : a * g x + b * g y - d = a * (g x - d) + b * (g y - d) := by
    calc
      a * g x + b * g y - d = a * g x + b * g y - (a + b) * d := by rw [hab, one_mul]
      _ = a * (g x - d) + b * (g y - d) := by ring
  have hcomb : a * (g x - d) ^ 2 + b * (g y - d) ^ 2 =
      (a + b) * (a * (g x - d) ^ 2 + b * (g y - d) ^ 2) := by rw [hab, one_mul]
  have hsq : 0 ≤ a * b * (g x - g y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a + b) * (a * (g x - d) ^ 2 + b * (g y - d) ^ 2) -
      (a * (g x - d) + b * (g y - d)) ^ 2 = a * b * (g x - g y) ^ 2 := by ring
  simp only [smul_eq_mul]
  rw [hd]
  linarith [hcomb, hsq, hid]

end ConvexHelpers

section TransmitPowerOptimization

variable (P : AirCompNetwork)

/-- Active cluster-UAV-slot association `(l, m, n) ∈ \mathcal{A}`, i.e., `a_{l,m}[n] = 1`. -/
def activePair (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : Prop :=
  a l m n = 1

lemma activePair_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    activePair P a l m n = (a l m n = 1) := by rfl

@[simp]
lemma activePair_iff {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} :
    activePair P a l m n ↔ a l m n = 1 := by
  rw [activePair_def]

lemma IsBinarySchedule.eq_zero_of_active_ne
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {l : Fin P.numClusters} {m m' : Fin P.numUAVs} {n : Fin P.numSlots}
    (hm : activePair P a l m n) (hne : m' ≠ m) :
    a l m' n = 0 := by
  rw [isBinarySchedule_iff] at ha
  rw [activePair_iff] at hm
  rcases ha.2.2 l m' n with h0 | h1
  · exact h0
  · exfalso
    have hnonneg : ∀ u ∈ (univ : Finset (Fin P.numUAVs)), 0 ≤ a l u n := fun u _ ↦ by
      rcases ha.2.2 l u n with hu | hu <;> linarith
    have hsub : ({m, m'} : Finset (Fin P.numUAVs)) ⊆ univ := subset_univ _
    have hsum := sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hnonneg u (mem_univ u)
    rw [sum_pair hne.symm] at hsum
    linarith [ha.1 l n]

lemma clusterSlotMse_eq_aligned_of_activePair
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots}
    (hm : activePair P a l m n) :
    clusterSlotMse P a p eta q l n = alignedSlotMse P p eta q l m n := by
  rw [clusterSlotMse_def, sum_eq_single m]
  · rw [(activePair_iff P).mp hm, one_mul]
  · intro m' _ hne; rw [ha.eq_zero_of_active_ne P hm hne, zero_mul]
  · intro hmem; exact (hmem (mem_univ m)).elim

lemma clusterSlotMse_eq_zero_of_no_activePair
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {n : Fin P.numSlots}
    (hnone : ∀ m, ¬ activePair P a l m n) :
    clusterSlotMse P a p eta q l n = 0 := by
  rw [isBinarySchedule_iff] at ha
  rw [clusterSlotMse_def]
  refine sum_eq_zero fun m _ ↦ ?_
  rcases ha.2.2 l m n with h0 | h1
  · rw [h0, zero_mul]
  · exact ((hnone m) ((activePair_iff P).mpr h1)).elim

/-- Power-domain channel weight `\theta_{l,(j,i),m}[n] = \eta_{l,m}[n] |h_{i,m}[n]|`, covering both
desired intra-cluster devices (`j = l`) and interfering devices (`j ≠ l`). -/
noncomputable def powerTheta (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l j : Fin P.numClusters) (i : Fin (P.clusterSize j))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  eta l m n * ‖channelCoeff P q j i m n‖

lemma powerTheta_def (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l j : Fin P.numClusters) (i : Fin (P.clusterSize j))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    powerTheta P eta q l j i m n = eta l m n * ‖channelCoeff P q j i m n‖ := by rfl

@[simp]
lemma powerTheta_apply (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l j : Fin P.numClusters) (i : Fin (P.clusterSize j))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    powerTheta P eta q l j i m n = eta l m n * ‖channelCoeff P q j i m n‖ := by rfl

lemma powerTheta_nonneg {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} (heta : 0 ≤ eta l m n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (j : Fin P.numClusters) (i : Fin (P.clusterSize j)) :
    0 ≤ powerTheta P eta q l j i m n := by
  rw [powerTheta_def]
  exact mul_nonneg heta (norm_nonneg _)

lemma powerTheta_sq (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l j : Fin P.numClusters) (i : Fin (P.clusterSize j))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    powerTheta P eta q l j i m n ^ 2 = eta l m n ^ 2 * channelGain P q j i m n := by
  rw [powerTheta_def, mul_pow, norm_channelCoeff_sq]

/-- Scaled noise term `\phi_{l,m}[n] = \eta_{l,m}^2[n] \sigma^2` in `\eqref{Cons:target MSE-P}`.
-/
noncomputable def powerPhi (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  eta l m n ^ 2 * P.noiseVar

lemma powerPhi_def (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    powerPhi P eta l m n = eta l m n ^ 2 * P.noiseVar := by rfl

@[simp]
lemma powerPhi_apply (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    powerPhi P eta l m n = eta l m n ^ 2 * P.noiseVar := by rfl

/-- Left-hand side of the transmit-power MSE constraint `\eqref{Cons:target MSE-P}` for active
tuple `(l, m, n)`. -/
noncomputable def powerMseLHS (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ) : ℝ :=
  (∑ k : Fin (P.clusterSize l),
      (powerTheta P eta q l l k m n * Real.sqrt (p l k n) - 1) ^ 2) +
    (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
      powerTheta P eta q l j i m n ^ 2 * p j i n) +
    powerPhi P eta l m n

lemma powerMseLHS_def (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ) :
    powerMseLHS P eta q l m n p =
      (∑ k : Fin (P.clusterSize l),
          (powerTheta P eta q l l k m n * Real.sqrt (p l k n) - 1) ^ 2) +
        (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          powerTheta P eta q l j i m n ^ 2 * p j i n) +
        powerPhi P eta l m n := by rfl

@[simp]
lemma powerMseLHS_apply (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ) :
    powerMseLHS P eta q l m n p =
      (∑ k : Fin (P.clusterSize l),
          (powerTheta P eta q l l k m n * Real.sqrt (p l k n) - 1) ^ 2) +
        (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          powerTheta P eta q l j i m n ^ 2 * p j i n) +
        powerPhi P eta l m n := by rfl

theorem powerMseLHS_eq (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ) :
    powerMseLHS P eta q l m n p / (P.clusterSize l : ℝ) ^ 2 =
      alignedSlotMse P p eta q l m n := by
  rw [powerMseLHS_def, alignedSlotMse_def, interferencePower_def, powerPhi_def]
  have h1 :
      (∑ k : Fin (P.clusterSize l),
          (powerTheta P eta q l l k m n * Real.sqrt (p l k n) - 1) ^ 2) =
        ∑ k : Fin (P.clusterSize l),
          (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2 :=
    sum_congr rfl fun k _ ↦ by rw [powerTheta_def, mul_right_comm]
  have h2 :
      (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          powerTheta P eta q l j i m n ^ 2 * p j i n) =
        eta l m n ^ 2 * ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          p j i n * channelGain P q j i m n := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [powerTheta_sq]
    ring
  rw [h1, h2]
  ring

theorem mseConstraint_iff_activePairs
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
    {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    (∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l) ↔
      ∀ l m n, activePair P a l m n →
        powerMseLHS P eta q l m n p ≤ Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 := by
  have hKpos : ∀ l : Fin P.numClusters, (0 : ℝ) < (P.clusterSize l : ℝ) ^ 2 := fun l ↦
    sq_pos_of_pos (Nat.cast_pos.mpr (P.clusterSize_pos l))
  constructor
  · intro h l m n hact
    have hm := h l n
    rw [clusterSlotMse_eq_aligned_of_activePair P ha p eta q hact, ← powerMseLHS_eq] at hm
    exact (div_le_iff₀ (hKpos l)).mp hm
  · intro h l n
    by_cases hex : ∃ m, activePair P a l m n
    · obtain ⟨m, hact⟩ := hex
      rw [clusterSlotMse_eq_aligned_of_activePair P ha p eta q hact, ← powerMseLHS_eq]
      exact (div_le_iff₀ (hKpos l)).mpr (h l m n hact)
    · push Not at hex
      rw [clusterSlotMse_eq_zero_of_no_activePair P ha p eta q hex]
      exact mul_nonneg hΓ (P.mseThreshold_pos l).le

/-- Feasibility of `(Γ, p)` for the transmit-power optimization subproblem
(`\eqref{Subproblem:P solved}`). -/
def IsFeasibleSubP (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ) : Prop :=
  WithinPowerBudget P p ∧ ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l

lemma isFeasibleSubP_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ) :
    IsFeasibleSubP P a eta q Γ p =
      (WithinPowerBudget P p ∧ ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l) := by
  rfl

@[simp]
lemma isFeasibleSubP_iff {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)} {Γ : ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ} :
    IsFeasibleSubP P a eta q Γ p ↔
      WithinPowerBudget P p ∧ ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l := by
  rw [isFeasibleSubP_def]

lemma isFeasibleSubP_nonneg_gamma
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)} {Γ : ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hfeas : IsFeasibleSubP P a eta q Γ p) :
    0 ≤ Γ := by
  rw [isFeasibleSubP_iff, withinPowerBudget_iff] at hfeas
  let l₀ : Fin P.numClusters := ⟨0, P.numClusters_pos⟩
  let n₀ : Fin P.numSlots := ⟨0, P.numSlots_pos⟩
  have hnonneg : 0 ≤ clusterSlotMse P a p eta q l₀ n₀ :=
    clusterSlotMse_nonneg P
      (fun l m n ↦ (((isRelaxedSchedule_iff P).mp ha.toRelaxed).2.2 l m n).1)
      hfeas.1.1 eta q l₀ n₀
  exact nonneg_of_mul_nonneg_left (le_trans hnonneg (hfeas.2 l₀ n₀)) (P.mseThreshold_pos l₀)

theorem isFeasibleSubP_iff_activePairs
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)} {Γ : ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ} :
    IsFeasibleSubP P a eta q Γ p ↔
      WithinPowerBudget P p ∧ 0 ≤ Γ ∧
        ∀ l m n, activePair P a l m n →
          powerMseLHS P eta q l m n p ≤ Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 := by
  constructor
  · intro hfeas
    have hΓ := isFeasibleSubP_nonneg_gamma P ha hfeas
    rw [isFeasibleSubP_iff] at hfeas
    exact ⟨hfeas.1, hΓ, (mseConstraint_iff_activePairs P ha hΓ).mp hfeas.2⟩
  · rintro ⟨hp, hΓ, hact⟩
    rw [isFeasibleSubP_iff]
    exact ⟨hp, (mseConstraint_iff_activePairs P ha hΓ).mpr hact⟩

private lemma convex_nonnegPowers :
    Convex ℝ {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ |
      ∀ l k n, 0 ≤ p l k n} :=
  fun _ hx _ hy _ _ ha hb _ l k n ↦ add_nonneg (mul_nonneg ha (hx l k n)) (mul_nonneg hb (hy l k n))

private lemma convexOn_misalignmentTerm {c : ℝ} (hc : 0 ≤ c) (l : Fin P.numClusters)
    (k : Fin (P.clusterSize l)) (n : Fin P.numSlots) :
    ConvexOn ℝ {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ |
        ∀ j i t, 0 ≤ p j i t} (fun p ↦ (c * Real.sqrt (p l k n) - 1) ^ 2) := by
  refine ⟨convex_nonnegPowers P, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : 0 ≤ a * x l k n + b * y l k n :=
    add_nonneg (mul_nonneg ha (hx l k n)) (mul_nonneg hb (hy l k n))
  have hsqrt : a * Real.sqrt (x l k n) + b * Real.sqrt (y l k n) ≤
      Real.sqrt (a * x l k n + b * y l k n) :=
    Real.strictConcaveOn_sqrt.concaveOn.2 (hx l k n) (hy l k n) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * c)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsq_xy := Real.sq_sqrt hxy
  have hsq_x := Real.sq_sqrt (hx l k n)
  have hsq_y := Real.sq_sqrt (hy l k n)
  calc
    (c * Real.sqrt (a * x l k n + b * y l k n) - 1) ^ 2
        = c ^ 2 * Real.sqrt (a * x l k n + b * y l k n) ^ 2 -
            2 * c * Real.sqrt (a * x l k n + b * y l k n) + 1 := by ring
    _ = c ^ 2 * (a * x l k n + b * y l k n) -
          2 * c * Real.sqrt (a * x l k n + b * y l k n) + 1 := by rw [hsq_xy]
    _ ≤ c ^ 2 * (a * x l k n + b * y l k n) -
          2 * c * (a * Real.sqrt (x l k n) + b * Real.sqrt (y l k n)) + (a + b) := by linarith
    _ = a * (c ^ 2 * Real.sqrt (x l k n) ^ 2 - 2 * c * Real.sqrt (x l k n) + 1) +
          b * (c ^ 2 * Real.sqrt (y l k n) ^ 2 - 2 * c * Real.sqrt (y l k n) + 1) := by
      rw [hsq_x, hsq_y]; ring
    _ = a * (c * Real.sqrt (x l k n) - 1) ^ 2 + b * (c * Real.sqrt (y l k n) - 1) ^ 2 := by ring

theorem convexOn_powerMseLHS
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} (heta : 0 ≤ eta l m n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ |
        ∀ j i t, 0 ≤ p j i t} (powerMseLHS P eta q l m n) := by
  have hS := convex_nonnegPowers P
  have h1 : ConvexOn ℝ
      {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ |
        ∀ j i t, 0 ≤ p j i t}
      (fun p ↦ ∑ k : Fin (P.clusterSize l),
        (powerTheta P eta q l l k m n * Real.sqrt (p l k n) - 1) ^ 2) :=
    convexOn_sum hS fun k _ ↦
      convexOn_misalignmentTerm P (powerTheta_nonneg P heta q l k) l k n
  have h2 : ConvexOn ℝ {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ |
      ∀ j i t, 0 ≤ p j i t}
      (fun p ↦ ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
        powerTheta P eta q l j i m n ^ 2 * p j i n) := by
    refine ⟨hS, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring
  have hsum : powerMseLHS P eta q l m n =
      ((fun p ↦ ∑ k : Fin (P.clusterSize l),
          (powerTheta P eta q l l k m n * Real.sqrt (p l k n) - 1) ^ 2) +
        (fun p ↦ ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          powerTheta P eta q l j i m n ^ 2 * p j i n)) +
        (fun _ ↦ powerPhi P eta l m n) :=
    funext fun p ↦ powerMseLHS_def P eta q l m n p
  rw [hsum]
  exact (h1.add h2).add (convexOn_const _ hS)

theorem convex_feasibleSubP
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (heta : IsNonnegNormFactor P eta)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {gp : ℝ × ((l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ) |
        IsFeasibleSubP P a eta q gp.1 gp.2} := by
  rintro ⟨Γ₁, p₁⟩ h1 ⟨Γ₂, p₂⟩ h2 t₁ t₂ ht₁ ht₂ hsum
  rw [Set.mem_ofPred_eq, isFeasibleSubP_iff, withinPowerBudget_iff] at h1 h2 ⊢
  dsimp only at h1 h2
  refine ⟨⟨fun l k n ↦ add_nonneg (mul_nonneg ht₁ (h1.1.1 l k n))
      (mul_nonneg ht₂ (h2.1.1 l k n)), fun l k ↦ ?_⟩, fun l n ↦ ?_⟩
  · calc
      ∑ n : Fin P.numSlots, (t₁ • p₁ + t₂ • p₂) l k n
          = t₁ * (∑ n : Fin P.numSlots, p₁ l k n) +
              t₂ * (∑ n : Fin P.numSlots, p₂ l k n) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
      _ ≤ t₁ * P.powerBudget l k + t₂ * P.powerBudget l k :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.1.2 l k) ht₁)
          (mul_le_mul_of_nonneg_left (h2.1.2 l k) ht₂)
      _ = P.powerBudget l k := by rw [← add_mul, hsum, one_mul]
  · rw [clusterSlotMse_def]
    have hKpos : (0 : ℝ) < (P.clusterSize l : ℝ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (P.clusterSize_pos l))
    have hterm : ∀ m : Fin P.numUAVs,
        a l m n * alignedSlotMse P (t₁ • p₁ + t₂ • p₂) eta q l m n ≤
          t₁ * (a l m n * alignedSlotMse P p₁ eta q l m n) +
            t₂ * (a l m n * alignedSlotMse P p₂ eta q l m n) := by
      intro m
      rw [← powerMseLHS_eq, ← powerMseLHS_eq, ← powerMseLHS_eq]
      have hconv := (convexOn_powerMseLHS P
        (((isNonnegNormFactor_iff P).mp heta) l m n) q).2 h1.1.1 h2.1.1 ht₁ ht₂ hsum
      have ha_nonneg : 0 ≤ a l m n := (((isRelaxedSchedule_iff P).mp ha.toRelaxed).2.2 l m n).1
      have hmul := mul_le_mul_of_nonneg_left hconv (div_nonneg ha_nonneg hKpos.le)
      simp only [smul_eq_mul] at hmul ⊢
      calc
        a l m n * (powerMseLHS P eta q l m n (t₁ • p₁ + t₂ • p₂) / (P.clusterSize l : ℝ) ^ 2)
            = a l m n / (P.clusterSize l : ℝ) ^ 2 *
                powerMseLHS P eta q l m n (t₁ • p₁ + t₂ • p₂) := by ring
        _ ≤ a l m n / (P.clusterSize l : ℝ) ^ 2 *
              (t₁ * powerMseLHS P eta q l m n p₁ + t₂ * powerMseLHS P eta q l m n p₂) := hmul
        _ = t₁ * (a l m n * (powerMseLHS P eta q l m n p₁ / (P.clusterSize l : ℝ) ^ 2)) +
              t₂ * (a l m n * (powerMseLHS P eta q l m n p₂ / (P.clusterSize l : ℝ) ^ 2)) := by
            ring
    calc
      ∑ m : Fin P.numUAVs, a l m n * alignedSlotMse P (t₁ • p₁ + t₂ • p₂) eta q l m n
          ≤ ∑ m : Fin P.numUAVs, (t₁ * (a l m n * alignedSlotMse P p₁ eta q l m n) +
              t₂ * (a l m n * alignedSlotMse P p₂ eta q l m n)) := sum_le_sum fun m _ ↦ hterm m
      _ = t₁ * clusterSlotMse P a p₁ eta q l n + t₂ * clusterSlotMse P a p₂ eta q l n := by
        rw [clusterSlotMse_def, clusterSlotMse_def, sum_add_distrib, mul_sum, mul_sum]
      _ ≤ t₁ * (Γ₁ * P.mseThreshold l) + t₂ * (Γ₂ * P.mseThreshold l) :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.2 l n) ht₁)
          (mul_le_mul_of_nonneg_left (h2.2 l n) ht₂)
      _ = (t₁ • Γ₁ + t₂ • Γ₂) * P.mseThreshold l := by simp only [smul_eq_mul]; ring

/-- Amplitude-domain QCQP expression for `\eqref{Cons:target MSE-P}` in variables
`u_{l,k}[n] = \sqrt{p_{l,k}[n]}`. -/
noncomputable def amplitudeMse (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (u : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ) : ℝ :=
  (∑ k : Fin (P.clusterSize l), (powerTheta P eta q l l k m n * u l k n - 1) ^ 2) +
    (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
      (powerTheta P eta q l j i m n * u j i n) ^ 2) +
    powerPhi P eta l m n

lemma amplitudeMse_def (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (u : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ) :
    amplitudeMse P eta q l m n u =
      (∑ k : Fin (P.clusterSize l), (powerTheta P eta q l l k m n * u l k n - 1) ^ 2) +
        (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          (powerTheta P eta q l j i m n * u j i n) ^ 2) +
        powerPhi P eta l m n := by rfl

lemma amplitudeMse_sqrt_eq_powerMseLHS
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp : ∀ j i, 0 ≤ p j i n) :
    amplitudeMse P eta q l m n (fun j i t ↦ Real.sqrt (p j i t)) =
      powerMseLHS P eta q l m n p := by
  rw [amplitudeMse_def, powerMseLHS_def]
  congr 1; congr 1
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (hp j i)]

theorem convexOn_amplitudeMse (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    ConvexOn ℝ Set.univ (amplitudeMse P eta q l m n) := by
  have h1 : ConvexOn ℝ Set.univ
      (fun u : (r : Fin P.numClusters) → Fin (P.clusterSize r) → Fin P.numSlots → ℝ ↦
        ∑ k : Fin (P.clusterSize l), (powerTheta P eta q l l k m n * u l k n - 1) ^ 2) :=
    convexOn_sum convex_univ fun k _ ↦
      convexOn_sq_sub
        (fun u : (r : Fin P.numClusters) → Fin (P.clusterSize r) → Fin P.numSlots → ℝ ↦
          powerTheta P eta q l l k m n * u l k n)
        (fun u v ↦ by simp only [Pi.add_apply]; ring)
        (fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) 1
  have h2 : ConvexOn ℝ Set.univ
      (fun u : (r : Fin P.numClusters) → Fin (P.clusterSize r) → Fin P.numSlots → ℝ ↦
        ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          (powerTheta P eta q l j i m n * u j i n) ^ 2) := by
    refine convexOn_sum convex_univ fun j _ ↦ convexOn_sum convex_univ fun i _ ↦ ?_
    simpa only [sub_zero] using convexOn_sq_sub
      (fun u : (r : Fin P.numClusters) → Fin (P.clusterSize r) → Fin P.numSlots → ℝ ↦
        powerTheta P eta q l j i m n * u j i n)
      (fun u v ↦ by simp only [Pi.add_apply]; ring)
      (fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) 0
  have h3 : ConvexOn ℝ Set.univ
      (fun _ : (r : Fin P.numClusters) → Fin (P.clusterSize r) → Fin P.numSlots → ℝ ↦
        powerPhi P eta l m n) := convexOn_const _ convex_univ
  have hsum : amplitudeMse P eta q l m n =
      ((fun u ↦ ∑ k : Fin (P.clusterSize l),
          (powerTheta P eta q l l k m n * u l k n - 1) ^ 2) +
        (fun u ↦ ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          (powerTheta P eta q l j i m n * u j i n) ^ 2)) +
        (fun _ ↦ powerPhi P eta l m n) :=
    funext fun u ↦ amplitudeMse_def P eta q l m n u
  rw [hsum]
  exact (h1.add h2).add h3

/-- Power allocation obtained by zeroing transmit power for clusters with no scheduled UAV at
slot `n` (`Remark \ref{power remark}`). -/
noncomputable def zeroUnscheduledPower
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ)
    (j : Fin P.numClusters) (i : Fin (P.clusterSize j)) (n : Fin P.numSlots) : ℝ :=
  if (∑ m : Fin P.numUAVs, a j m n) = 0 then 0 else p j i n

lemma zeroUnscheduledPower_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ)
    (j : Fin P.numClusters) (i : Fin (P.clusterSize j)) (n : Fin P.numSlots) :
    zeroUnscheduledPower P a p j i n =
      if (∑ m : Fin P.numUAVs, a j m n) = 0 then 0 else p j i n := by rfl

@[simp]
lemma zeroUnscheduledPower_apply (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ)
    (j : Fin P.numClusters) (i : Fin (P.clusterSize j)) (n : Fin P.numSlots) :
    zeroUnscheduledPower P a p j i n =
      if (∑ m : Fin P.numUAVs, a j m n) = 0 then 0 else p j i n := by rfl

lemma zeroUnscheduledPower_le (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    {j : Fin P.numClusters} {i : Fin (P.clusterSize j)} {n : Fin P.numSlots}
    (hp : 0 ≤ p j i n) :
    zeroUnscheduledPower P a p j i n ≤ p j i n := by
  rw [zeroUnscheduledPower_def]
  split_ifs
  · exact hp
  · exact le_rfl

theorem zeroUnscheduledPower_withinBudget
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp : WithinPowerBudget P p) :
    WithinPowerBudget P (zeroUnscheduledPower P a p) := by
  rw [withinPowerBudget_iff] at hp ⊢
  refine ⟨fun l k n ↦ ?_, fun l k ↦ ?_⟩
  · rw [zeroUnscheduledPower_def]; split_ifs <;> [exact le_rfl; exact hp.1 l k n]
  · exact le_trans (sum_le_sum fun n _ ↦ zeroUnscheduledPower_le P a (hp.1 l k n)) (hp.2 l k)

theorem alignedSlotMse_zeroUnscheduled_le
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {l : Fin P.numClusters} {n : Fin P.numSlots}
    (hsched : (∑ m' : Fin P.numUAVs, a l m' n) ≠ 0)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp : ∀ j i, 0 ≤ p j i n)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (m : Fin P.numUAVs) :
    alignedSlotMse P (zeroUnscheduledPower P a p) eta q l m n ≤
      alignedSlotMse P p eta q l m n := by
  rw [alignedSlotMse_def, alignedSlotMse_def, interferencePower_def, interferencePower_def]
  have hmatch : ∀ k : Fin (P.clusterSize l), zeroUnscheduledPower P a p l k n = p l k n :=
    fun k ↦ by simp [hsched]
  have hinterf :
      (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          zeroUnscheduledPower P a p j i n * channelGain P q j i m n) ≤
        ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          p j i n * channelGain P q j i m n :=
    sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (zeroUnscheduledPower_le P a (hp j i))
        (channelGain_pos P q j i m n).le
  have hKpos : (0 : ℝ) < (P.clusterSize l : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (P.clusterSize_pos l))
  simp_rw [hmatch]
  gcongr

theorem alignedSlotMse_zeroUnscheduled_lt
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {l : Fin P.numClusters} {n : Fin P.numSlots}
    (hsched : (∑ m' : Fin P.numUAVs, a l m' n) ≠ 0)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp : ∀ j i, 0 ≤ p j i n)
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {m : Fin P.numUAVs} (heta : 0 < eta l m n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (hunsched : ∃ j i, j ≠ l ∧ (∑ m' : Fin P.numUAVs, a j m' n) = 0 ∧ 0 < p j i n) :
    alignedSlotMse P (zeroUnscheduledPower P a p) eta q l m n <
      alignedSlotMse P p eta q l m n := by
  obtain ⟨j₀, i₀, hjne, hj0, hp0⟩ := hunsched
  rw [alignedSlotMse_def, alignedSlotMse_def, interferencePower_def, interferencePower_def]
  have hmatch : ∀ k : Fin (P.clusterSize l), zeroUnscheduledPower P a p l k n = p l k n :=
    fun k ↦ by simp [hsched]
  have hinterf :
      (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          zeroUnscheduledPower P a p j i n * channelGain P q j i m n) <
        ∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
          p j i n * channelGain P q j i m n := by
    refine sum_lt_sum (fun j _ ↦ sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (zeroUnscheduledPower_le P a (hp j i))
        (channelGain_pos P q j i m n).le) ?_
    refine ⟨j₀, mem_erase.mpr ⟨hjne, mem_univ _⟩, sum_lt_sum (fun i _ ↦
      mul_le_mul_of_nonneg_right (zeroUnscheduledPower_le P a (hp j₀ i))
        (channelGain_pos P q j₀ i m n).le) ?_⟩
    refine ⟨i₀, mem_univ _, ?_⟩
    rw [zeroUnscheduledPower_def, ite_eq_left_iff.mpr fun hc ↦ (hc hj0).elim, zero_mul]
    exact mul_pos hp0 (channelGain_pos P q j₀ i₀ m n)
  have hKpos : (0 : ℝ) < (P.clusterSize l : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (P.clusterSize_pos l))
  have heta2 : 0 < eta l m n ^ 2 := sq_pos_of_pos heta
  simp_rw [hmatch]
  gcongr

lemma alignedSlotMse_zeroUnscheduled_lt_of_active
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots}
    (hact : activePair P a l m n)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp : ∀ j i, 0 ≤ p j i n)
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (heta : 0 < eta l m n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (hunsched : ∃ j i, (∑ m' : Fin P.numUAVs, a j m' n) = 0 ∧ 0 < p j i n) :
    alignedSlotMse P (zeroUnscheduledPower P a p) eta q l m n <
      alignedSlotMse P p eta q l m n := by
  have hsched : (∑ m' : Fin P.numUAVs, a l m' n) ≠ 0 := by
    have hnonneg : ∀ m', 0 ≤ a l m' n :=
      fun m' ↦ (((isRelaxedSchedule_iff P).mp ha.toRelaxed).2.2 l m' n).1
    have hge : 1 ≤ ∑ m' : Fin P.numUAVs, a l m' n := by
      rw [← (activePair_iff P).mp hact]
      exact single_le_sum (fun m' _ ↦ hnonneg m') (mem_univ m)
    linarith
  obtain ⟨j, i, hj0, hp0⟩ := hunsched
  have hjne : j ≠ l := fun heq ↦ hsched (heq ▸ hj0)
  exact alignedSlotMse_zeroUnscheduled_lt P hsched hp heta q ⟨j, i, hjne, hj0, hp0⟩

theorem clusterSlotMse_zeroUnscheduled_le
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {l : Fin P.numClusters} {n : Fin P.numSlots} (ha : ∀ m, 0 ≤ a l m n)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp : ∀ j i, 0 ≤ p j i n) (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    clusterSlotMse P a (zeroUnscheduledPower P a p) eta q l n ≤
      clusterSlotMse P a p eta q l n := by
  rw [clusterSlotMse_def, clusterSlotMse_def]
  refine sum_le_sum fun m _ ↦ ?_
  rcases eq_or_lt_of_le (ha m) with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · have hsum_pos : 0 < ∑ m' : Fin P.numUAVs, a l m' n :=
      lt_of_lt_of_le hpos (single_le_sum (fun m' _ ↦ ha m') (mem_univ m))
    exact mul_le_mul_of_nonneg_left
      (alignedSlotMse_zeroUnscheduled_le P hsum_pos.ne' hp eta q m) (ha m)

lemma clusterSlotMse_zeroUnscheduled_lt_of_active
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots}
    (hact : activePair P a l m n)
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp : ∀ j i, 0 ≤ p j i n)
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (heta : 0 < eta l m n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (hunsched : ∃ j i, (∑ m' : Fin P.numUAVs, a j m' n) = 0 ∧ 0 < p j i n) :
    clusterSlotMse P a (zeroUnscheduledPower P a p) eta q l n <
      clusterSlotMse P a p eta q l n := by
  rw [clusterSlotMse_eq_aligned_of_activePair P ha _ eta q hact,
    clusterSlotMse_eq_aligned_of_activePair P ha _ eta q hact]
  exact alignedSlotMse_zeroUnscheduled_lt_of_active P ha hact hp heta q hunsched

theorem feasibleSubP_zeroUnscheduled
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)} {Γ : ℝ}
    {p : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hfeas : IsFeasibleSubP P a eta q Γ p) :
    IsFeasibleSubP P a eta q Γ (zeroUnscheduledPower P a p) := by
  rw [isFeasibleSubP_iff] at hfeas ⊢
  have hp0 := ((withinPowerBudget_iff P).mp hfeas.1).1
  refine ⟨zeroUnscheduledPower_withinBudget P a hfeas.1, fun l n ↦ ?_⟩
  exact le_trans (clusterSlotMse_zeroUnscheduled_le P
    (fun m ↦ (((isRelaxedSchedule_iff P).mp ha.toRelaxed).2.2 l m n).1)
    (fun j i ↦ hp0 j i n) eta q) (hfeas.2 l n)

end TransmitPowerOptimization

section NormalizingFactorOptimization

variable (P : AirCompNetwork)

/-- Feasibility predicate for the normalizing-factor optimization subproblem
(`\eqref{Subproblem:eta original}`). -/
def IsFeasibleSubEta (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  IsNonnegNormFactor P eta ∧ ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l

lemma isFeasibleSubEta_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsFeasibleSubEta P a p q Γ eta =
      (IsNonnegNormFactor P eta ∧ ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l) :=
  by rfl

@[simp]
lemma isFeasibleSubEta_iff {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    {q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)} {Γ : ℝ}
    {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} :
    IsFeasibleSubEta P a p q Γ eta ↔
      IsNonnegNormFactor P eta ∧ ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l := by
  rw [isFeasibleSubEta_def]

/-- Scalar quadratic objective of the decoupled normalizing-factor subproblem
(`\eqref{Subproblem:eta solved}`) for `(l, m, n)`. -/
noncomputable def normFactorQuadObj
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) (x : ℝ) : ℝ :=
  (∑ k : Fin (P.clusterSize l),
      (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) +
    x ^ 2 * (interferencePower P p q l m n + P.noiseVar)

lemma normFactorQuadObj_def
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) (x : ℝ) :
    normFactorQuadObj P p q l m n x =
      (∑ k : Fin (P.clusterSize l),
          (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) +
        x ^ 2 * (interferencePower P p q l m n + P.noiseVar) := by rfl

@[simp]
lemma normFactorQuadObj_apply
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) (x : ℝ) :
    normFactorQuadObj P p q l m n x =
      (∑ k : Fin (P.clusterSize l),
          (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) +
        x ^ 2 * (interferencePower P p q l m n + P.noiseVar) := by rfl

lemma alignedSlotMse_eq_normFactorQuadObj
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    alignedSlotMse P p eta q l m n =
      normFactorQuadObj P p q l m n (eta l m n) / (P.clusterSize l : ℝ) ^ 2 := by
  rw [alignedSlotMse_def, normFactorQuadObj_def]

theorem convexOn_normFactorQuadObj
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    ConvexOn ℝ Set.univ (normFactorQuadObj P p q l m n) := by
  have h1 : ConvexOn ℝ Set.univ
      (fun x ↦ ∑ k : Fin (P.clusterSize l),
        (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) := by
    refine convexOn_sum convex_univ fun k _ ↦ ?_
    have hmul : ConvexOn ℝ Set.univ
        (fun x ↦ (x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) - 1) ^ 2) :=
      convexOn_sq_sub (fun x ↦ x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖))
        (fun x y ↦ by ring) (fun r x ↦ by simp only [smul_eq_mul]; ring) 1
    simpa only [← mul_assoc] using hmul
  have h2 : ConvexOn ℝ Set.univ
      (fun x ↦ x ^ 2 * (interferencePower P p q l m n + P.noiseVar)) := by
    have hcoeff : 0 ≤ interferencePower P p q l m n + P.noiseVar :=
      add_nonneg (interferencePower_nonneg P hp q l m n) P.noiseVar_pos.le
    have hsq : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
      simpa only [sub_zero] using
        convexOn_sq_sub (fun x : ℝ ↦ x) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0
    simpa only [smul_eq_mul, mul_comm] using hsq.smul hcoeff
  have hsum : normFactorQuadObj P p q l m n =
      (fun x ↦ ∑ k : Fin (P.clusterSize l),
          (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) +
        (fun x ↦ x ^ 2 * (interferencePower P p q l m n + P.noiseVar)) :=
    funext fun x ↦ normFactorQuadObj_def P p q l m n x
  rw [hsum]
  exact h1.add h2

/-- Numerator `\sum_{k \in \mathcal{K}_l} \sqrt{p_k[n]} |h_{k,m}[n]|` of `\eqref{Solution:eta}`.
-/
noncomputable def normFactorNum
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  ∑ k : Fin (P.clusterSize l), Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖

lemma normFactorNum_def (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    normFactorNum P p q l m n =
      ∑ k : Fin (P.clusterSize l), Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ := by rfl

lemma normFactorNum_nonneg
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 ≤ normFactorNum P p q l m n := by
  rw [normFactorNum_def]
  exact sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Denominator `\sum_{k \in \mathcal{K}_l} p_k[n] |h_{k,m}[n]|^2 + I_{l,m}[n] + \sigma^2` of
`\eqref{Solution:eta}`. -/
noncomputable def normFactorDenom
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) +
    interferencePower P p q l m n + P.noiseVar

lemma normFactorDenom_def
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    normFactorDenom P p q l m n =
      (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) +
        interferencePower P p q l m n + P.noiseVar := by rfl

lemma normFactorDenom_pos
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    0 < normFactorDenom P p q l m n := by
  rw [normFactorDenom_def]
  have h1 : 0 ≤ ∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2 :=
    sum_nonneg fun k _ ↦ mul_nonneg (hp l k n) (sq_nonneg _)
  have h2 := interferencePower_nonneg P hp q l m n
  linarith [P.noiseVar_pos]

/-- Closed-form optimal normalizing factor `\eta_{l,m}^{\star}[n]` (`\eqref{Solution:eta}`). -/
noncomputable def optNormFactor (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  if a l m n = 1 then normFactorNum P p q l m n / normFactorDenom P p q l m n else 0

lemma optNormFactor_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    optNormFactor P a p q l m n =
      if a l m n = 1 then normFactorNum P p q l m n / normFactorDenom P p q l m n else 0 := by
  rfl

@[simp]
lemma optNormFactor_apply (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    optNormFactor P a p q l m n =
      if a l m n = 1 then normFactorNum P p q l m n / normFactorDenom P p q l m n else 0 := by
  rfl

lemma optNormFactor_eq_div {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} (hact : a l m n = 1) :
    optNormFactor P a p q l m n =
      (∑ k : Fin (P.clusterSize l), Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) /
        ((∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) +
          (∑ j ∈ univ.erase l, ∑ i : Fin (P.clusterSize j),
            p j i n * ‖channelCoeff P q j i m n‖ ^ 2) + P.noiseVar) := by
  rw [optNormFactor_def, ite_eq_left_iff.mpr fun hc ↦ (hc hact).elim, normFactorNum_def,
    normFactorDenom_def, interferencePower_def]
  congr 2; congr 1
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [norm_channelCoeff_sq]

theorem optNormFactor_nonneg (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsNonnegNormFactor P (optNormFactor P a p q) := by
  rw [isNonnegNormFactor_iff]
  intro l m n
  rw [optNormFactor_def]
  split_ifs
  · exact div_nonneg (normFactorNum_nonneg P p q l m n) (normFactorDenom_pos P hp q l m n).le
  · exact le_rfl

/-- Optimal MSE ratio `\Gamma^{\star}` achieved by `optNormFactor` (corrected
`\eqref{Solution:eta-Gamma}` dividing by `\varepsilon_l`). -/
noncomputable def optGammaOfNormFactor
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (univ : Finset (Fin P.numClusters × Fin P.numSlots)).sup'
    (univ_nonempty_iff.mpr ⟨⟨⟨0, P.numClusters_pos⟩, ⟨0, P.numSlots_pos⟩⟩⟩)
    fun ln ↦ clusterSlotMse P a p (optNormFactor P a p q) q ln.1 ln.2 / P.mseThreshold ln.1

lemma optGammaOfNormFactor_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    optGammaOfNormFactor P a p q =
      (univ : Finset (Fin P.numClusters × Fin P.numSlots)).sup'
        (univ_nonempty_iff.mpr ⟨⟨⟨0, P.numClusters_pos⟩, ⟨0, P.numSlots_pos⟩⟩⟩)
        fun ln ↦
          clusterSlotMse P a p (optNormFactor P a p q) q ln.1 ln.2 / P.mseThreshold ln.1 := by
  rfl

theorem normFactorQuadObj_completing_square
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) (x : ℝ) :
    normFactorQuadObj P p q l m n x =
      normFactorDenom P p q l m n *
          (x - normFactorNum P p q l m n / normFactorDenom P p q l m n) ^ 2 +
        ((P.clusterSize l : ℝ) -
          normFactorNum P p q l m n ^ 2 / normFactorDenom P p q l m n) := by
  have hA : normFactorDenom P p q l m n ≠ 0 := (normFactorDenom_pos P hp q l m n).ne'
  rw [normFactorQuadObj_def]
  have hexp :
      (∑ k : Fin (P.clusterSize l),
          (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) =
        x ^ 2 * (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) -
          2 * x * normFactorNum P p q l m n + (P.clusterSize l : ℝ) := by
    have hterm : ∀ k : Fin (P.clusterSize l),
        (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2 =
          x ^ 2 * (p l k n * ‖channelCoeff P q l k m n‖ ^ 2) -
            2 * x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) + 1 := fun k ↦ by
      calc
        (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2
            = x ^ 2 * (Real.sqrt (p l k n) ^ 2 * ‖channelCoeff P q l k m n‖ ^ 2) -
                2 * x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) + 1 := by ring
        _ = x ^ 2 * (p l k n * ‖channelCoeff P q l k m n‖ ^ 2) -
              2 * x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) + 1 := by
          rw [Real.sq_sqrt (hp l k n)]
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul,
      mul_one, normFactorNum_def]
  rw [hexp]
  field_simp [hA]
  rw [normFactorDenom_def]
  ring

theorem optNormFactor_minimizes_quad
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} (hact : a l m n = 1) :
    (∀ x : ℝ, normFactorQuadObj P p q l m n (optNormFactor P a p q l m n) ≤
        normFactorQuadObj P p q l m n x) ∧
      (∀ x : ℝ, x ≠ optNormFactor P a p q l m n →
        normFactorQuadObj P p q l m n (optNormFactor P a p q l m n) <
          normFactorQuadObj P p q l m n x) ∧
      HasDerivAt (normFactorQuadObj P p q l m n) 0 (optNormFactor P a p q l m n) := by
  have hopt : optNormFactor P a p q l m n =
      normFactorNum P p q l m n / normFactorDenom P p q l m n := by
    rw [optNormFactor_def, ite_eq_left_iff.mpr fun hc ↦ (hc hact).elim]
  have hA : 0 < normFactorDenom P p q l m n := normFactorDenom_pos P hp q l m n
  have hfun : normFactorQuadObj P p q l m n = fun x ↦
      normFactorDenom P p q l m n *
          (x - normFactorNum P p q l m n / normFactorDenom P p q l m n) ^ 2 +
        ((P.clusterSize l : ℝ) -
          normFactorNum P p q l m n ^ 2 / normFactorDenom P p q l m n) :=
    funext fun x ↦ normFactorQuadObj_completing_square P hp q l m n x
  refine ⟨fun x ↦ ?_, fun x hne ↦ ?_, ?_⟩
  · rw [hfun, hopt]; dsimp only
    rw [sub_self, sq, mul_zero, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg hA.le (sq_nonneg _))
  · rw [hfun, hopt]; dsimp only
    rw [sub_self, sq, mul_zero, mul_zero, zero_add]
    exact lt_add_of_pos_left _
      (mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr (hopt ▸ hne))))
  · rw [hfun, hopt]
    have hd := (((hasDerivAt_id (normFactorNum P p q l m n / normFactorDenom P p q l m n)).sub_const
        (normFactorNum P p q l m n / normFactorDenom P p q l m n)).pow 2).const_mul
        (normFactorDenom P p q l m n) |>.add_const
        ((P.clusterSize l : ℝ) -
          normFactorNum P p q l m n ^ 2 / normFactorDenom P p q l m n)
    simpa using hd

theorem optNormFactor_isOptimal_subEta
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleSubEta P a p q (optGammaOfNormFactor P a p q) (optNormFactor P a p q) ∧
      ∀ Γ eta, IsFeasibleSubEta P a p q Γ eta → optGammaOfNormFactor P a p q ≤ Γ := by
  refine ⟨?_, ?_⟩
  · rw [isFeasibleSubEta_iff]
    refine ⟨optNormFactor_nonneg P a hp q, fun l n ↦ ?_⟩
    have hle : clusterSlotMse P a p (optNormFactor P a p q) q l n / P.mseThreshold l ≤
        optGammaOfNormFactor P a p q := by
      rw [optGammaOfNormFactor_def]
      exact le_sup' (fun ln : Fin P.numClusters × Fin P.numSlots ↦
        clusterSlotMse P a p (optNormFactor P a p q) q ln.1 ln.2 / P.mseThreshold ln.1)
        (mem_univ (l, n))
    exact (div_le_iff₀ (P.mseThreshold_pos l)).mp hle
  · intro Γ eta hfeas
    rw [isFeasibleSubEta_iff] at hfeas
    rw [optGammaOfNormFactor_def]
    refine sup'_le _ _ fun ln _ ↦ ?_
    rw [div_le_iff₀ (P.mseThreshold_pos ln.1)]
    refine le_trans ?_ (hfeas.2 ln.1 ln.2)
    rw [clusterSlotMse_def, clusterSlotMse_def]
    refine sum_le_sum fun m _ ↦ ?_
    rcases ((isBinarySchedule_iff P).mp ha).2.2 ln.1 m ln.2 with h0 | h1
    · rw [h0, zero_mul, zero_mul]
    · rw [h1, one_mul, one_mul, alignedSlotMse_eq_normFactorQuadObj,
        alignedSlotMse_eq_normFactorQuadObj]
      have hKpos : (0 : ℝ) < (P.clusterSize ln.1 : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (P.clusterSize_pos ln.1))
      exact div_le_div_of_nonneg_right
        ((optNormFactor_minimizes_quad P hp q h1).1 (eta ln.1 m ln.2)) hKpos.le

theorem convex_feasibleSubEta
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ} (ha : IsBinarySchedule P a)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {ge : ℝ × (Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) |
        IsFeasibleSubEta P a p q ge.1 ge.2} := by
  rintro ⟨Γ₁, eta₁⟩ h1 ⟨Γ₂, eta₂⟩ h2 t₁ t₂ ht₁ ht₂ hsum
  rw [Set.mem_ofPred_eq, isFeasibleSubEta_iff, isNonnegNormFactor_iff] at h1 h2 ⊢
  dsimp only at h1 h2
  refine ⟨fun l m n ↦ add_nonneg (mul_nonneg ht₁ (h1.1 l m n)) (mul_nonneg ht₂ (h2.1 l m n)),
    fun l n ↦ ?_⟩
  rw [clusterSlotMse_def]
  have hKpos : (0 : ℝ) < (P.clusterSize l : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (P.clusterSize_pos l))
  have hterm : ∀ m : Fin P.numUAVs,
      a l m n * alignedSlotMse P p (t₁ • eta₁ + t₂ • eta₂) q l m n ≤
        t₁ * (a l m n * alignedSlotMse P p eta₁ q l m n) +
          t₂ * (a l m n * alignedSlotMse P p eta₂ q l m n) := by
    intro m
    rw [alignedSlotMse_eq_normFactorQuadObj, alignedSlotMse_eq_normFactorQuadObj,
      alignedSlotMse_eq_normFactorQuadObj]
    have hconv := (convexOn_normFactorQuadObj P hp q l m n).2
      (Set.mem_univ (eta₁ l m n)) (Set.mem_univ (eta₂ l m n)) ht₁ ht₂ hsum
    have ha_nonneg : 0 ≤ a l m n := (((isRelaxedSchedule_iff P).mp ha.toRelaxed).2.2 l m n).1
    have hmul := mul_le_mul_of_nonneg_left hconv (div_nonneg ha_nonneg hKpos.le)
    simp only [smul_eq_mul] at hmul ⊢
    calc
      a l m n * (normFactorQuadObj P p q l m n (t₁ * eta₁ l m n + t₂ * eta₂ l m n) /
          (P.clusterSize l : ℝ) ^ 2)
          = a l m n / (P.clusterSize l : ℝ) ^ 2 *
              normFactorQuadObj P p q l m n (t₁ * eta₁ l m n + t₂ * eta₂ l m n) := by ring
      _ ≤ a l m n / (P.clusterSize l : ℝ) ^ 2 *
            (t₁ * normFactorQuadObj P p q l m n (eta₁ l m n) +
              t₂ * normFactorQuadObj P p q l m n (eta₂ l m n)) := hmul
      _ = t₁ * (a l m n * (normFactorQuadObj P p q l m n (eta₁ l m n) /
              (P.clusterSize l : ℝ) ^ 2)) +
            t₂ * (a l m n * (normFactorQuadObj P p q l m n (eta₂ l m n) /
              (P.clusterSize l : ℝ) ^ 2)) := by ring
  calc
    ∑ m : Fin P.numUAVs, a l m n * alignedSlotMse P p (t₁ • eta₁ + t₂ • eta₂) q l m n
        ≤ ∑ m : Fin P.numUAVs, (t₁ * (a l m n * alignedSlotMse P p eta₁ q l m n) +
            t₂ * (a l m n * alignedSlotMse P p eta₂ q l m n)) := sum_le_sum fun m _ ↦ hterm m
    _ = t₁ * clusterSlotMse P a p eta₁ q l n + t₂ * clusterSlotMse P a p eta₂ q l n := by
      rw [clusterSlotMse_def, clusterSlotMse_def, sum_add_distrib, mul_sum, mul_sum]
    _ ≤ t₁ * (Γ₁ * P.mseThreshold l) + t₂ * (Γ₂ * P.mseThreshold l) :=
      add_le_add (mul_le_mul_of_nonneg_left (h1.2 l n) ht₁)
        (mul_le_mul_of_nonneg_left (h2.2 l n) ht₂)
    _ = (t₁ • Γ₁ + t₂ • Γ₂) * P.mseThreshold l := by simp only [smul_eq_mul]; ring

/-- Parametric optimal normalizing factor `\eta^{\star}(I, \sigma^2)` as a function of the desired
signal sum, desired power-gain sum, inter-cluster interference `I`, and noise variance `\sigma^2`
(`Remark \ref{eta remark}`). -/
noncomputable def normFactorFormula (sigSum sqSigSum inter noise : ℝ) : ℝ :=
  sigSum / (sqSigSum + inter + noise)

lemma normFactorFormula_def (sigSum sqSigSum inter noise : ℝ) :
    normFactorFormula sigSum sqSigSum inter noise = sigSum / (sqSigSum + inter + noise) := by rfl

lemma optNormFactor_eq_formula {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} (hact : a l m n = 1) :
    optNormFactor P a p q l m n =
      normFactorFormula
        (∑ k : Fin (P.clusterSize l), Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖)
        (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2)
        (interferencePower P p q l m n) P.noiseVar := by
  rw [optNormFactor_def, ite_eq_left_iff.mpr fun hc ↦ (hc hact).elim, normFactorNum_def,
    normFactorDenom_def, normFactorFormula_def]

theorem normFactorFormula_antitone {sigSum sqSigSum I₁ I₂ σ₁ σ₂ : ℝ}
    (hsig : 0 ≤ sigSum) (hsq : 0 ≤ sqSigSum)
    (hI₁ : 0 ≤ I₁) (hσ₁ : 0 < σ₁) (hI : I₁ ≤ I₂) (hσ : σ₁ ≤ σ₂) :
    normFactorFormula sigSum sqSigSum I₂ σ₂ ≤ normFactorFormula sigSum sqSigSum I₁ σ₁ := by
  rw [normFactorFormula_def, normFactorFormula_def]
  exact div_le_div_of_nonneg_left hsig (by linarith : 0 < sqSigSum + I₁ + σ₁) (by linarith)

theorem normFactorFormula_strictAnti {sigSum sqSigSum I₁ I₂ σ₁ σ₂ : ℝ}
    (hsig : 0 < sigSum) (hsq : 0 ≤ sqSigSum)
    (hI₁ : 0 ≤ I₁) (hσ₁ : 0 < σ₁) (hsum : I₁ + σ₁ < I₂ + σ₂) :
    normFactorFormula sigSum sqSigSum I₂ σ₂ < normFactorFormula sigSum sqSigSum I₁ σ₁ := by
  rw [normFactorFormula_def, normFactorFormula_def]
  exact div_lt_div_of_pos_left hsig (by linarith : 0 < sqSigSum + I₁ + σ₁) (by linarith)

theorem optNormFactor_antitone_interference
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} (hact : a l m n = 1)
    {p₁ p₂ : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Fin P.numSlots → ℝ}
    (hp₁ : ∀ j i, 0 ≤ p₁ j i n) (hsame : ∀ k : Fin (P.clusterSize l), p₁ l k n = p₂ l k n)
    (hI : interferencePower P p₁ q l m n ≤ interferencePower P p₂ q l m n) :
    optNormFactor P a p₂ q l m n ≤ optNormFactor P a p₁ q l m n := by
  rw [optNormFactor_eq_formula P p₁ q hact, optNormFactor_eq_formula P p₂ q hact]
  have hnum :
      (∑ k : Fin (P.clusterSize l), Real.sqrt (p₂ l k n) * ‖channelCoeff P q l k m n‖) =
        ∑ k : Fin (P.clusterSize l), Real.sqrt (p₁ l k n) * ‖channelCoeff P q l k m n‖ :=
    sum_congr rfl fun k _ ↦ by rw [hsame k]
  have hsq :
      (∑ k : Fin (P.clusterSize l), p₂ l k n * ‖channelCoeff P q l k m n‖ ^ 2) =
        ∑ k : Fin (P.clusterSize l), p₁ l k n * ‖channelCoeff P q l k m n‖ ^ 2 :=
    sum_congr rfl fun k _ ↦ by rw [hsame k]
  rw [hnum, hsq]
  exact normFactorFormula_antitone
    (sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (sum_nonneg fun k _ ↦ mul_nonneg (hp₁ l k) (sq_nonneg _))
    (by
      rw [interferencePower_def]
      exact sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦
        mul_nonneg (hp₁ j i) (channelGain_pos P q j i m n).le)
    P.noiseVar_pos hI le_rfl

theorem quadError_monotoneOn {I σ₂ : ℝ} (hI : 0 ≤ I) (hσ : 0 < σ₂) :
    MonotoneOn (fun x : ℝ ↦ x ^ 2 * (I + σ₂)) (Set.Ici 0) :=
  fun _ hx _ _ hxy ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy 2) (by linarith)

theorem interferenceNoiseError_monotoneOn
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    MonotoneOn (fun x : ℝ ↦ x ^ 2 * (interferencePower P p q l m n + P.noiseVar)) (Set.Ici 0) :=
  quadError_monotoneOn (interferencePower_nonneg P hp q l m n) P.noiseVar_pos

theorem misalignmentQuad_antitoneOn
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots} (hact : a l m n = 1) :
    AntitoneOn
      (fun x : ℝ ↦ ∑ k : Fin (P.clusterSize l),
        (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2)
      (Set.Icc 0 (optNormFactor P a p q l m n)) := by
  intro x₁ hx₁ x₂ hx₂ hx
  have hS1 : 0 ≤ normFactorNum P p q l m n := normFactorNum_nonneg P p q l m n
  have hS2 : 0 ≤ ∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2 :=
    sum_nonneg fun k _ ↦ mul_nonneg (hp l k n) (sq_nonneg _)
  have hD : 0 < normFactorDenom P p q l m n := normFactorDenom_pos P hp q l m n
  have hS2_le_D :
      (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) ≤
        normFactorDenom P p q l m n := by
    rw [normFactorDenom_def]
    linarith [interferencePower_nonneg P hp q l m n, P.noiseVar_pos]
  have hx2_le : x₂ ≤ normFactorNum P p q l m n / normFactorDenom P p q l m n := by
    simpa [optNormFactor_def, hact] using hx₂.2
  have hx1_le : x₁ ≤ normFactorNum P p q l m n / normFactorDenom P p q l m n := le_trans hx hx2_le
  have hle2 : x₁ + x₂ ≤ 2 * normFactorNum P p q l m n / normFactorDenom P p q l m n := by
    rw [mul_div_assoc]; linarith
  have hsum_le : (x₁ + x₂) * normFactorDenom P p q l m n ≤ 2 * normFactorNum P p q l m n :=
    (le_div_iff₀ hD).mp hle2
  have hlin : (x₁ + x₂) *
      (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) ≤
        2 * normFactorNum P p q l m n :=
    le_trans (mul_le_mul_of_nonneg_left hS2_le_D (add_nonneg hx₁.1 hx₂.1)) hsum_le
  have hexp : ∀ x : ℝ,
      (∑ k : Fin (P.clusterSize l),
          (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2) =
        x ^ 2 * (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) -
          2 * x * normFactorNum P p q l m n + (P.clusterSize l : ℝ) := by
    intro x
    have hterm : ∀ k : Fin (P.clusterSize l),
        (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2 =
          x ^ 2 * (p l k n * ‖channelCoeff P q l k m n‖ ^ 2) -
            2 * x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) + 1 := fun k ↦ by
      calc
        (x * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2
            = x ^ 2 * (Real.sqrt (p l k n) ^ 2 * ‖channelCoeff P q l k m n‖ ^ 2) -
                2 * x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) + 1 := by ring
        _ = x ^ 2 * (p l k n * ‖channelCoeff P q l k m n‖ ^ 2) -
              2 * x * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) + 1 := by
          rw [Real.sq_sqrt (hp l k n)]
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul,
      mul_one, normFactorNum_def]
  dsimp only
  rw [hexp x₂, hexp x₁]
  have hdiff_le : (x₂ - x₁) * ((x₁ + x₂) *
      (∑ k : Fin (P.clusterSize l), p l k n * ‖channelCoeff P q l k m n‖ ^ 2) -
        2 * normFactorNum P p q l m n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr hlin)
  linarith

end NormalizingFactorOptimization

end Papers.arxiv_2210_10963
