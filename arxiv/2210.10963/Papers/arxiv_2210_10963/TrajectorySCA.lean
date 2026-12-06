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
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.Calculus.RadialPotential
import PaperLib.Optimization.Convex.TangentMinorant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# UAV Trajectory Optimization via Successive Convex Approximation

Formalization of Section III.D (`\eqref{Subproblem:Q original}` through
`\eqref{Subproblem:Q solved}`) of `arXiv:2210.10963v1` under standard Lean axioms:

1. Trajectory subproblem `\eqref{Subproblem:Q original}` (`IsFeasibleSubQ`) and exact MSE
   reformulation into `G`, `F`, `C` (`gTerm`, `fTerm`, `cTerm`, `alignedSlotMse_eq_g_add_c_sub_f`).
2. Slack reformulation `\eqref{Subproblem:Q reduced}` (`gHatTerm`, `IsFeasibleSubQReduced`,
   `feasibleSubQReduced_to_feasibleSubQ`, `feasibleSubQ_to_feasibleSubQReduced`,
   `isFeasibleSubQ_iff_exists_reduced`).
3. Convexity of `gHatTerm` (`convexOn_gHatTerm`), first-order Taylor lower bound
   `fTermLowerBound` (`\eqref{Geq:F}`, `fTerm_ge_fTermLowerBound`, `concaveOn_fTermLowerBound`),
   joint convexity of the MSE surrogate (`convexOn_scaSurrogate`), and affine tangent lower bounds
   `slackDistLowerBound` (`\eqref{Geq:S slack}`) and `collisionLowerBound`
   (`\eqref{Geq:Q collision}`).
4. Convex SCA subproblem `\eqref{Subproblem:Q solved}` (`IsFeasibleSubQSCA`,
   `convex_feasibleSubQSCA`), conservative feasibility (`feasibleSubQSCA_to_feasibleSubQ`),
   reference-point feasibility (`feasibleSubQ_self_to_feasibleSubQSCA`), and optimal-value upper
   bound (`sInf_subQ_le_sInf_subQSCA`).

## Source correspondence (`arXiv:2210.10963v1`, Section III.D)

- `\eqref{Subproblem:Q original}`, `\eqref{Eq:instant MSE_Q}`, `\eqref{Cons:target MSE_Q}`:
  `IsFeasibleSubQ`, `gTerm`, `fTerm`, `cTerm`, `alignedSlotMse_eq_g_add_c_sub_f`.
- `\eqref{Subproblem:Q reduced}`, `\eqref{Cons:target MSE-QS}`, `\eqref{Cons:S slack}`:
  `gHatTerm`, `IsFeasibleSubQReduced`, `feasibleSubQReduced_to_feasibleSubQ`,
  `feasibleSubQ_to_feasibleSubQReduced`, `isFeasibleSubQ_iff_exists_reduced`.
- `\eqref{Geq:F}`, `\eqref{Geq:S slack}`, `\eqref{Geq:Q collision}`:
  `convexOn_gHatTerm`, `fTermLowerBound`, `fTerm_ge_fTermLowerBound`, `convexOn_norm_sq_sub`,
  `concaveOn_fTermLowerBound`, `convexOn_scaSurrogate`, `slackDistLowerBound`,
  `collisionLowerBound`.
- `\eqref{Subproblem:Q solved}`, `\eqref{Cons:target MSE SCA}`–`\eqref{Cons:Q collision SCA}`:
  `IsFeasibleSubQSCA`, `convex_feasibleSubQSCA`, `feasibleSubQSCA_to_feasibleSubQ`,
  `feasibleSubQ_self_to_feasibleSubQSCA`, `sInf_subQ_le_sInf_subQSCA`.

## Formalization Notes

- In `C_{l,m}[n]` (`multiUAV_draft.tex:661`), `K` is written instead of `K_l`
  (`(P.clusterSize l : ℝ)`).
- In `\eqref{Cons:target MSE-QS}` (`multiUAV_draft.tex:687`) and `\eqref{Cons:target MSE SCA}`
  (`multiUAV_draft.tex:749`), `\varepsilon_l \Gamma` omits the factor `K_l^2` present in
  `\eqref{Cons:target MSE_Q}` (`multiUAV_draft.tex:678`); we use `\Gamma \varepsilon_l K_l^2`.
- In `\eqref{Geq:F}` (`multiUAV_draft.tex:725-732`), the derivative sum over `k ∈ \mathcal{K}_l`
  is factored outside `(\|\bm q_m[n] - \mathbf{w}_k\|_2^2 - \|\bm q_m^r[n] - \mathbf{w}_k\|_2^2)`
  instead of pairing each `k`-th partial derivative with its own `k`-th squared distance
  difference; `fTermLowerBound` sums each paired term over `k`.
- In `\eqref{Cons:Q collision SCA}` (`multiUAV_draft.tex:751`), `d_{\min}` is written instead of
  `d_{\min}^2` (`P.minSep ^ 2`).
-/

public section

namespace Papers.arxiv_2210_10963

open Finset
open scoped InnerProductSpace

section Definitions

variable (P : AirCompNetwork)

/-- Trajectory optimization subproblem `\eqref{Subproblem:Q original}` feasibility predicate for
fixed schedule `a`, powers `p`, and normalizing factors `eta`. -/
def IsFeasibleSubQ
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (Γ : ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsFeasibleTrajectory P q ∧ ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l

/-- Received signal and inter-cluster interference power term `G_{l,m}[n]` scaled by `η^2`
(`multiUAV_draft.tex:655`). -/
noncomputable def gTerm
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  eta l m n ^ 2 * ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
    p l' k n * P.refChannelGain *
      (P.altitude ^ 2 + uavDistSq P q l' k m n) ^ (-P.pathLossExp / 2)

/-- Cross-term `F_{l,m}[n]` linear in `η` and channel amplitudes (`multiUAV_draft.tex:657`). -/
noncomputable def fTerm
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  2 * eta l m n * ∑ k : Fin (P.clusterSize l),
    Real.sqrt (P.refChannelGain * p l k n) *
      (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4)

/-- Trajectory-independent constant term `C_{l,m}[n] = K_l + η_{l,m}[n]^2 σ^2`
(`multiUAV_draft.tex:661`, with corrected `K_l`). -/
noncomputable def cTerm
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  (P.clusterSize l : ℝ) + eta l m n ^ 2 * P.noiseVar

/-- Slack-variable version `\hat{G}_{l,m}[n]` of `G_{l,m}[n]` (`multiUAV_draft.tex:694`). -/
noncomputable def gHatTerm
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
      Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  eta l m n ^ 2 * ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
    p l' k n * P.refChannelGain * (P.altitude ^ 2 + s l' k m n) ^ (-P.pathLossExp / 2)

/-- Feasibility predicate for the slack reformulation `\eqref{Subproblem:Q reduced}` (with `0 ≤ Γ`,
nonnegative slacks `0 ≤ s`, and corrected `K_l^2` scaling). -/
def IsFeasibleSubQReduced
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (Γ : ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
      Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  0 ≤ Γ ∧
  IsFeasibleTrajectory P q ∧
  (∀ l' k m n, 0 ≤ s l' k m n ∧ s l' k m n ≤ uavDistSq P q l' k m n) ∧
  (∀ l m n, a l m n = 1 →
    gHatTerm P p eta s l m n + cTerm P eta l m n - fTerm P p eta q l m n ≤
      Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2)

/-- First-order Taylor concave lower bound `F^{lb}_{l,m}[n]` on `F_{l,m}[n]` around `qRef`,
properly summed over `k ∈ \mathcal{K}_l` (`\eqref{Geq:F}`). -/
noncomputable def fTermLowerBound
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  fTerm P p eta qRef l m n -
    ∑ k : Fin (P.clusterSize l),
      (eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
        (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4))) *
      (uavDistSq P q l k m n - uavDistSq P qRef l k m n)

/-- First-order Taylor affine lower bound `D^{lb}_{k,m}[n]` on `‖q_m[n] - w_k‖^2`
(`\eqref{Geq:S slack}`). -/
noncomputable def slackDistLowerBound
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  uavDistSq P qRef l k m n +
    2 * ⟪qRef m (slotIdx P n) - P.devicePos l k,
      q m (slotIdx P n) - qRef m (slotIdx P n)⟫_ℝ

/-- First-order Taylor affine lower bound `d^{lb}_{m,i}[n]` on `‖q_m[n] - q_i[n]‖^2`
(`\eqref{Geq:Q collision}`). -/
noncomputable def collisionLowerBound
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (m i : Fin P.numUAVs) (n : Fin P.numSlots) : ℝ :=
  -‖qRef m (slotIdx P n) - qRef i (slotIdx P n)‖ ^ 2 +
    2 * ⟪qRef m (slotIdx P n) - qRef i (slotIdx P n),
      q m (slotIdx P n) - q i (slotIdx P n)⟫_ℝ

/-- Feasibility predicate for the convex SCA trajectory subproblem `\eqref{Subproblem:Q solved}`
around reference trajectory `qRef` (with corrected `K_l^2` and `d_{\min}^2`). -/
def IsFeasibleSubQSCA
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (Γ : ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
      Fin P.numUAVs → Fin P.numSlots → ℝ) : Prop :=
  0 ≤ Γ ∧
  (∀ m, q m 0 = q m (Fin.last P.numSlots)) ∧
  (∀ m n, ‖q m (slotIdx P n) - q m (trajPrevIdx P n)‖ ≤ P.maxSpeed * P.slotDuration) ∧
  (∀ l m n, a l m n = 1 →
    gHatTerm P p eta s l m n + cTerm P eta l m n - fTermLowerBound P p eta qRef q l m n ≤
      Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2) ∧
  (∀ l k m n, 0 ≤ s l k m n ∧ s l k m n ≤ slackDistLowerBound P qRef q l k m n) ∧
  (∀ m i, m ≠ i → ∀ n, P.minSep ^ 2 ≤ collisionLowerBound P qRef q m i n)

end Definitions

section ApiLemmas

variable (P : AirCompNetwork)
variable {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
variable {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
variable {s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
  Fin P.numUAVs → Fin P.numSlots → ℝ}

lemma isFeasibleSubQ_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ : ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    IsFeasibleSubQ P a p eta Γ q =
      (IsFeasibleTrajectory P q ∧
        ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l) := by rfl

@[simp]
lemma isFeasibleSubQ_iff {Γ : ℝ} :
    IsFeasibleSubQ P a p eta Γ q ↔
      IsFeasibleTrajectory P q ∧
        ∀ l n, clusterSlotMse P a p eta q l n ≤ Γ * P.mseThreshold l := by
  rw [isFeasibleSubQ_def]

lemma gTerm_def (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    gTerm P p eta q l m n =
      eta l m n ^ 2 * ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
        p l' k n * P.refChannelGain *
          (P.altitude ^ 2 + uavDistSq P q l' k m n) ^ (-P.pathLossExp / 2) := by rfl

lemma fTerm_def (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    fTerm P p eta q l m n =
      2 * eta l m n * ∑ k : Fin (P.clusterSize l),
        Real.sqrt (P.refChannelGain * p l k n) *
          (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4) := by rfl

lemma cTerm_def (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    cTerm P eta l m n = (P.clusterSize l : ℝ) + eta l m n ^ 2 * P.noiseVar := by rfl

lemma gHatTerm_def (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
      Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    gHatTerm P p eta s l m n =
      eta l m n ^ 2 * ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
        p l' k n * P.refChannelGain *
          (P.altitude ^ 2 + s l' k m n) ^ (-P.pathLossExp / 2) := by rfl

@[simp]
lemma gHatTerm_uavDistSq (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    gHatTerm P p eta (uavDistSq P q) l m n = gTerm P p eta q l m n := by
  rw [gHatTerm_def, gTerm_def]

lemma isFeasibleSubQReduced_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ : ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
      Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsFeasibleSubQReduced P a p eta Γ q s =
      (0 ≤ Γ ∧ IsFeasibleTrajectory P q ∧
        (∀ l' k m n, 0 ≤ s l' k m n ∧ s l' k m n ≤ uavDistSq P q l' k m n) ∧
        (∀ l m n, a l m n = 1 →
          gHatTerm P p eta s l m n + cTerm P eta l m n - fTerm P p eta q l m n ≤
            Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2)) := by rfl

@[simp]
lemma isFeasibleSubQReduced_iff {Γ : ℝ} :
    IsFeasibleSubQReduced P a p eta Γ q s ↔
      0 ≤ Γ ∧ IsFeasibleTrajectory P q ∧
      (∀ l' k m n, 0 ≤ s l' k m n ∧ s l' k m n ≤ uavDistSq P q l' k m n) ∧
      (∀ l m n, a l m n = 1 →
        gHatTerm P p eta s l m n + cTerm P eta l m n - fTerm P p eta q l m n ≤
          Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2) := by
  rw [isFeasibleSubQReduced_def]

lemma fTermLowerBound_def
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    fTermLowerBound P p eta qRef q l m n =
      fTerm P p eta qRef l m n -
        ∑ k : Fin (P.clusterSize l),
          (eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
            (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4))) *
          (uavDistSq P q l k m n - uavDistSq P qRef l k m n) := by rfl

@[simp]
lemma fTermLowerBound_self (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    fTermLowerBound P p eta qRef qRef l m n = fTerm P p eta qRef l m n := by
  simp [fTermLowerBound_def]

lemma slackDistLowerBound_def
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    slackDistLowerBound P qRef q l k m n =
      uavDistSq P qRef l k m n +
        2 * ⟪qRef m (slotIdx P n) - P.devicePos l k,
          q m (slotIdx P n) - qRef m (slotIdx P n)⟫_ℝ := by rfl

@[simp]
lemma slackDistLowerBound_self (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    slackDistLowerBound P qRef qRef l k m n = uavDistSq P qRef l k m n := by
  simp [slackDistLowerBound_def]

lemma collisionLowerBound_def
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (m i : Fin P.numUAVs) (n : Fin P.numSlots) :
    collisionLowerBound P qRef q m i n =
      -‖qRef m (slotIdx P n) - qRef i (slotIdx P n)‖ ^ 2 +
        2 * ⟪qRef m (slotIdx P n) - qRef i (slotIdx P n),
          q m (slotIdx P n) - q i (slotIdx P n)⟫_ℝ := by rfl

@[simp]
lemma collisionLowerBound_self (m i : Fin P.numUAVs) (n : Fin P.numSlots) :
    collisionLowerBound P qRef qRef m i n =
      ‖qRef m (slotIdx P n) - qRef i (slotIdx P n)‖ ^ 2 := by
  rw [collisionLowerBound_def, real_inner_self_eq_norm_sq]; ring

lemma isFeasibleSubQSCA_def (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
      Fin P.numUAVs → Fin P.numSlots → ℝ) :
    IsFeasibleSubQSCA P a p eta qRef Γ q s =
      (0 ≤ Γ ∧ (∀ m, q m 0 = q m (Fin.last P.numSlots)) ∧
       (∀ m n, ‖q m (slotIdx P n) - q m (trajPrevIdx P n)‖ ≤ P.maxSpeed * P.slotDuration) ∧
       (∀ l m n, a l m n = 1 →
         gHatTerm P p eta s l m n + cTerm P eta l m n - fTermLowerBound P p eta qRef q l m n ≤
           Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2) ∧
       (∀ l k m n, 0 ≤ s l k m n ∧ s l k m n ≤ slackDistLowerBound P qRef q l k m n) ∧
       (∀ m i, m ≠ i → ∀ n, P.minSep ^ 2 ≤ collisionLowerBound P qRef q m i n)) := by rfl

@[simp]
lemma isFeasibleSubQSCA_iff {Γ : ℝ} :
    IsFeasibleSubQSCA P a p eta qRef Γ q s ↔
      0 ≤ Γ ∧ (∀ m, q m 0 = q m (Fin.last P.numSlots)) ∧
      (∀ m n, ‖q m (slotIdx P n) - q m (trajPrevIdx P n)‖ ≤ P.maxSpeed * P.slotDuration) ∧
      (∀ l m n, a l m n = 1 →
        gHatTerm P p eta s l m n + cTerm P eta l m n - fTermLowerBound P p eta qRef q l m n ≤
          Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2) ∧
      (∀ l k m n, 0 ≤ s l k m n ∧ s l k m n ≤ slackDistLowerBound P qRef q l k m n) ∧
      (∀ m i, m ≠ i → ∀ n, P.minSep ^ 2 ≤ collisionLowerBound P qRef q m i n) := by
  rw [isFeasibleSubQSCA_def]

end ApiLemmas

section ReformulationAndBounds

variable (P : AirCompNetwork)
variable {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
variable {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
variable {s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
  Fin P.numUAVs → Fin P.numSlots → ℝ}

lemma IsFeasibleSubQ.gamma_nonneg {Γ : ℝ} (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n) (hq : IsFeasibleSubQ P a p eta Γ q) : 0 ≤ Γ := by
  rw [isFeasibleSubQ_iff] at hq
  have ha0 : ∀ l m n, 0 ≤ a l m n :=
    fun l m n ↦ ((isRelaxedSchedule_iff P).mp ha.toRelaxed).2.2 l m n |>.1
  let l₀ : Fin P.numClusters := ⟨0, P.numClusters_pos⟩
  let n₀ : Fin P.numSlots := ⟨0, P.numSlots_pos⟩
  exact nonneg_of_mul_nonneg_left
    ((clusterSlotMse_nonneg P ha0 hp eta q l₀ n₀).trans (hq.2 l₀ n₀)) (P.mseThreshold_pos l₀)

/-- Exact reformulation of `K_l^2 * mse_{l,m,n}` as `G_{l,m}[n] + C_{l,m}[n] - F_{l,m}[n]`
(`\eqref{Eq:instant MSE_Q}`). -/
theorem alignedSlotMse_eq_g_add_c_sub_f (hp : ∀ l k n, 0 ≤ p l k n)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    (P.clusterSize l : ℝ) ^ 2 * alignedSlotMse P p eta q l m n =
      gTerm P p eta q l m n + cTerm P eta l m n - fTerm P p eta q l m n := by
  have hKpos : (0 : ℝ) < (P.clusterSize l : ℝ) ^ 2 := by
    have := P.clusterSize_pos l; positivity
  rw [alignedSlotMse_def, mul_div_cancel₀ _ hKpos.ne']
  have hterm : ∀ k : Fin (P.clusterSize l),
      (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2 =
        eta l m n ^ 2 * (p l k n * channelGain P q l k m n) + 1 -
          2 * eta l m n * (Real.sqrt (P.refChannelGain * p l k n) *
            (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4)) := by
    intro k
    have hsqp : Real.sqrt (p l k n) ^ 2 = p l k n := Real.sq_sqrt (hp l k n)
    have hsqh : ‖channelCoeff P q l k m n‖ ^ 2 = channelGain P q l k m n :=
      norm_channelCoeff_sq P q l k m n
    have hbase : 0 ≤ P.altitude ^ 2 + uavDistSq P q l k m n := by
      have := P.altitude_pos; have := uavDistSq_nonneg P q l k m n; positivity
    have hpow : Real.sqrt ((P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 2)) =
        (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase]; ring_nf
    have hsqrt : Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ =
        Real.sqrt (P.refChannelGain * p l k n) *
          (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4) := by
      rw [norm_channelCoeff, channelGain_eq_rpow_sq,
        Real.sqrt_mul P.refChannelGain_pos.le, hpow, ← mul_assoc,
        ← Real.sqrt_mul (hp l k n), mul_comm (p l k n) P.refChannelGain]
    calc (eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1) ^ 2
        = eta l m n ^ 2 * (Real.sqrt (p l k n) ^ 2 * ‖channelCoeff P q l k m n‖ ^ 2) + 1 -
            2 * eta l m n * (Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖) := by ring
      _ = eta l m n ^ 2 * (p l k n * channelGain P q l k m n) + 1 -
            2 * eta l m n * (Real.sqrt (P.refChannelGain * p l k n) *
              (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4)) := by
          rw [hsqp, hsqh, hsqrt]
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one,
    ← mul_sum]
  have hsumG :
      (∑ k : Fin (P.clusterSize l), p l k n * channelGain P q l k m n) +
        interferencePower P p q l m n =
      ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
        p l' k n * P.refChannelGain *
          (P.altitude ^ 2 + uavDistSq P q l' k m n) ^ (-P.pathLossExp / 2) := by
    rw [interferencePower_def, add_sum_erase univ
      (fun j ↦ ∑ i : Fin (P.clusterSize j), p j i n * channelGain P q j i m n) (mem_univ l)]
    refine sum_congr rfl fun l' _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [channelGain_eq_rpow_sq, mul_assoc]
  rw [gTerm_def, cTerm_def, fTerm_def]
  have hleft :
      eta l m n ^ 2 * ∑ k : Fin (P.clusterSize l), p l k n * channelGain P q l k m n +
        eta l m n ^ 2 * (interferencePower P p q l m n + P.noiseVar) =
      eta l m n ^ 2 *
        ((∑ k : Fin (P.clusterSize l), p l k n * channelGain P q l k m n) +
          interferencePower P p q l m n) + eta l m n ^ 2 * P.noiseVar := by ring
  calc eta l m n ^ 2 * ∑ k : Fin (P.clusterSize l), p l k n * channelGain P q l k m n +
          (P.clusterSize l : ℝ) -
          2 * eta l m n * ∑ k : Fin (P.clusterSize l),
            Real.sqrt (P.refChannelGain * p l k n) *
              (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4) +
          eta l m n ^ 2 * (interferencePower P p q l m n + P.noiseVar)
      = eta l m n ^ 2 *
          ((∑ k : Fin (P.clusterSize l), p l k n * channelGain P q l k m n) +
            interferencePower P p q l m n) +
          ((P.clusterSize l : ℝ) + eta l m n ^ 2 * P.noiseVar) -
          2 * eta l m n * ∑ k : Fin (P.clusterSize l),
            Real.sqrt (P.refChannelGain * p l k n) *
              (P.altitude ^ 2 + uavDistSq P q l k m n) ^ (-P.pathLossExp / 4) := by
          linarith [hleft]
    _ = _ := by rw [hsumG]

private lemma binary_assoc_unique_one (ha : IsBinarySchedule P a)
    {l : Fin P.numClusters} {m₀ m : Fin P.numUAVs} {n : Fin P.numSlots}
    (hm₀ : a l m₀ n = 1) (hne : m ≠ m₀) : a l m n = 0 := by
  rw [isBinarySchedule_iff] at ha
  rcases ha.2.2 l m n with h0 | h1
  · exact h0
  · exfalso
    have hnonneg : ∀ m' ∈ (univ : Finset (Fin P.numUAVs)), 0 ≤ a l m' n := by
      intro m' _; rcases ha.2.2 l m' n with h0' | h1' <;> linarith
    have hpair : ∑ m' ∈ ({m₀, m} : Finset (Fin P.numUAVs)), a l m' n = 2 := by
      rw [sum_pair hne.symm, hm₀, h1]; norm_num
    have hle := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({m₀, m} : Finset (Fin P.numUAVs))) fun m' hm' _ ↦ hnonneg m' hm'
    linarith [ha.1 l n]

private lemma clusterSlotMse_eq_aligned_of_eq_one (ha : IsBinarySchedule P a)
    {l : Fin P.numClusters} {m₀ : Fin P.numUAVs} {n : Fin P.numSlots} (hm₀ : a l m₀ n = 1) :
    clusterSlotMse P a p eta q l n = alignedSlotMse P p eta q l m₀ n := by
  rw [clusterSlotMse_def, sum_eq_single m₀]
  · rw [hm₀, one_mul]
  · intro m _ hm; rw [binary_assoc_unique_one P ha hm₀ hm, zero_mul]
  · intro hm₀_mem; exact absurd (mem_univ m₀) hm₀_mem

private lemma clusterSlotMse_eq_zero_or_exists_one (ha : IsBinarySchedule P a)
    (l : Fin P.numClusters) (n : Fin P.numSlots) :
    clusterSlotMse P a p eta q l n = 0 ∨
      ∃ m₀ : Fin P.numUAVs,
        a l m₀ n = 1 ∧ clusterSlotMse P a p eta q l n = alignedSlotMse P p eta q l m₀ n := by
  by_cases h : ∃ m₀ : Fin P.numUAVs, a l m₀ n = 1
  · obtain ⟨m₀, hm₀⟩ := h
    exact Or.inr ⟨m₀, hm₀, clusterSlotMse_eq_aligned_of_eq_one P ha hm₀⟩
  · left; rw [clusterSlotMse_def]
    refine sum_eq_zero fun m _ ↦ ?_
    rcases ((isBinarySchedule_iff P).mp ha).2.2 l m n with h0 | h1
    · rw [h0, zero_mul]
    · exact absurd ⟨m, h1⟩ h

/-- Any feasible point of `\eqref{Subproblem:Q reduced}` is feasible for
`\eqref{Subproblem:Q original}`. -/
theorem feasibleSubQReduced_to_feasibleSubQ {Γ : ℝ} (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n) (hred : IsFeasibleSubQReduced P a p eta Γ q s) :
    IsFeasibleSubQ P a p eta Γ q := by
  rw [isFeasibleSubQReduced_iff] at hred
  rcases hred with ⟨hΓ, htraj, hslk, hmse⟩
  rw [isFeasibleSubQ_iff]
  refine ⟨htraj, fun l n ↦ ?_⟩
  rcases clusterSlotMse_eq_zero_or_exists_one P ha l n with hzero | ⟨m₀, hm₀, hcl⟩
  · rw [hzero]; exact mul_nonneg hΓ (P.mseThreshold_pos l).le
  · rw [hcl]
    have hKpos : (0 : ℝ) < (P.clusterSize l : ℝ) ^ 2 := by
      have := P.clusterSize_pos l; positivity
    refine le_of_mul_le_mul_left ?_ hKpos
    rw [alignedSlotMse_eq_g_add_c_sub_f P hp q l m₀ n]
    have hg_le : gTerm P p eta q l m₀ n ≤ gHatTerm P p eta s l m₀ n := by
      rw [gTerm_def, gHatTerm_def]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun l' _ ↦ sum_le_sum fun k _ ↦ ?_)
        (sq_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp l' k n) P.refChannelGain_pos.le)
      have hpos : 0 < P.altitude ^ 2 + s l' k m₀ n := by
        have := P.altitude_pos; have := (hslk l' k m₀ n).1; positivity
      have hle : P.altitude ^ 2 + s l' k m₀ n ≤ P.altitude ^ 2 + uavDistSq P q l' k m₀ n := by
        linarith [(hslk l' k m₀ n).2]
      exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith [P.pathLossExp_pos])
    rw [show (P.clusterSize l : ℝ) ^ 2 * (Γ * P.mseThreshold l) =
      Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 by ring]
    linarith [hg_le, hmse l m₀ n hm₀]

/-- Any feasible point of `\eqref{Subproblem:Q original}` is feasible for
`\eqref{Subproblem:Q reduced}` with tight slack `s = uavDistSq P q`. -/
theorem feasibleSubQ_to_feasibleSubQReduced {Γ : ℝ} (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n) (hq : IsFeasibleSubQ P a p eta Γ q) :
    IsFeasibleSubQReduced P a p eta Γ q (uavDistSq P q) := by
  have hΓ : 0 ≤ Γ := hq.gamma_nonneg P ha hp
  rw [isFeasibleSubQ_iff] at hq
  rcases hq with ⟨htraj, hmse⟩
  rw [isFeasibleSubQReduced_iff]
  refine ⟨hΓ, htraj, fun l' k m n ↦ ⟨uavDistSq_nonneg P q l' k m n, le_rfl⟩,
    fun l m n hm ↦ ?_⟩
  rw [gHatTerm_uavDistSq, ← alignedSlotMse_eq_g_add_c_sub_f P hp q l m n]
  have hcl := clusterSlotMse_eq_aligned_of_eq_one (p := p) (eta := eta) (q := q) P ha hm
  have hle : alignedSlotMse P p eta q l m n ≤ Γ * P.mseThreshold l := by
    rw [← hcl]; exact hmse l n
  have hK : (0 : ℝ) ≤ (P.clusterSize l : ℝ) ^ 2 := sq_nonneg _
  calc (P.clusterSize l : ℝ) ^ 2 * alignedSlotMse P p eta q l m n
      ≤ (P.clusterSize l : ℝ) ^ 2 * (Γ * P.mseThreshold l) :=
        mul_le_mul_of_nonneg_left hle hK
    _ = Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 := by ring

/-- Equivalence between `\eqref{Subproblem:Q original}` and `\eqref{Subproblem:Q reduced}`
(via existence of a nonnegative slack `s`). -/
theorem isFeasibleSubQ_iff_exists_reduced {Γ : ℝ} (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n) :
    IsFeasibleSubQ P a p eta Γ q ↔ ∃ s, IsFeasibleSubQReduced P a p eta Γ q s :=
  ⟨fun hq ↦ ⟨uavDistSq P q, feasibleSubQ_to_feasibleSubQReduced P ha hp hq⟩,
    fun ⟨_, hred⟩ ↦ feasibleSubQReduced_to_feasibleSubQ P ha hp hred⟩

/-- Slacks at the `gHatTerm` singularity `s = -P.altitude ^ 2` violate `IsFeasibleSubQReduced`
because `0 < P.altitude ^ 2`. -/
lemma not_isFeasibleSubQReduced_neg_altitude_sq
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ) (Γ : ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsFeasibleSubQReduced P a p eta Γ q (fun _ _ _ _ ↦ -P.altitude ^ 2) := by
  intro hred
  have hnonneg := (((isFeasibleSubQReduced_iff P).mp hred).2.2.1
    ⟨0, P.numClusters_pos⟩ ⟨0, P.clusterSize_pos _⟩
    ⟨0, P.numUAVs_pos⟩ ⟨0, P.numSlots_pos⟩).1
  have hpos : 0 < P.altitude ^ 2 := sq_pos_of_pos P.altitude_pos
  linarith

/-- Joint convexity of `s ↦ gHatTerm P p eta s l m n` on `{s | ∀ l' k m' n', 0 ≤ s l' k m' n'}`.
-/
theorem convexOn_gHatTerm (hp : ∀ l k n, 0 ≤ p l k n)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    ConvexOn ℝ
      {s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
          Fin P.numUAVs → Fin P.numSlots → ℝ | ∀ l' k m' n', 0 ≤ s l' k m' n'}
      (fun s ↦ gHatTerm P p eta s l m n) := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ w₁ w₂ hw₁ hw₂ _ l' k m' n' ↦
      add_nonneg (mul_nonneg hw₁ (hs₁ l' k m' n')) (mul_nonneg hw₂ (hs₂ l' k m' n')),
      fun s₁ hs₁ s₂ hs₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  have hconv := convexOn_rpow_neg (q := P.pathLossExp / 2) (by linarith [P.pathLossExp_pos])
  simp only [smul_eq_mul]
  rw [gHatTerm_def, gHatTerm_def, gHatTerm_def]
  have hcomb : ∀ l' k,
      (P.altitude ^ 2 + (w₁ * s₁ l' k m n + w₂ * s₂ l' k m n)) ^ (-P.pathLossExp / 2) ≤
        w₁ * (P.altitude ^ 2 + s₁ l' k m n) ^ (-P.pathLossExp / 2) +
          w₂ * (P.altitude ^ 2 + s₂ l' k m n) ^ (-P.pathLossExp / 2) := by
    intro l' k
    have hx₁ : 0 < P.altitude ^ 2 + s₁ l' k m n := by
      have := P.altitude_pos; have := hs₁ l' k m n; positivity
    have hx₂ : 0 < P.altitude ^ 2 + s₂ l' k m n := by
      have := P.altitude_pos; have := hs₂ l' k m n; positivity
    have harg : P.altitude ^ 2 + (w₁ * s₁ l' k m n + w₂ * s₂ l' k m n) =
        w₁ • (P.altitude ^ 2 + s₁ l' k m n) + w₂ • (P.altitude ^ 2 + s₂ l' k m n) := by
      simp only [smul_eq_mul]
      linear_combination -P.altitude ^ 2 * hw
    rw [harg]
    simpa only [smul_eq_mul, neg_div] using hconv.2 hx₁ hx₂ hw₁ hw₂ hw
  have hsum :
      ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
        p l' k n * P.refChannelGain *
          (P.altitude ^ 2 + (w₁ • s₁ + w₂ • s₂) l' k m n) ^ (-P.pathLossExp / 2) ≤
      ∑ l' : Fin P.numClusters,
        (w₁ * ∑ k : Fin (P.clusterSize l'), p l' k n * P.refChannelGain *
            (P.altitude ^ 2 + s₁ l' k m n) ^ (-P.pathLossExp / 2) +
         w₂ * ∑ k : Fin (P.clusterSize l'), p l' k n * P.refChannelGain *
            (P.altitude ^ 2 + s₂ l' k m n) ^ (-P.pathLossExp / 2)) := by
    refine sum_le_sum fun l' _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    have hc : 0 ≤ p l' k n * P.refChannelGain := mul_nonneg (hp l' k n) P.refChannelGain_pos.le
    calc p l' k n * P.refChannelGain *
            (P.altitude ^ 2 + (w₁ • s₁ + w₂ • s₂) l' k m n) ^ (-P.pathLossExp / 2)
        ≤ p l' k n * P.refChannelGain *
            (w₁ * (P.altitude ^ 2 + s₁ l' k m n) ^ (-P.pathLossExp / 2) +
              w₂ * (P.altitude ^ 2 + s₂ l' k m n) ^ (-P.pathLossExp / 2)) :=
          mul_le_mul_of_nonneg_left (hcomb l' k) hc
      _ = w₁ * (p l' k n * P.refChannelGain *
              (P.altitude ^ 2 + s₁ l' k m n) ^ (-P.pathLossExp / 2)) +
            w₂ * (p l' k n * P.refChannelGain *
              (P.altitude ^ 2 + s₂ l' k m n) ^ (-P.pathLossExp / 2)) := by ring
  calc eta l m n ^ 2 * ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
          p l' k n * P.refChannelGain *
            (P.altitude ^ 2 + (w₁ • s₁ + w₂ • s₂) l' k m n) ^ (-P.pathLossExp / 2)
      ≤ eta l m n ^ 2 * ∑ l' : Fin P.numClusters,
          (w₁ * ∑ k : Fin (P.clusterSize l'), p l' k n * P.refChannelGain *
              (P.altitude ^ 2 + s₁ l' k m n) ^ (-P.pathLossExp / 2) +
           w₂ * ∑ k : Fin (P.clusterSize l'), p l' k n * P.refChannelGain *
              (P.altitude ^ 2 + s₂ l' k m n) ^ (-P.pathLossExp / 2)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = w₁ * (eta l m n ^ 2 * ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
            p l' k n * P.refChannelGain *
              (P.altitude ^ 2 + s₁ l' k m n) ^ (-P.pathLossExp / 2)) +
          w₂ * (eta l m n ^ 2 * ∑ l' : Fin P.numClusters, ∑ k : Fin (P.clusterSize l'),
            p l' k n * P.refChannelGain *
              (P.altitude ^ 2 + s₂ l' k m n) ^ (-P.pathLossExp / 2)) := by
        simp_rw [sum_add_distrib, ← mul_sum]; ring

/-- First-order Taylor lower bound `\eqref{Geq:F}`: `F^{lb}_{l,m}[n] ≤ F_{l,m}[n]` for `η ≥ 0`. -/
theorem fTerm_ge_fTermLowerBound
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (heta : 0 ≤ eta l m n) :
    fTermLowerBound P p eta qRef q l m n ≤ fTerm P p eta q l m n := by
  have hconv := convexOn_rpow_neg (q := P.pathLossExp / 4) (by linarith [P.pathLossExp_pos])
  rw [fTermLowerBound_def, fTerm_def, fTerm_def, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  set x₀ : ℝ := P.altitude ^ 2 + uavDistSq P qRef l k m n
  set x : ℝ := P.altitude ^ 2 + uavDistSq P q l k m n
  have hx₀ : 0 < x₀ := by
    have := P.altitude_pos; have := uavDistSq_nonneg P qRef l k m n; positivity
  have hx : 0 < x := by
    have := P.altitude_pos; have := uavDistSq_nonneg P q l k m n; positivity
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ (-(P.pathLossExp / 4)))
      (-(P.pathLossExp / 4) * x₀ ^ (-(P.pathLossExp / 4) - 1)) x₀ := by
    simpa only [id, one_mul] using
      (hasDerivAt_id x₀).rpow_const (p := -(P.pathLossExp / 4)) (Or.inl hx₀.ne')
  have htan := hconv.add_mul_le_of_hasDerivAt hx₀ hx hd
  have hexp : x₀ ^ (-(P.pathLossExp / 4) - 1) = (x₀ ^ ((P.pathLossExp + 4) / 4))⁻¹ := by
    rw [show -(P.pathLossExp / 4) - 1 = -((P.pathLossExp + 4) / 4) by ring, Real.rpow_neg hx₀.le]
  have hdiff : x - x₀ = uavDistSq P q l k m n - uavDistSq P qRef l k m n := by simp [x, x₀]
  rw [hexp, hdiff] at htan
  have hc : 0 ≤ 2 * eta l m n * Real.sqrt (P.refChannelGain * p l k n) := by positivity
  have hmul := mul_le_mul_of_nonneg_left htan hc
  have hden_ne : x₀ ^ ((P.pathLossExp + 4) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx₀ _).ne'
  rw [← neg_div] at hmul
  have heq_lhs :
      2 * eta l m n * Real.sqrt (P.refChannelGain * p l k n) *
        (x₀ ^ (-P.pathLossExp / 4) +
          (-P.pathLossExp / 4) * (x₀ ^ ((P.pathLossExp + 4) / 4))⁻¹ *
            (uavDistSq P q l k m n - uavDistSq P qRef l k m n)) =
      2 * eta l m n * (Real.sqrt (P.refChannelGain * p l k n) * x₀ ^ (-P.pathLossExp / 4)) -
        eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
          (2 * x₀ ^ ((P.pathLossExp + 4) / 4)) *
            (uavDistSq P q l k m n - uavDistSq P qRef l k m n) := by
    rw [mul_comm (p l k n) P.refChannelGain]; field_simp [hden_ne]; ring
  rw [heq_lhs] at hmul
  simpa only [x, mul_assoc] using hmul

/-- Global convexity of `v ↦ ‖v - w‖^2` on any real normed (in particular inner product) space.
-/
theorem convexOn_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : E) :
    ConvexOn ℝ Set.univ (fun v : E ↦ ‖v - w‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpt : a • x + b • y - w = a • (x - w) + b • (y - w) := by
    calc a • x + b • y - w
        = a • x + b • y - (a + b) • w := by rw [hab, one_smul]
      _ = a • (x - w) + b • (y - w) := by module
  have hnorm : ‖a • x + b • y - w‖ ≤ a * ‖x - w‖ + b * ‖y - w‖ := by
    rw [hpt]
    calc ‖a • (x - w) + b • (y - w)‖
        ≤ ‖a • (x - w)‖ + ‖b • (y - w)‖ := norm_add_le _ _
      _ = a * ‖x - w‖ + b * ‖y - w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y - w‖ ^ 2 ≤ (a * ‖x - w‖ + b * ‖y - w‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a • x + b • y - w)]) hnorm
  have hquad : (a * ‖x - w‖ + b * ‖y - w‖) ^ 2 ≤ a * ‖x - w‖ ^ 2 + b * ‖y - w‖ ^ 2 := by
    have ha' : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb' : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    have hdiff : a * ‖x - w‖ ^ 2 + b * ‖y - w‖ ^ 2 - (a * ‖x - w‖ + b * ‖y - w‖) ^ 2 =
        a * b * (‖x - w‖ - ‖y - w‖) ^ 2 := by
      calc a * ‖x - w‖ ^ 2 + b * ‖y - w‖ ^ 2 - (a * ‖x - w‖ + b * ‖y - w‖) ^ 2
          = (a - a ^ 2) * ‖x - w‖ ^ 2 + (b - b ^ 2) * ‖y - w‖ ^ 2 -
              2 * a * b * ‖x - w‖ * ‖y - w‖ := by ring
        _ = (a * b) * ‖x - w‖ ^ 2 + (a * b) * ‖y - w‖ ^ 2 -
              2 * a * b * ‖x - w‖ * ‖y - w‖ := by rw [ha', hb']
        _ = a * b * (‖x - w‖ - ‖y - w‖) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (‖x - w‖ - ‖y - w‖) ^ 2 := by positivity
    linarith
  simpa only [smul_eq_mul] using hsq.trans hquad

/-- Concavity of `q ↦ fTermLowerBound P p eta qRef q l m n` when `η ≥ 0`. -/
theorem concaveOn_fTermLowerBound
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (heta : 0 ≤ eta l m n) :
    ConcaveOn ℝ Set.univ (fun q ↦ fTermLowerBound P p eta qRef q l m n) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  simp only [smul_eq_mul, fTermLowerBound_def]
  have hsum_le :
      ∑ k : Fin (P.clusterSize l),
        (eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
          (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4))) *
        (uavDistSq P (w₁ • q₁ + w₂ • q₂) l k m n - uavDistSq P qRef l k m n) ≤
      w₁ * ∑ k : Fin (P.clusterSize l),
        (eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
          (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4))) *
        (uavDistSq P q₁ l k m n - uavDistSq P qRef l k m n) +
      w₂ * ∑ k : Fin (P.clusterSize l),
        (eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
          (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4))) *
        (uavDistSq P q₂ l k m n - uavDistSq P qRef l k m n) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    have hc : 0 ≤ eta l m n * P.pathLossExp * Real.sqrt (p l k n * P.refChannelGain) /
        (2 * (P.altitude ^ 2 + uavDistSq P qRef l k m n) ^ ((P.pathLossExp + 4) / 4)) := by
      have := P.pathLossExp_pos; have := P.altitude_pos; have := uavDistSq_nonneg P qRef l k m n
      positivity
    have huav : uavDistSq P (w₁ • q₁ + w₂ • q₂) l k m n ≤
        w₁ * uavDistSq P q₁ l k m n + w₂ * uavDistSq P q₂ l k m n := by
      rw [uavDistSq_def, uavDistSq_def, uavDistSq_def]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (convexOn_norm_sq_sub (P.devicePos l k)).2
          (Set.mem_univ (q₁ m (slotIdx P n))) (Set.mem_univ (q₂ m (slotIdx P n))) hw₁ hw₂ hw
    have hdiff : uavDistSq P (w₁ • q₁ + w₂ • q₂) l k m n - uavDistSq P qRef l k m n ≤
        w₁ * (uavDistSq P q₁ l k m n - uavDistSq P qRef l k m n) +
          w₂ * (uavDistSq P q₂ l k m n - uavDistSq P qRef l k m n) := by
      linarith [show (w₁ + w₂) * uavDistSq P qRef l k m n = uavDistSq P qRef l k m n by
        rw [hw, one_mul]]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hc
      _ = _ := by ring
  have hf_eq : w₁ * fTerm P p eta qRef l m n + w₂ * fTerm P p eta qRef l m n =
      fTerm P p eta qRef l m n := by rw [← add_mul, hw, one_mul]
  linarith [hsum_le, hf_eq]

/-- Joint convexity of the SCA MSE surrogate function in `(Γ, q, s)` on the nonnegative slack
domain `0 ≤ s`. -/
theorem convexOn_scaSurrogate (hp : ∀ l k n, 0 ≤ p l k n)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (heta : 0 ≤ eta l m n) :
    ConvexOn ℝ
      {x : ℝ ×
          (Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) ×
          ((l' : Fin P.numClusters) → Fin (P.clusterSize l') →
            Fin P.numUAVs → Fin P.numSlots → ℝ) |
        ∀ l' k m' n', 0 ≤ x.2.2 l' k m' n'}
      (fun x ↦
        gHatTerm P p eta x.2.2 l m n + cTerm P eta l m n -
          fTermLowerBound P p eta qRef x.2.1 l m n -
          x.1 * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2) := by
  refine ⟨fun x₁ hx₁ x₂ hx₂ w₁ w₂ hw₁ hw₂ _ l' k m' n' ↦
      add_nonneg (mul_nonneg hw₁ (hx₁ l' k m' n')) (mul_nonneg hw₂ (hx₂ l' k m' n')),
      fun x₁ hx₁ x₂ hx₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hg := (convexOn_gHatTerm P hp eta l m n).2 hx₁ hx₂ hw₁ hw₂ hw
  have hf := (concaveOn_fTermLowerBound P p qRef l m n heta).2
    (Set.mem_univ x₁.2.1) (Set.mem_univ x₂.2.1) hw₁ hw₂ hw
  simp only [smul_eq_mul] at hg hf
  have hc : w₁ * cTerm P eta l m n + w₂ * cTerm P eta l m n = cTerm P eta l m n := by
    rw [← add_mul, hw, one_mul]
  linarith [hg, hf, hc]

/-- Lower bound `\eqref{Geq:S slack}`: `D^{lb}_{k,m}[n] ≤ ‖q_m[n] - w_k‖^2`. -/
theorem slackDistLowerBound_le (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    slackDistLowerBound P qRef q l k m n ≤ uavDistSq P q l k m n := by
  rw [slackDistLowerBound_def, uavDistSq_def, uavDistSq_def]
  set u := qRef m (slotIdx P n) - P.devicePos l k
  set v := q m (slotIdx P n) - P.devicePos l k
  have hdiff : q m (slotIdx P n) - qRef m (slotIdx P n) = v - u := by simp [u, v]
  have huv : u + (v - u) = v := add_sub_cancel u v
  rw [hdiff]
  have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
    calc ‖v‖ ^ 2 = ‖u + (v - u)‖ ^ 2 := by rw [huv]
      _ = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := norm_add_sq_real u (v - u)
  linarith [sq_nonneg ‖v - u‖]

/-- Affinity of `q ↦ slackDistLowerBound P qRef q l k m n` under affine combinations. -/
theorem slackDistLowerBound_affine_comb
    (qRef q₁ q₂ : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {w₁ w₂ : ℝ} (hw : w₁ + w₂ = 1) (l : Fin P.numClusters) (k : Fin (P.clusterSize l))
    (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    slackDistLowerBound P qRef (w₁ • q₁ + w₂ • q₂) l k m n =
      w₁ * slackDistLowerBound P qRef q₁ l k m n +
        w₂ * slackDistLowerBound P qRef q₂ l k m n := by
  rw [slackDistLowerBound_def, slackDistLowerBound_def, slackDistLowerBound_def]
  have hpt :
      (w₁ • q₁ + w₂ • q₂) m (slotIdx P n) - qRef m (slotIdx P n) =
        w₁ • (q₁ m (slotIdx P n) - qRef m (slotIdx P n)) +
          w₂ • (q₂ m (slotIdx P n) - qRef m (slotIdx P n)) := by
    simp only [Pi.add_apply, Pi.smul_apply]
    calc w₁ • q₁ m (slotIdx P n) + w₂ • q₂ m (slotIdx P n) - qRef m (slotIdx P n)
        = w₁ • q₁ m (slotIdx P n) + w₂ • q₂ m (slotIdx P n) -
            (w₁ + w₂) • qRef m (slotIdx P n) := by rw [hw, one_smul]
      _ = w₁ • (q₁ m (slotIdx P n) - qRef m (slotIdx P n)) +
            w₂ • (q₂ m (slotIdx P n) - qRef m (slotIdx P n)) := by module
  rw [hpt, inner_add_right, inner_smul_right, inner_smul_right]
  have huav : w₁ * uavDistSq P qRef l k m n + w₂ * uavDistSq P qRef l k m n =
      uavDistSq P qRef l k m n := by rw [← add_mul, hw, one_mul]
  linarith [huav]

/-- Lower bound `\eqref{Geq:Q collision}`: `d^{lb}_{m,i}[n] ≤ ‖q_m[n] - q_i[n]‖^2`. -/
theorem collisionLowerBound_le (m i : Fin P.numUAVs) (n : Fin P.numSlots) :
    collisionLowerBound P qRef q m i n ≤
      ‖q m (slotIdx P n) - q i (slotIdx P n)‖ ^ 2 := by
  rw [collisionLowerBound_def]
  set u := qRef m (slotIdx P n) - qRef i (slotIdx P n)
  set v := q m (slotIdx P n) - q i (slotIdx P n)
  have hsq : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real v u
  linarith [sq_nonneg ‖v - u‖, real_inner_comm u v]

/-- Affinity of `q ↦ collisionLowerBound P qRef q m i n` under affine combinations. -/
theorem collisionLowerBound_affine_comb
    (qRef q₁ q₂ : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {w₁ w₂ : ℝ} (hw : w₁ + w₂ = 1) (m i : Fin P.numUAVs) (n : Fin P.numSlots) :
    collisionLowerBound P qRef (w₁ • q₁ + w₂ • q₂) m i n =
      w₁ * collisionLowerBound P qRef q₁ m i n +
        w₂ * collisionLowerBound P qRef q₂ m i n := by
  rw [collisionLowerBound_def, collisionLowerBound_def, collisionLowerBound_def]
  have hpt :
      (w₁ • q₁ + w₂ • q₂) m (slotIdx P n) - (w₁ • q₁ + w₂ • q₂) i (slotIdx P n) =
        w₁ • (q₁ m (slotIdx P n) - q₁ i (slotIdx P n)) +
          w₂ • (q₂ m (slotIdx P n) - q₂ i (slotIdx P n)) := by
    simp only [Pi.add_apply, Pi.smul_apply]; module
  rw [hpt, inner_add_right, inner_smul_right, inner_smul_right]
  have hnorm : w₁ * ‖qRef m (slotIdx P n) - qRef i (slotIdx P n)‖ ^ 2 +
      w₂ * ‖qRef m (slotIdx P n) - qRef i (slotIdx P n)‖ ^ 2 =
      ‖qRef m (slotIdx P n) - qRef i (slotIdx P n)‖ ^ 2 := by rw [← add_mul, hw, one_mul]
  linarith [hnorm]

end ReformulationAndBounds

section SCASubproblem

variable (P : AirCompNetwork)
variable {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
variable {eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
variable {qRef q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)}
variable {s : (l' : Fin P.numClusters) → Fin (P.clusterSize l') →
  Fin P.numUAVs → Fin P.numSlots → ℝ}

/-- Joint convexity of the feasible set of the SCA trajectory subproblem
`\eqref{Subproblem:Q solved}` in `(Γ, q, s)`. -/
theorem convex_feasibleSubQSCA
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (hp : ∀ l k n, 0 ≤ p l k n) (heta : ∀ l m n, 0 ≤ eta l m n)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ
      {x : ℝ ×
          (Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2)) ×
          ((l' : Fin P.numClusters) → Fin (P.clusterSize l') →
            Fin P.numUAVs → Fin P.numSlots → ℝ) |
        IsFeasibleSubQSCA P a p eta qRef x.1 x.2.1 x.2.2} := by
  rintro ⟨Γ₁, q₁, s₁⟩ hx₁ ⟨Γ₂, q₂, s₂⟩ hx₂ w₁ w₂ hw₁ hw₂ hw
  simp only [Set.mem_ofPred_eq, isFeasibleSubQSCA_iff] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨hΓ₁, hper₁, hspd₁, hmse₁, hslk₁, hcol₁⟩
  rcases hx₂ with ⟨hΓ₂, hper₂, hspd₂, hmse₂, hslk₂, hcol₂⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hw₁ hΓ₁) (mul_nonneg hw₂ hΓ₂), ?_, ?_, ?_, ?_, ?_⟩
  · intro m; simp only [Pi.add_apply, Pi.smul_apply, hper₁ m, hper₂ m]
  · intro m n
    have hdiff :
        (w₁ • q₁ + w₂ • q₂) m (slotIdx P n) - (w₁ • q₁ + w₂ • q₂) m (trajPrevIdx P n) =
          w₁ • (q₁ m (slotIdx P n) - q₁ m (trajPrevIdx P n)) +
            w₂ • (q₂ m (slotIdx P n) - q₂ m (trajPrevIdx P n)) := by
      simp only [Pi.add_apply, Pi.smul_apply]; module
    rw [hdiff]
    calc ‖w₁ • (q₁ m (slotIdx P n) - q₁ m (trajPrevIdx P n)) +
            w₂ • (q₂ m (slotIdx P n) - q₂ m (trajPrevIdx P n))‖
        ≤ ‖w₁ • (q₁ m (slotIdx P n) - q₁ m (trajPrevIdx P n))‖ +
            ‖w₂ • (q₂ m (slotIdx P n) - q₂ m (trajPrevIdx P n))‖ := norm_add_le _ _
      _ = w₁ * ‖q₁ m (slotIdx P n) - q₁ m (trajPrevIdx P n)‖ +
            w₂ * ‖q₂ m (slotIdx P n) - q₂ m (trajPrevIdx P n)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hw₁, Real.norm_of_nonneg hw₂]
      _ ≤ w₁ * (P.maxSpeed * P.slotDuration) + w₂ * (P.maxSpeed * P.slotDuration) :=
          add_le_add (mul_le_mul_of_nonneg_left (hspd₁ m n) hw₁)
            (mul_le_mul_of_nonneg_left (hspd₂ m n) hw₂)
      _ = P.maxSpeed * P.slotDuration := by rw [← add_mul, hw, one_mul]
  · intro l m n ha_eq
    have hconv := (convexOn_scaSurrogate P hp qRef l m n (heta l m n)).2
      (x := (Γ₁, q₁, s₁)) (y := (Γ₂, q₂, s₂))
      (fun l' k m' n' ↦ (hslk₁ l' k m' n').1) (fun l' k m' n' ↦ (hslk₂ l' k m' n').1)
      hw₁ hw₂ hw
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hconv
    have h1 : gHatTerm P p eta s₁ l m n + cTerm P eta l m n -
        fTermLowerBound P p eta qRef q₁ l m n -
        Γ₁ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 ≤ 0 :=
      sub_nonpos.mpr (hmse₁ l m n ha_eq)
    have h2 : gHatTerm P p eta s₂ l m n + cTerm P eta l m n -
        fTermLowerBound P p eta qRef q₂ l m n -
        Γ₂ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 ≤ 0 :=
      sub_nonpos.mpr (hmse₂ l m n ha_eq)
    exact sub_nonpos.mp (hconv.trans
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw₁ h1)
        (mul_nonpos_of_nonneg_of_nonpos hw₂ h2)))
  · intro l k m n
    refine ⟨add_nonneg (mul_nonneg hw₁ (hslk₁ l k m n).1) (mul_nonneg hw₂ (hslk₂ l k m n).1), ?_⟩
    rw [slackDistLowerBound_affine_comb P qRef q₁ q₂ hw]
    exact add_le_add (mul_le_mul_of_nonneg_left (hslk₁ l k m n).2 hw₁)
      (mul_le_mul_of_nonneg_left (hslk₂ l k m n).2 hw₂)
  · intro m i hmi n
    rw [collisionLowerBound_affine_comb P qRef q₁ q₂ hw]
    calc P.minSep ^ 2 = w₁ * P.minSep ^ 2 + w₂ * P.minSep ^ 2 := by rw [← add_mul, hw, one_mul]
      _ ≤ w₁ * collisionLowerBound P qRef q₁ m i n +
            w₂ * collisionLowerBound P qRef q₂ m i n :=
          add_le_add (mul_le_mul_of_nonneg_left (hcol₁ m i hmi n) hw₁)
            (mul_le_mul_of_nonneg_left (hcol₂ m i hmi n) hw₂)

/-- Every feasible point of `\eqref{Subproblem:Q solved}` is feasible for the slack reformulation
`\eqref{Subproblem:Q reduced}`. -/
theorem feasibleSubQSCA_to_feasibleSubQReduced {Γ : ℝ}
    (heta : ∀ l m n, 0 ≤ eta l m n)
    (hsca : IsFeasibleSubQSCA P a p eta qRef Γ q s) :
    IsFeasibleSubQReduced P a p eta Γ q s := by
  rw [isFeasibleSubQSCA_iff] at hsca
  rcases hsca with ⟨hΓ, hper, hspd, hmse, hslk, hcol⟩
  rw [isFeasibleSubQReduced_iff, isFeasibleTrajectory_iff]
  refine ⟨hΓ, ⟨hper, hspd, fun m i hmi n ↦ ?_⟩, fun l' k m n ↦ ?_, fun l m n ha_eq ↦ ?_⟩
  · have hsq : P.minSep ^ 2 ≤ ‖q m (slotIdx P n) - q i (slotIdx P n)‖ ^ 2 :=
      (hcol m i hmi n).trans (collisionLowerBound_le P m i n)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  · exact ⟨(hslk l' k m n).1, (hslk l' k m n).2.trans (slackDistLowerBound_le P l' k m n)⟩
  · have hf := fTerm_ge_fTermLowerBound P p qRef q l m n (heta l m n)
    linarith [hmse l m n ha_eq]

/-- Every feasible point `(Γ, q, s)` of `\eqref{Subproblem:Q solved}` gives a feasible solution
`(Γ, q)` of the original trajectory subproblem `\eqref{Subproblem:Q original}`. -/
theorem feasibleSubQSCA_to_feasibleSubQ {Γ : ℝ} (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n) (heta : ∀ l m n, 0 ≤ eta l m n)
    (hsca : IsFeasibleSubQSCA P a p eta qRef Γ q s) :
    IsFeasibleSubQ P a p eta Γ q :=
  feasibleSubQReduced_to_feasibleSubQ P ha hp
    (feasibleSubQSCA_to_feasibleSubQReduced P heta hsca)

/-- Any feasible trajectory `qRef` of `\eqref{Subproblem:Q original}` with ratio `Γ` yields the
feasible SCA point `(Γ, qRef, uavDistSq P qRef)` for `\eqref{Subproblem:Q solved}` around `qRef`.
-/
theorem feasibleSubQ_self_to_feasibleSubQSCA {Γ : ℝ} (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n)
    (hqRef : IsFeasibleSubQ P a p eta Γ qRef) :
    IsFeasibleSubQSCA P a p eta qRef Γ qRef (uavDistSq P qRef) := by
  have hΓ : 0 ≤ Γ := hqRef.gamma_nonneg P ha hp
  rw [isFeasibleSubQ_iff, isFeasibleTrajectory_iff] at hqRef
  rcases hqRef with ⟨⟨hper, hspd, hcol⟩, hmse⟩
  rw [isFeasibleSubQSCA_iff]
  refine ⟨hΓ, hper, hspd, fun l m n hm ↦ ?_, fun l k m n ↦ ?_, fun m i hmi n ↦ ?_⟩
  · rw [gHatTerm_uavDistSq, fTermLowerBound_self,
      ← alignedSlotMse_eq_g_add_c_sub_f P hp qRef l m n]
    have hcl := clusterSlotMse_eq_aligned_of_eq_one (p := p) (eta := eta) (q := qRef) P ha hm
    have hle : alignedSlotMse P p eta qRef l m n ≤ Γ * P.mseThreshold l := by
      rw [← hcl]; exact hmse l n
    have hK : (0 : ℝ) ≤ (P.clusterSize l : ℝ) ^ 2 := sq_nonneg _
    calc (P.clusterSize l : ℝ) ^ 2 * alignedSlotMse P p eta qRef l m n
        ≤ (P.clusterSize l : ℝ) ^ 2 * (Γ * P.mseThreshold l) :=
          mul_le_mul_of_nonneg_left hle hK
      _ = Γ * P.mseThreshold l * (P.clusterSize l : ℝ) ^ 2 := by ring
  · exact ⟨uavDistSq_nonneg P qRef l k m n, by simp⟩
  · rw [collisionLowerBound_self]
    exact pow_le_pow_left₀ P.minSep_nonneg (hcol m i hmi n) 2

private lemma bddBelow_subQ (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (ha : IsBinarySchedule P a) (hp : ∀ l k n, 0 ≤ p l k n) :
    BddBelow {Γ : ℝ | ∃ q, IsFeasibleSubQ P a p eta Γ q} :=
  ⟨0, fun _ ⟨_, h⟩ ↦ h.gamma_nonneg P ha hp⟩

/-- When the SCA subproblem `\eqref{Subproblem:Q solved}` has a nonempty feasible set, its
optimal objective value upper-bounds the optimal value of `\eqref{Subproblem:Q original}`. -/
theorem sInf_subQ_le_sInf_subQSCA_of_nonempty (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n) (heta : ∀ l m n, 0 ≤ eta l m n)
    (qRef : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ({Γ : ℝ | ∃ q s, IsFeasibleSubQSCA P a p eta qRef Γ q s}).Nonempty) :
    sInf {Γ : ℝ | ∃ q, IsFeasibleSubQ P a p eta Γ q} ≤
      sInf {Γ : ℝ | ∃ q s, IsFeasibleSubQSCA P a p eta qRef Γ q s} := by
  refine csInf_le_csInf (bddBelow_subQ P eta ha hp) hne ?_
  rintro Γ ⟨q, s, hsca⟩
  exact ⟨q, feasibleSubQSCA_to_feasibleSubQ P ha hp heta hsca⟩

/-- Whenever `qRef` is feasible for `\eqref{Subproblem:Q original}` with ratio `ΓRef`, the
optimal value of `\eqref{Subproblem:Q solved}` around `qRef` lies between the optimal value of
`\eqref{Subproblem:Q original}` and `ΓRef`. -/
theorem sInf_subQ_le_sInf_subQSCA (ha : IsBinarySchedule P a)
    (hp : ∀ l k n, 0 ≤ p l k n) (heta : ∀ l m n, 0 ≤ eta l m n) {ΓRef : ℝ}
    (hqRef : IsFeasibleSubQ P a p eta ΓRef qRef) :
    sInf {Γ : ℝ | ∃ q, IsFeasibleSubQ P a p eta Γ q} ≤
        sInf {Γ : ℝ | ∃ q s, IsFeasibleSubQSCA P a p eta qRef Γ q s} ∧
      sInf {Γ : ℝ | ∃ q s, IsFeasibleSubQSCA P a p eta qRef Γ q s} ≤ ΓRef := by
  have hself := feasibleSubQ_self_to_feasibleSubQSCA P ha hp hqRef
  have hmem : ΓRef ∈ {Γ : ℝ | ∃ q s, IsFeasibleSubQSCA P a p eta qRef Γ q s} :=
    ⟨qRef, uavDistSq P qRef, hself⟩
  have hbdd : BddBelow {Γ : ℝ | ∃ q s, IsFeasibleSubQSCA P a p eta qRef Γ q s} :=
    ⟨0, fun _ ⟨_, _, h⟩ ↦ ((isFeasibleSubQSCA_iff P).mp h).1⟩
  exact ⟨sInf_subQ_le_sInf_subQSCA_of_nonempty P ha hp heta qRef ⟨ΓRef, hmem⟩,
    csInf_le hbdd hmem⟩

end SCASubproblem

end Papers.arxiv_2210_10963
