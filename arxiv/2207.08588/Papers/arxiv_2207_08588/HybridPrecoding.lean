/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asil Koc, Tho Le-Ngoc, "Nature-Inspired
   Intelligent {\alpha}-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
   Multiple-Output Systems", arXiv:2207.08588 (v1), https://arxiv.org/abs/2207.08588. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08588.SystemModel
public import Papers.arxiv_2207_08588.AlphaFairnessLimits
public import Papers.arxiv_2207_08588.AnalogBeamformer
public import Papers.arxiv_2207_08588.PrecoderCalculus
public import Papers.arxiv_2207_08588.DigitalPrecoder
public import Papers.arxiv_2207_08588.Metaheuristics

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# End-to-End NI-$\alpha$HP Hybrid Precoding Synthesis and Non-Degenerate Witness

Formalization of Algorithm 6 (`\label{alg_NIaHP}`, NI-$\alpha$HP) combining Stage 1 (Section IV.A
analog RF beamformer) and Stage 2 (Section IV.B Proposition 1 digital BB precoder and
Algorithms 1–5 metaheuristic optimizers), together with existence of global $\alpha$-fair
precoders and a concrete multi-user multi-group mmWave MIMO witness instantiating every component
simultaneously, in Asil Koc and Tho Le-Ngoc, *Nature-Inspired Intelligent $\alpha$-Fair Hybrid
Precoding in Multiuser Massive Multiple-Input Multiple-Output Systems* (`arXiv:2207.08588v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08588.unpackSearchAgent`,
  `Papers.arxiv_2207_08588.packSearchAgent`,
  `Papers.arxiv_2207_08588.isFeasibleAgent_unpack_iff`:
  isomorphism between normalized `2K`-dimensional unit-cube vectors `Fin (K + K) → ℝ` and
  power/dual coordinate pairs `(Fin K → ℝ) × (Fin K → ℝ)`.
- `Papers.arxiv_2207_08588.sinr_pos_optBBVec`,
  `Papers.arxiv_2207_08588.ueRate_pos_optBBVec`,
  `Papers.arxiv_2207_08588.hpAlphaFairObj_ne_bot_optBBVec`:
  positive-definite resolvent alignment proving `0 < sinr`, `0 < ueRate`, and finite objective
  value whenever user powers and effective channels are strictly positive/nonzero.
- `Papers.arxiv_2207_08588.upperSemicontinuous_hpAlphaFairObj`,
  `Papers.arxiv_2207_08588.exists_isMaxOn_hpAlphaFairObj`:
  upper semicontinuity of `hpAlphaFairObj` and compactness existence of global maximizers on
  the digital BB power ball `{B | bbNormSq B ≤ P_T}`.
- `Papers.arxiv_2207_08588.niAlphaHP_rfBeamformer`,
  `Papers.arxiv_2207_08588.niAlphaFairAgentObj`,
  `Papers.arxiv_2207_08588.niAlphaHP_feasible_of_agent`,
  `Papers.arxiv_2207_08588.niAlphaHP_stage2_optimality`:
  Stage-1 RF beamformer, Stage-2 decoded hybrid precoder feasibility (`IsFeasibleHP`), exact
  transmit-power saturation, and optimality equivalence with `\eqref{eq_obj_2_BB}` and
  `\eqref{eq_obj_3_BB}`.
- `Papers.arxiv_2207_08588.niAlphaHP_pso_feasible_and_monotone`,
  `Papers.arxiv_2207_08588.niAlphaHP_gwo_feasible_and_monotone`,
  `Papers.arxiv_2207_08588.niAlphaHP_aco_feasible_and_monotone`,
  `Papers.arxiv_2207_08588.niAlphaHP_cs_feasible_and_monotone`,
  `Papers.arxiv_2207_08588.niAlphaHP_fa_feasible_and_monotone`:
  end-to-end Algorithm 6 monotonicity and iterative feasibility (`IsFeasibleHP` + exact
  `P_T` power saturation) for all five NI-$\alpha$HP metaheuristics.
- `Papers.arxiv_2207_08588.exists_joint_nondegenerate_mimo_witness`:
  concrete `M = 4`, `G = 2`, `K = 2`, `L = 2` multipath MIMO witness jointly satisfying
  `IsGroupQuantPair`, `IsConstantModulus`, semi-unitarity, nonzero effective channels,
  `IsFeasibleHP`, strict SINR/rate positivity, Jain's fairness bounds, and PSO/GWO iterative
  monotonicity.

## Source correspondence

- `\label{alg_NIaHP}` (`L1505–1561`): `niAlphaHP_rfBeamformer`, `niAlphaFairAgentObj`,
  `niAlphaHP_feasible_of_agent`, `niAlphaHP_stage2_optimality`, and the five
  `niAlphaHP_*_feasible_and_monotone` theorems.
- `\eqref{eq_search_agent}`–`\eqref{eq_obj_3_BB}`: `unpackSearchAgent`, `packSearchAgent`,
  `isFeasibleAgent_unpack_iff`, `exists_isMaxOn_hpAlphaFairObj`.
- Sections II–V joint integration: `exists_joint_nondegenerate_mimo_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08588

open Complex Matrix Optimization
open scoped ComplexOrder InnerProductSpace

/-! ### Normalized `2K` search-agent packing and unpacking -/

section AgentPacking

/-- Split a `2K`-dimensional search-agent vector `v : Fin (K + K) → ℝ` (`\eqref{eq_search_agent}`)
into normalized power weights `p̂` and dual weights `β̂`. -/
def unpackSearchAgent {K : ℕ} (v : Fin (K + K) → ℝ) : (Fin K → ℝ) × (Fin K → ℝ) :=
  (fun k ↦ v (Fin.castAdd K k), fun k ↦ v (Fin.natAdd K k))

/-- Definitional unfolding of `unpackSearchAgent`. -/
theorem unpackSearchAgent_def {K : ℕ} (v : Fin (K + K) → ℝ) :
    unpackSearchAgent v = (fun k ↦ v (Fin.castAdd K k), fun k ↦ v (Fin.natAdd K k)) := by
  rw [unpackSearchAgent]

/-- First-component evaluation of `unpackSearchAgent`. -/
@[simp]
theorem unpackSearchAgent_fst {K : ℕ} (v : Fin (K + K) → ℝ) (k : Fin K) :
    (unpackSearchAgent v).1 k = v (Fin.castAdd K k) := by
  rw [unpackSearchAgent_def]

/-- Second-component evaluation of `unpackSearchAgent`. -/
@[simp]
theorem unpackSearchAgent_snd {K : ℕ} (v : Fin (K + K) → ℝ) (k : Fin K) :
    (unpackSearchAgent v).2 k = v (Fin.natAdd K k) := by
  rw [unpackSearchAgent_def]

/-- Concatenate a pair `(p̂, β̂)` into a `2K`-dimensional vector `Fin (K + K) → ℝ`. -/
def packSearchAgent {K : ℕ} (a : (Fin K → ℝ) × (Fin K → ℝ)) : Fin (K + K) → ℝ :=
  fun i ↦ Fin.addCases a.1 a.2 i

/-- Definitional unfolding of `packSearchAgent`. -/
theorem packSearchAgent_def {K : ℕ} (a : (Fin K → ℝ) × (Fin K → ℝ)) :
    packSearchAgent a = fun i ↦ Fin.addCases a.1 a.2 i := by
  funext i
  rw [packSearchAgent]

/-- `unpackSearchAgent` left-inverts `packSearchAgent`. -/
@[simp]
theorem unpackSearchAgent_packSearchAgent {K : ℕ} (a : (Fin K → ℝ) × (Fin K → ℝ)) :
    unpackSearchAgent (packSearchAgent a) = a := by
  ext k
  · rw [unpackSearchAgent_fst, packSearchAgent_def]
    dsimp only
    rw [Fin.addCases_left]
  · rw [unpackSearchAgent_snd, packSearchAgent_def]
    dsimp only
    rw [Fin.addCases_right]

/-- `packSearchAgent` left-inverts `unpackSearchAgent`. -/
@[simp]
theorem packSearchAgent_unpackSearchAgent {K : ℕ} (v : Fin (K + K) → ℝ) :
    packSearchAgent (unpackSearchAgent v) = v := by
  ext i
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [packSearchAgent_def]
    dsimp only
    rw [Fin.addCases_left, unpackSearchAgent_fst]
  · rw [packSearchAgent_def]
    dsimp only
    rw [Fin.addCases_right, unpackSearchAgent_snd]

/-- Membership of `v` in `unitBox (K + K)` is equivalent to all coordinates of
`unpackSearchAgent v` lying in `[0, 1]`. -/
theorem mem_unitBox_unpack_iff {K : ℕ} {v : Fin (K + K) → ℝ} :
    v ∈ unitBox (K + K) ↔
      ∀ k : Fin K,
        (unpackSearchAgent v).1 k ∈ Set.Icc (0 : ℝ) 1 ∧
          (unpackSearchAgent v).2 k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_unitBox_iff]
  constructor
  · intro hv k
    exact ⟨hv (Fin.castAdd K k), hv (Fin.natAdd K k)⟩
  · intro h i
    refine Fin.addCases (fun k ↦ (h k).1) (fun k ↦ (h k).2) i

/-- Equivalence between `IsFeasibleAgent K (unpackSearchAgent v)` and `v ∈ unitBox (K + K)` with
strictly positive power and dual block sums. -/
theorem isFeasibleAgent_unpack_iff {K : ℕ} {v : Fin (K + K) → ℝ} :
    IsFeasibleAgent K (unpackSearchAgent v) ↔
      v ∈ unitBox (K + K) ∧
        0 < ∑ k : Fin K, (unpackSearchAgent v).1 k ∧
          0 < ∑ k : Fin K, (unpackSearchAgent v).2 k := by
  rw [isFeasibleAgent_iff, mem_unitBox_unpack_iff]

/-- Any `v ∈ unitBox (K + K)` with at least one positive coordinate in each `K`-block gives a
feasible search agent. -/
theorem isFeasibleAgent_unpack_of_mem_unitBox_of_pos {K : ℕ} {v : Fin (K + K) → ℝ}
    (hv : v ∈ unitBox (K + K)) (h₁ : ∃ k : Fin K, 0 < (unpackSearchAgent v).1 k)
    (h₂ : ∃ k : Fin K, 0 < (unpackSearchAgent v).2 k) :
    IsFeasibleAgent K (unpackSearchAgent v) := by
  have hmem := mem_unitBox_unpack_iff.1 hv
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine isFeasibleAgent_unpack_iff.2 ⟨hv, ?_, ?_⟩
  · exact Finset.sum_pos' (fun k _ ↦ (hmem k).1.1) ⟨k₁, Finset.mem_univ k₁, hk₁⟩
  · exact Finset.sum_pos' (fun k _ ↦ (hmem k).2.1) ⟨k₂, Finset.mem_univ k₂, hk₂⟩

end AgentPacking

/-! ### Positive-definite alignment and global maximizer existence -/

section ResolventAndExistence

/-- Because `kktDualMatrix` is positive definite, its resolvent aligns positively with
`effectiveChannelVec F (h k)`, guaranteeing strict SINR positivity whenever `0 < p k` and
`effectiveChannelVec F (h k) ≠ 0`. -/
theorem re_inner_optBBVec_pos {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {p β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) {k : Fin K}
    (hp : 0 < p k) (hk : effectiveChannelVec F (h k) ≠ 0) :
    0 < Complex.re ⟪effectiveChannelVec F (h k), optBBVec h F σSq p β k⟫_ℂ := by
  let w := kktResolventDir h F σSq β k
  have hw_ne : w ≠ 0 := kktResolventDir_ne_zero h F hσ hβ hk
  have hw_lp : WithLp.ofLp w ≠ 0 := fun h0 ↦ hw_ne (WithLp.ofLp_injective 2 h0)
  have hA_pd : (kktDualMatrix h F σSq β).PosDef := kktDualMatrix_posDef h F hσ hβ
  have hre_w : 0 < Complex.re
      (star (WithLp.ofLp w) ⬝ᵥ (kktDualMatrix h F σSq β *ᵥ WithLp.ofLp w)) := by
    simpa [RCLike.re_to_complex] using hA_pd.re_dotProduct_pos hw_lp
  have hAw : kktDualMatrix h F σSq β *ᵥ WithLp.ofLp w =
      WithLp.ofLp (effectiveChannelVec F (h k)) :=
    kktDualMatrix_mulVec_kktResolventDir h F hσ hβ k
  have hin_w : 0 < Complex.re ⟪effectiveChannelVec F (h k), w⟫_ℂ := by
    rw [← inner_conj_symm, Complex.conj_re, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simpa [hAw] using hre_w
  let c : ℝ := Real.sqrt (p k) / ‖w‖
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.2 hp) (norm_pos_iff.2 hw_ne)
  have hopt_eq : optBBVec h F σSq p β k = (c : ℂ) • w := by
    rw [optBBVec_def, smul_smul, Complex.ofReal_div, div_eq_mul_inv]
  rw [hopt_eq, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  exact mul_pos hc_pos hin_w

/-- Whenever `0 < σSq`, `∀ u, 0 ≤ β u`, `0 < p k`, and `effectiveChannelVec F (h k) ≠ 0`, the
Proposition 1 precoder `optBBVec h F σSq p β` achieves strictly positive SINR at UE `k`. -/
theorem sinr_pos_optBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {p β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) {k : Fin K}
    (hp : 0 < p k) (hk : effectiveChannelVec F (h k) ≠ 0) :
    0 < sinr h F (optBBVec h F σSq p β) σSq k := by
  rw [sinr_eq_norm_inner_sq]
  have hre_pos := re_inner_optBBVec_pos h F hσ hβ hp hk
  have hin_ne : ⟪effectiveChannelVec F (h k), optBBVec h F σSq p β k⟫_ℂ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hden : 0 < (∑ u ∈ Finset.univ.erase k,
      ‖⟪effectiveChannelVec F (h k), optBBVec h F σSq p β u⟫_ℂ‖ ^ 2) + σSq :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ
  exact div_pos (sq_pos_of_pos (norm_pos_iff.2 hin_ne)) hden

/-- Whenever `0 < σSq`, `∀ u, 0 ≤ β u`, `0 < p k`, and `effectiveChannelVec F (h k) ≠ 0`, the
Proposition 1 precoder achieves strictly positive UE rate at UE `k`. -/
theorem ueRate_pos_optBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {p β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) {k : Fin K}
    (hp : 0 < p k) (hk : effectiveChannelVec F (h k) ≠ 0) :
    0 < ueRate h F (optBBVec h F σSq p β) σSq k :=
  ueRate_pos_of_sinr_pos h F (optBBVec h F σSq p β) (sinr_pos_optBBVec h F hσ hβ hp hk)

/-- Whenever `0 < σSq`, `∀ u, 0 ≤ β u`, all user powers `0 < p k`, and all effective channels are
nonzero, `hpAlphaFairObj α h F (optBBVec h F σSq p β) σSq` is finite (`≠ ⊥`) for all `α : ℝ`. -/
theorem hpAlphaFairObj_ne_bot_optBBVec {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {p β : Fin K → ℝ} (hp : ∀ k : Fin K, 0 < p k)
    (hβ : ∀ u : Fin K, 0 ≤ β u) (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0) :
    hpAlphaFairObj α h F (optBBVec h F σSq p β) σSq ≠ ⊥ := by
  rw [hpAlphaFairObj_def, alphaFairnessObj_ne_bot_iff]
  intro k
  exact alphaUtility_ne_bot_iff.2 (Or.inl (ueRate_pos_optBBVec h F hσ hβ (hp k) (hchan k)))

private lemma continuous_sinr_of_pos {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    Continuous (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦ sinr h F B σSq k) := by
  have hinner : ∀ u : Fin K, Continuous (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦
      ‖⟪effectiveChannelVec F (h k), B u⟫_ℂ‖ ^ 2) := fun u ↦
    ((continuous_const.inner (continuous_apply u)).norm).pow 2
  have hnum : Continuous (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦
      ‖⟪effectiveChannelVec F (h k), B k⟫_ℂ‖ ^ 2) := hinner k
  have hsum_cont : Continuous (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦
      ∑ u ∈ Finset.univ.erase k, ‖⟪effectiveChannelVec F (h k), B u⟫_ℂ‖ ^ 2) := by
    induction (Finset.univ.erase k) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hinner a).add ih
  have hden : Continuous (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦ sinrDenom h F B σSq k) := by
    simp_rw [sinrDenom_def]
    exact hsum_cont.add continuous_const
  have hsinr_eq : (fun B ↦ sinr h F B σSq k) =
      fun B ↦ ‖⟪effectiveChannelVec F (h k), B k⟫_ℂ‖ ^ 2 / sinrDenom h F B σSq k := by
    ext B
    exact sinr_eq_div_sinrDenom h F B σSq k
  rw [hsinr_eq]
  exact hnum.div hden fun B ↦ (sinrDenom_pos h F B hσ k).ne'

private lemma continuous_ueRate_of_pos {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) :
    Continuous (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦ ueRate h F B σSq) := by
  refine continuous_pi fun k ↦ ?_
  have hrate_eq : (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦ ueRate h F B σSq k) =
      fun B ↦ Real.log (1 + sinr h F B σSq k) / Real.log 2 := by
    ext B
    rw [ueRate_def, Real.logb]
  rw [hrate_eq]
  refine (Continuous.log (continuous_const.add (continuous_sinr_of_pos h F hσ k)) ?_).div_const _
  intro B
  change (1 : ℝ) + sinr h F B σSq k ≠ 0
  linarith [sinr_nonneg h F B hσ.le k]

/-- For `0 < σSq`, the hybrid precoding objective `B ↦ hpAlphaFairObj α h F B σSq` is upper
semicontinuous on `Fin K → EuclideanSpace ℂ (Fin N_RF)`. -/
theorem upperSemicontinuous_hpAlphaFairObj {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) :
    UpperSemicontinuous (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦
      hpAlphaFairObj α h F B σSq) := by
  have hcomp : (fun B : Fin K → EuclideanSpace ℂ (Fin N_RF) ↦ hpAlphaFairObj α h F B σSq) =
      alphaFairnessObj α ∘ fun B ↦ ueRate h F B σSq := by
    ext B
    exact hpAlphaFairObj_def α h F B σSq
  rw [hcomp]
  exact (upperSemicontinuous_alphaFairnessObj α).comp (continuous_ueRate_of_pos h F hσ)

/-- **Existence of optimal digital baseband precoders**: for `0 < σSq` and `0 ≤ P_T`, the compact
power ball `{B | bbNormSq B ≤ P_T}` admits a global maximizer `BStar` of `hpAlphaFairObj α h F ·
σSq`. (When `K > 0`, `0 < P_T`, and all effective channels are nonzero, finiteness `≠ ⊥` at any
such maximizer follows separately via `hpAlphaFairObj_ne_bot_optBBVec`, as established inside
`niAlphaHP_stage2_optimality`.) -/
theorem exists_isMaxOn_hpAlphaFairObj {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq P_T : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P_T) :
    ∃ BStar : Fin K → EuclideanSpace ℂ (Fin N_RF),
      bbNormSq BStar ≤ P_T ∧
      IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar := by
  let S : Set (Fin K → EuclideanSpace ℂ (Fin N_RF)) := {B | bbNormSq B ≤ P_T}
  have hne : S.Nonempty := ⟨0, by simp [S, bbNormSq_def, hP]⟩
  have hclosed : IsClosed S := isClosed_le continuous_bbNormSq continuous_const
  have hsub : S ⊆ Metric.closedBall (0 : Fin K → EuclideanSpace ℂ (Fin N_RF)) (Real.sqrt P_T) := by
    intro B hB
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    have hk_sq : ‖B k‖ ^ 2 ≤ P_T := by
      have hsingle : ‖B k‖ ^ 2 ≤ bbNormSq B := by
        rw [bbNormSq_def]
        exact Finset.single_le_sum (fun u _ ↦ sq_nonneg (‖B u‖)) (Finset.mem_univ k)
      exact hsingle.trans hB
    exact Real.le_sqrt_of_sq_le hk_sq
  have hcomp : IsCompact S :=
    (isCompact_closedBall 0 (Real.sqrt P_T)).of_isClosed_subset hclosed hsub
  obtain ⟨BStar, hBStar, hmax⟩ :=
    ((upperSemicontinuous_hpAlphaFairObj α h F hσ).upperSemicontinuousOn S).exists_isMaxOn
      hne hcomp
  exact ⟨BStar, hBStar, hmax⟩

end ResolventAndExistence

/-! ### Algorithm 6 (NI-$\alpha$HP) end-to-end synthesis -/

section Alg6EndToEnd

/-- Stage-1 block-concatenated analog RF beamformer
`\mathbf{F} = [\mathbf{F}_1, \dots, \mathbf{F}_G]` of Algorithm 6. -/
noncomputable def niAlphaHP_rfBeamformer {G Mx My : ℕ} {N_RF : Fin G → ℕ} (d : ℝ)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My) :
    Matrix (Fin (Mx * My)) (Fin (∑ g : Fin G, N_RF g)) ℂ :=
  rfBeamformer Mx My d (concatPairs groupPairs)

/-- Definitional unfolding of `niAlphaHP_rfBeamformer`. -/
theorem niAlphaHP_rfBeamformer_def {G Mx My : ℕ} {N_RF : Fin G → ℕ} (d : ℝ)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My) :
    niAlphaHP_rfBeamformer d groupPairs = rfBeamformer Mx My d (concatPairs groupPairs) := by
  rw [niAlphaHP_rfBeamformer]

/-- Stage 1 of Algorithm 6 satisfies the constant-modulus constraint `C_5`. -/
theorem niAlphaHP_rfBeamformer_isConstantModulus {G Mx My : ℕ} {N_RF : Fin G → ℕ} (d : ℝ)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My) :
    IsConstantModulus (niAlphaHP_rfBeamformer d groupPairs) := by
  rw [niAlphaHP_rfBeamformer_def]
  exact rfBeamformer_isConstantModulus d (concatPairs groupPairs)

/-- Stage 1 of Algorithm 6 satisfies semi-unitarity `Fᴴ * F = 1` when `0 < Mx`, `0 < My`, each
group's quantized angle-pair list is injective, and distinct groups use disjoint angle-pairs. -/
theorem niAlphaHP_rfBeamformer_conjTranspose_mul_self {G Mx My : ℕ} {N_RF : Fin G → ℕ}
    (hMx : 0 < Mx) (hMy : 0 < My)
    {groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My}
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂) :
    (niAlphaHP_rfBeamformer (1 / 2) groupPairs)ᴴ *
      niAlphaHP_rfBeamformer (1 / 2) groupPairs = 1 := by
  rw [niAlphaHP_rfBeamformer_def]
  exact rfBeamformer_conjTranspose_mul_self hMx hMy (concatPairs_injective hinj hdisj)

/-- Objective maximized by the five nature-inspired algorithms in Stage 2 of Algorithm 6:
equals `hpAlphaFairObj α h F (paramBBVec ...) σSq` on feasible normalized search agents and `⊥`
otherwise, preventing zero-sum degenerate vectors from dominating feasible candidates. -/
noncomputable def niAlphaFairAgentObj {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq P_T : ℝ) (v : Fin (K + K) → ℝ) : EReal :=
  ⨆ (_ : IsFeasibleAgent K (unpackSearchAgent v)),
    hpAlphaFairObj α h F (paramBBVec h F σSq P_T (unpackSearchAgent v)) σSq

/-- Definitional unfolding of `niAlphaFairAgentObj`. -/
theorem niAlphaFairAgentObj_def {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq P_T : ℝ) (v : Fin (K + K) → ℝ) :
    niAlphaFairAgentObj α h F σSq P_T v =
      ⨆ (_ : IsFeasibleAgent K (unpackSearchAgent v)),
        hpAlphaFairObj α h F (paramBBVec h F σSq P_T (unpackSearchAgent v)) σSq := by
  rw [niAlphaFairAgentObj]

/-- Evaluation of `niAlphaFairAgentObj` on a feasible search agent. -/
theorem niAlphaFairAgentObj_eq_of_isFeasible {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq P_T : ℝ) {v : Fin (K + K) → ℝ} (hv : IsFeasibleAgent K (unpackSearchAgent v)) :
    niAlphaFairAgentObj α h F σSq P_T v =
      hpAlphaFairObj α h F (paramBBVec h F σSq P_T (unpackSearchAgent v)) σSq := by
  have hne : Nonempty (IsFeasibleAgent K (unpackSearchAgent v)) := ⟨hv⟩
  rw [niAlphaFairAgentObj_def, iSup_const]

/-- Evaluation of `niAlphaFairAgentObj` outside the feasible agent set. -/
theorem niAlphaFairAgentObj_eq_bot_of_not_isFeasible {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq P_T : ℝ) {v : Fin (K + K) → ℝ} (hv : ¬ IsFeasibleAgent K (unpackSearchAgent v)) :
    niAlphaFairAgentObj α h F σSq P_T v = ⊥ := by
  have he : IsEmpty (IsFeasibleAgent K (unpackSearchAgent v)) := ⟨hv⟩
  rw [niAlphaFairAgentObj_def, iSup_of_empty]

/-- Any search agent with `niAlphaFairAgentObj α h F σSq P_T v ≠ ⊥` is feasible. -/
theorem isFeasibleAgent_of_niAlphaFairAgentObj_ne_bot {M N_RF K : ℕ} {α : ℝ}
    {h : Fin K → Fin M → ℂ} {F : Matrix (Fin M) (Fin N_RF) ℂ}
    {σSq P_T : ℝ} {v : Fin (K + K) → ℝ}
    (hne : niAlphaFairAgentObj α h F σSq P_T v ≠ ⊥) :
    IsFeasibleAgent K (unpackSearchAgent v) := by
  by_contra hnot
  exact hne (niAlphaFairAgentObj_eq_bot_of_not_isFeasible α h F σSq P_T hnot)

/-- `niAlphaFairAgentObj` never takes the value `⊤`. -/
theorem niAlphaFairAgentObj_ne_top {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq P_T : ℝ) (v : Fin (K + K) → ℝ) :
    niAlphaFairAgentObj α h F σSq P_T v ≠ ⊤ := by
  classical
  by_cases hv : IsFeasibleAgent K (unpackSearchAgent v)
  · rw [niAlphaFairAgentObj_eq_of_isFeasible α h F σSq P_T hv, hpAlphaFairObj_def]
    exact alphaFairnessObj_ne_top α _
  · rw [niAlphaFairAgentObj_eq_bot_of_not_isFeasible α h F σSq P_T hv]
    simp

/-- Any search agent in `unitBox (K + K)` with strictly positive power components, nonzero dual
weight sum, and nonzero effective channels yields finite `niAlphaFairAgentObj ≠ ⊥`. -/
theorem niAlphaFairAgentObj_ne_bot_of_pos {M N_RF K : ℕ} [NeZero K] (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq P_T : ℝ} (hσ : 0 < σSq) (hP : 0 < P_T) {v : Fin (K + K) → ℝ}
    (hv : v ∈ unitBox (K + K)) (hp : ∀ k : Fin K, 0 < (unpackSearchAgent v).1 k)
    (hβsum : 0 < ∑ k : Fin K, (unpackSearchAgent v).2 k)
    (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0) :
    niAlphaFairAgentObj α h F σSq P_T v ≠ ⊥ := by
  have hmem := mem_unitBox_unpack_iff.1 hv
  have hpsum : 0 < ∑ k : Fin K, (unpackSearchAgent v).1 k :=
    Finset.sum_pos' (fun k _ ↦ (hmem k).1.1) ⟨0, Finset.mem_univ 0, hp 0⟩
  have hfeas : IsFeasibleAgent K (unpackSearchAgent v) :=
    isFeasibleAgent_unpack_iff.2 ⟨hv, hpsum, hβsum⟩
  rw [niAlphaFairAgentObj_eq_of_isFeasible α h F σSq P_T hfeas, paramBBVec_def]
  have hp_pos :
      ∀ k : Fin K, 0 < normScalar P_T (unpackSearchAgent v).1 * (unpackSearchAgent v).1 k :=
    fun k ↦ by
      rw [normScalar_def]
      exact mul_pos (div_pos hP hpsum) (hp k)
  have hβ_nn :
      ∀ u : Fin K, 0 ≤ normScalar P_T (unpackSearchAgent v).2 * (unpackSearchAgent v).2 u :=
    fun u ↦ by
      rw [normScalar_def]
      exact mul_nonneg (div_nonneg hP.le hβsum.le) (hmem u).2.1
  exact hpAlphaFairObj_ne_bot_optBBVec α h F hσ hp_pos hβ_nn hchan

/-- **Algorithm 6 end-to-end feasibility and power-saturation theorem**: pairing Stage 1
`F := niAlphaHP_rfBeamformer (1 / 2) groupPairs` with Stage 2 `B := paramBBVec h F σSq P_T a`
yields `IsConstantModulus F`, `Fᴴ * F = 1`, exact power saturation `transmitPower F B = P_T`,
`IsFeasibleHP P_T F B`, and nonnegative rates (strictly positive SINR/rates when `a.1 > 0`). -/
theorem niAlphaHP_feasible_of_agent {G Mx My K : ℕ} {N_RF : Fin G → ℕ}
    (hMx : 0 < Mx) (hMy : 0 < My)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂)
    (h : Fin K → Fin (Mx * My) → ℂ) {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hchan : ∀ k : Fin K,
      effectiveChannelVec (niAlphaHP_rfBeamformer (1 / 2) groupPairs) (h k) ≠ 0)
    {v : Fin (K + K) → ℝ} (hv : IsFeasibleAgent K (unpackSearchAgent v)) :
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let B := paramBBVec h F σSq P_T (unpackSearchAgent v)
    IsConstantModulus F ∧ Fᴴ * F = 1 ∧ transmitPower F B = P_T ∧ IsFeasibleHP P_T F B ∧
      (∀ k : Fin K, 0 ≤ ueRate h F B σSq k) ∧ 0 ≤ sumRate h F B σSq ∧
      ((∀ k : Fin K, 0 < (unpackSearchAgent v).1 k) → 0 < P_T →
        ∀ k : Fin K, 0 < sinr h F B σSq k ∧ 0 < ueRate h F B σSq k) := by
  intro F B
  have hcm : IsConstantModulus F := niAlphaHP_rfBeamformer_isConstantModulus (1 / 2) groupPairs
  have hsemi : Fᴴ * F = 1 :=
    niAlphaHP_rfBeamformer_conjTranspose_mul_self hMx hMy hinj hdisj
  have hnorm : bbNormSq B = P_T := bbNormSq_paramBBVec_eq h F hP hσ hv hchan
  have hpow : transmitPower F B = P_T := by
    rw [transmitPower_eq_sum_norm_sq_of_semiUnitary hsemi, ← bbNormSq_def, hnorm]
  have hfeas : IsFeasibleHP P_T F B := (isFeasibleHP_iff P_T F B).2 ⟨hpow.le, hcm⟩
  have hr_nn : ∀ k : Fin K, 0 ≤ ueRate h F B σSq k := fun k ↦ ueRate_nonneg h F B hσ.le k
  have hsr_nn : 0 ≤ sumRate h F B σSq := by
    rw [sumRate_def]
    exact Finset.sum_nonneg fun k _ ↦ hr_nn k
  refine ⟨hcm, hsemi, hpow, hfeas, hr_nn, hsr_nn, fun hp_pos hP_pos k ↦ ?_⟩
  obtain ⟨hmem, hs1, hs2⟩ := (isFeasibleAgent_iff K (unpackSearchAgent v)).1 hv
  have hsinr : 0 < sinr h F B σSq k := by
    dsimp [B]
    rw [paramBBVec_def]
    refine sinr_pos_optBBVec h F hσ (fun u ↦ ?_) ?_ (hchan k)
    · rw [normScalar_def]
      exact mul_nonneg (div_nonneg hP_pos.le hs2.le) (hmem u).2.1
    · rw [normScalar_def]
      exact mul_pos (div_pos hP_pos hs1) (hp_pos k)
  exact ⟨hsinr, ueRate_pos_of_sinr_pos h F B hsinr⟩

/-- **Stage-2 optimality equivalence (`\eqref{eq_obj_2_BB}` & `\eqref{eq_obj_3_BB}`)**: when
`Fᴴ * F = 1`, `K > 0`, `0 < P_T`, `0 < σSq`, `0 ≤ α`, and all effective channels are nonzero, any
global maximizer `vStar` of `niAlphaFairAgentObj α h F σSq P_T` automatically lies in the feasible
agent domain, yields a decoded precoder `BStar` globally maximizing `hpAlphaFairObj α h F · σSq` on
the hybrid power ball `{B | transmitPower F B ≤ P_T}`, and solves the SINR-target power
minimization problem `\eqref{eq_obj_2_BB}`. -/
theorem niAlphaHP_stage2_optimality {M N_RF K : ℕ} [NeZero K] {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hsemi : Fᴴ * F = 1) (hσ : 0 < σSq) (hP : 0 < P_T) (hα : 0 ≤ α)
    (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {vStar : Fin (K + K) → ℝ}
    (hmax : IsMaxOn (niAlphaFairAgentObj α h F σSq P_T) Set.univ vStar) :
    let BStar := paramBBVec h F σSq P_T (unpackSearchAgent vStar)
    IsFeasibleAgent K (unpackSearchAgent vStar) ∧
      hpAlphaFairObj α h F BStar σSq ≠ ⊥ ∧
      transmitPower F BStar = P_T ∧
      IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | transmitPower F B ≤ P_T} BStar ∧
      IsFeasibleBB h F σSq P_T (fun k ↦ sinr h F BStar σSq k) BStar ∧
      (∀ B : Fin K → EuclideanSpace ℂ (Fin N_RF),
        (∀ k : Fin K, sinr h F BStar σSq k ≤ sinr h F B σSq k) →
        transmitPower F BStar ≤ transmitPower F B) := by
  intro BStar
  let v₀ : Fin (K + K) → ℝ := fun _ ↦ 1 / 2
  have hv₀_box : v₀ ∈ unitBox (K + K) := mem_unitBox_iff.2 fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hv₀_p : ∀ k : Fin K, 0 < (unpackSearchAgent v₀).1 k := fun _ ↦ by simp [v₀]
  have hv₀_βsum : 0 < ∑ k : Fin K, (unpackSearchAgent v₀).2 k := by
    simp only [unpackSearchAgent_snd, v₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.2 (NeZero.pos K)) (by norm_num)
  have hne_v₀ : niAlphaFairAgentObj α h F σSq P_T v₀ ≠ ⊥ :=
    niAlphaFairAgentObj_ne_bot_of_pos α h F hσ hP hv₀_box hv₀_p hv₀_βsum hchan
  have hle_v₀ : niAlphaFairAgentObj α h F σSq P_T v₀ ≤ niAlphaFairAgentObj α h F σSq P_T vStar :=
    hmax (Set.mem_univ v₀)
  have hne_vStar : niAlphaFairAgentObj α h F σSq P_T vStar ≠ ⊥ := by
    intro hbot
    rw [hbot, le_bot_iff] at hle_v₀
    exact hne_v₀ hle_v₀
  have hv_feas : IsFeasibleAgent K (unpackSearchAgent vStar) :=
    isFeasibleAgent_of_niAlphaFairAgentObj_ne_bot hne_vStar
  have hne_B : hpAlphaFairObj α h F BStar σSq ≠ ⊥ := by
    rwa [niAlphaFairAgentObj_eq_of_isFeasible α h F σSq P_T hv_feas] at hne_vStar
  have hpow : transmitPower F BStar = P_T := by
    rw [transmitPower_eq_sum_norm_sq_of_semiUnitary hsemi, ← bbNormSq_def]
    exact bbNormSq_paramBBVec_eq h F hP.le hσ hv_feas hchan
  have hball_eq :
      {B : Fin K → EuclideanSpace ℂ (Fin N_RF) | transmitPower F B ≤ P_T} =
        {B | bbNormSq B ≤ P_T} := by
    ext B
    simp [transmitPower_eq_sum_norm_sq_of_semiUnitary hsemi, bbNormSq_def]
  obtain ⟨BOpt, hBOpt_ball, hBOpt_max⟩ := exists_isMaxOn_hpAlphaFairObj α h F hσ hP.le
  have hne_BOpt : hpAlphaFairObj α h F BOpt σSq ≠ ⊥ := by
    have hv₀_feas := isFeasibleAgent_of_niAlphaFairAgentObj_ne_bot hne_v₀
    have hB₀_ball : bbNormSq (paramBBVec h F σSq P_T (unpackSearchAgent v₀)) ≤ P_T :=
      (bbNormSq_paramBBVec_eq h F hP.le hσ hv₀_feas hchan).le
    have hle := hBOpt_max hB₀_ball
    change hpAlphaFairObj α h F (paramBBVec h F σSq P_T (unpackSearchAgent v₀)) σSq ≤
      hpAlphaFairObj α h F BOpt σSq at hle
    rw [← niAlphaFairAgentObj_eq_of_isFeasible α h F σSq P_T hv₀_feas] at hle
    intro hbot
    rw [hbot, le_bot_iff] at hle
    exact hne_v₀ hle
  obtain ⟨aOpt, haOpt_feas, _, _, _, hobj_opt, _⟩ :=
    exists_isMaxOn_feasibleAgent_of_isMaxOn_ball h F hσ hP hα hchan hBOpt_ball hne_BOpt hBOpt_max
  have hmax_bb : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar := by
    intro B' hB'
    have h1 : hpAlphaFairObj α h F B' σSq ≤ hpAlphaFairObj α h F BOpt σSq := hBOpt_max hB'
    have hfeas_pack : IsFeasibleAgent K (unpackSearchAgent (packSearchAgent aOpt)) := by
      simpa using haOpt_feas
    have h2 : hpAlphaFairObj α h F BOpt σSq =
        niAlphaFairAgentObj α h F σSq P_T (packSearchAgent aOpt) := by
      rw [niAlphaFairAgentObj_eq_of_isFeasible α h F σSq P_T hfeas_pack,
        unpackSearchAgent_packSearchAgent, hobj_opt]
    have h3 : niAlphaFairAgentObj α h F σSq P_T (packSearchAgent aOpt) ≤
        niAlphaFairAgentObj α h F σSq P_T vStar := hmax (Set.mem_univ _)
    have h4 : niAlphaFairAgentObj α h F σSq P_T vStar = hpAlphaFairObj α h F BStar σSq :=
      niAlphaFairAgentObj_eq_of_isFeasible α h F σSq P_T hv_feas
    exact h1.trans (h2 ▸ h3.trans_eq h4)
  have hmax_tx : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq)
      {B | transmitPower F B ≤ P_T} BStar := by
    rwa [hball_eq]
  have hBStar_ball : bbNormSq BStar ≤ P_T :=
    (bbNormSq_paramBBVec_eq h F hP.le hσ hv_feas hchan).le
  obtain ⟨hfeas_bb, hmin_bb⟩ :=
    isMinPower_of_isMax_hpAlphaFairObj h F hσ hP ⟨0, hchan 0⟩ hBStar_ball hne_B hmax_bb
  refine ⟨hv_feas, hne_B, hpow, hmax_tx, hfeas_bb, fun B hsinr ↦ ?_⟩
  rw [transmitPower_eq_sum_norm_sq_of_semiUnitary hsemi,
    transmitPower_eq_sum_norm_sq_of_semiUnitary hsemi, ← bbNormSq_def, ← bbNormSq_def]
  exact hmin_bb B hsinr

private lemma niAlphaHP_feasible_and_monotone_of_init {G Mx My K N_S : ℕ} {N_RF : Fin G → ℕ}
    (hMx : 0 < Mx) (hMy : 0 < My)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂)
    (α : ℝ) (h : Fin K → Fin (Mx * My) → ℂ) {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hchan : ∀ k : Fin K,
      effectiveChannelVec (niAlphaHP_rfBeamformer (1 / 2) groupPairs) (h k) ≠ 0)
    (initPop : Fin N_S → Fin (K + K) → ℝ) (bestRun : ℕ → Fin (K + K) → ℝ)
    (hmono : Monotone fun q ↦
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T (bestRun q))
    (hinit : ∃ i₀ : Fin N_S,
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T
        (initPop i₀) ≠ ⊥)
    (hle0 : ∀ i : Fin N_S,
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T (initPop i) ≤
        niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T
          (bestRun 0)) :
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let obj := niAlphaFairAgentObj α h F σSq P_T
    Monotone (fun q ↦ obj (bestRun q)) ∧
      ∀ q : ℕ,
        let B := paramBBVec h F σSq P_T (unpackSearchAgent (bestRun q))
        IsFeasibleAgent K (unpackSearchAgent (bestRun q)) ∧
          obj (bestRun q) ≠ ⊥ ∧ transmitPower F B = P_T ∧ IsFeasibleHP P_T F B := by
  intro F obj
  obtain ⟨i₀, hi₀⟩ := hinit
  have h0_ne : obj (bestRun 0) ≠ ⊥ := fun hbot ↦ hi₀ (le_bot_iff.1 ((hle0 i₀).trans_eq hbot))
  refine ⟨hmono, fun q ↦ ?_⟩
  have hle : obj (bestRun 0) ≤ obj (bestRun q) := hmono (Nat.zero_le q)
  have hne : obj (bestRun q) ≠ ⊥ := fun hbot ↦ h0_ne (le_bot_iff.1 (hle.trans_eq hbot))
  have hfeas_a : IsFeasibleAgent K (unpackSearchAgent (bestRun q)) :=
    isFeasibleAgent_of_niAlphaFairAgentObj_ne_bot hne
  obtain ⟨_, _, hpow, hhp, _⟩ :=
    niAlphaHP_feasible_of_agent hMx hMy groupPairs hinj hdisj h hP hσ hchan hfeas_a
  exact ⟨hfeas_a, hne, hpow, hhp⟩

/-- **Algorithm 6 with PSO-`\alpha`HP (`\label{alg_NIaHP}`, Alg. 1)**: whenever at least one
initial agent has finite `niAlphaFairAgentObj`, the PSO global-best objective is monotone
non-decreasing and every iteration `q` produces a feasible agent and a feasible constant-modulus
hybrid precoder saturating `transmitPower = P_T`. -/
theorem niAlphaHP_pso_feasible_and_monotone {G Mx My K N_S : ℕ} [NeZero N_S] {N_RF : Fin G → ℕ}
    (hMx : 0 < Mx) (hMy : 0 < My)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂)
    (α : ℝ) (h : Fin K → Fin (Mx * My) → ℂ) {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hchan : ∀ k : Fin K,
      effectiveChannelVec (niAlphaHP_rfBeamformer (1 / 2) groupPairs) (h k) ≠ 0)
    (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin (K + K) → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin (K + K) → ℝ)
    (hinit : ∃ i₀ : Fin N_S,
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T (pos0 i₀) ≠ ⊥) :
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let obj := niAlphaFairAgentObj α h F σSq P_T
    let bestRun := psoGBestRun obj κ w₁ w₂ vMin vMax pos0 vel0
    let B (q : ℕ) := paramBBVec h F σSq P_T (unpackSearchAgent (bestRun q))
    Monotone (fun q ↦ obj (bestRun q)) ∧ ∀ q, IsFeasibleAgent K (unpackSearchAgent (bestRun q)) ∧
      obj (bestRun q) ≠ ⊥ ∧ transmitPower F (B q) = P_T ∧ IsFeasibleHP P_T F (B q) :=
  niAlphaHP_feasible_and_monotone_of_init hMx hMy groupPairs hinj hdisj α h hP hσ hchan pos0 _
    (psoGlobalBest_monotone _ κ w₁ w₂ vMin vMax pos0 vel0) hinit
    (le_obj_psoGlobalBest_zero _ κ w₁ w₂ vMin vMax pos0 vel0)

/-- **Algorithm 6 with GWO-`\alpha`HP (`\label{alg_NIaHP}`, Alg. 2)**: monotone objective and
iterative hybrid precoder feasibility (`IsFeasibleHP` + `transmitPower = P_T`). -/
theorem niAlphaHP_gwo_feasible_and_monotone {G Mx My K N_S : ℕ} [NeZero N_S] {N_RF : Fin G → ℕ}
    (hMx : 0 < Mx) (hMy : 0 < My)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂)
    (α : ℝ) (h : Fin K → Fin (Mx * My) → ℂ) {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hchan : ∀ k : Fin K,
      effectiveChannelVec (niAlphaHP_rfBeamformer (1 / 2) groupPairs) (h k) ≠ 0)
    (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin (K + K) → ℝ) (wolves0 : Fin N_S → Fin (K + K) → ℝ)
    (hinit : ∃ i₀ : Fin N_S,
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T
        (wolves0 i₀) ≠ ⊥) :
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let obj := niAlphaFairAgentObj α h F σSq P_T
    let bestRun := gwoBestRun obj w₁ w₂ wolves0
    let B (q : ℕ) := paramBBVec h F σSq P_T (unpackSearchAgent (bestRun q))
    Monotone (fun q ↦ obj (bestRun q)) ∧ ∀ q, IsFeasibleAgent K (unpackSearchAgent (bestRun q)) ∧
      obj (bestRun q) ≠ ⊥ ∧ transmitPower F (B q) = P_T ∧ IsFeasibleHP P_T F (B q) :=
  niAlphaHP_feasible_and_monotone_of_init hMx hMy groupPairs hinj hdisj α h hP hσ hchan wolves0 _
    (gwoBest_monotone _ w₁ w₂ wolves0) hinit (le_obj_gwoBestRun_zero _ w₁ w₂ wolves0)

/-- **Algorithm 6 with ACO-`\alpha`HP (`\label{alg_NIaHP}`, Alg. 3)**: monotone objective and
iterative hybrid precoder feasibility (`IsFeasibleHP` + `transmitPower = P_T`). -/
theorem niAlphaHP_aco_feasible_and_monotone {G Mx My K N_S k1 : ℕ} [NeZero N_S] [NeZero k1]
    {N_RF : Fin G → ℕ} (hMx : 0 < Mx) (hMy : 0 < My)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂)
    (α : ℝ) (h : Fin K → Fin (Mx * My) → ℂ) {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hchan : ∀ k : Fin K,
      effectiveChannelVec (niAlphaHP_rfBeamformer (1 / 2) groupPairs) (h k) ≠ 0)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin (K + K) → ℝ)
    (hinit : ∃ i₀ : Fin N_S,
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T
        (initAnts i₀) ≠ ⊥) :
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let obj := niAlphaFairAgentObj α h F σSq P_T
    let bestRun := acoBestRun obj choice w initAnts
    let B (q : ℕ) := paramBBVec h F σSq P_T (unpackSearchAgent (bestRun q))
    Monotone (fun q ↦ obj (bestRun q)) ∧ ∀ q, IsFeasibleAgent K (unpackSearchAgent (bestRun q)) ∧
      obj (bestRun q) ≠ ⊥ ∧ transmitPower F (B q) = P_T ∧ IsFeasibleHP P_T F (B q) :=
  niAlphaHP_feasible_and_monotone_of_init hMx hMy groupPairs hinj hdisj α h hP hσ hchan initAnts _
    (acoBest_monotone _ choice w initAnts) hinit (le_obj_acoBestRun_zero _ choice w initAnts)

/-- **Algorithm 6 with CS-`\alpha`HP (`\label{alg_NIaHP}`, Alg. 4)**: monotone objective and
iterative hybrid precoder feasibility (`IsFeasibleHP` + `transmitPower = P_T`). -/
theorem niAlphaHP_cs_feasible_and_monotone {G Mx My K N_S : ℕ} [NeZero N_S] {N_RF : Fin G → ℕ}
    (hMx : 0 < Mx) (hMy : 0 < My)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂)
    (α : ℝ) (h : Fin K → Fin (Mx * My) → ℂ) {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hchan : ∀ k : Fin K,
      effectiveChannelVec (niAlphaHP_rfBeamformer (1 / 2) groupPairs) (h k) ≠ 0)
    (k2 : ℝ) (w₁ w₄ : ℕ → Fin N_S → ℝ) (partner : ℕ → Fin N_S → Fin N_S)
    (pop0 : Fin N_S → Fin (K + K) → ℝ)
    (hinit : ∃ i₀ : Fin N_S,
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T (pop0 i₀) ≠ ⊥) :
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let obj := niAlphaFairAgentObj α h F σSq P_T
    let bestRun := csBestRun obj k2 w₁ w₄ partner pop0
    let B (q : ℕ) := paramBBVec h F σSq P_T (unpackSearchAgent (bestRun q))
    Monotone (fun q ↦ obj (bestRun q)) ∧ ∀ q, IsFeasibleAgent K (unpackSearchAgent (bestRun q)) ∧
      obj (bestRun q) ≠ ⊥ ∧ transmitPower F (B q) = P_T ∧ IsFeasibleHP P_T F (B q) :=
  niAlphaHP_feasible_and_monotone_of_init hMx hMy groupPairs hinj hdisj α h hP hσ hchan pop0 _
    (csBestRun_obj_monotone _ k2 w₁ w₄ partner pop0) hinit
    (le_obj_csBestRun_zero _ k2 w₁ w₄ partner pop0)

/-- **Algorithm 6 with FA-`\alpha`HP (`\label{alg_NIaHP}`, Alg. 5)**: monotone objective and
iterative hybrid precoder feasibility (`IsFeasibleHP` + `transmitPower = P_T`). -/
theorem niAlphaHP_fa_feasible_and_monotone {G Mx My K m : ℕ} [NeZero m] {N_RF : Fin G → ℕ}
    (hMx : 0 < Mx) (hMy : 0 < My)
    (groupPairs : ∀ g : Fin G, Fin (N_RF g) → Fin Mx × Fin My)
    (hinj : ∀ g : Fin G, Function.Injective (groupPairs g))
    (hdisj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ →
      ∀ (j₁ : Fin (N_RF g₁)) (j₂ : Fin (N_RF g₂)), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂)
    (α : ℝ) (h : Fin K → Fin (Mx * My) → ℂ) {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hchan : ∀ k : Fin K,
      effectiveChannelVec (niAlphaHP_rfBeamformer (1 / 2) groupPairs) (h k) ≠ 0)
    (k1 k2 : ℝ) (w : ℕ → Fin m → Fin m → Fin (K + K) → ℝ)
    (pop0 : Fin m → Fin (K + K) → ℝ)
    (hinit : ∃ i₀ : Fin m,
      niAlphaFairAgentObj α h (niAlphaHP_rfBeamformer (1 / 2) groupPairs) σSq P_T (pop0 i₀) ≠ ⊥) :
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let obj := niAlphaFairAgentObj α h F σSq P_T
    let bestRun := faBestRun obj k1 k2 w pop0
    let B (q : ℕ) := paramBBVec h F σSq P_T (unpackSearchAgent (bestRun q))
    Monotone (fun q ↦ obj (bestRun q)) ∧ ∀ q, IsFeasibleAgent K (unpackSearchAgent (bestRun q)) ∧
      obj (bestRun q) ≠ ⊥ ∧ transmitPower F (B q) = P_T ∧ IsFeasibleHP P_T F (B q) :=
  niAlphaHP_feasible_and_monotone_of_init hMx hMy groupPairs hinj hdisj α h hP hσ hchan pop0 _
    (faBestRun_obj_monotone _ k1 k2 w pop0) hinit (le_obj_faBestRun_zero _ k1 k2 w pop0)

end Alg6EndToEnd

/-! ### Concrete joint non-degenerate multi-group MIMO witness -/

section JointDomainWitness

private lemma phaseResponseVec_dot_steeringVec_quant {Mx My : ℕ} (hMx : 0 < Mx) (hMy : 0 < My)
    (m m' : Fin Mx) (n n' : Fin My) :
    phaseResponseVec Mx My (1 / 2) (quantAngle Mx m) (quantAngle My n) ⬝ᵥ
      steeringVec Mx My (1 / 2) (quantAngle Mx m') (quantAngle My n') =
      if (m, n) = (m', n') then (Real.sqrt (Mx * My) : ℂ) else 0 := by
  have hphi : phaseResponseVec Mx My (1 / 2) (quantAngle Mx m) (quantAngle My n) =
      (Real.sqrt (Mx * My) : ℂ) •
        star (steeringVec Mx My (1 / 2) (quantAngle Mx m) (quantAngle My n)) := by
    ext i
    rw [steeringVec_def, Pi.smul_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      star_mul', Pi.star_apply, star_star, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hpos : (0 : ℝ) < Real.sqrt (Mx * My) := Real.sqrt_pos.2 (by positivity)
    have hne : (Real.sqrt (Mx * My) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    field_simp [hne]
  rw [hphi, smul_dotProduct, smul_eq_mul, dotProduct_star_steeringVec_quantAngle hMx hMy]
  split_ifs <;> simp

/-- **Concrete joint domain witness**: instantiates a non-degenerate `M = 4` (`4 × 1` ULA),
`G = 2` group, `K = 2` UE, `L = 2` multipath mmWave MIMO system (`P_T = 2`, `σ^2 = 1`, `α = 2`)
simultaneously verifying Stage 1 (`IsGroupQuantPair`, `IsConstantModulus`, `Fᴴ * F = 1`),
nonvanishing non-orthogonal effective channels, Stage 2 (`IsFeasibleHP`, exact power
saturation `transmitPower = 2`), strict SINR and UE rate positivity, finite `hpAlphaFairObj ≠ ⊥`,
Jain's fairness index bounds `[1/2, 1]`, nonnegative rate gap, and Algorithm 6 monotonicity under
both PSO (`Alg. 1`) and GWO (`Alg. 2`). -/
theorem exists_joint_nondegenerate_mimo_witness :
    let groupPairs : ∀ _ : Fin 2, Fin 1 → Fin 4 × Fin 1 :=
      fun g _ ↦ match g with | ⟨0, _⟩ => (3, 0) | ⟨1, _⟩ => (0, 0)
    let F := niAlphaHP_rfBeamformer (1 / 2) groupPairs
    let θ : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
    let δθ : Fin 2 → ℝ := fun _ ↦ 0
    let ψ : Fin 2 → ℝ := fun g ↦ match g with | ⟨0, _⟩ => Real.pi / 4 | ⟨1, _⟩ => 3 * Real.pi / 4
    let δψ : Fin 2 → ℝ := fun _ ↦ Real.pi / 12
    let γx : Fin 2 → ℝ := fun l ↦
      match l with | ⟨0, _⟩ => quantAngle 4 3 | ⟨1, _⟩ => quantAngle 4 0
    let γy : Fin 2 → ℝ := fun _ ↦ 0
    let h : Fin 2 → Fin (4 * 1) → ℂ := fun k ↦
      pathChannelVec 4 1 (1 / 2) 0 (fun _ ↦ 1)
        (fun l ↦ match k, l with
          | ⟨0, _⟩, ⟨0, _⟩ => 2
          | ⟨0, _⟩, ⟨1, _⟩ => 1
          | ⟨1, _⟩, ⟨0, _⟩ => 1
          | ⟨1, _⟩, ⟨1, _⟩ => 2) γx γy
    let v₀ : Fin (2 + 2) → ℝ := fun _ ↦ 1 / 2
    let B₀ := paramBBVec h F 1 2 (unpackSearchAgent v₀)
    (∀ g : Fin 2, IsGroupQuantPair 4 1 θ δθ ψ δψ g
      (groupPairs g 0).1 (groupPairs g 0).2 (dirCosX (θ g) (ψ g)) (dirCosY (θ g) (ψ g))) ∧
      IsConstantModulus F ∧ Fᴴ * F = 1 ∧
      (∀ k : Fin 2, effectiveChannelVec F (h k) ≠ 0) ∧
      IsFeasibleHP 2 F B₀ ∧ transmitPower F B₀ = 2 ∧
      (∀ k : Fin 2, 0 < sinr h F B₀ 1 k ∧ 0 < ueRate h F B₀ 1 k) ∧
      hpAlphaFairObj 2 h F B₀ 1 ≠ ⊥ ∧
      jainsFairnessIndex (ueRate h F B₀ 1) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      0 ≤ rateGap (ueRate h F B₀ 1) ∧
      (∀ q : ℕ,
        let vPso := psoGBestRun (niAlphaFairAgentObj 2 h F 1 2)
          (psoInertia 4) (fun _ _ _ ↦ 1 / 2) (fun _ _ _ ↦ 1 / 2) (-1) 1
          (fun _ : Fin 2 ↦ v₀) (fun _ _ ↦ 0) q
        let vGwo := gwoBestRun (niAlphaFairAgentObj 2 h F 1 2)
          (fun _ _ _ _ ↦ 1 / 2) (fun _ _ _ _ ↦ 1) (fun _ : Fin 3 ↦ v₀) q
        IsFeasibleHP 2 F (paramBBVec h F 1 2 (unpackSearchAgent vPso)) ∧
          IsFeasibleHP 2 F (paramBBVec h F 1 2 (unpackSearchAgent vGwo))) := by
  intro groupPairs F θ δθ ψ δψ γx γy h v₀ B₀
  have hinj : ∀ g : Fin 2, Function.Injective (groupPairs g) := fun _ a b _ ↦ Subsingleton.elim a b
  have hdisj : ∀ g₁ g₂ : Fin 2, g₁ ≠ g₂ →
      ∀ (j₁ j₂ : Fin 1), groupPairs g₁ j₁ ≠ groupPairs g₂ j₂ := by
    intro g₁ g₂ hne _ _
    fin_cases g₁ <;> fin_cases g₂
    · exact False.elim (hne rfl)
    · simp [groupPairs]
    · simp [groupPairs]
    · exact False.elim (hne rfl)
  have hcm : IsConstantModulus F := niAlphaHP_rfBeamformer_isConstantModulus (1 / 2) groupPairs
  have hsemi : Fᴴ * F = 1 :=
    niAlphaHP_rfBeamformer_conjTranspose_mul_self (by norm_num) (by norm_num) hinj hdisj
  have hsqrt2 : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact ⟨by linarith, by linarith⟩
  have hquant : ∀ g : Fin 2, IsGroupQuantPair 4 1 θ δθ ψ δψ g
      (groupPairs g 0).1 (groupPairs g 0).2 (dirCosX (θ g) (ψ g)) (dirCosY (θ g) (ψ g)) := by
    intro g
    rw [isGroupQuantPair_iff]
    have hmem_self : (dirCosX (θ g) (ψ g), dirCosY (θ g) (ψ g)) ∈
        aodSupport (θ g) (δθ g) (ψ g) (δψ g) := by
      rw [mem_aodSupport_iff]
      dsimp only [δθ, δψ]
      refine ⟨θ g, ⟨le_of_eq (sub_zero _), le_of_eq (add_zero _).symm⟩, ψ g,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩
    have hy_tile : dirCosY (θ g) (ψ g) ∈ quantTile 1 (0 : Fin 1) := by
      rw [mem_quantTile_iff, quantAngle_def]
      norm_num
      exact (dirCos_mem_Icc (θ g) (ψ g)).2
    have htile : (dirCosX (θ g) (ψ g), dirCosY (θ g) (ψ g)) ∈
        quantTile 4 (groupPairs g 0).1 ×ˢ quantTile 1 (groupPairs g 0).2 := by
      refine Set.mk_mem_prod ?_ ?_
      · fin_cases g
        · dsimp only [groupPairs, θ, ψ]
          rw [mem_quantTile_iff, quantAngle_def, dirCosX_def, Real.sin_pi_div_two, one_mul,
            Real.cos_pi_div_four]
          norm_num
          exact hsqrt2
        · dsimp only [groupPairs, θ, ψ]
          rw [mem_quantTile_iff, quantAngle_def, dirCosX_def, Real.sin_pi_div_two, one_mul]
          have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
            rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_four]
          rw [hcos3]
          norm_num
          exact ⟨by linarith [hsqrt2.2], by linarith [hsqrt2.1]⟩
      · fin_cases g <;> exact hy_tile
    have hdisj_supp : ∀ t : Fin 2, t ≠ g →
        (dirCosX (θ g) (ψ g), dirCosY (θ g) (ψ g)) ∉ aodSupport (θ t) (δθ t) (ψ t) (δψ t) := by
      intro t htg hmem
      rw [mem_aodSupport_iff] at hmem
      obtain ⟨θ', hθ', ψ', hψ', heq⟩ := hmem
      have hθ_eq : θ' = Real.pi / 2 := by
        simp only [θ, δθ, sub_zero, add_zero, Set.mem_Icc] at hθ'
        linarith
      have hcos_eq : dirCosX (θ g) (ψ g) = Real.cos ψ' := by
        have hx := congrArg Prod.fst heq
        simpa [dirCosX_def, hθ_eq, Real.sin_pi_div_two] using hx
      fin_cases g <;> fin_cases t
      · exact htg rfl
      · have hpos_lhs : 0 < dirCosX (θ 0) (ψ 0) := by
          dsimp only [θ, ψ]
          rw [dirCosX_def, Real.sin_pi_div_two, one_mul, Real.cos_pi_div_four]
          positivity
        have hcos_lhs : dirCosX (θ 0) (ψ 0) = Real.cos ψ' := hcos_eq
        have hψ_bounds : ψ' ∈ Set.Ioo (Real.pi / 2) (Real.pi + Real.pi / 2) := by
          dsimp only [ψ, δψ] at hψ'
          rw [Set.mem_Icc] at hψ'
          exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hneg_rhs : Real.cos ψ' < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hψ_bounds.1 hψ_bounds.2
        linarith
      · have hneg_lhs : dirCosX (θ 1) (ψ 1) < 0 := by
          dsimp only [θ, ψ]
          rw [dirCosX_def, Real.sin_pi_div_two, one_mul]
          rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_four]
          have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
          linarith
        have hcos_lhs : dirCosX (θ 1) (ψ 1) = Real.cos ψ' := hcos_eq
        have hψ_bounds : ψ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          dsimp only [ψ, δψ] at hψ'
          rw [Set.mem_Icc] at hψ'
          exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hpos_rhs : 0 < Real.cos ψ' := Real.cos_pos_of_mem_Ioo hψ_bounds
        linarith
      · exact htg rfl
    exact ⟨htile, hmem_self, hdisj_supp⟩
  have hchan : ∀ k : Fin 2, effectiveChannelVec F (h k) ≠ 0 := by
    intro k
    let idx0 : Fin (∑ _ : Fin 2, (1 : ℕ)) := finSigmaFinEquiv ⟨0, 0⟩
    intro hzero
    have hcomp := congrArg (fun x : EuclideanSpace ℂ (Fin (∑ _ : Fin 2, 1)) ↦ x idx0) hzero
    rw [PiLp.zero_apply, effectiveChannelVec_apply, Matrix.mulVec, dotProduct] at hcomp
    have hdot_eq : ∑ i : Fin (4 * 1), Fᴴ idx0 i * star (h k) i =
        star (h k ⬝ᵥ fun i ↦ F i idx0) := by
      rw [dotProduct, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Pi.star_apply, star_mul', mul_comm]
    rw [hdot_eq, star_eq_zero] at hcomp
    have hcol : (fun i : Fin (4 * 1) ↦ F i idx0) =
        steeringVec 4 1 (1 / 2) (quantAngle 4 3) (quantAngle 1 0) := by
      ext i
      simp only [F, idx0, niAlphaHP_rfBeamformer_def, rfBeamformer_apply, concatPairs_apply_sigma,
        groupPairs]
    have h0_eq : h k =
        (match k with | ⟨0, _⟩ => (2 : ℂ) | ⟨1, _⟩ => (1 : ℂ)) •
            phaseResponseVec 4 1 (1 / 2) (quantAngle 4 3) 0 +
          (match k with | ⟨0, _⟩ => (1 : ℂ) | ⟨1, _⟩ => (2 : ℂ)) •
            phaseResponseVec 4 1 (1 / 2) (quantAngle 4 0) 0 := by
      dsimp [h]
      rw [pathChannelVec_def, Fin.sum_univ_two]
      fin_cases k <;> simp [γx, γy, Real.rpow_zero]
    have hq10 : quantAngle 1 0 = 0 := by
      rw [quantAngle_def]
      norm_num
    rw [hcol, h0_eq, hq10, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at hcomp
    have hd3 := phaseResponseVec_dot_steeringVec_quant (by norm_num) (by norm_num) (3 : Fin 4)
      (3 : Fin 4) (0 : Fin 1) (0 : Fin 1)
    have hd0 := phaseResponseVec_dot_steeringVec_quant (by norm_num) (by norm_num) (0 : Fin 4)
      (3 : Fin 4) (0 : Fin 1) (0 : Fin 1)
    rw [hq10] at hd3 hd0
    simp only [↓reduceIte] at hd3
    have hne03 : ((0 : Fin 4), (0 : Fin 1)) ≠ ((3 : Fin 4), (0 : Fin 1)) := by decide
    simp only [hne03, ↓reduceIte] at hd0
    rw [hd3, hd0, mul_zero, add_zero] at hcomp
    have hsqrt4 : (Real.sqrt ((4 : ℕ) * (1 : ℕ)) : ℂ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hsqrt4] at hcomp
    fin_cases k <;> norm_num at hcomp
  have hv₀_box : v₀ ∈ unitBox (2 + 2) := mem_unitBox_iff.2 fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hv₀_p : ∀ k : Fin 2, 0 < (unpackSearchAgent v₀).1 k := fun _ ↦ by simp [v₀]
  have hv₀_βsum : 0 < ∑ k : Fin 2, (unpackSearchAgent v₀).2 k := by
    simp [unpackSearchAgent_snd, v₀]
  have hv₀_feas : IsFeasibleAgent 2 (unpackSearchAgent v₀) :=
    isFeasibleAgent_unpack_of_mem_unitBox_of_pos hv₀_box ⟨0, hv₀_p 0⟩ ⟨0, by simp [v₀]⟩
  obtain ⟨_, _, hpow, hhp, hr_nn, _, hpos⟩ :=
    niAlphaHP_feasible_of_agent (σSq := 1) (P_T := 2) (by norm_num) (by norm_num)
      groupPairs hinj hdisj h (by norm_num) (by norm_num) hchan hv₀_feas
  have hpos' := hpos hv₀_p (by norm_num)
  have hobj_ne : hpAlphaFairObj 2 h F B₀ 1 ≠ ⊥ := by
    rw [hpAlphaFairObj_def, alphaFairnessObj_ne_bot_iff]
    exact fun k ↦ alphaUtility_ne_bot_iff.2 (Or.inl (hpos' k).2)
  have hjain : jainsFairnessIndex (ueRate h F B₀ 1) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    have hj := jainsFairnessIndex_mem_Icc hr_nn ⟨0, (hpos' 0).2⟩
    refine ⟨?_, hj.2⟩
    norm_num at hj
    exact hj.1
  have hgap : 0 ≤ rateGap (ueRate h F B₀ 1) := rateGap_nonneg _
  have hobj₀_ne : niAlphaFairAgentObj 2 h F 1 2 v₀ ≠ ⊥ :=
    niAlphaFairAgentObj_ne_bot_of_pos 2 h F (by norm_num) (by norm_num) hv₀_box hv₀_p hv₀_βsum hchan
  have hpso := niAlphaHP_pso_feasible_and_monotone (σSq := 1) (P_T := 2)
    (by norm_num) (by norm_num) groupPairs hinj hdisj 2 h (by norm_num) (by norm_num) hchan
    (psoInertia 4) (fun _ _ _ ↦ 1 / 2) (fun _ _ _ ↦ 1 / 2) (-1) 1 (fun _ : Fin 2 ↦ v₀)
    (fun _ _ ↦ 0) ⟨0, hobj₀_ne⟩
  have hgwo := niAlphaHP_gwo_feasible_and_monotone (σSq := 1) (P_T := 2)
    (by norm_num) (by norm_num) groupPairs hinj hdisj 2 h (by norm_num) (by norm_num) hchan
    (fun _ _ _ _ ↦ 1 / 2) (fun _ _ _ _ ↦ 1) (fun _ : Fin 3 ↦ v₀) ⟨0, hobj₀_ne⟩
  refine ⟨hquant, hcm, hsemi, hchan, hhp, hpow, hpos', hobj_ne, hjain, hgap, fun q ↦
    ⟨(hpso.2 q).2.2.2, (hgwo.2 q).2.2.2⟩⟩

end JointDomainWitness

end Papers.arxiv_2207_08588
