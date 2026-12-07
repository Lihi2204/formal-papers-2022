/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Cheng, Nan Liu, Wei Kang, "On the
   Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data
   Collection", arXiv:2212.05914, https://arxiv.org/abs/2212.05914, DOI:
   https://doi.org/10.3390/e25040625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2212_05914.Defs


/-!
# Sections IV and VI Converse Proofs for Epidemiological Data Collection

This module formalizes the information-theoretic converse proofs of Section IV (*Proof of Theorem 1:
Converse when $E < N - 1$*, lines 258–354) and Section VI (*Proof of Theorem 1: Converse when
$E \ge N - 1$*, lines 587–611) of Jiale Cheng, Nan Liu, and Wei Kang (`arXiv:2212.05914v1`).

## Main declarations

* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma1_converse_iteration_succ`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma1_converse_iteration`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma1_converse_iteration_mul`:
  Lemma 1 (Eq. (17)) iterative inequality across linearly independent combinations.
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma2_condMutualInfo_answers_queries_eq_zero`:
  Lemma 2 (Eq. (22)) conditional independence of answers from complementary queries.
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma3_condEntropy_answers_given_target_eq`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma3_condMutualInfo_answers_target_eq_zero`:
  Lemma 3 (Eq. (23)) independence of any $E$ server answers from the target linear combination.
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma4_pointwise_split`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.han_inequality_answerSub`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma4_converse_initial_avg`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.lemma4_exists_subset_converse_initial`:
  Lemma 4 (Eqs. (29)–(35)) initial answer split and Han's inequality.
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.converse_download_lower_bound`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.converse_commRate_upper_bound`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.converse_asymptotic_upper_bound_tsum`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.tendsto_converse_upper_bound`:
  Section IV converse download and communication rate bounds when $E < N - 1$ (Eqs. (36)–(37)).
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.converse_download_lower_bound_eq_succ`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.converse_commRate_upper_bound_eq_succ`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.tendsto_converse_upper_bound_eq_succ`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.converse_infeasible_of_le`:
  Section VI converse bounds when $E \ge N - 1$ (Eqs. (58)–(66)).

## Source correspondence

* Section IV (*Converse when $E < N - 1$*, `main.tex`,
  lines 258–354):
  - Lemma 1 (Eq. (17), lines 260–278) ->
    `EpidemiologicalScheme.lemma1_converse_iteration_succ`,
    `EpidemiologicalScheme.lemma1_converse_iteration`,
    `EpidemiologicalScheme.lemma1_converse_iteration_mul`
  - Lemma 2 (Eq. (22), lines 282–290) ->
    `EpidemiologicalScheme.lemma2_condMutualInfo_answers_queries_eq_zero`
  - Lemma 3 (Eq. (23), lines 294–311) ->
    `EpidemiologicalScheme.lemma3_condEntropy_answers_given_target_eq`,
    `EpidemiologicalScheme.lemma3_condMutualInfo_answers_target_eq_zero`
  - Lemma 4 (Eq. (29), lines 315–338) ->
    `EpidemiologicalScheme.lemma4_pointwise_split`,
    `EpidemiologicalScheme.han_inequality_answerSub`,
    `EpidemiologicalScheme.lemma4_converse_initial_avg`,
    `EpidemiologicalScheme.lemma4_exists_subset_converse_initial`
  - Converse download and rate upper bounds (Eqs. (36)–(37), lines 339–354) ->
    `EpidemiologicalScheme.converse_download_lower_bound`,
    `EpidemiologicalScheme.converse_commRate_upper_bound`,
    `EpidemiologicalScheme.converse_asymptotic_upper_bound_tsum`,
    `EpidemiologicalScheme.tendsto_converse_upper_bound`
* Section VI (*Converse when $E \ge N - 1$*, `main.tex`,
  lines 587–611):
  - Eqs. (58)–(62) (lines 591–610) ->
    `EpidemiologicalScheme.converse_download_lower_bound_eq_succ`,
    `EpidemiologicalScheme.converse_commRate_upper_bound_eq_succ`,
    `EpidemiologicalScheme.tendsto_converse_upper_bound_eq_succ`,
    `EpidemiologicalScheme.converse_infeasible_of_le`
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05914

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology

/-! ### 1. Auxiliary Conditional Determinism under Independence -/

section AuxEntropy

variable (F : Type*) [Fintype F]
variable {Ω X Y Z B₀ W₀ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype B₀] [MeasurableSpace B₀] [MeasurableSingletonClass B₀]
  [Fintype W₀] [MeasurableSpace W₀] [MeasurableSingletonClass W₀]

/-- If $I_q(U; V) = 0$, $H_q(G \mid U) = 0$, $H_q(Q_1 \mid V) = 0$, and $H_q(A \mid Q_1, U) = 0$,
then $H_q(A \mid G, V) = H_q(A \mid G, Q_1)$. -/
theorem qaryCondEntropy_of_indep_joint_det
    {U : Ω → X} {V : Ω → Y} {A : Ω → Z} {G : Ω → B₀} {Q₁ : Ω → W₀}
    {P : Measure Ω} [IsProbabilityMeasure P] (hUV : qaryMutualInfo F U V P = 0)
    (hGU : qaryCondEntropy F G U P = 0) (hQV : qaryCondEntropy F Q₁ V P = 0)
    (hAQU : qaryCondEntropy F A (fun ω ↦ (Q₁ ω, U ω)) P = 0) :
    qaryCondEntropy F A (fun ω ↦ (G ω, V ω)) P = qaryCondEntropy F A (fun ω ↦ (G ω, Q₁ ω)) P := by
  have hUU : qaryCondEntropy F U U P = 0 := qaryCondEntropy_comp_self F id U P
  have hVV : qaryCondEntropy F V V P = 0 := qaryCondEntropy_comp_self F id V P
  have hU_GV := qaryCondEntropy_cond_eq_of_indep_det F hUV hUU hGU hVV
  have hU_GQ := qaryCondEntropy_cond_eq_of_indep_det F hUV hUU hGU hQV
  have hA_UGQ : qaryCondEntropy F A (fun ω ↦ (U ω, (G ω, Q₁ ω))) P = 0 := by
    have hle := qaryCondEntropy_le_comp_right F A (fun ω ↦ (U ω, (G ω, Q₁ ω)))
      (fun p : X × (B₀ × W₀) ↦ (p.2.2, p.1)) P
    change qaryCondEntropy F A _ P ≤ qaryCondEntropy F A (fun ω ↦ (Q₁ ω, U ω)) P at hle
    linarith [qaryCondEntropy_nonneg F A (fun ω ↦ (U ω, (G ω, Q₁ ω))) P]
  have hQ_UGV : qaryCondEntropy F Q₁ (fun ω ↦ (U ω, (G ω, V ω))) P = 0 := by
    have hle := qaryCondEntropy_le_comp_right F Q₁ (fun ω ↦ (U ω, (G ω, V ω)))
      (fun p : X × (B₀ × Y) ↦ p.2.2) P
    change qaryCondEntropy F Q₁ _ P ≤ qaryCondEntropy F Q₁ V P at hle
    linarith [qaryCondEntropy_nonneg F Q₁ (fun ω ↦ (U ω, (G ω, V ω))) P]
  have hA_UGV : qaryCondEntropy F A (fun ω ↦ (U ω, (G ω, V ω))) P = 0 := by
    rw [← qaryCondEntropy_add_det_right F hQ_UGV]
    have hle := qaryCondEntropy_le_comp_right F A (fun ω ↦ (Q₁ ω, (U ω, (G ω, V ω))))
      (fun p : W₀ × (X × (B₀ × Y)) ↦ (p.1, p.2.1)) P
    change qaryCondEntropy F A _ P ≤ qaryCondEntropy F A (fun ω ↦ (Q₁ ω, U ω)) P at hle
    linarith [qaryCondEntropy_nonneg F A (fun ω ↦ (Q₁ ω, (U ω, (G ω, V ω)))) P]
  have hQ_GV : qaryCondEntropy F Q₁ (fun ω ↦ (G ω, V ω)) P = 0 := by
    linarith [qaryCondEntropy_prod_right_le F Q₁ G V P,
      qaryCondEntropy_nonneg F Q₁ (fun ω ↦ (G ω, V ω)) P]
  have hQ_AGV : qaryCondEntropy F Q₁ (fun ω ↦ (A ω, (G ω, V ω))) P = 0 := by
    linarith [qaryCondEntropy_prod_right_le F Q₁ A (fun ω ↦ (G ω, V ω)) P,
      qaryCondEntropy_nonneg F Q₁ (fun ω ↦ (A ω, (G ω, V ω))) P]
  have hle_A : qaryCondEntropy F A (fun ω ↦ (G ω, V ω)) P ≤
      qaryCondEntropy F A (fun ω ↦ (G ω, Q₁ ω)) P := by
    rw [← qaryCondEntropy_add_det_right F hQ_GV]
    exact qaryCondEntropy_le_comp_right F A (fun ω ↦ (Q₁ ω, (G ω, V ω)))
      (fun p : W₀ × (B₀ × Y) ↦ (p.2.1, p.1)) P
  have hle_U : qaryCondEntropy F U (fun ω ↦ (A ω, (G ω, V ω))) P ≤
      qaryCondEntropy F U (fun ω ↦ (A ω, (G ω, Q₁ ω))) P := by
    rw [← qaryCondEntropy_add_det_right F hQ_AGV]
    exact qaryCondEntropy_le_comp_right F U (fun ω ↦ (Q₁ ω, (A ω, (G ω, V ω))))
      (fun p : W₀ × (Z × (B₀ × Y)) ↦ (p.2.1, (p.2.2.1, p.1))) P
  linarith [qaryCondEntropy_prod_left F A U (fun ω ↦ (G ω, V ω)) P,
    qaryCondEntropy_prod_left_swap F A U (fun ω ↦ (G ω, V ω)) P,
    qaryCondEntropy_prod_left F A U (fun ω ↦ (G ω, Q₁ ω)) P,
    qaryCondEntropy_prod_left_swap F A U (fun ω ↦ (G ω, Q₁ ω)) P]

end AuxEntropy

namespace EpidemiologicalScheme

variable {F : Type*} [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {K N E L : ℕ}
  {Noise : Type*} [Fintype Noise] [MeasurableSpace Noise] [MeasurableSingletonClass Noise]
  {Share : Type*} [Fintype Share] [MeasurableSpace Share] [MeasurableSingletonClass Share]
  {CollRand : Type*} [Fintype CollRand] [MeasurableSpace CollRand]
  [MeasurableSingletonClass CollRand]
  {Query : Type*} [Fintype Query] [MeasurableSpace Query] [MeasurableSingletonClass Query]
  {Answer : Type*} [Fintype Answer] [MeasurableSpace Answer] [MeasurableSingletonClass Answer]
  (S : EpidemiologicalScheme F Ω P K N E L Noise Share CollRand Query Answer)

/-! ### 2. Lemma 2 (Eq. (22)): Conditional Independence of Answers from Other Queries -/

/-- Any $g(W_{[1:K]}, D_{[1:K],[1:N]})$ has zero conditional entropy given
$(W_{[1:K]}, Z_{[1:K]})$. -/
theorem msg_upload_func_det {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (g : (Fin K → Fin L → F) → (Fin K → Fin N → Share) → Y) :
    qaryCondEntropy F (fun ω ↦ g (S.W ω) (fun k m ↦ S.D k m ω)) (fun ω ↦ (S.W ω, S.Z ω)) P = 0 := by
  have hW : qaryCondEntropy F S.W (fun ω ↦ (S.W ω, S.Z ω)) P = 0 :=
    qaryCondEntropy_comp_self F Prod.fst (fun ω ↦ (S.W ω, S.Z ω)) P
  have hWD : qaryCondEntropy F (fun ω ↦ (S.W ω, fun k m ↦ S.D k m ω))
      (fun ω ↦ (S.W ω, S.Z ω)) P = 0 := by
    rw [qaryCondEntropy_prod_left_swap, hW, zero_add]
    linarith [qaryCondEntropy_prod_right_le F (fun ω k m ↦ S.D k m ω) S.W
      (fun ω ↦ (S.W ω, S.Z ω)) P, S.uploadAll_det,
      qaryCondEntropy_nonneg F (fun ω k m ↦ S.D k m ω) (fun ω ↦ (S.W ω, (S.W ω, S.Z ω))) P]
  have hle := qaryCondEntropy_comp_left_le F
    (fun p : (Fin K → Fin L → F) × (Fin K → Fin N → Share) ↦ g p.1 p.2)
    (fun ω ↦ (S.W ω, fun k m ↦ S.D k m ω)) (fun ω ↦ (S.W ω, S.Z ω)) P
  change qaryCondEntropy F (fun ω ↦ g (S.W ω) (fun k m ↦ S.D k m ω))
    (fun ω ↦ (S.W ω, S.Z ω)) P ≤ _ at hle
  linarith [qaryCondEntropy_nonneg F (fun ω ↦ g (S.W ω) (fun k m ↦ S.D k m ω))
    (fun ω ↦ (S.W ω, S.Z ω)) P]
/-- Server answers $A_{\mathcal{N}_1}^{\mathbf{f}}$ are deterministic given
$(Q_{\mathcal{N}_1}^{\mathbf{f}}, W_{[1:K]}, Z_{[1:K]})$. -/
theorem answerSub_det_msg_noise (f : Fin K → F) (N₁ : Finset (Fin N)) :
    qaryCondEntropy F (subTuple (S.A f) N₁)
      (fun ω ↦ (subTuple (S.Q f) N₁ ω, (S.W ω, S.Z ω))) P = 0 := by
  have hD : qaryCondEntropy F (S.uploadSub N₁)
      (fun ω ↦ (subTuple (S.Q f) N₁ ω, (S.W ω, S.Z ω))) P = 0 := by
    linarith [qaryCondEntropy_prod_right_le F (S.uploadSub N₁) (subTuple (S.Q f) N₁)
      (fun ω ↦ (S.W ω, S.Z ω)) P, qaryCondEntropy_nonneg F (S.uploadSub N₁)
      (fun ω ↦ (subTuple (S.Q f) N₁ ω, (S.W ω, S.Z ω))) P, S.uploadSub_det N₁]
  rw [← qaryCondEntropy_add_det_right F hD]
  have hle := qaryCondEntropy_le_comp_right F (subTuple (S.A f) N₁)
    (fun ω ↦ (S.uploadSub N₁ ω, (subTuple (S.Q f) N₁ ω, (S.W ω, S.Z ω)))) (fun p ↦ (p.2.1, p.1)) P
  change qaryCondEntropy F (subTuple (S.A f) N₁) _ P ≤
    qaryCondEntropy F (subTuple (S.A f) N₁)
      (fun ω ↦ (subTuple (S.Q f) N₁ ω, S.uploadSub N₁ ω)) P at hle
  linarith [S.answerSub_det f N₁, qaryCondEntropy_nonneg F (subTuple (S.A f) N₁)
    (fun ω ↦ (S.uploadSub N₁ ω, (subTuple (S.Q f) N₁ ω, (S.W ω, S.Z ω)))) P]
/-- **Lemma 2** (Eq. (22), Section IV, lines 282–290):
$I_q(A_{\mathcal{N}_1}^{\mathbf{f}}; Q_{\mathcal{N}_2}^{\mathbf{f}} \mid
W_{\mathcal{K}}, Z', Q_{\mathcal{N}_1}^{\mathbf{f}}) = 0$. -/
theorem lemma2_condMutualInfo_answers_queries_eq_zero (f : Fin K → F)
    (N₁ N₂ : Finset (Fin N)) (K₀ : Finset (Fin K)) :
    qaryCondMutualInfo F (subTuple (S.A f) N₁) (subTuple (S.Q f) N₂)
      (fun ω ↦ (subTuple (fun k ω' ↦ S.W ω' k) K₀ ω, S.Z' ω, subTuple (S.Q f) N₁ ω)) P = 0 := by
  rw [qaryCondMutualInfo_comm]
  refine qaryCondMutualInfo_eq_zero_of_det_left F ?_
  have hle := qaryCondEntropy_le_comp_right F (subTuple (S.Q f) N₂)
    (fun ω ↦ (subTuple (fun k ω' ↦ S.W ω' k) K₀ ω, S.Z' ω, subTuple (S.Q f) N₁ ω))
    (fun p : (↥K₀ → Fin L → F) × CollRand × (↥N₁ → Query) ↦ p.2.1) P
  change qaryCondEntropy F (subTuple (S.Q f) N₂) _ P ≤
    qaryCondEntropy F (subTuple (S.Q f) N₂) S.Z' P at hle
  linarith [S.querySub_det f N₂, qaryCondEntropy_nonneg F (subTuple (S.Q f) N₂)
    (fun ω ↦ (subTuple (fun k ω' ↦ S.W ω' k) K₀ ω, S.Z' ω, subTuple (S.Q f) N₁ ω)) P]
/-- Dropping complementary queries and collector randomness when conditioning
$A_{\mathcal{N}_1}^{\mathbf{f}}$ on $g(W, D)$ and $Q_{\mathcal{N}_1}^{\mathbf{f}}$. -/
theorem qaryCondEntropy_answerSub_drop_compl_queries {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (f : Fin K → F) (N₁ : Finset (Fin N))
    (g : (Fin K → Fin L → F) → (Fin K → Fin N → Share) → Y) :
    qaryCondEntropy F (subTuple (S.A f) N₁)
      (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), (fun n ↦ S.Q f n ω), S.Z' ω)) P =
    qaryCondEntropy F (subTuple (S.A f) N₁)
      (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), subTuple (S.Q f) N₁ ω)) P :=
  qaryCondEntropy_of_indep_joint_det F (S.msg_noise_query_indep f) (S.msg_upload_func_det g)
    (qaryCondEntropy_comp_self F (fun p : (Fin N → Query) × CollRand ↦ fun i : ↥N₁ ↦ p.1 i.1)
      (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P) (S.answerSub_det_msg_noise f N₁)
/-- Replacing all queries $Q_{[1:N]}^{\mathbf{f}}$ by $Q_{\mathcal{N}_1}^{\mathbf{f}}$ in the
conditioning set alongside $Z'$ (Eq. (31)). -/
theorem qaryCondEntropy_answerSub_given_queryAll_eq_querySub {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (f : Fin K → F) (N₁ : Finset (Fin N))
    (g : (Fin K → Fin L → F) → (Fin K → Fin N → Share) → Y) :
    qaryCondEntropy F (subTuple (S.A f) N₁)
      (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), (fun n ↦ S.Q f n ω), S.Z' ω)) P =
    qaryCondEntropy F (subTuple (S.A f) N₁)
      (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), subTuple (S.Q f) N₁ ω, S.Z' ω)) P := by
  refine qaryCondEntropy_of_indep_joint_det F (S.msg_noise_query_indep f) (S.msg_upload_func_det g)
    (qaryCondEntropy_comp_self F
      (fun p : (Fin N → Query) × CollRand ↦ (fun i : ↥N₁ ↦ p.1 i.1, p.2))
      (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P) ?_
  have hle := qaryCondEntropy_le_comp_right F (subTuple (S.A f) N₁)
    (fun ω ↦ ((subTuple (S.Q f) N₁ ω, S.Z' ω), (S.W ω, S.Z ω)))
    (fun p : ((↥N₁ → Query) × CollRand) × ((Fin K → Fin L → F) × (Fin K → Noise)) ↦ (p.1.1, p.2)) P
  change qaryCondEntropy F (subTuple (S.A f) N₁) _ P ≤
    qaryCondEntropy F (subTuple (S.A f) N₁)
      (fun ω ↦ (subTuple (S.Q f) N₁ ω, (S.W ω, S.Z ω))) P at hle
  linarith [S.answerSub_det_msg_noise f N₁, qaryCondEntropy_nonneg F (subTuple (S.A f) N₁)
    (fun ω ↦ ((subTuple (S.Q f) N₁ ω, S.Z' ω), (S.W ω, S.Z ω))) P]
/-- Single-server specialization of `qaryCondEntropy_answerSub_drop_compl_queries` (Eq. (19)). -/
theorem qaryCondEntropy_answer_single_drop_compl_queries {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (f : Fin K → F) (n : Fin N)
    (g : (Fin K → Fin L → F) → (Fin K → Fin N → Share) → Y) :
    qaryCondEntropy F (S.A f n)
      (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), (fun m ↦ S.Q f m ω), S.Z' ω)) P =
    qaryCondEntropy F (S.A f n) (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), S.Q f n ω)) P := by
  refine qaryCondEntropy_of_indep_joint_det F (S.msg_noise_query_indep f) (S.msg_upload_func_det g)
    (qaryCondEntropy_comp_self F (fun p : (Fin N → Query) × CollRand ↦ p.1 n)
      (fun ω ↦ (fun m ↦ S.Q f m ω, S.Z' ω)) P) ?_
  have hD : qaryCondEntropy F (fun ω (k : Fin K) ↦ S.D k n ω)
      (fun ω ↦ (S.Q f n ω, (S.W ω, S.Z ω))) P = 0 := by
    have h1 := qaryCondEntropy_comp_left_le F (fun (d : Fin K → Fin N → Share) (k : Fin K) ↦ d k n)
      (fun ω k m ↦ S.D k m ω) (fun ω ↦ (S.W ω, S.Z ω)) P
    have h2 := qaryCondEntropy_le_comp_right F (fun ω k ↦ S.D k n ω)
      (fun ω ↦ (S.Q f n ω, (S.W ω, S.Z ω)))
      (fun p : Query × ((Fin K → Fin L → F) × (Fin K → Noise)) ↦ p.2) P
    change qaryCondEntropy F (fun ω k ↦ S.D k n ω) (fun ω ↦ (S.W ω, S.Z ω)) P ≤ _ at h1
    change qaryCondEntropy F (fun ω k ↦ S.D k n ω) (fun ω ↦ (S.Q f n ω, (S.W ω, S.Z ω))) P ≤
      qaryCondEntropy F (fun ω k ↦ S.D k n ω) (fun ω ↦ (S.W ω, S.Z ω)) P at h2
    linarith [S.uploadAll_det, qaryCondEntropy_nonneg F (fun ω k ↦ S.D k n ω)
      (fun ω ↦ (S.Q f n ω, (S.W ω, S.Z ω))) P]
  rw [← qaryCondEntropy_add_det_right F hD]
  have hle := qaryCondEntropy_le_comp_right F (S.A f n)
    (fun ω ↦ (fun k ↦ S.D k n ω, (S.Q f n ω, (S.W ω, S.Z ω)))) (fun p ↦ (p.2.1, p.1)) P
  change qaryCondEntropy F (S.A f n) _ P ≤
    qaryCondEntropy F (S.A f n) (fun ω ↦ (S.Q f n ω, fun k ↦ S.D k n ω)) P at hle
  linarith [S.answer_det f n, qaryCondEntropy_nonneg F (S.A f n)
    (fun ω ↦ (fun k ↦ S.D k n ω, (S.Q f n ω, (S.W ω, S.Z ω)))) P]

/-! ### 3. Lemma 3 (Eq. (23)): Privacy of Any $E$ Server Answers Against Target Statistics -/

/-- Step (Eq. (28)) of Lemma 3 (Eqs. (24)–(28)): for $|\mathcal{E}| \le E$,
$I_q(D_{[1:K],\mathcal{E}}; W^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}, Z') = 0$. -/
theorem lemma3_condMutualInfo_uploads_target_eq_zero (f : Fin K → F) (T : Finset (Fin N))
    (hT : T.card ≤ E) :
    qaryCondMutualInfo F (S.uploadSub T) (linearCombMsgRV f S.W)
      (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P = 0 := by
  have hQ_det : qaryCondEntropy F (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω))
      (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P = 0 :=
    qaryCondEntropy_comp_self F (fun p : (Fin N → Query) × CollRand ↦ (fun i : ↥T ↦ p.1 i.1, p.2))
      (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P
  have hW_det : qaryCondEntropy F (linearCombMsgRV f S.W) (fun ω ↦ (S.W ω, S.Z ω)) P = 0 :=
    qaryCondEntropy_comp_self F
      (fun p : (Fin K → Fin L → F) × (Fin K → Noise) ↦ linearCombMsg f p.1)
      (fun ω ↦ (S.W ω, S.Z ω)) P
  have h1 := qaryCondEntropy_eq_of_indep_det F (S.msg_noise_query_indep f)
    (S.uploadSub_det T) hQ_det
  have h2 := qaryCondEntropy_cond_eq_of_indep_det F (S.msg_noise_query_indep f)
    (S.uploadSub_det T) hW_det hQ_det
  have h3 : qaryCondEntropy F (S.uploadSub T) (linearCombMsgRV f S.W) P =
      qaryEntropy F (S.uploadSub T) P :=
    qaryCondEntropy_eq_of_indep_det F (S.user_privacy_servers T hT)
      (qaryCondEntropy_comp_self F id (S.uploadSub T) P)
      (qaryCondEntropy_comp_self F (linearCombMsg f) S.W P)
  rw [qaryCondMutualInfo_eq_cond_sub, h1, h2, h3, sub_self]
/-- **Lemma 3** conditional mutual information form (Eq. (23), Eqs. (24)–(28)):
$I_q(A_{\mathcal{E}}^{\mathbf{f}}; W^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}, Z') = 0$. -/
theorem lemma3_condMutualInfo_answers_target_eq_zero (f : Fin K → F) (T : Finset (Fin N))
    (hT : T.card ≤ E) :
    qaryCondMutualInfo F (subTuple (S.A f) T) (linearCombMsgRV f S.W)
      (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P = 0 := by
  have hdet : qaryCondEntropy F (subTuple (S.A f) T)
      (fun ω ↦ (S.uploadSub T ω, (subTuple (S.Q f) T ω, S.Z' ω))) P = 0 := by
    have hle := qaryCondEntropy_le_comp_right F (subTuple (S.A f) T)
      (fun ω ↦ (S.uploadSub T ω, (subTuple (S.Q f) T ω, S.Z' ω))) (fun p ↦ (p.2.1, p.1)) P
    change qaryCondEntropy F (subTuple (S.A f) T) _ P ≤
      qaryCondEntropy F (subTuple (S.A f) T)
        (fun ω ↦ (subTuple (S.Q f) T ω, S.uploadSub T ω)) P at hle
    linarith [S.answerSub_det f T, qaryCondEntropy_nonneg F (subTuple (S.A f) T)
      (fun ω ↦ (S.uploadSub T ω, (subTuple (S.Q f) T ω, S.Z' ω))) P]
  linarith [qaryCondMutualInfo_le_of_det_left F hdet (V := linearCombMsgRV f S.W),
    S.lemma3_condMutualInfo_uploads_target_eq_zero f T hT,
    qaryCondMutualInfo_nonneg F (subTuple (S.A f) T) (linearCombMsgRV f S.W)
      (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P]
/-- **Lemma 3** (Eq. (23), Section IV, lines 294–311):
$H_q(A_{\mathcal{E}}^{\mathbf{f}} \mid W^{\mathbf{f}}, Q_{\mathcal{E}}^{\mathbf{f}}, Z') =
H_q(A_{\mathcal{E}}^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}, Z')$ for
$|\mathcal{E}| \le E$. -/
theorem lemma3_condEntropy_answers_given_target_eq (f : Fin K → F) (T : Finset (Fin N))
    (hT : T.card ≤ E) :
    qaryCondEntropy F (subTuple (S.A f) T)
      (fun ω ↦ (linearCombMsgRV f S.W ω, subTuple (S.Q f) T ω, S.Z' ω)) P =
    qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P := by
  have hmi := S.lemma3_condMutualInfo_answers_target_eq_zero f T hT
  rw [qaryCondMutualInfo_eq_cond_sub] at hmi; linarith

/-! ### 4. Lemma 1 (Eq. (17)): Converse Iteration Across Linear Combinations -/

/-- Remaining non-colluding server answer conditional entropy
$H_q(A_{[1:N]\setminus\mathcal{E}}^{\mathbf{f}_{\mathrm{curr}}} \mid
W^{\mathbf{f}_1}, \dots, W^{\mathbf{f}_m}, D_{[1:K],\mathcal{E}},
Q_{[1:N]}^{\mathbf{f}_{\mathrm{curr}}}, Z')$. -/
@[expose] def remAnswerEntropy {m : ℕ} (f_tuple : Fin m → Fin K → F) (f_curr : Fin K → F)
    (T : Finset (Fin N)) : ℝ :=
  qaryCondEntropy F (subTuple (S.A f_curr) Tᶜ)
    (fun ω ↦ (linearCombTupleRV f_tuple S.W ω, S.uploadSub T ω, (fun n ↦ S.Q f_curr n ω), S.Z' ω)) P
/-- Nonnegativity of `remAnswerEntropy`. -/
theorem remAnswerEntropy_nonneg {m : ℕ} (f_tuple : Fin m → Fin K → F) (f_curr : Fin K → F)
    (T : Finset (Fin N)) : 0 ≤ S.remAnswerEntropy f_tuple f_curr T :=
  qaryCondEntropy_nonneg F _ _ P
/-- Step (Eq. (20)) of Lemma 1: conditioned on $A_{[1:N]\setminus\mathcal{E}}^{\mathbf{f}'}$,
$D_{[1:K],\mathcal{E}}$, $Q_{[1:N]}^{\mathbf{f}'}$, $Z'$, and prior linear combinations, the
conditional entropy of $W^{\mathbf{f}'}$ is at most $\varepsilon$. -/
theorem qaryCondEntropy_linearCombMsg_given_remAnswers_le {k : ℕ}
    (f_prev : Fin k → Fin K → F) (f' : Fin K → F) (T : Finset (Fin N)) :
    qaryCondEntropy F (linearCombMsgRV f' S.W)
      (fun ω ↦ (subTuple (S.A f') Tᶜ ω,
        (linearCombTupleRV f_prev S.W ω, S.uploadSub T ω, (fun n ↦ S.Q f' n ω), S.Z' ω))) P ≤
      S.fanoSlack := by
  classical
  let C₀ := fun ω ↦ (subTuple (S.A f') Tᶜ ω,
    (linearCombTupleRV f_prev S.W ω, S.uploadSub T ω, (fun n ↦ S.Q f' n ω), S.Z' ω))
  have hAT_det : qaryCondEntropy F (subTuple (S.A f') T) C₀ P = 0 := by
    have hle := qaryCondEntropy_le_comp_right F (subTuple (S.A f') T) C₀
      (fun p ↦ (fun i : ↥T ↦ p.2.2.2.1 i.1, p.2.2.1)) P
    change qaryCondEntropy F (subTuple (S.A f') T) C₀ P ≤
      qaryCondEntropy F (subTuple (S.A f') T)
        (fun ω ↦ (subTuple (S.Q f') T ω, S.uploadSub T ω)) P at hle
    linarith [S.answerSub_det f' T, qaryCondEntropy_nonneg F (subTuple (S.A f') T) C₀ P]
  rw [← qaryCondEntropy_add_det_right F hAT_det]
  let recAll : (↥T → Answer) × ((↥Tᶜ → Answer) × ((Fin k → Fin L → F) ×
      (Fin K × ↥T → Share) × (Fin N → Query) × CollRand)) →
      (Fin N → Answer) × (Fin N → Query) × CollRand :=
    fun p ↦ (fun n ↦ if h : n ∈ T then p.1 ⟨n, h⟩ else p.2.1 ⟨n, Finset.mem_compl.mpr h⟩,
      p.2.2.2.2.1, p.2.2.2.2.2)
  have hcomp : (fun ω ↦ (fun n ↦ S.A f' n ω, fun n ↦ S.Q f' n ω, S.Z' ω)) =
      recAll ∘ fun ω ↦ (subTuple (S.A f') T ω, C₀ ω) := by
    funext ω; ext1
    · funext n; dsimp [recAll]; split_ifs <;> rfl
    · rfl
  have hle := qaryCondEntropy_le_comp_right F (linearCombMsgRV f' S.W)
    (fun ω ↦ (subTuple (S.A f') T ω, C₀ ω)) recAll P
  rw [← hcomp] at hle; exact hle.trans (S.decodability f')
/-- Step (Eq. (21)) of Lemma 1: for linearly independent
$\mathbf{f}_1, \dots, \mathbf{f}_{k+1} \in F^K$ and $|\mathcal{E}| \le E$,
$H_q(W^{\mathbf{f}_{k+1}} \mid W^{\mathbf{f}_1}, \dots, W^{\mathbf{f}_k},
D_{[1:K],\mathcal{E}}, Q_{[1:N]}^{\mathbf{f}_{k+1}}, Z') = L$. -/
theorem qaryCondEntropy_linearCombMsg_succ_given_uploads_queries {k : ℕ}
    {f : Fin (k + 1) → Fin K → F} (hf : LinearIndependent F f)
    {T : Finset (Fin N)} (hT : T.card ≤ E) :
    qaryCondEntropy F (linearCombMsgRV (f (Fin.last k)) S.W)
      (fun ω ↦ (linearCombTupleRV (fun j : Fin k ↦ f j.castSucc) S.W ω,
        S.uploadSub T ω, (fun n ↦ S.Q (f (Fin.last k)) n ω), S.Z' ω)) P = (L : ℝ) := by
  let f' := f (Fin.last k)
  let f_init : Fin k → Fin K → F := fun j ↦ f j.castSucc
  have hW'_det : qaryCondEntropy F (linearCombMsgRV f' S.W) (fun ω ↦ (S.W ω, S.Z ω)) P = 0 :=
    qaryCondEntropy_comp_self F (fun p : (Fin K → Fin L → F) × (Fin K → Noise) ↦
      linearCombMsg f' p.1) (fun ω ↦ (S.W ω, S.Z ω)) P
  have hWD_det := S.msg_upload_func_det
    (fun w d ↦ (linearCombTuple f_init w, fun p : Fin K × ↥T ↦ d p.1 p.2.1))
  have hQZ_det : qaryCondEntropy F (fun ω ↦ (fun n ↦ S.Q f' n ω, S.Z' ω))
      (fun ω ↦ (fun n ↦ S.Q f' n ω, S.Z' ω)) P = 0 :=
    qaryCondEntropy_comp_self F id (fun ω ↦ (fun n ↦ S.Q f' n ω, S.Z' ω)) P
  have h1 : qaryCondEntropy F (linearCombMsgRV f' S.W)
      (fun ω ↦ (linearCombTupleRV f_init S.W ω, S.uploadSub T ω, (fun n ↦ S.Q f' n ω), S.Z' ω)) P =
      qaryCondEntropy F (linearCombMsgRV f' S.W)
        (fun ω ↦ ((linearCombTuple f_init (S.W ω), fun p : Fin K × ↥T ↦ S.D p.1 p.2.1 ω),
          (fun n ↦ S.Q f' n ω, S.Z' ω))) P := by
    have hcomp : (MeasurableEquiv.prodAssoc ∘
        fun ω ↦ ((linearCombTuple f_init (S.W ω), fun p : Fin K × ↥T ↦ S.D p.1 p.2.1 ω),
          (fun n ↦ S.Q f' n ω, S.Z' ω))) =
        fun ω ↦ (linearCombTupleRV f_init S.W ω, S.uploadSub T ω, (fun n ↦ S.Q f' n ω), S.Z' ω) :=
      rfl
    rw [← hcomp]
    exact qaryCondEntropy_comp_equiv_right F MeasurableEquiv.prodAssoc (linearCombMsgRV f' S.W) _ P
  have h2 := qaryCondEntropy_cond_eq_of_indep_det F (S.msg_noise_query_indep f')
    hW'_det hWD_det hQZ_det
  have hWU_indep : qaryMutualInfo F S.W (S.uploadSub T) P = 0 := by
    have hpriv : qaryMutualInfo F (S.uploadSub T) S.W P = 0 := S.user_privacy_servers T hT
    linarith [hpriv, qaryMutualInfo_eq_sub_qaryCondEntropy F (S.uploadSub T) S.W P,
      qaryMutualInfo_eq_sub_qaryCondEntropy F S.W (S.uploadSub T) P,
      qaryEntropy_prod_eq_left F (S.uploadSub T) S.W P,
      qaryEntropy_prod_eq_right F (S.uploadSub T) S.W P]
  have h3 : qaryCondEntropy F (linearCombMsgRV f' S.W)
      (fun ω ↦ (linearCombTuple f_init (S.W ω), fun p : Fin K × ↥T ↦ S.D p.1 p.2.1 ω)) P =
      qaryCondEntropy F (linearCombMsgRV f' S.W) (linearCombTupleRV f_init S.W) P :=
    qaryCondEntropy_cond_eq_of_indep_det F hWU_indep
      (qaryCondEntropy_comp_self F (linearCombMsg f') S.W P)
      (qaryCondEntropy_comp_self F (linearCombTuple f_init) S.W P)
      (qaryCondEntropy_comp_self F id (S.uploadSub T) P)
  rw [h1, h2, h3]; exact qaryCondEntropy_linearCombMsg_succ hf S.msg_uniform
/-- **Lemma 1** cleared-denominator form for $|\mathcal{E}| \le E$ (Eq. (17)). -/
theorem lemma1_converse_iteration_card_compl_mul {k : ℕ}
    {f : Fin (k + 1) → Fin K → F} (hf : LinearIndependent F f)
    {f_prev : Fin K → F} (hprev : LinearIndependent F ![f_prev, f (Fin.last k)])
    {T : Finset (Fin N)} (hT : T.card ≤ E) :
    (Tᶜ.card : ℝ) * S.remAnswerEntropy (fun j : Fin k ↦ f j.castSucc) f_prev T ≥
      ((L : ℝ) - S.fanoSlack) + S.remAnswerEntropy f (f (Fin.last k)) T := by
  let f' := f (Fin.last k)
  let f_init : Fin k → Fin K → F := fun j ↦ f j.castSucc
  let C_prev := fun ω ↦ (linearCombTupleRV f_init S.W ω, S.uploadSub T ω,
    (fun n ↦ S.Q f_prev n ω), S.Z' ω)
  let C_next := fun ω ↦ (linearCombTupleRV f_init S.W ω, S.uploadSub T ω,
    (fun n ↦ S.Q f' n ω), S.Z' ω)
  have h_step1 : (∑ n ∈ Tᶜ, qaryCondEntropy F (S.A f_prev n) C_prev P) ≤
      (Tᶜ.card : ℝ) * S.remAnswerEntropy f_init f_prev T :=
    card_mul_qaryCondEntropy_subTuple_ge_sum F (S.A f_prev) C_prev P Tᶜ
  let g : (Fin K → Fin L → F) → (Fin K → Fin N → Share) →
      (Fin k → Fin L → F) × (Fin K × ↥T → Share) :=
    fun w d ↦ (linearCombTuple f_init w, fun p ↦ d p.1 p.2.1)
  have h_step2 : (∑ n ∈ Tᶜ, qaryCondEntropy F (S.A f_prev n) C_prev P) =
      ∑ n ∈ Tᶜ, qaryCondEntropy F (S.A f' n) C_next P := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hc1 : (MeasurableEquiv.prodAssoc ∘
        fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), (fun m ↦ S.Q f_prev m ω), S.Z' ω)) = C_prev := rfl
    have hc2 : (MeasurableEquiv.prodAssoc ∘
        fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), (fun m ↦ S.Q f' m ω), S.Z' ω)) = C_next := rfl
    rw [← hc1, ← hc2,
      qaryCondEntropy_comp_equiv_right F MeasurableEquiv.prodAssoc (S.A f_prev n) _ P,
      qaryCondEntropy_comp_equiv_right F MeasurableEquiv.prodAssoc (S.A f' n) _ P,
      S.qaryCondEntropy_answer_single_drop_compl_queries f_prev n g,
      S.qaryCondEntropy_answer_single_drop_compl_queries f' n g]
    exact S.qaryCondEntropy_answer_given_single_query_eq n hprev g
  have h_step3 := qaryCondEntropy_subTuple_le_sum F (S.A f') C_next P Tᶜ
  have h_step4 := S.qaryCondEntropy_linearCombMsg_given_remAnswers_le f_init f' T
  have h_chain1 := qaryCondEntropy_prod_left F (linearCombMsgRV f' S.W)
    (subTuple (S.A f') Tᶜ) C_next P
  have h_chain2 := qaryCondEntropy_prod_left_swap F (linearCombMsgRV f' S.W)
    (subTuple (S.A f') Tᶜ) C_next P
  have h_step5 := S.qaryCondEntropy_linearCombMsg_succ_given_uploads_queries hf hT
  have h_snoc : qaryCondEntropy F (subTuple (S.A f') Tᶜ)
      (fun ω ↦ (linearCombMsgRV f' S.W ω, C_next ω)) P = S.remAnswerEntropy f f' T := by
    let eTuple : (Fin (k + 1) → Fin L → F) ≃ (Fin L → F) × (Fin k → Fin L → F) :=
      (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin L → F)).symm
    let eCond : ((Fin (k + 1) → Fin L → F) × (Fin K × ↥T → Share) ×
        (Fin N → Query) × CollRand) ≃ᵐ ((Fin L → F) × ((Fin k → Fin L → F) ×
          (Fin K × ↥T → Share) × (Fin N → Query) × CollRand)) :=
      ⟨⟨fun p ↦ ((eTuple p.1).1, ((eTuple p.1).2, p.2)),
        fun p ↦ (eTuple.symm (p.1, p.2.1), p.2.2),
        fun p ↦ by simp only [Prod.mk.eta, eTuple.symm_apply_apply],
        fun p ↦ by have h := eTuple.apply_symm_apply (p.1, p.2.1); simp only [h]⟩,
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : (eCond ∘ fun ω ↦ (linearCombTupleRV f S.W ω, S.uploadSub T ω,
        (fun n ↦ S.Q f' n ω), S.Z' ω)) = fun ω ↦ (linearCombMsgRV f' S.W ω, C_next ω) := rfl
    dsimp [remAnswerEntropy]; rw [← hcomp]
    exact qaryCondEntropy_comp_equiv_right F eCond (subTuple (S.A f') Tᶜ) _ P
  linarith
/-- **Lemma 1** cleared-denominator form for $|\mathcal{E}| = E$ (Eq. (17)). -/
theorem lemma1_converse_iteration_mul {k : ℕ}
    {f : Fin (k + 1) → Fin K → F} (hf : LinearIndependent F f)
    {f_prev : Fin K → F} (hprev : LinearIndependent F ![f_prev, f (Fin.last k)])
    {T : Finset (Fin N)} (hT : T.card = E) :
    ((N - E : ℕ) : ℝ) * S.remAnswerEntropy (fun j : Fin k ↦ f j.castSucc) f_prev T ≥
      ((L : ℝ) - S.fanoSlack) + S.remAnswerEntropy f (f (Fin.last k)) T := by
  have hcard : Tᶜ.card = N - E := by rw [Finset.card_compl, Fintype.card_fin, hT]
  rw [← hcard]; exact S.lemma1_converse_iteration_card_compl_mul hf hprev hT.le
/-- **Lemma 1** divided form (Eq. (17), Section IV, lines 260–266) for $E < N$. -/
theorem lemma1_converse_iteration {k : ℕ} (hEN : E < N)
    {f : Fin (k + 1) → Fin K → F} (hf : LinearIndependent F f)
    {f_prev : Fin K → F} (hprev : LinearIndependent F ![f_prev, f (Fin.last k)])
    {T : Finset (Fin N)} (hT : T.card = E) :
    S.remAnswerEntropy (fun j : Fin k ↦ f j.castSucc) f_prev T ≥
      ((L : ℝ) - S.fanoSlack) / ((N - E : ℕ) : ℝ) +
        (1 / ((N - E : ℕ) : ℝ)) * S.remAnswerEntropy f (f (Fin.last k)) T := by
  have hpos : (0 : ℝ) < ((N - E : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hEN
  rw [ge_iff_le, one_div, ← div_eq_inv_mul, ← add_div, div_le_iff₀ hpos, mul_comm]
  exact S.lemma1_converse_iteration_mul hf hprev hT
/-- **Lemma 1** (Eq. (17), Section IV, lines 260–266) specialized to consecutive elements
$\mathbf{f}_k, \mathbf{f}_{k+1}$ of a linearly independent tuple
$f : \mathrm{Fin}\;(k + 2) \to \mathrm{Fin}\;K \to F$. -/
theorem lemma1_converse_iteration_succ {k : ℕ} (hEN : E < N)
    {f : Fin (k + 2) → Fin K → F} (hf : LinearIndependent F f)
    {T : Finset (Fin N)} (hT : T.card = E) :
    S.remAnswerEntropy (fun j : Fin (k + 1) ↦ f j.castSucc) (f (Fin.castSucc (Fin.last k))) T ≥
      ((L : ℝ) - S.fanoSlack) / ((N - E : ℕ) : ℝ) +
        (1 / ((N - E : ℕ) : ℝ)) * S.remAnswerEntropy f (f (Fin.last (k + 1))) T := by
  have hpair : LinearIndependent F ![f (Fin.castSucc (Fin.last k)), f (Fin.last (k + 1))] := by
    let idx : Fin 2 → Fin (k + 2) := ![Fin.castSucc (Fin.last k), Fin.last (k + 1)]
    have hidx : Function.Injective idx := by
      intro i j hij; have hval := congrArg Fin.val hij
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [idx] at hval)
    have heq : f ∘ idx = ![f (Fin.castSucc (Fin.last k)), f (Fin.last (k + 1))] := by
      ext i m; fin_cases i <;> rfl
    simpa only [← heq] using hf.comp idx hidx
  exact S.lemma1_converse_iteration hEN hf hpair hT

/-! ### 5. Lemma 4 (Eq. (29)): Converse Initial Split and Han's Inequality -/

/-- Pointwise answer-split inequality of **Lemma 4** (Eqs. (30)–(33)). -/
theorem lemma4_pointwise_split {f : Fin K → F} (hf : f ≠ 0) (T : Finset (Fin N))
    (hT : T.card ≤ E) :
    qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P ≥
      ((L : ℝ) - S.fanoSlack) +
        qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P +
        S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T := by
  let QZ := fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)
  have hchain1 := qaryCondEntropy_prod_left F (linearCombMsgRV f S.W) (fun ω n ↦ S.A f n ω) QZ P
  have hchain2 := qaryCondEntropy_prod_left_swap F (linearCombMsgRV f S.W)
    (fun ω n ↦ S.A f n ω) QZ P
  have hW_QZ : qaryCondEntropy F (linearCombMsgRV f S.W) QZ P = (L : ℝ) := by
    have hW_det : qaryCondEntropy F (linearCombMsgRV f S.W) (fun ω ↦ (S.W ω, S.Z ω)) P = 0 :=
      qaryCondEntropy_comp_self F (fun p : (Fin K → Fin L → F) × (Fin K → Noise) ↦
        linearCombMsg f p.1) (fun ω ↦ (S.W ω, S.Z ω)) P
    have heq : qaryCondEntropy F (linearCombMsgRV f S.W) QZ P =
        qaryEntropy F (linearCombMsgRV f S.W) P :=
      qaryCondEntropy_eq_of_indep_det F (S.msg_noise_query_indep f) hW_det
        (qaryCondEntropy_comp_self F id QZ P)
    rw [heq, qaryEntropy_linearCombMsgRV hf S.msg_uniform]
  have hdec : qaryCondEntropy F (linearCombMsgRV f S.W) (fun ω ↦ (fun n ↦ S.A f n ω, QZ ω)) P ≤
      S.fanoSlack := S.decodability f
  have hsplit_le : qaryCondEntropy F (fun ω ↦ (subTuple (S.A f) T ω, subTuple (S.A f) Tᶜ ω))
      (fun ω ↦ (linearCombMsgRV f S.W ω, QZ ω)) P ≤
      qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (linearCombMsgRV f S.W ω, QZ ω)) P :=
    qaryCondEntropy_comp_left_le F
      (fun a : Fin N → Answer ↦ (fun i : ↥T ↦ a i.1, fun i : ↥Tᶜ ↦ a i.1))
      (fun ω n ↦ S.A f n ω) (fun ω ↦ (linearCombMsgRV f S.W ω, QZ ω)) P
  have hsplit_chain := qaryCondEntropy_prod_left_swap F (subTuple (S.A f) T) (subTuple (S.A f) Tᶜ)
    (fun ω ↦ (linearCombMsgRV f S.W ω, QZ ω)) P
  have hNan09 : qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (linearCombMsgRV f S.W ω, QZ ω)) P =
      qaryCondEntropy F (subTuple (S.A f) T)
        (fun ω ↦ (linearCombMsgRV f S.W ω, subTuple (S.Q f) T ω, S.Z' ω)) P :=
    S.qaryCondEntropy_answerSub_given_queryAll_eq_querySub f T (fun w _ ↦ linearCombMsg f w)
  have hNan10 := S.lemma3_condEntropy_answers_given_target_eq f T hT
  let C₁ := fun ω ↦ (linearCombTupleRV (fun _ : Fin 1 ↦ f) S.W ω, S.uploadSub T ω,
    (fun n ↦ S.Q f n ω), S.Z' ω)
  have hAT_det : qaryCondEntropy F (subTuple (S.A f) T) C₁ P = 0 := by
    have hle := qaryCondEntropy_le_comp_right F (subTuple (S.A f) T) C₁
      (fun p ↦ (fun i : ↥T ↦ p.2.2.1 i.1, p.2.1)) P
    change qaryCondEntropy F (subTuple (S.A f) T) C₁ P ≤
      qaryCondEntropy F (subTuple (S.A f) T)
        (fun ω ↦ (subTuple (S.Q f) T ω, S.uploadSub T ω)) P at hle
    linarith [S.answerSub_det f T, qaryCondEntropy_nonneg F (subTuple (S.A f) T) C₁ P]
  have hNan12 : S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T ≤
      qaryCondEntropy F (subTuple (S.A f) Tᶜ)
        (fun ω ↦ (subTuple (S.A f) T ω, (linearCombMsgRV f S.W ω, QZ ω))) P := by
    dsimp [remAnswerEntropy]; rw [← qaryCondEntropy_add_det_right F hAT_det]
    exact qaryCondEntropy_le_comp_right F (subTuple (S.A f) Tᶜ)
      (fun ω ↦ (subTuple (S.A f) T ω, C₁ ω)) (fun p ↦ (p.1, (p.2.1 0, p.2.2.2))) P
  linarith
/-- Conditioning $A_{\mathcal{E}}^{\mathbf{f}}$ on $(Q_{\mathcal{E}}^{\mathbf{f}}, Z')$ equals
conditioning on $(Q_{[1:N]}^{\mathbf{f}}, Z')$ (Eq. (7)). -/
theorem qaryCondEntropy_answerSub_querySub_eq_queryAll (f : Fin K → F) (T : Finset (Fin N)) :
    qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P =
      qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P := by
  rw [qaryCondEntropy_add_det_right F (S.querySub_det f T),
    qaryCondEntropy_add_det_right F (S.queryAll_det f)]
/-- Han's inequality lower bound for the subset-answer conditional entropies (Eq. (35) in Lemma
4). -/
theorem han_inequality_answerSub (hEN : E ≤ N) (f : Fin K → F) :
    ((E : ℝ) / (N : ℝ)) * (Nat.choose N E : ℝ) *
        qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P ≤
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard E,
        qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P := by
  have heq : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard E,
      qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard E,
        qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P :=
    Finset.sum_congr rfl fun T _ ↦ S.qaryCondEntropy_answerSub_querySub_eq_queryAll f T
  rw [heq]
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simp only [CharP.cast_eq_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun T _ ↦ qaryCondEntropy_nonneg F _ _ P
  · exact han_inequality_qaryCondEntropy F hE hEN (S.A f) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P
/-- **Lemma 4** subset-averaged form (Eqs. (29), (34)). -/
theorem lemma4_converse_initial_avg (hEN : E ≤ N) {f : Fin K → F} (hf : f ≠ 0) :
    (1 - (E : ℝ) / (N : ℝ)) * (Nat.choose N E : ℝ) *
        qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P ≥
      (Nat.choose N E : ℝ) * ((L : ℝ) - S.fanoSlack) +
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard E,
          S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T := by
  let S_E := (Finset.univ : Finset (Fin N)).powersetCard E
  have hcard : (S_E.card : ℝ) = (Nat.choose N E : ℝ) := by
    simp [S_E, Finset.card_powersetCard, Fintype.card_fin]
  have hsum_split : (∑ T ∈ S_E, (((L : ℝ) - S.fanoSlack) +
      qaryCondEntropy F (subTuple (S.A f) T) (fun ω ↦ (subTuple (S.Q f) T ω, S.Z' ω)) P +
      S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T)) ≤
      ∑ _T ∈ S_E,
        qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P :=
    Finset.sum_le_sum fun T hT ↦
      S.lemma4_pointwise_split hf T (Finset.mem_powersetCard.mp hT).2.le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_const, nsmul_eq_mul, hcard] at hsum_split
  linarith [S.han_inequality_answerSub hEN f]
/-- **Lemma 4** existential subset form (Eq. (29), lines 315–321). -/
theorem lemma4_exists_subset_converse_initial (hEN : E ≤ N) {f : Fin K → F} (hf : f ≠ 0) :
    ∃ T : Finset (Fin N), T.card = E ∧
      (1 - (E : ℝ) / (N : ℝ)) *
          qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P ≥
        ((L : ℝ) - S.fanoSlack) + S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T := by
  let S_E := (Finset.univ : Finset (Fin N)).powersetCard E
  have hne : S_E.Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]; exact hEN
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ :=
    S_E.exists_min_image (fun T ↦ S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T) hne
  refine ⟨T₀, (Finset.mem_powersetCard.mp hT₀_mem).2, ?_⟩
  have hcard : (S_E.card : ℝ) = (Nat.choose N E : ℝ) := by
    simp [S_E, Finset.card_powersetCard, Fintype.card_fin]
  have hchoose_pos : (0 : ℝ) < (Nat.choose N E : ℝ) := by exact_mod_cast Nat.choose_pos hEN
  have hsum_ge : (Nat.choose N E : ℝ) * S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T₀ ≤
      ∑ T ∈ S_E, S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun T hT ↦ hT₀_min T hT
  have havg := S.lemma4_converse_initial_avg hEN hf
  have hcomm : (1 - (E : ℝ) / (N : ℝ)) * (Nat.choose N E : ℝ) *
      qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P =
      (Nat.choose N E : ℝ) * ((1 - (E : ℝ) / (N : ℝ)) *
        qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P) := by
    ring
  have hmul : (Nat.choose N E : ℝ) *
      (((L : ℝ) - S.fanoSlack) + S.remAnswerEntropy (fun _ : Fin 1 ↦ f) f T₀) ≤
      (Nat.choose N E : ℝ) * ((1 - (E : ℝ) / (N : ℝ)) *
        qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P) := by
    rw [mul_add, ← hcomm]; exact (add_le_add le_rfl hsum_ge).trans havg
  exact le_of_mul_le_mul_left hmul hchoose_pos

/-! ### 6. Section IV and Section VI Inductive Converse Bounds -/

/-- Inductive tail lower bound on `remAnswerEntropy` by iterating **Lemma 1** (Eq. (17)). -/
theorem remAnswerEntropy_ge_geom_sum (hEN : E < N) (n m : ℕ)
    {f : Fin (m + 1 + n) → Fin K → F} (hf : LinearIndependent F f)
    {T : Finset (Fin N)} (hT : T.card = E) :
    S.remAnswerEntropy (fun i : Fin (m + 1) ↦ f ⟨i.1, by omega⟩) (f ⟨m, by omega⟩) T ≥
      (∑ k ∈ Finset.range n, (1 / ((N - E : ℕ) : ℝ)) ^ (k + 1)) * ((L : ℝ) - S.fanoSlack) := by
  induction n generalizing m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, ge_iff_le]
    exact S.remAnswerEntropy_nonneg _ _ T
  | succ n ih =>
    let f_cast : Fin ((m + 1) + 1 + n) → Fin K → F := fun i ↦ f ⟨i.1, by omega⟩
    have hf_cast : LinearIndependent F f_cast :=
      hf.comp (fun i : Fin ((m + 1) + 1 + n) ↦ (⟨i.1, by omega⟩ : Fin (m + 1 + (n + 1))))
        (fun _ _ hij ↦ Fin.ext (Fin.mk.inj_iff.mp hij))
    have h_ih := ih (m + 1) hf_cast
    let f_pref : Fin ((m + 1) + 1) → Fin K → F := fun i ↦ f ⟨i.1, by omega⟩
    have hf_pref : LinearIndependent F f_pref :=
      hf.comp (fun i : Fin ((m + 1) + 1) ↦ (⟨i.1, by omega⟩ : Fin (m + 1 + (n + 1))))
        (fun _ _ hij ↦ Fin.ext (Fin.mk.inj_iff.mp hij))
    have hpair : LinearIndependent F ![f ⟨m, by omega⟩, f_pref (Fin.last (m + 1))] := by
      let idx : Fin 2 → Fin (m + 1 + (n + 1)) := ![⟨m, by omega⟩, ⟨m + 1, by omega⟩]
      have hidx_inj : Function.Injective idx := by
        intro i j hij; have hval := congrArg Fin.val hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [idx] at hval)
      have heq : f ∘ idx = ![f ⟨m, by omega⟩, f_pref (Fin.last (m + 1))] := by
        ext i k; fin_cases i <;> rfl
      simpa only [← heq] using hf.comp idx hidx_inj
    have hstep := S.lemma1_converse_iteration hEN hf_pref hpair hT
    change S.remAnswerEntropy f_pref (f_pref (Fin.last (m + 1))) T ≥ _ at h_ih
    change S.remAnswerEntropy (fun i : Fin (m + 1) ↦ f ⟨i.1, by omega⟩)
      (f ⟨m, by omega⟩) T ≥ _ at hstep
    have hpos : (0 : ℝ) ≤ 1 / ((N - E : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h_ih hpos
    have hsum_eq :
        ((L : ℝ) - S.fanoSlack) / ((N - E : ℕ) : ℝ) +
          (1 / ((N - E : ℕ) : ℝ)) *
            ((∑ k ∈ Finset.range n, (1 / ((N - E : ℕ) : ℝ)) ^ (k + 1)) *
              ((L : ℝ) - S.fanoSlack)) =
        (∑ k ∈ Finset.range (n + 1), (1 / ((N - E : ℕ) : ℝ)) ^ (k + 1)) *
          ((L : ℝ) - S.fanoSlack) := by
      rw [Finset.sum_range_succ', pow_one, add_mul, ← mul_assoc, Finset.mul_sum, add_comm]
      congr 1; · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      · ring
    linarith
/-- **Section IV Converse Download Lower Bound** (Eqs. (36)–(37)). -/
theorem converse_download_lower_bound (hEN : E < N) {m : ℕ} (hm : 0 < m)
    {f : Fin m → Fin K → F} (hf : LinearIndependent F f) :
    (1 - (E : ℝ) / (N : ℝ)) *
        qaryCondEntropy F (fun ω n ↦ S.A (f ⟨0, hm⟩) n ω)
          (fun ω ↦ (fun n ↦ S.Q (f ⟨0, hm⟩) n ω, S.Z' ω)) P ≥
      (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) * ((L : ℝ) - S.fanoSlack) := by
  obtain ⟨T, hT, hinit⟩ := S.lemma4_exists_subset_converse_initial hEN.le (hf.ne_zero ⟨0, hm⟩)
  let f_cast : Fin (0 + 1 + (m - 1)) → Fin K → F := fun i ↦ f ⟨i.1, by omega⟩
  have hf_cast : LinearIndependent F f_cast :=
    hf.comp (fun i : Fin (0 + 1 + (m - 1)) ↦ (⟨i.1, by omega⟩ : Fin m))
      (fun _ _ hij ↦ Fin.ext (Fin.mk.inj_iff.mp hij))
  have htail := S.remAnswerEntropy_ge_geom_sum hEN (m - 1) 0 hf_cast hT
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hsum : ((L : ℝ) - S.fanoSlack) +
      (∑ k ∈ Finset.range (m - 1), (1 / ((N - E : ℕ) : ℝ)) ^ (k + 1)) * ((L : ℝ) - S.fanoSlack) =
      (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) * ((L : ℝ) - S.fanoSlack) := by
    conv_rhs => rw [hm_eq, Finset.sum_range_succ']
    rw [pow_zero, add_mul, one_mul, add_comm]
  have hrem_eq : S.remAnswerEntropy (fun _ : Fin 1 ↦ f ⟨0, hm⟩) (f ⟨0, hm⟩) T =
      S.remAnswerEntropy (fun i : Fin (0 + 1) ↦ f_cast ⟨i.1, by omega⟩)
        (f_cast ⟨0, by omega⟩) T := by congr 1; funext i; fin_cases i; rfl
  linarith
/-- Total marginal server answer entropy $\sum_{n=1}^N H_q(A_n^{\mathbf{f}})$ upper-bounds
$H_q(A_{[1:N]}^{\mathbf{f}} \mid Q_{[1:N]}^{\mathbf{f}}, Z')$ (Section IV, lines 349–350). -/
theorem qaryCondEntropy_answers_le_sum_qaryEntropy (f : Fin K → F) :
    qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P ≤
      ∑ n : Fin N, qaryEntropy F (S.A f n) P := by
  calc
    qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P
      = qaryCondEntropy F (subTuple (S.A f) Finset.univ) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P :=
        (qaryCondEntropy_subTuple_univ F (S.A f) _ P).symm
    _ ≤ ∑ n ∈ Finset.univ, qaryCondEntropy F (S.A f n) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P :=
        qaryCondEntropy_subTuple_le_sum F (S.A f) _ P Finset.univ
    _ ≤ ∑ n : Fin N, qaryEntropy F (S.A f n) P :=
        Finset.sum_le_sum fun n _ ↦ qaryCondEntropy_le_qaryEntropy F (S.A f n) _ P
/-- **Section IV Finite-$K$ Communication Rate Converse Bound** (lines 348–351). -/
theorem converse_commRate_upper_bound (hEN : E < N) {m : ℕ} (hm : 0 < m)
    {f : Fin m → Fin K → F} (hf : LinearIndependent F f) (hεL : S.fanoSlack < (L : ℝ)) :
    S.commRate (f ⟨0, hm⟩) ≤ (1 - (E : ℝ) / (N : ℝ)) /
      ((∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) * (1 - S.fanoSlack / (L : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le E) hEN)
  have h1mE_pos : 0 < 1 - (E : ℝ) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast hEN
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_lt S.fanoSlack_nonneg hεL
  have hLε_pos : 0 < (L : ℝ) - S.fanoSlack := sub_pos.mpr hεL
  have hsum_pos : 0 < ∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    rw [hm_eq, Finset.sum_range_succ', pow_zero]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (m - 1)) ↦
      (by positivity : (0 : ℝ) ≤ (1 / ((N - E : ℕ) : ℝ)) ^ (k + 1))]
  have hdl := S.converse_download_lower_bound hEN hm hf
  have hle_sum := S.qaryCondEntropy_answers_le_sum_qaryEntropy (f ⟨0, hm⟩)
  have hsum_ans : (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) * ((L : ℝ) - S.fanoSlack) ≤
      (1 - (E : ℝ) / (N : ℝ)) * ∑ n : Fin N, qaryEntropy F (S.A (f ⟨0, hm⟩) n) P :=
    hdl.trans (mul_le_mul_of_nonneg_left hle_sum h1mE_pos.le)
  have hans_pos : 0 < ∑ n : Fin N, qaryEntropy F (S.A (f ⟨0, hm⟩) n) P := by
    by_contra hnot
    have hle : ∑ n : Fin N, qaryEntropy F (S.A (f ⟨0, hm⟩) n) P ≤ 0 := le_of_not_gt hnot
    linarith [mul_pos hsum_pos hLε_pos, mul_nonpos_of_nonneg_of_nonpos h1mE_pos.le hle]
  have h1mεL : (1 - S.fanoSlack / (L : ℝ)) * (L : ℝ) = (L : ℝ) - S.fanoSlack := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hL_pos.ne']
  have h1mεL_pos : 0 < 1 - S.fanoSlack / (L : ℝ) := by rw [sub_pos, div_lt_one hL_pos]; exact hεL
  refine (div_le_div_iff₀ hans_pos (mul_pos hsum_pos h1mεL_pos)).mpr ?_
  calc
    (L : ℝ) * ((∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) * (1 - S.fanoSlack / (L : ℝ)))
      = (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) *
          ((1 - S.fanoSlack / (L : ℝ)) * (L : ℝ)) := by ring
    _ = (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) * ((L : ℝ) - S.fanoSlack) := by
          rw [h1mεL]
    _ ≤ (1 - (E : ℝ) / (N : ℝ)) * ∑ n : Fin N, qaryEntropy F (S.A (f ⟨0, hm⟩) n) P := hsum_ans
/-- **Section IV Asymptotic Capacity Upper Bound Evaluation** (lines 351–353). -/
theorem converse_asymptotic_upper_bound_tsum {N E : ℕ} (hEN : E + 1 < N) :
    (1 - (E : ℝ) / (N : ℝ)) / (∑' k : ℕ, (1 / ((N - E : ℕ) : ℝ)) ^ k) =
      ((N - E - 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hNE_pos : (0 : ℝ) < ((N - E : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - E)
  have hr_nonneg : (0 : ℝ) ≤ 1 / ((N - E : ℕ) : ℝ) := by positivity
  have hr_lt_one : 1 / ((N - E : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hNE_pos]; exact_mod_cast (by omega : 1 < N - E)
  rw [tsum_geometric_of_lt_one hr_nonneg hr_lt_one, div_inv_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNE_ne : ((N - E : ℕ) : ℝ) ≠ 0 := hNE_pos.ne'
  have hcast1 : ((N - E : ℕ) : ℝ) = (N : ℝ) - (E : ℝ) := Nat.cast_sub (by omega)
  have hcast2 : ((N - E - 1 : ℕ) : ℝ) = ((N - E : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N - E), Nat.cast_one]
  rw [hcast2]; rw [hcast1] at hNE_ne ⊢; field_simp
/-- As $m \to \infty$, the finite-$m$ converse bound factor converges to $(N - E - 1) / N$. -/
theorem tendsto_converse_upper_bound {N E : ℕ} (hEN : E + 1 < N) :
    Tendsto (fun m : ℕ ↦ (1 - (E : ℝ) / (N : ℝ)) /
      (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k))
      atTop (nhds (((N - E - 1 : ℕ) : ℝ) / (N : ℝ))) := by
  have hNE_pos : (0 : ℝ) < ((N - E : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - E)
  have hr_nonneg : (0 : ℝ) ≤ 1 / ((N - E : ℕ) : ℝ) := by positivity
  have hr_lt_one : 1 / ((N - E : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hNE_pos]; exact_mod_cast (by omega : 1 < N - E)
  have hhas : HasSum (fun k : ℕ ↦ (1 / ((N - E : ℕ) : ℝ)) ^ k)
      (∑' k : ℕ, (1 / ((N - E : ℕ) : ℝ)) ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).hasSum
  have htsum_ne : (∑' k : ℕ, (1 / ((N - E : ℕ) : ℝ)) ^ k) ≠ 0 := by
    rw [tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
    exact inv_ne_zero (sub_ne_zero.mpr hr_lt_one.ne')
  rw [← converse_asymptotic_upper_bound_tsum hEN]
  exact tendsto_const_nhds.div hhas.tendsto_sum_nat htsum_ne
/-- **Section VI Converse Download Lower Bound when $N = E + 1$** (Eq. (58)). -/
theorem converse_download_lower_bound_eq_succ (hNE : N = E + 1) {m : ℕ} (hm : 0 < m)
    {f : Fin m → Fin K → F} (hf : LinearIndependent F f) :
    (1 - (E : ℝ) / (N : ℝ)) * qaryCondEntropy F (fun ω n ↦ S.A (f ⟨0, hm⟩) n ω)
      (fun ω ↦ (fun n ↦ S.Q (f ⟨0, hm⟩) n ω, S.Z' ω)) P ≥ (m : ℝ) * ((L : ℝ) - S.fanoSlack) := by
  have hdl := S.converse_download_lower_bound (by omega) hm hf
  have hsub : N - E = 1 := by omega
  rw [hsub] at hdl
  simpa only [Nat.cast_one, div_one, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] using hdl
/-- **Section VI Communication Rate Upper Bound when $N = E + 1$** (lines 604–609). -/
theorem converse_commRate_upper_bound_eq_succ (hNE : N = E + 1) {m : ℕ} (hm : 0 < m)
    {f : Fin m → Fin K → F} (hf : LinearIndependent F f) (hεL : S.fanoSlack < (L : ℝ)) :
    S.commRate (f ⟨0, hm⟩) ≤
      (1 - (E : ℝ) / (N : ℝ)) / ((m : ℝ) * (1 - S.fanoSlack / (L : ℝ))) := by
  have hbound := S.converse_commRate_upper_bound (by omega) hm hf hεL
  have hsub : N - E = 1 := by omega
  rw [hsub] at hbound
  simpa only [Nat.cast_one, div_one, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] using hbound
/-- As $K \to \infty$, the Section VI upper bound $(1 - E / N) / K$ tends to $0$ (Eqs.
(63)–(66)). -/
theorem tendsto_converse_upper_bound_eq_succ (N E : ℕ) :
    Tendsto (fun K : ℕ ↦ (1 - (E : ℝ) / (N : ℝ)) / (K : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
/-- **Section VI Infeasibility when $N \le E$** (line 588): $L \le S.\mathrm{fanoSlack}$. -/
theorem converse_infeasible_of_le (hNE : N ≤ E) {f : Fin K → F} (hf : f ≠ 0) :
    (L : ℝ) ≤ S.fanoSlack := by
  have hcard : (Finset.univ : Finset (Fin N)).card ≤ E := by simpa [Fintype.card_fin] using hNE
  have hsplit := S.lemma4_pointwise_split hf Finset.univ hcard
  have huniv : qaryCondEntropy F (subTuple (S.A f) Finset.univ)
      (fun ω ↦ (subTuple (S.Q f) Finset.univ ω, S.Z' ω)) P =
      qaryCondEntropy F (fun ω n ↦ S.A f n ω) (fun ω ↦ (fun n ↦ S.Q f n ω, S.Z' ω)) P := by
    rw [S.qaryCondEntropy_answerSub_querySub_eq_queryAll f Finset.univ,
      qaryCondEntropy_subTuple_univ]
  linarith [S.remAnswerEntropy_nonneg (fun _ : Fin 1 ↦ f) f Finset.univ]
end EpidemiologicalScheme

/-! ### 7. Operational Capacity Converse Bounds (Sections IV & VI) -/

section OperationalConverse

/-- The finite-$m$ zero-slack converse upper bound expression from Section IV (lines 348–351) and
Section VI (lines 605–608):
$$\overline{R}(N, E, m) := \frac{1 - E / N}{\sum_{k=0}^{m-1} (N - E)^{-k}}.$$ -/
@[expose] def converseFiniteBound (N E m : ℕ) : ℝ :=
  (1 - (E : ℝ) / (N : ℝ)) / (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k)

theorem converseFiniteBound_def (N E m : ℕ) :
    converseFiniteBound N E m =
      (1 - (E : ℝ) / (N : ℝ)) / (∑ k ∈ Finset.range m, (1 / ((N - E : ℕ) : ℝ)) ^ k) := by rfl

theorem converseFiniteBound_nonneg {N E m : ℕ} (hEN : E ≤ N) :
    0 ≤ converseFiniteBound N E m := by
  dsimp [converseFiniteBound]
  refine div_nonneg ?_ (Finset.sum_nonneg fun k _ ↦ by positivity)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [sub_nonneg, div_le_one (by exact_mod_cast hN : (0 : ℝ) < N)]
    exact_mod_cast hEN

/-- As message length $L_j \to \infty$ and error probability $p_j \to 0$, the normalized Fano
slack `fanoSlackOf F (L j) (p j) / L j` vanishes ($o(L) / L \to 0$, Eq. (12)). -/
theorem tendsto_fanoSlackOf_div_zero (F : Type*) [Fintype F] [Nontrivial F]
    {L : ℕ → ℕ} {p : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hp_nn : ∀ j, 0 ≤ p j) (hp : Tendsto p atTop (nhds 0)) :
    Tendsto (fun j ↦ fanoSlackOf F (L j) (p j) / (L j : ℝ)) atTop (nhds 0) := by
  have hL_real : Tendsto (fun j ↦ (L j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have hupper : Tendsto (fun j ↦ (Real.log 2 / Real.log (Fintype.card F)) / (L j : ℝ) + p j)
      atTop (nhds 0) := by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop hL_real).add hp
  refine squeeze_zero' ?_ ?_ hupper
  · exact Eventually.of_forall fun j ↦
      div_nonneg (fanoSlackOf_nonneg F (L j) (hp_nn j)) (Nat.cast_nonneg _)
  · filter_upwards [hL.eventually_ge_atTop 1] with j hj
    have hLj_pos : (0 : ℝ) < (L j : ℝ) := by exact_mod_cast (by omega : 0 < L j)
    calc
      fanoSlackOf F (L j) (p j) / (L j : ℝ)
        ≤ (Real.log 2 / Real.log (Fintype.card F) + p j * (L j : ℝ)) / (L j : ℝ) :=
          div_le_div_of_nonneg_right (fanoSlackOf_le F (L j) (p j)) hLj_pos.le
      _ = (Real.log 2 / Real.log (Fintype.card F)) / (L j : ℝ) + p j := by
          rw [add_div, mul_div_cancel_right₀ _ hLj_pos.ne']

/-- **Section VI Operational Infeasibility when $N \le E$** (line 588): for $K \ge 1$ and $N \le E$,
no rate is $\epsilon$-error achievable, so `capacity F K N E = 0`. -/
theorem not_isAchievableRate_of_le.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ} (hK : 1 ≤ K) (hNE : N ≤ E)
    (R : ℝ) : ¬ IsAchievableRate.{u} F K N E R := by
  rintro ⟨_, L, S, hL, hPe, _⟩
  have hratio := tendsto_fanoSlackOf_div_zero F hL
    (fun j ↦ (S j).scheme.maxDecodingErrorProb_nonneg) hPe
  have hlt1 : ∀ᶠ j in atTop,
      fanoSlackOf F (L j) (S j).scheme.maxDecodingErrorProb / (L j : ℝ) < 1 :=
    hratio.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨j, hjL, hjlt⟩ := ((hL.eventually_ge_atTop 1).and hlt1).exists
  have hLj_pos : (0 : ℝ) < (L j : ℝ) := by exact_mod_cast (by omega : 0 < L j)
  have hf : (Pi.single (⟨0, hK⟩ : Fin K) (1 : F) : Fin K → F) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h ⟨0, hK⟩)
  have hinf := (S j).scheme.converse_infeasible_of_le hNE hf
  have hge1 : (1 : ℝ) ≤ (S j).scheme.fanoSlack / (L j : ℝ) :=
    (one_le_div hLj_pos).mpr hinf
  exact not_lt_of_ge hge1 hjlt

theorem capacity_eq_zero_of_le.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ} (hK : 1 ≤ K) (hNE : N ≤ E) :
    capacity.{u} F K N E = 0 := by
  have hempty : {R : ℝ | IsAchievableRate.{u} F K N E R} = ∅ :=
    Set.eq_empty_of_forall_notMem fun R hR ↦ not_isAchievableRate_of_le hK hNE R hR
  rw [capacity_def, hempty, Real.sSup_empty]

/-- **Operational Converse Bound for Achievable Rates** (Sections IV & VI): for $E < N$ and
$K \ge 1$, every $\epsilon$-error achievable rate satisfies $R \le \overline{R}(N, E, K)$. -/
theorem le_converseFiniteBound_of_isAchievableRate.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ} (hK : 1 ≤ K) (hEN : E < N)
    {R : ℝ} (hR : IsAchievableRate.{u} F K N E R) :
    R ≤ converseFiniteBound N E K := by
  classical
  rcases hR with ⟨_, L, S, hL, hPe, hrate⟩
  let f : Fin K → Fin K → F := fun k ↦ Pi.single k (1 : F)
  have hf : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply] at hi
    exact hi
  have hf0 : f ⟨0, hK⟩ ≠ 0 := hf.ne_zero ⟨0, hK⟩
  have hratio : Tendsto (fun j ↦ (S j).scheme.fanoSlack / (L j : ℝ)) atTop (nhds 0) :=
    tendsto_fanoSlackOf_div_zero F hL (fun j ↦ (S j).scheme.maxDecodingErrorProb_nonneg) hPe
  have hbound_ev : ∀ᶠ j in atTop,
      R ≤ converseFiniteBound N E K /
        (1 - (S j).scheme.fanoSlack / (L j : ℝ)) := by
    filter_upwards [hL.eventually_ge_atTop 1, hratio.eventually (gt_mem_nhds zero_lt_one)] with j
      hjL hjlt
    have hLj_pos : (0 : ℝ) < (L j : ℝ) := by exact_mod_cast (by omega : 0 < L j)
    have hεL : (S j).scheme.fanoSlack < (L j : ℝ) := (div_lt_one hLj_pos).mp hjlt
    have h1 := hrate j (f ⟨0, hK⟩) hf0
    have h2 := (S j).scheme.converse_commRate_upper_bound hEN hK hf hεL
    have heq : (1 - (E : ℝ) / (N : ℝ)) /
        ((∑ k ∈ Finset.range K, (1 / ((N - E : ℕ) : ℝ)) ^ k) *
          (1 - (S j).scheme.fanoSlack / (L j : ℝ))) =
        converseFiniteBound N E K / (1 - (S j).scheme.fanoSlack / (L j : ℝ)) := by
      dsimp [converseFiniteBound]; rw [div_mul_eq_div_div]
    exact h1.trans (h2.trans_eq heq)
  have htend : Tendsto (fun j ↦ converseFiniteBound N E K /
      (1 - (S j).scheme.fanoSlack / (L j : ℝ))) atTop (nhds (converseFiniteBound N E K)) := by
    have hden : Tendsto (fun j ↦ 1 - (S j).scheme.fanoSlack / (L j : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
    have hdiv := (tendsto_const_nhds (x := converseFiniteBound N E K)).div hden one_ne_zero
    simpa only [div_one, Pi.div_def] using hdiv
  exact ge_of_tendsto htend hbound_ev

/-- **Operational Capacity Converse Bound** (Sections IV & VI): for $E < N$ and $K \ge 1$,
$C_F(K, N, E) \le \overline{R}(N, E, K)$. -/
theorem capacity_le_converseFiniteBound.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {K N E : ℕ} (hK : 1 ≤ K) (hEN : E < N) :
    capacity.{u} F K N E ≤ converseFiniteBound N E K := by
  by_cases hne : ({R : ℝ | IsAchievableRate.{u} F K N E R}).Nonempty
  · exact csSup_le hne fun R hR ↦ le_converseFiniteBound_of_isAchievableRate hK hEN hR
  · rw [capacity_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact converseFiniteBound_nonneg hEN.le

end OperationalConverse

end Papers.arxiv_2212_05914
