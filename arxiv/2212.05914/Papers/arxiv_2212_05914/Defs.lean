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

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Papers.arxiv_2212_05914.Entropy


/-!
# Section II System Model and Linear Combinations of Uniform Messages

This module formalizes Section II (*System Model*, lines 126–235) of Jiale Cheng, Nan Liu, and Wei
Kang, *"On the Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological
Data Collection"* (`arXiv:2212.05914v1`).

## Main declarations

* `Papers.«arxiv-2212.05914».linearCombMsg`, `Papers.«arxiv-2212.05914».linearCombMsgRV`,
  `Papers.«arxiv-2212.05914».linearCombTuple`, `Papers.«arxiv-2212.05914».linearCombTupleRV`:
  desired linear combination $W^{\mathbf{f}} = \sum_{k=1}^K f_k W_k \in F^L$ (Eq. 5) and tuples of
  linear combinations.
* `Papers.«arxiv-2212.05914».qaryEntropy_linearCombTupleRV`,
  `Papers.«arxiv-2212.05914».qaryEntropy_linearCombMsgRV`,
  `Papers.«arxiv-2212.05914».qaryCondEntropy_linearCombMsg_succ`:
  linearly independent combinations of i.i.d. uniform messages over $F^L$ have joint $q$-ary
  entropy $m L$ and conditional $q$-ary entropy $L$.
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme`:
  complete Section II system model with upload determinism (Eq. (4)), user privacy against $E$
  colluding servers (Eq. (3)), query determinism (Eq. (7)), message-query independence (Eq. (8)),
  $\mathbf{f}$-oblivious server answer computation (Eq. (9)), reconstruction function (Eq. (10)),
  user privacy against the data collector (Eq. (13)), and literal data-collector privacy against
  non-colluding servers (Eq. (14)).
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.maxDecodingErrorProb`,
  `Papers.«arxiv-2212.05914».fanoSlackOf`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.fanoSlack`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.decodability_fano`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.decodability`:
  maximum decoding error probability $P_e$ (Eq. (11)) and Fano's inequality deriving Eq. (12).
* `Papers.«arxiv-2212.05914».EpidemiologicalScheme.collector_privacy_server_with_uploads`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.commRate`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.commRate_eq_of_linearIndependent`,
  `Papers.«arxiv-2212.05914».EpidemiologicalScheme.commRate_eq_of_ne_zero`:
  upload-extended server privacy derived from literal Eq. (14), communication rate (Eq. (15)),
  and rate invariance across nonzero coefficient vectors.
* `Papers.«arxiv-2212.05914».SchemeInstance`, `Papers.«arxiv-2212.05914».IsAchievableRate`,
  `Papers.«arxiv-2212.05914».capacity`:
  operational $\epsilon$-error achievable rates and supremum capacity $C := \sup R$ (line 234).

## Source correspondence

* Section II (*System Model*, `main.tex`, lines 126–235):
  - Eqs. (1)–(2) -> `EpidemiologicalScheme.qaryEntropy_msg_single`,
    `EpidemiologicalScheme.qaryEntropy_msg_all_eq_sum`
  - Eq. (3) -> `EpidemiologicalScheme.user_privacy_servers`
  - Eq. (4) -> `EpidemiologicalScheme.upload_det`,
    `EpidemiologicalScheme.uploadAll_det`, `EpidemiologicalScheme.uploadSub_det`
  - Eq. (5) -> `linearCombMsg`, `linearCombMsgRV`
  - Eqs. (6)–(7) -> `EpidemiologicalScheme.query_det`,
    `EpidemiologicalScheme.queryAll_det`, `EpidemiologicalScheme.querySub_det`
  - Eq. (8) -> `EpidemiologicalScheme.msg_noise_query_indep`
  - Eq. (9) -> `EpidemiologicalScheme.answerFn`,
    `EpidemiologicalScheme.answer_eq`, `EpidemiologicalScheme.answer_det`,
    `EpidemiologicalScheme.answerSub_det`
  - Eqs. (10)–(12) -> `EpidemiologicalScheme.reconstruct`,
    `EpidemiologicalScheme.decodingErrorProb`, `EpidemiologicalScheme.maxDecodingErrorProb`,
    `EpidemiologicalScheme.decodability_fano`, `EpidemiologicalScheme.decodability`
  - Eq. (13) -> `EpidemiologicalScheme.user_privacy_collector`
  - Eq. (14) -> `EpidemiologicalScheme.collector_privacy_server`,
    `EpidemiologicalScheme.collector_privacy_server_with_uploads`,
    `EpidemiologicalScheme.qaryCondEntropy_answer_given_single_query_eq`
  - Eq. (15) -> `EpidemiologicalScheme.commRate`,
    `EpidemiologicalScheme.commRate_eq_of_linearIndependent`,
    `EpidemiologicalScheme.commRate_eq_of_ne_zero`
  - Line 234 ($\epsilon$-error achievable rates and capacity $C := \sup R$) ->
    `IsAchievableRate`, `capacity`
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05914

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology

/-! ### 1. Linear Combinations of Uniform Independent Messages over Finite Fields -/

section LinearCombinations

/-- The desired statistics $W^{\mathbf{f}} = \sum_{k=1}^K f_k W_k \in F^L$ (Eq. 5). -/
@[expose] def linearCombMsg {F : Type*} [Semiring F] {K L : ℕ} (f : Fin K → F)
    (w : Fin K → Fin L → F) : Fin L → F :=
  fun l ↦ ∑ k : Fin K, f k * w k l

theorem linearCombMsg_apply {F : Type*} [Semiring F] {K L : ℕ} (f : Fin K → F)
    (w : Fin K → Fin L → F) (l : Fin L) :
    linearCombMsg f w l = ∑ k : Fin K, f k * w k l := by rfl

/-- Random-variable form of the linear combination
$W^{\mathbf{f}}(\omega) = \sum_{k=1}^K f_k W_k(\omega)$. -/
@[expose] def linearCombMsgRV {F Ω : Type*} [Semiring F] {K L : ℕ} (f : Fin K → F)
    (W : Ω → (Fin K → Fin L → F)) (ω : Ω) : Fin L → F :=
  linearCombMsg f (W ω)

theorem linearCombMsgRV_apply {F Ω : Type*} [Semiring F] {K L : ℕ} (f : Fin K → F)
    (W : Ω → (Fin K → Fin L → F)) (ω : Ω) :
    linearCombMsgRV f W ω = linearCombMsg f (W ω) := by rfl

/-- An $m$-tuple of linear combinations
$(W^{\mathbf{f}_1}, \dots, W^{\mathbf{f}_m}) \in (F^L)^m$. -/
@[expose] def linearCombTuple {F : Type*} [Semiring F] {m K L : ℕ} (f : Fin m → Fin K → F)
    (w : Fin K → Fin L → F) : Fin m → Fin L → F :=
  fun i ↦ linearCombMsg (f i) w

/-- Random-variable form of an $m$-tuple of linear combinations
$(W^{\mathbf{f}_1}(\omega), \dots, W^{\mathbf{f}_m}(\omega))$. -/
@[expose] def linearCombTupleRV {F Ω : Type*} [Semiring F] {m K L : ℕ} (f : Fin m → Fin K → F)
    (W : Ω → (Fin K → Fin L → F)) (ω : Ω) : Fin m → Fin L → F :=
  linearCombTuple f (W ω)

/-- `linearCombTuple f` as an $F$-linear map $(F^L)^K \to_{\mathrm{lin}} (F^L)^m$. -/
def linearCombTupleLinearMap {F : Type*} [CommSemiring F] {m K L : ℕ}
    (f : Fin m → Fin K → F) :
    (Fin K → Fin L → F) →ₗ[F] (Fin m → Fin L → F) where
  toFun := linearCombTuple f
  map_add' x y := by
    ext i l; dsimp [linearCombTuple, linearCombMsg]
    simp_rw [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i l; dsimp [linearCombTuple, linearCombMsg]
    simp_rw [← mul_assoc, mul_comm (f i _) c, mul_assoc, ← Finset.mul_sum]

/-- If $T : V_1 \to_{\mathrm{lin}} V_2$ is a surjective linear map between finite $F$-vector
spaces and $U : \Omega \to V_1$ achieves maximum Shannon entropy $\ln |V_1|$, then $T \circ U$
achieves maximum Shannon entropy $\ln |V_2|$. -/
theorem shannonEntropyRVReal_surjective_linearMap {F Ω V₁ V₂ : Type*} [Field F]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [AddCommGroup V₁] [Module F V₁] [Fintype V₁]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁] [AddCommGroup V₂] [Module F V₂]
    [Fintype V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T : V₁ →ₗ[F] V₂}
    (hT : Function.Surjective T) {U : Ω → V₁} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : shannonEntropyRVReal U P = Real.log (Fintype.card V₁)) :
    shannonEntropyRVReal (T ∘ U) P = Real.log (Fintype.card V₂) := by
  classical
  obtain ⟨S, hTS⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
  have hTS_apply : ∀ y : V₂, T (S y) = y := fun y ↦ LinearMap.congr_fun hTS y
  let e : V₁ ≃ᵐ V₂ × ↥(LinearMap.ker T) :=
    ⟨⟨fun x ↦ (T x, ⟨x - S (T x), by simp [LinearMap.mem_ker, hTS_apply]⟩),
      fun p ↦ S p.1 + p.2.1,
      fun x ↦ by dsimp; abel,
      fun ⟨y, z, hz⟩ ↦ by
        ext1
        · dsimp; rw [map_add, hTS_apply, LinearMap.mem_ker.mp hz, add_zero]
        · ext1; dsimp
          have hz0 : T z = 0 := LinearMap.mem_ker.mp hz
          rw [map_add, hTS_apply, hz0, add_zero, add_sub_cancel_left]⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hcard : Fintype.card V₁ = Fintype.card V₂ * Fintype.card ↥(LinearMap.ker T) := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
  have hlog : Real.log (Fintype.card V₁) =
      Real.log (Fintype.card V₂) + Real.log (Fintype.card ↥(LinearMap.ker T)) := by
    rw [hcard, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have heq : shannonEntropyRVReal (e ∘ U) P = shannonEntropyRVReal U P :=
    shannonEntropyRVReal_comp_equiv e Measurable.of_discrete.aemeasurable
  have hsub : shannonEntropyRVReal (e ∘ U) P ≤
      shannonEntropyRVReal (T ∘ U) P +
        shannonEntropyRVReal (fun ω ↦ (e (U ω)).2) P :=
    shannonEntropyRVReal_prod_le_add Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  have hle1 : shannonEntropyRVReal (T ∘ U) P ≤ Real.log (Fintype.card V₂) :=
    shannonEntropyReal_le_log_card _
  have hle2 : shannonEntropyRVReal (fun ω ↦ (e (U ω)).2) P ≤
      Real.log (Fintype.card ↥(LinearMap.ker T)) :=
    shannonEntropyReal_le_log_card _
  linarith

/-- If $f_1, \dots, f_m \in F^K$ are linearly independent over $F$, then `linearCombTuple f` is
surjective. -/
theorem linearCombTuple_surjective {F : Type*} [Field F] {m K L : ℕ}
    {f : Fin m → Fin K → F} (hf : LinearIndependent F f) :
    Function.Surjective (linearCombTupleLinearMap (L := L) f) := by
  classical
  let A : (Fin m → F) →ₗ[F] (Fin K → F) :=
    Fintype.linearCombination F f
  have hA_inj : Function.Injective A := by
    intro x y hxy
    have h0 : A (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hsub : x - y = 0 := by
      ext i
      exact Fintype.linearIndependent_iff.mp hf (x - y) h0 i
    exact sub_eq_zero.mp hsub
  obtain ⟨B, hBA⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA_inj)
  intro y
  refine ⟨fun k l ↦ ∑ i : Fin m, B (Pi.single k 1) i * y i l, ?_⟩
  ext i₀ l₀
  dsimp [linearCombTupleLinearMap, linearCombTuple, linearCombMsg]
  have hBi : ∀ i : Fin m, (∑ k : Fin K, f i₀ k * B (Pi.single k 1) i) =
      if i = i₀ then 1 else 0 := by
    intro i
    have h1 : B (A (Pi.single i₀ 1)) i = (Pi.single i₀ (1 : F) : Fin m → F) i :=
      congrFun (LinearMap.congr_fun hBA (Pi.single i₀ 1)) i
    have hA_i0 : A (Pi.single i₀ 1) = f i₀ := by simp [A]
    have h_expand : f i₀ = ∑ k : Fin K, f i₀ k • (Pi.single k 1 : Fin K → F) := by
      ext k
      simp [Pi.single_apply]
    rw [hA_i0, h_expand, map_sum] at h1
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, Pi.single_apply]
  calc
    (∑ k : Fin K, f i₀ k * ∑ i : Fin m, B (Pi.single k 1) i * y i l₀)
      = ∑ i : Fin m, (∑ k : Fin K, f i₀ k * B (Pi.single k 1) i) * y i l₀ := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
    _ = y i₀ l₀ := by
      simp_rw [hBi]
      simp

/-- If $W : \Omega \to (F^L)^K$ achieves maximum $q$-ary entropy $K \cdot L$ (i.i.d. uniform user
messages, Eqs. 1–2) and $f_1, \dots, f_m \in F^K$ are linearly independent, then the $m$-tuple
$(W^{f_1}, \dots, W^{f_m})$ has $q$-ary Shannon entropy $m \cdot L$. -/
theorem qaryEntropy_linearCombTupleRV {F Ω : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {m K L : ℕ} {f : Fin m → Fin K → F}
    (hf : LinearIndependent F f) {W : Ω → (Fin K → Fin L → F)} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hW : shannonEntropyRVReal W P = Real.log (Fintype.card (Fin K → Fin L → F))) :
    qaryEntropy F (linearCombTupleRV f W) P = (m * L : ℝ) := by
  have hsurj :=
    shannonEntropyRVReal_surjective_linearMap (linearCombTuple_surjective (L := L) hf) hW
  rw [qaryEntropy_def]
  change shannonEntropyRVReal (linearCombTupleLinearMap f ∘ W) P / Real.log (Fintype.card F) = _
  rw [hsurj]
  have hcard : Fintype.card (Fin m → Fin L → F) = (Fintype.card F) ^ (m * L) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm L]
  rw [hcard, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ (log_card_ne_zero F)]
  push_cast
  rfl

/-- For a single nonzero coefficient vector $\mathbf{f} \in F^K \setminus \{0\}$,
$H_q(W^{\mathbf{f}}) = L$. -/
theorem qaryEntropy_linearCombMsgRV {F Ω : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {K L : ℕ} {f : Fin K → F} (hf : f ≠ 0)
    {W : Ω → (Fin K → Fin L → F)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : shannonEntropyRVReal W P = Real.log (Fintype.card (Fin K → Fin L → F))) :
    qaryEntropy F (linearCombMsgRV f W) P = (L : ℝ) := by
  have hli : LinearIndependent F (fun _ : Fin 1 ↦ f) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simp only [Fin.sum_univ_one] at hg
    exact (smul_eq_zero.mp hg).resolve_right hf
  have htuple := qaryEntropy_linearCombTupleRV hli hW
  let e : (Fin 1 → Fin L → F) ≃ᵐ (Fin L → F) :=
    ⟨Equiv.funUnique (Fin 1) (Fin L → F), Measurable.of_discrete, Measurable.of_discrete⟩
  have heq : qaryEntropy F (linearCombMsgRV f W) P =
      qaryEntropy F (linearCombTupleRV (fun _ : Fin 1 ↦ f) W) P :=
    qaryEntropy_comp_equiv F e (linearCombTupleRV (fun _ : Fin 1 ↦ f) W) P
  rw [heq, htuple, Nat.cast_one, one_mul]

/-- If $f_1, \dots, f_{k+1} \in F^K$ are linearly independent over $F$, then the $(k+1)$-st linear
combination $W^{f_{k+1}}$ conditioned on the first $k$ linear combinations
$(W^{f_1}, \dots, W^{f_k})$ has $q$-ary conditional entropy $L$:
$H_q(W^{f_{k+1}} \mid W^{f_1}, \dots, W^{f_k}) = L$. -/
theorem qaryCondEntropy_linearCombMsg_succ {F Ω : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {k K L : ℕ} {f : Fin (k + 1) → Fin K → F}
    (hf : LinearIndependent F f) {W : Ω → (Fin K → Fin L → F)} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hW : shannonEntropyRVReal W P = Real.log (Fintype.card (Fin K → Fin L → F))) :
    qaryCondEntropy F (linearCombMsgRV (f (Fin.last k)) W)
      (linearCombTupleRV (fun j : Fin k ↦ f j.castSucc) W) P = (L : ℝ) := by
  have hf_init : LinearIndependent F (fun j : Fin k ↦ f j.castSucc) :=
    hf.comp Fin.castSucc (Fin.castSucc_injective k)
  have h_all := qaryEntropy_linearCombTupleRV hf hW
  have h_init := qaryEntropy_linearCombTupleRV hf_init hW
  let e : (Fin (k + 1) → Fin L → F) ≃ᵐ (Fin L → F) × (Fin k → Fin L → F) :=
    ⟨(Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin L → F)).symm,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have heq : qaryEntropy F (linearCombTupleRV f W) P =
      qaryEntropy F (fun ω ↦ (linearCombMsgRV (f (Fin.last k)) W ω,
        linearCombTupleRV (fun j : Fin k ↦ f j.castSucc) W ω)) P :=
    (qaryEntropy_comp_equiv F e (linearCombTupleRV f W) P).symm
  have hchain := qaryEntropy_prod_eq_right F (linearCombMsgRV (f (Fin.last k)) W)
    (linearCombTupleRV (fun j : Fin k ↦ f j.castSucc) W) P
  rw [heq, hchain, h_init] at h_all
  push_cast at h_all
  linarith

end LinearCombinations

/-! ### 2. Complete Section II System Model (`EpidemiologicalScheme`) -/

section SystemModel

/-- A **privacy-preserving epidemiological data collection scheme** on a discrete probability space
$(\Omega, P)$ over a finite field $F$ with $K$ users, $N$ servers, collusion threshold $E$, and
message length $L$, encoding the complete system model of Section II (Eqs. 1–15). -/
structure EpidemiologicalScheme (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (Ω : Type*) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K N E L : ℕ)
    (Noise : Type*) [Fintype Noise] [MeasurableSpace Noise] [MeasurableSingletonClass Noise]
    (Share : Type*) [Fintype Share] [MeasurableSpace Share] [MeasurableSingletonClass Share]
    (CollRand : Type*) [Fintype CollRand] [MeasurableSpace CollRand]
    [MeasurableSingletonClass CollRand]
    (Query : Type*) [Fintype Query] [MeasurableSpace Query] [MeasurableSingletonClass Query]
    (Answer : Type*) [Fintype Answer] [MeasurableSpace Answer]
    [MeasurableSingletonClass Answer] where
  /-- Personal messages $W_{[1:K]} : \Omega \to (F^L)^K$ of the $K$ users. -/
  W : Ω → (Fin K → Fin L → F)
  /-- Privately generated random noises $Z_{[1:K]}$ of the $K$ users. -/
  Z : Ω → (Fin K → Noise)
  /-- Uploaded content $D_{k,n} \in \mathfrak{D}$ from user $k$ to server $n$. -/
  D : Fin K → Fin N → Ω → Share
  /-- Privately generated randomness $Z' \in \mathcal{Z}$ of the data collector. -/
  Z' : Ω → CollRand
  /-- Query $Q_n^{\mathbf{f}} \in \mathfrak{Q}_n$ sent to server $n$ for coefficient vector
  $\mathbf{f}$. -/
  Q : (Fin K → F) → Fin N → Ω → Query
  /-- Server $n$'s deterministic answer function $a_n : \mathfrak{Q}_n \times \mathfrak{D}^K \to
  \mathfrak{A}_n$ (Section II, line 187), independent of the private coefficient vector
  $\mathbf{f}$. -/
  answerFn : Fin N → Query → (Fin K → Share) → Answer
  /-- Answer $A_n^{\mathbf{f}} \in \mathfrak{A}_n$ returned by server $n$ for coefficient vector
  $\mathbf{f}$. -/
  A : (Fin K → F) → Fin N → Ω → Answer
  /-- Server $n$ computes $A_n^{\mathbf{f}} = a_n(Q_n^{\mathbf{f}}, D_{[1:K],n})$ deterministically
  from its received query and stored shares (Section II, lines 185–194, Eq. (9)). -/
  answer_eq :
    ∀ (f : Fin K → F) (n : Fin N) (ω : Ω), A f n ω = answerFn n (Q f n ω) (fun k ↦ D k n ω)
  /-- Data collector reconstruction function $\phi$ (Eq. (10)). -/
  reconstruct : (Fin N → Answer) → (Fin N → Query) →
    (Fin K → F) → CollRand → (Fin L → F)
  /-- Uniform independent user messages (Eqs. (1)–(2)): $W_{[1:K]}$ achieves maximum Shannon
  entropy $K L \ln |F|$. -/
  msg_uniform : shannonEntropyRVReal W P = Real.log (Fintype.card (Fin K → Fin L → F))
  /-- Privacy constraint of the users against up to $E$ colluding servers (Eq. (3)):
  $I_q(D_{[1:K],\mathcal{E}}; W_{[1:K]}) = 0$ for all $\mathcal{E} \subseteq [1:N]$ with
  $|\mathcal{E}| \le E$. -/
  user_privacy_servers :
    ∀ S : Finset (Fin N), S.card ≤ E →
      qaryMutualInfo F (fun ω (p : Fin K × ↥S) ↦ D p.1 p.2.1 ω) W P = 0
  /-- Deterministic user upload encoding (Eq. (4)):
  $H_q(D_{k,[1:N]} \mid W_k, Z_k) = 0$ for all $k \in [1:K]$. -/
  upload_det :
    ∀ k : Fin K,
      qaryCondEntropy F (fun ω (n : Fin N) ↦ D k n ω) (fun ω ↦ (W ω k, Z ω k)) P = 0
  /-- Deterministic query generation (Eqs. (6)–(7)):
  $H_q(Q_n^{\mathbf{f}} \mid Z') = 0$ for all $\mathbf{f}$ and $n \in [1:N]$. -/
  query_det :
    ∀ (f : Fin K → F) (n : Fin N), qaryCondEntropy F (Q f n) Z' P = 0
  /-- Independence of user messages and noises from queries and collector randomness (Eq. (8)):
  $I_q(W_{[1:K]}, Z_{[1:K]}; Q_{[1:N]}^{\mathbf{f}}, Z') = 0$. -/
  msg_noise_query_indep :
    ∀ f : Fin K → F,
      qaryMutualInfo F (fun ω ↦ (W ω, Z ω)) (fun ω ↦ (fun n ↦ Q f n ω, Z' ω)) P = 0
  /-- Privacy constraint of the users against the data collector (Eq. (13)):
  $I_q(W_{[1:K]}; A_{[1:N]}^{\mathbf{f}}, Q_{[1:N]}^{\mathbf{f}}, Z' \mid W^{\mathbf{f}}) = 0$ for
  all $\mathbf{f} \in F^K$. -/
  user_privacy_collector :
    ∀ f : Fin K → F,
      qaryCondMutualInfo F W
        (fun ω ↦ (fun n ↦ A f n ω, fun n ↦ Q f n ω, Z' ω))
        (linearCombMsgRV f W) P = 0
  /-- Privacy constraint of the data collector against non-colluding servers (Eq. (14)):
  for every server $n \in [1:N]$ and linearly independent $\mathbf{f}, \mathbf{f}' \in F^K$,
  $(A_n^{\mathbf{f}}, Q_n^{\mathbf{f}}, W_{[1:K]})$ and
  $(A_n^{\mathbf{f}'}, Q_n^{\mathbf{f}'}, W_{[1:K]})$ have identical joint distribution. -/
  collector_privacy_server :
    ∀ (n : Fin N) (f f' : Fin K → F), LinearIndependent F ![f, f'] →
      P.map (fun ω ↦ (A f n ω, Q f n ω, W ω)) =
        P.map (fun ω ↦ (A f' n ω, Q f' n ω, W ω))

/-- Uniform Fano conditional-entropy slack associated with decoding error probability $p \ge 0$
over a finite field $F$ and message length $L$: equals $0$ when $p = 0$ and
$\frac{\ln 2}{\ln |F|} + p L$ otherwise. -/
@[expose] def fanoSlackOf (F : Type*) [Fintype F] (L : ℕ) (p : ℝ) : ℝ :=
  (if p = 0 then 0 else Real.log 2 / Real.log (Fintype.card F)) + p * (L : ℝ)

@[simp]
theorem fanoSlackOf_zero (F : Type*) [Fintype F] (L : ℕ) :
    fanoSlackOf F L 0 = 0 := by
  simp [fanoSlackOf]

theorem fanoSlackOf_nonneg (F : Type*) [Fintype F] [Nontrivial F] (L : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ fanoSlackOf F L p := by
  dsimp [fanoSlackOf]
  split_ifs
  · positivity
  · exact add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (log_card_pos F).le)
      (mul_nonneg hp (Nat.cast_nonneg L))

theorem fanoSlackOf_le (F : Type*) [Fintype F] [Nontrivial F] (L : ℕ) (p : ℝ) :
    fanoSlackOf F L p ≤ Real.log 2 / Real.log (Fintype.card F) + p * (L : ℝ) := by
  dsimp [fanoSlackOf]
  split_ifs
  · have h : 0 ≤ Real.log 2 / Real.log (Fintype.card F) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (log_card_pos F).le
    linarith
  · exact le_rfl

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

/-- Each user $k$'s message $W_k \in F^L$ has $q$-ary Shannon entropy $H_q(W_k) = L$ (Eq. 2). -/
theorem qaryEntropy_msg_single (k : Fin K) :
    qaryEntropy F (fun ω ↦ S.W ω k) P = (L : ℝ) := by
  classical
  have hsingle : (fun ω ↦ S.W ω k) = linearCombMsgRV (Pi.single k (1 : F)) S.W := by
    funext ω l
    dsimp [linearCombMsgRV, linearCombMsg]
    rw [Finset.sum_eq_single k
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ False.elim (h (Finset.mem_univ k)))]
    simp
  have hne : (Pi.single k (1 : F) : Fin K → F) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h k)
  rw [hsingle]
  exact qaryEntropy_linearCombMsgRV hne S.msg_uniform

/-- Total message entropy satisfies $H_q(W_{[1:K]}) = \sum_{k=1}^K H_q(W_k) = K \cdot L$ (Eq. 1). -/
theorem qaryEntropy_msg_all_eq_sum :
    qaryEntropy F S.W P = ∑ k : Fin K, qaryEntropy F (fun ω ↦ S.W ω k) P := by
  have hall : qaryEntropy F S.W P = (K * L : ℝ) := by
    rw [qaryEntropy_def]
    rw [S.msg_uniform]
    have hcard : Fintype.card (Fin K → Fin L → F) = (Fintype.card F) ^ (K * L) := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm L]
    rw [hcard, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ (log_card_ne_zero F)]
    push_cast
    rfl
  rw [hall]
  simp_rw [S.qaryEntropy_msg_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Subset of uploaded shares
$D_{[1:K],\mathcal{E}}(\omega) = (D_{k,n}(\omega))_{k \in [1:K],\, n \in \mathcal{E}}$. -/
@[expose] def uploadSub (T : Finset (Fin N)) (ω : Ω) : Fin K × ↥T → Share :=
  fun p ↦ S.D p.1 p.2.1 ω

/-- All user uploads $D_{[1:K],[1:N]}$ are deterministic given $(W_{[1:K]}, Z_{[1:K]})$ (Eq. 4). -/
theorem uploadAll_det :
    qaryCondEntropy F (fun ω (k : Fin K) (m : Fin N) ↦ S.D k m ω)
      (fun ω ↦ (S.W ω, S.Z ω)) P = 0 := by
  refine qaryCondEntropy_pi_eq_zero F fun k : Fin K ↦ ?_
  have hle := qaryCondEntropy_le_comp_right F (fun ω (m : Fin N) ↦ S.D k m ω)
    (fun ω ↦ (S.W ω, S.Z ω))
    (fun wz : (Fin K → Fin L → F) × (Fin K → Noise) ↦ (wz.1 k, wz.2 k)) P
  change qaryCondEntropy F (fun ω (m : Fin N) ↦ S.D k m ω) (fun ω ↦ (S.W ω, S.Z ω)) P ≤
    qaryCondEntropy F (fun ω (m : Fin N) ↦ S.D k m ω) (fun ω ↦ (S.W ω k, S.Z ω k)) P at hle
  linarith [S.upload_det k,
    qaryCondEntropy_nonneg F (fun ω (m : Fin N) ↦ S.D k m ω) (fun ω ↦ (S.W ω, S.Z ω)) P]

/-- For any server subset $\mathcal{E} \subseteq [1:N]$, the uploaded content
$D_{[1:K],\mathcal{E}}$ is deterministically determined by $(W_{[1:K]}, Z_{[1:K]})$ (Eq. (4)):
$H_q(D_{[1:K],\mathcal{E}} \mid W_{[1:K]}, Z_{[1:K]}) = 0$. -/
theorem uploadSub_det (T : Finset (Fin N)) :
    qaryCondEntropy F (S.uploadSub T) (fun ω ↦ (S.W ω, S.Z ω)) P = 0 := by
  refine qaryCondEntropy_pi_eq_zero F fun p : Fin K × ↥T ↦ ?_
  change qaryCondEntropy F (S.D p.1 p.2.1) (fun ω ↦ (S.W ω, S.Z ω)) P = 0
  have h1 := S.upload_det p.1
  let proj_n : (Fin N → Share) → Share := fun d ↦ d p.2.1
  have h2 : qaryCondEntropy F (S.D p.1 p.2.1) (fun ω ↦ (S.W ω p.1, S.Z ω p.1)) P ≤
      qaryCondEntropy F (fun ω (n : Fin N) ↦ S.D p.1 n ω) (fun ω ↦ (S.W ω p.1, S.Z ω p.1)) P :=
    qaryCondEntropy_comp_left_le F proj_n (fun ω (n : Fin N) ↦ S.D p.1 n ω)
      (fun ω ↦ (S.W ω p.1, S.Z ω p.1)) P
  let proj_k : (Fin K → Fin L → F) × (Fin K → Noise) → (Fin L → F) × Noise :=
    fun wz ↦ (wz.1 p.1, wz.2 p.1)
  have h3 : qaryCondEntropy F (S.D p.1 p.2.1) (fun ω ↦ (S.W ω, S.Z ω)) P ≤
      qaryCondEntropy F (S.D p.1 p.2.1) (fun ω ↦ (S.W ω p.1, S.Z ω p.1)) P :=
    qaryCondEntropy_le_comp_right F (S.D p.1 p.2.1) (fun ω ↦ (S.W ω, S.Z ω)) proj_k P
  have hnn := qaryCondEntropy_nonneg F (S.D p.1 p.2.1) (fun ω ↦ (S.W ω, S.Z ω)) P
  linarith

/-- All queries $Q_{[1:N]}^{\mathbf{f}}$ are deterministically determined by $Z'$ (Eq. (7)):
$H_q(Q_{[1:N]}^{\mathbf{f}} \mid Z') = 0$. -/
theorem queryAll_det (f : Fin K → F) :
    qaryCondEntropy F (fun ω (n : Fin N) ↦ S.Q f n ω) S.Z' P = 0 :=
  qaryCondEntropy_pi_eq_zero F fun n ↦ S.query_det f n

/-- For any server subset $\mathcal{E} \subseteq [1:N]$, the queries $Q_{\mathcal{E}}^{\mathbf{f}}$
are deterministically determined by $Z'$ (Eq. (7)):
$H_q(Q_{\mathcal{E}}^{\mathbf{f}} \mid Z') = 0$. -/
theorem querySub_det (f : Fin K → F) (T : Finset (Fin N)) :
    qaryCondEntropy F (subTuple (S.Q f) T) S.Z' P = 0 :=
  qaryCondEntropy_pi_eq_zero F fun i : ↥T ↦ S.query_det f i.1

/-- Deterministic server answer generation (Eq. (9)):
$H_q(A_n^{\mathbf{f}} \mid Q_n^{\mathbf{f}}, D_{[1:K],n}) = 0$ for all $n \in [1:N]$. -/
theorem answer_det (f : Fin K → F) (n : Fin N) :
    qaryCondEntropy F (S.A f n) (fun ω ↦ (S.Q f n ω, fun k ↦ S.D k n ω)) P = 0 := by
  have hcomp : S.A f n = (fun qd : Query × (Fin K → Share) ↦ S.answerFn n qd.1 qd.2) ∘
      fun ω ↦ (S.Q f n ω, fun k ↦ S.D k n ω) := funext fun ω ↦ S.answer_eq f n ω
  rw [hcomp, qaryCondEntropy_comp_self]

/-- For any server subset $\mathcal{E} \subseteq [1:N]$, the answers $A_{\mathcal{E}}^{\mathbf{f}}$
are deterministically determined by $(Q_{\mathcal{E}}^{\mathbf{f}}, D_{[1:K],\mathcal{E}})$
(Eq. (9)):
$H_q(A_{\mathcal{E}}^{\mathbf{f}} \mid Q_{\mathcal{E}}^{\mathbf{f}}, D_{[1:K],\mathcal{E}}) = 0$. -/
theorem answerSub_det (f : Fin K → F) (T : Finset (Fin N)) :
    qaryCondEntropy F (subTuple (S.A f) T)
      (fun ω ↦ (subTuple (S.Q f) T ω, S.uploadSub T ω)) P = 0 := by
  refine qaryCondEntropy_pi_eq_zero F fun i : ↥T ↦ ?_
  change qaryCondEntropy F (S.A f i.1)
    (fun ω ↦ (subTuple (S.Q f) T ω, S.uploadSub T ω)) P = 0
  have h1 := S.answer_det f i.1
  let proj_i : (↥T → Query) × (Fin K × ↥T → Share) → Query × (Fin K → Share) :=
    fun qd ↦ (qd.1 i, fun k ↦ qd.2 (k, i))
  have h2 : qaryCondEntropy F (S.A f i.1)
      (fun ω ↦ (subTuple (S.Q f) T ω, S.uploadSub T ω)) P ≤
      qaryCondEntropy F (S.A f i.1) (fun ω ↦ (S.Q f i.1 ω, fun k ↦ S.D k i.1 ω)) P :=
    qaryCondEntropy_le_comp_right F (S.A f i.1)
      (fun ω ↦ (subTuple (S.Q f) T ω, S.uploadSub T ω)) proj_i P
  have hnn := qaryCondEntropy_nonneg F (S.A f i.1)
    (fun ω ↦ (subTuple (S.Q f) T ω, S.uploadSub T ω)) P
  linarith

/-- Reconstruction estimate
$\hat{W}^{\mathbf{f}} = \phi(A_{[1:N]}^{\mathbf{f}}, Q_{[1:N]}^{\mathbf{f}}, \mathbf{f}, Z')$
(Eq. (10)). -/
@[expose] def reconstructedMsg (f : Fin K → F) (ω : Ω) : Fin L → F :=
  S.reconstruct (fun n ↦ S.A f n ω) (fun n ↦ S.Q f n ω) f (S.Z' ω)

theorem reconstructedMsg_def (f : Fin K → F) (ω : Ω) :
    S.reconstructedMsg f ω =
      S.reconstruct (fun n ↦ S.A f n ω) (fun n ↦ S.Q f n ω) f (S.Z' ω) := by rfl

/-- Decoding error probability $\Pr\{\hat{W}^{\mathbf{f}} \ne W^{\mathbf{f}}\}$ for coefficient
vector $\mathbf{f}$ (Eq. 11). -/
@[expose] def decodingErrorProb (f : Fin K → F) : ℝ :=
  P.real {ω | S.reconstructedMsg f ω ≠ linearCombMsgRV f S.W ω}

theorem decodingErrorProb_def (f : Fin K → F) :
    S.decodingErrorProb f =
      P.real {ω | S.reconstructedMsg f ω ≠ linearCombMsgRV f S.W ω} := by rfl

theorem decodingErrorProb_nonneg (f : Fin K → F) : 0 ≤ S.decodingErrorProb f :=
  measureReal_nonneg

theorem decodingErrorProb_le_one (f : Fin K → F) : S.decodingErrorProb f ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Worst-case decoding error probability $P_e = \max_{\mathbf{f}} \Pr\{\hat{W}^{\mathbf{f}} \ne
W^{\mathbf{f}}\}$ across all coefficient vectors $\mathbf{f} \in F^K$ (Eq. 11). -/
@[expose] def maxDecodingErrorProb : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun f : Fin K → F ↦ S.decodingErrorProb f)

theorem decodingErrorProb_le_maxDecodingErrorProb (f : Fin K → F) :
    S.decodingErrorProb f ≤ S.maxDecodingErrorProb :=
  Finset.le_sup' (fun g : Fin K → F ↦ S.decodingErrorProb g) (Finset.mem_univ f)

theorem maxDecodingErrorProb_nonneg : 0 ≤ S.maxDecodingErrorProb :=
  (S.decodingErrorProb_nonneg 0).trans (S.decodingErrorProb_le_maxDecodingErrorProb 0)

theorem maxDecodingErrorProb_le_one : S.maxDecodingErrorProb ≤ 1 :=
  Finset.sup'_le _ _ fun f _ ↦ S.decodingErrorProb_le_one f

theorem maxDecodingErrorProb_eq_zero_iff :
    S.maxDecodingErrorProb = 0 ↔ ∀ f : Fin K → F, S.decodingErrorProb f = 0 := by
  constructor
  · intro h f
    exact le_antisymm ((S.decodingErrorProb_le_maxDecodingErrorProb f).trans_eq h)
      (S.decodingErrorProb_nonneg f)
  · intro h
    refine le_antisymm ?_ S.maxDecodingErrorProb_nonneg
    exact Finset.sup'_le _ _ fun f _ ↦ (h f).le

/-- Uniform Fano conditional-entropy slack derived from `S.maxDecodingErrorProb` (Eq. 12). -/
@[expose] def fanoSlack : ℝ :=
  fanoSlackOf F L S.maxDecodingErrorProb

theorem fanoSlack_nonneg : 0 ≤ S.fanoSlack :=
  fanoSlackOf_nonneg F L S.maxDecodingErrorProb_nonneg

theorem fanoSlack_eq_zero_of_maxDecodingErrorProb_eq_zero (h : S.maxDecodingErrorProb = 0) :
    S.fanoSlack = 0 := by
  rw [fanoSlack, h, fanoSlackOf_zero]

/-- **Fano's inequality for `EpidemiologicalScheme`** (Eq. (12)):
for every coefficient vector $\mathbf{f} \in F^K$,
$$H_q(W^{\mathbf{f}} \mid A_{[1:N]}^{\mathbf{f}}, Q_{[1:N]}^{\mathbf{f}}, Z')
  \le \frac{h_{\mathrm{bin}}(P_e(\mathbf{f}))}{\ln |F|} + P_e(\mathbf{f}) \cdot L.$$ -/
theorem decodability_fano (f : Fin K → F) :
    qaryCondEntropy F (linearCombMsgRV f S.W)
      (fun ω ↦ (fun n ↦ S.A f n ω, fun n ↦ S.Q f n ω, S.Z' ω)) P ≤
      Real.binEntropy (S.decodingErrorProb f) / Real.log (Fintype.card F) +
        S.decodingErrorProb f * (L : ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hconst : linearCombMsgRV f S.W =
        (fun _ : (Fin N → Answer) × (Fin N → Query) × CollRand ↦
          (default : Fin 0 → F)) ∘
        (fun ω ↦ (fun n ↦ S.A f n ω, fun n ↦ S.Q f n ω, S.Z' ω)) := by
      funext ω; exact Subsingleton.elim _ _
    rw [hconst, qaryCondEntropy_comp_self, Nat.cast_zero, mul_zero, add_zero]
    exact div_nonneg (Real.binEntropy_nonneg (S.decodingErrorProb_nonneg f)
      (S.decodingErrorProb_le_one f)) (log_card_pos F).le
  · have hcard : 2 ≤ Fintype.card (Fin L → F) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact (Nat.le_self_pow (Nat.ne_of_gt hL) 2).trans
        (Nat.pow_le_pow_left (Fintype.one_lt_card : 1 < Fintype.card F) L)
    let gHat : (Fin N → Answer) × (Fin N → Query) × CollRand → (Fin L → F) :=
      fun v ↦ S.reconstruct v.1 v.2.1 f v.2.2
    have hfano := qaryCondEntropy_le_fano F hcard
      (U := linearCombMsgRV f S.W)
      (V := fun ω ↦ (fun n ↦ S.A f n ω, fun n ↦ S.Q f n ω, S.Z' ω)) (P := P) gHat
    have hlog : Real.log (Fintype.card (Fin L → F)) / Real.log (Fintype.card F) = (L : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
        mul_div_cancel_right₀ _ (log_card_ne_zero F)]
    rw [hlog] at hfano
    exact hfano

/-- **Uniform Fano decodability bound** (Eq. (12)):
$H_q(W^{\mathbf{f}} \mid A_{[1:N]}^{\mathbf{f}}, Q_{[1:N]}^{\mathbf{f}}, Z')$ is bounded above by
`S.fanoSlack` for all $\mathbf{f} \in F^K$. -/
theorem decodability (f : Fin K → F) :
    qaryCondEntropy F (linearCombMsgRV f S.W)
      (fun ω ↦ (fun n ↦ S.A f n ω, fun n ↦ S.Q f n ω, S.Z' ω)) P ≤ S.fanoSlack := by
  have hfano := S.decodability_fano f
  have hpe_le : S.decodingErrorProb f ≤ S.maxDecodingErrorProb :=
    S.decodingErrorProb_le_maxDecodingErrorProb f
  dsimp [fanoSlack, fanoSlackOf]
  split_ifs with h0
  · have hpf : S.decodingErrorProb f = 0 :=
      le_antisymm (hpe_le.trans_eq h0) (S.decodingErrorProb_nonneg f)
    rw [hpf, Real.binEntropy_zero, zero_div, zero_mul, add_zero] at hfano
    simpa [h0] using hfano
  · have hbin : Real.binEntropy (S.decodingErrorProb f) / Real.log (Fintype.card F) ≤
        Real.log 2 / Real.log (Fintype.card F) :=
      div_le_div_of_nonneg_right (Real.binEntropy_le_log_two) (log_card_pos F).le
    have hmul : S.decodingErrorProb f * (L : ℝ) ≤ S.maxDecodingErrorProb * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hpe_le (Nat.cast_nonneg L)
    linarith

/-- Upload-extended single-server privacy derived from literal Eq. (14), message-query
independence (Eq. (8)), upload determinism (Eq. (4)), and $\mathbf{f}$-oblivious server answer
computation (Eq. (9)):
$(A_n^{\mathbf{f}}, Q_n^{\mathbf{f}}, W_{[1:K]}, D_{[1:K],[1:N]}) \sim
 (A_n^{\mathbf{f}'}, Q_n^{\mathbf{f}'}, W_{[1:K]}, D_{[1:K],[1:N]})$. -/
theorem collector_privacy_server_with_uploads (n : Fin N) {f f' : Fin K → F}
    (hff' : LinearIndependent F ![f, f']) :
    P.map (fun ω ↦ (S.A f n ω, S.Q f n ω, S.W ω, fun k m ↦ S.D k m ω)) =
      P.map (fun ω ↦ (S.A f' n ω, S.Q f' n ω, S.W ω, fun k m ↦ S.D k m ω)) := by
  have hQ_eq : P.map (S.Q f n) = P.map (S.Q f' n) := by
    let pQ : Answer × Query × (Fin K → Fin L → F) → Query := fun p ↦ p.2.1
    have h1 : P.map (S.Q f n) = (P.map (fun ω ↦ (S.A f n ω, S.Q f n ω, S.W ω))).map pQ :=
      (Measure.map_map (g := pQ) (f := fun ω ↦ (S.A f n ω, S.Q f n ω, S.W ω))
        Measurable.of_discrete Measurable.of_discrete).symm
    have h2 : P.map (S.Q f' n) = (P.map (fun ω ↦ (S.A f' n ω, S.Q f' n ω, S.W ω))).map pQ :=
      (Measure.map_map (g := pQ) (f := fun ω ↦ (S.A f' n ω, S.Q f' n ω, S.W ω))
        Measurable.of_discrete Measurable.of_discrete).symm
    rw [h1, h2, S.collector_privacy_server n f f' hff']
  have hWD_det : qaryCondEntropy F (fun ω ↦ (S.W ω, fun k m ↦ S.D k m ω))
      (fun ω ↦ (S.W ω, S.Z ω)) P = 0 := by
    have hW : qaryCondEntropy F S.W (fun ω ↦ (S.W ω, S.Z ω)) P = 0 :=
      qaryCondEntropy_comp_self F Prod.fst (fun ω ↦ (S.W ω, S.Z ω)) P
    rw [qaryCondEntropy_prod_left_swap, hW, zero_add]
    linarith [qaryCondEntropy_prod_right_le F (fun ω k m ↦ S.D k m ω) S.W
      (fun ω ↦ (S.W ω, S.Z ω)) P, S.uploadAll_det,
      qaryCondEntropy_nonneg F (fun ω k m ↦ S.D k m ω) (fun ω ↦ (S.W ω, (S.W ω, S.Z ω))) P]
  have hprod : ∀ g : Fin K → F,
      P.map (fun ω ↦ ((S.W ω, fun k m ↦ S.D k m ω), S.Q g n ω)) =
        (P.map (fun ω ↦ (S.W ω, fun k m ↦ S.D k m ω))).prod (P.map (S.Q g n)) := fun g ↦ by
    have hQ_det : qaryCondEntropy F (S.Q g n) (fun ω ↦ (fun m ↦ S.Q g m ω, S.Z' ω)) P = 0 :=
      qaryCondEntropy_comp_self F (fun p : (Fin N → Query) × CollRand ↦ p.1 n)
        (fun ω ↦ (fun m ↦ S.Q g m ω, S.Z' ω)) P
    have hcond := qaryCondEntropy_eq_of_indep_det F (S.msg_noise_query_indep g) hWD_det hQ_det
    have hmi : qaryMutualInfo F (fun ω ↦ (S.W ω, fun k m ↦ S.D k m ω)) (S.Q g n) P = 0 := by
      rw [qaryMutualInfo_eq_sub_qaryCondEntropy, hcond, sub_self]
    exact map_prod_eq_prod_map_of_qaryMutualInfo_eq_zero F hmi
  let lift : ((Fin K → Fin L → F) × (Fin K → Fin N → Share)) × Query →
      Answer × Query × (Fin K → Fin L → F) × (Fin K → Fin N → Share) :=
    fun p ↦ (S.answerFn n p.2 (fun k ↦ p.1.2 k n), p.2, p.1.1, p.1.2)
  have hlift : ∀ g : Fin K → F,
      (fun ω ↦ (S.A g n ω, S.Q g n ω, S.W ω, fun k m ↦ S.D k m ω)) =
        lift ∘ fun ω ↦ ((S.W ω, fun k m ↦ S.D k m ω), S.Q g n ω) := fun g ↦ by
    funext ω; dsimp [lift]; rw [S.answer_eq g n ω]
  rw [hlift f, hlift f',
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    hprod f, hprod f', hQ_eq]

/-- By Eq. (14), for any server $n \in [1:N]$, any linearly independent
$\mathbf{f}, \mathbf{f}' \in F^K$, and any function $g(W_{[1:K]}, D_{[1:K],[1:N]})$ of the user
messages and server uploads,
$H_q(A_n^{\mathbf{f}} \mid g(W, D), Q_n^{\mathbf{f}}) =
 H_q(A_n^{\mathbf{f}'} \mid g(W, D), Q_n^{\mathbf{f}'})$. -/
theorem qaryCondEntropy_answer_given_single_query_eq {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    (n : Fin N) {f f' : Fin K → F}
    (hff' : LinearIndependent F ![f, f'])
    (g : (Fin K → Fin L → F) → (Fin K → Fin N → Share) → Y) :
    qaryCondEntropy F (S.A f n) (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), S.Q f n ω)) P =
      qaryCondEntropy F (S.A f' n) (fun ω ↦ (g (S.W ω) (fun k m ↦ S.D k m ω), S.Q f' n ω)) P := by
  let proj : Answer × Query × (Fin K → Fin L → F) × (Fin K → Fin N → Share) →
      Answer × (Y × Query) :=
    fun p ↦ (p.1, (g p.2.2.1 p.2.2.2, p.2.1))
  have h1 : P.map (fun ω ↦ (S.A f n ω, (g (S.W ω) (fun k m ↦ S.D k m ω), S.Q f n ω))) =
      (P.map (fun ω ↦ (S.A f n ω, S.Q f n ω, S.W ω, fun k m ↦ S.D k m ω))).map proj :=
    (Measure.map_map (g := proj)
      (f := fun ω ↦ (S.A f n ω, S.Q f n ω, S.W ω, fun k m ↦ S.D k m ω))
      Measurable.of_discrete Measurable.of_discrete).symm
  have h2 : P.map (fun ω ↦ (S.A f' n ω, (g (S.W ω) (fun k m ↦ S.D k m ω), S.Q f' n ω))) =
      (P.map (fun ω ↦ (S.A f' n ω, S.Q f' n ω, S.W ω, fun k m ↦ S.D k m ω))).map proj :=
    (Measure.map_map (g := proj)
      (f := fun ω ↦ (S.A f' n ω, S.Q f' n ω, S.W ω, fun k m ↦ S.D k m ω))
      Measurable.of_discrete Measurable.of_discrete).symm
  rw [qaryCondEntropy_def, qaryCondEntropy_def, condEntropyRVReal_def, condEntropyRVReal_def]
  rw [h1, h2, S.collector_privacy_server_with_uploads n hff']

/-- Individual server answer entropy $H_q(A_n^{\mathbf{f}})$ is invariant across linearly
independent coefficient vectors $\mathbf{f}, \mathbf{f}'$. -/
theorem qaryEntropy_answer_eq_of_linearIndependent (n : Fin N) {f f' : Fin K → F}
    (hff' : LinearIndependent F ![f, f']) :
    qaryEntropy F (S.A f n) P = qaryEntropy F (S.A f' n) P := by
  let proj : Answer × Query × (Fin K → Fin L → F) → Answer := fun p ↦ p.1
  have hmap : P.map (S.A f n) = P.map (S.A f' n) := by
    have h1 : P.map (S.A f n) = (P.map (fun ω ↦ (S.A f n ω, S.Q f n ω, S.W ω))).map proj :=
      (Measure.map_map (g := proj) (f := fun ω ↦ (S.A f n ω, S.Q f n ω, S.W ω))
        Measurable.of_discrete Measurable.of_discrete).symm
    have h2 : P.map (S.A f' n) = (P.map (fun ω ↦ (S.A f' n ω, S.Q f' n ω, S.W ω))).map proj :=
      (Measure.map_map (g := proj) (f := fun ω ↦ (S.A f' n ω, S.Q f' n ω, S.W ω))
        Measurable.of_discrete Measurable.of_discrete).symm
    rw [h1, h2, S.collector_privacy_server n f f' hff']
  rw [qaryEntropy_def, qaryEntropy_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def]
  rw [hmap]

/-- Communication rate $R(\mathbf{f}) := \frac{L}{\sum_{n=1}^N H_q(A_n^{\mathbf{f}})}$ (Eq. 15). -/
@[expose] def commRate (f : Fin K → F) : ℝ :=
  (L : ℝ) / ∑ n : Fin N, qaryEntropy F (S.A f n) P

theorem commRate_def (f : Fin K → F) :
    S.commRate f = (L : ℝ) / ∑ n : Fin N, qaryEntropy F (S.A f n) P := by rfl

theorem commRate_nonneg (f : Fin K → F) : 0 ≤ S.commRate f :=
  div_nonneg (Nat.cast_nonneg L) (Finset.sum_nonneg fun n _ ↦ qaryEntropy_nonneg F (S.A f n) P)

/-- By data-collector privacy against non-colluding servers (Eq. (14)), the communication rate
$R(\mathbf{f})$ is invariant across linearly independent coefficient vectors (Section II, line
231). -/
theorem commRate_eq_of_linearIndependent {f f' : Fin K → F}
    (hff' : LinearIndependent F ![f, f']) :
    S.commRate f = S.commRate f' := by
  dsimp [commRate]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact S.qaryEntropy_answer_eq_of_linearIndependent n hff'

/-- For $K \ge 2$ users, the communication rate $R(\mathbf{f})$ is identical for all nonzero
coefficient vectors $\mathbf{f}, \mathbf{f}' \in F^K \setminus \{0\}$ (Section II, line 231). -/
theorem commRate_eq_of_ne_zero (hK : 2 ≤ K) {f f' : Fin K → F} (hf : f ≠ 0) (hf' : f' ≠ 0) :
    S.commRate f = S.commRate f' := by
  classical
  by_cases hli : LinearIndependent F ![f, f']
  · exact S.commRate_eq_of_linearIndependent hli
  · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hf
    obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Fin K, k₁ ≠ k₀ := by
      by_cases h0 : k₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    let g : Fin K → F := Pi.single k₁ 1
    have hli_fg : LinearIndependent F ![f, g] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrFun hc k₀
      have h1 := congrFun hc k₁
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, g, Pi.single_eq_of_ne hk₁.symm,
        Pi.single_eq_same, mul_zero, mul_one, add_zero, Pi.zero_apply] at h0 h1
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hk₀
      rw [hc0, zero_mul, zero_add] at h1
      fin_cases i <;> assumption
    have hdep : ∃ a : F, a ≠ 0 ∧ f' = a • f := by
      have hspan : f' ∈ Submodule.span F {f} := by
        by_contra hnot
        refine hli ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hc1 : c 1 = 0 := by
          by_contra h1
          have hmem : f' = (-(c 1)⁻¹ * c 0) • f := by
            have : c 1 • f' = -(c 0 • f) := eq_neg_of_add_eq_zero_right hc
            calc f' = (c 1)⁻¹ • (c 1 • f') := by rw [inv_smul_smul₀ h1]
              _ = (c 1)⁻¹ • (-(c 0 • f)) := by rw [this]
              _ = (-(c 1)⁻¹ * c 0) • f := by
                rw [smul_neg, smul_smul, neg_mul, neg_smul]
          exact hnot (hmem ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton f)))
        rw [hc1, zero_smul, add_zero] at hc
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hf
        fin_cases i <;> assumption
      rcases Submodule.mem_span_singleton.mp hspan with ⟨a, rfl⟩
      refine ⟨a, ?_, rfl⟩
      rintro rfl
      exact hf' (zero_smul F f)
    rcases hdep with ⟨a, ha, rfl⟩
    have hli_f'g : LinearIndependent F ![a • f, g] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrFun hc k₀
      have h1 := congrFun hc k₁
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, g, Pi.single_eq_of_ne hk₁.symm,
        Pi.single_eq_same, mul_zero, mul_one, add_zero, Pi.zero_apply] at h0 h1
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero ha hk₀)
      rw [hc0, zero_mul, zero_add] at h1
      fin_cases i <;> assumption
    exact (S.commRate_eq_of_linearIndependent hli_fg).trans
      (S.commRate_eq_of_linearIndependent hli_f'g).symm

end EpidemiologicalScheme

/-! ### 3. Operational $\epsilon$-Error Achievable Rates and Capacity (Section II, line 234) -/

/-- Existential package of a concrete finite-alphabet `EpidemiologicalScheme` over a finite field
$F$ with parameters $(K, N, E, L)$. -/
structure SchemeInstance.{u} (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (K N E L : ℕ) where
  /-- Probability sample space $\Omega$. -/
  Ω : Type u
  /-- Measurable space instance on $\Omega$. -/
  instMΩ : MeasurableSpace Ω
  instDΩ : DiscreteMeasurableSpace Ω
  /-- Probability measure $P$ on $\Omega$. -/
  P : Measure Ω
  instP : IsProbabilityMeasure P
  /-- User private noise alphabet $\mathfrak{Z}$. -/
  Noise : Type u
  /-- Finiteness of the user noise alphabet. -/
  instFNoise : Fintype Noise
  /-- Measurable space instance on the user noise alphabet. -/
  instMNoise : MeasurableSpace Noise
  instMSNoise : MeasurableSingletonClass Noise
  /-- Uploaded share alphabet $\mathfrak{D}$. -/
  Share : Type u
  /-- Finiteness of the uploaded share alphabet. -/
  instFShare : Fintype Share
  /-- Measurable space instance on the uploaded share alphabet. -/
  instMShare : MeasurableSpace Share
  instMSShare : MeasurableSingletonClass Share
  /-- Data collector private randomness alphabet $\mathcal{Z}$. -/
  CollRand : Type u
  /-- Finiteness of the collector randomness alphabet. -/
  instFCollRand : Fintype CollRand
  /-- Measurable space instance on the collector randomness alphabet. -/
  instMCollRand : MeasurableSpace CollRand
  instMSCollRand : MeasurableSingletonClass CollRand
  /-- Query alphabet $\mathfrak{Q}$. -/
  Query : Type u
  /-- Finiteness of the query alphabet. -/
  instFQuery : Fintype Query
  /-- Measurable space instance on the query alphabet. -/
  instMQuery : MeasurableSpace Query
  instMSQuery : MeasurableSingletonClass Query
  /-- Server answer alphabet $\mathfrak{A}$. -/
  Answer : Type u
  /-- Finiteness of the server answer alphabet. -/
  instFAnswer : Fintype Answer
  /-- Measurable space instance on the server answer alphabet. -/
  instMAnswer : MeasurableSpace Answer
  instMSAnswer : MeasurableSingletonClass Answer
  /-- Underlying `EpidemiologicalScheme` realizing parameters $(K, N, E, L)$ over $F$. -/
  scheme : @EpidemiologicalScheme F _ _ _ _ Ω instMΩ instDΩ P instP K N E L
    Noise instFNoise instMNoise instMSNoise
    Share instFShare instMShare instMSShare
    CollRand instFCollRand instMCollRand instMSCollRand
    Query instFQuery instMQuery instMSQuery
    Answer instFAnswer instMAnswer instMSAnswer

attribute [scoped instance] SchemeInstance.instMΩ SchemeInstance.instDΩ SchemeInstance.instP
  SchemeInstance.instFNoise SchemeInstance.instMNoise SchemeInstance.instMSNoise
  SchemeInstance.instFShare SchemeInstance.instMShare SchemeInstance.instMSShare
  SchemeInstance.instFCollRand SchemeInstance.instMCollRand SchemeInstance.instMSCollRand
  SchemeInstance.instFQuery SchemeInstance.instMQuery SchemeInstance.instMSQuery
  SchemeInstance.instFAnswer SchemeInstance.instMAnswer SchemeInstance.instMSAnswer

/-- A rate $R \ge 0$ is **$\epsilon$-error achievable** for parameters $(K, N, E)$ over $F$
(Section II, line 234) if there exists a sequence of `EpidemiologicalScheme`s with message lengths
$L_j \to \infty$ whose worst-case decoding error probability $P_e(S_j) \to 0$ and whose
communication rate satisfies $R \le R(S_j, \mathbf{f})$ for every nonzero $\mathbf{f} \in F^K$. -/
@[expose] def IsAchievableRate.{u} (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (K N E : ℕ) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (L : ℕ → ℕ) (S : ∀ j : ℕ, SchemeInstance.{u} F K N E (L j)),
      Tendsto L atTop atTop ∧
      Tendsto (fun j ↦ (S j).scheme.maxDecodingErrorProb) atTop (nhds 0) ∧
      ∀ j, ∀ f : Fin K → F, f ≠ 0 → R ≤ (S j).scheme.commRate f

/-- The **$\epsilon$-error capacity** $C := \sup R$ of the privacy-preserving epidemiological data
collection problem (Section II, line 234) over finite field $F$ with $K$ users, $N$ servers, and
collusion threshold $E$. -/
@[expose] def capacity.{u} (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (K N E : ℕ) : ℝ :=
  sSup {R : ℝ | IsAchievableRate.{u} F K N E R}

theorem capacity_def.{u} (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (K N E : ℕ) :
    capacity.{u} F K N E = sSup {R : ℝ | IsAchievableRate.{u} F K N E R} := by rfl

theorem capacity_nonneg.{u} (F : Type u) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (K N E : ℕ) :
    0 ≤ capacity.{u} F K N E :=
  Real.sSup_nonneg fun _ hR ↦ hR.1

end SystemModel

end Papers.arxiv_2212_05914
