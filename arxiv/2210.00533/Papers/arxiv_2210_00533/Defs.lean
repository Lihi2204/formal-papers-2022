module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rony Bou Rouphael, Maël Le Treust,
   "Strategic Communication via Cascade Multiple-Description Network", arXiv:2210.00533 (v1),
   https://arxiv.org/abs/2210.00533. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Definitions for Strategic Communication via Cascade Multiple-Description Network

This module formalizes the system model, strategy spaces, long-run cost functions, sequential
Stackelberg best-response sets, single-letter optimization programs, converse auxiliary
distributions, and binary-example posteriors from Rony Bou Rouphael and Maël Le Treust,
"Strategic Communication via Cascade Multiple-Description Network" (`arXiv:2210.00533v1`).
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

/-! ## Section II: System Model and Coding Strategies -/

/-- Message set cardinality $2^{\lfloor n R \rfloor}$ for blocklength $n$ and rate $R$. -/
noncomputable abbrev msgCard (n : ℕ) (R : ℝ) : ℕ :=
  2 ^ Nat.floor ((n : ℝ) * R)

/-- Positivity of message set cardinality `0 < msgCard n R`. -/
lemma msgCard_pos (n : ℕ) (R : ℝ) : 0 < msgCard n R :=
  Nat.two_pow_pos _

/-- Nonemptiness of the message index type `Fin (msgCard n R)`. -/
scoped instance instNonemptyFinMsgCard (n : ℕ) (R : ℝ) :
    Nonempty (Fin (msgCard n R)) :=
  ⟨⟨0, msgCard_pos n R⟩⟩

/-- Encoder coding strategy
$\sigma : \mathcal{U}^n \to \Delta(\{1, \dots, 2^{\lfloor n R_1 \rfloor}\})$ (Definition 1). -/
abbrev EncoderStrategy (U : Type*) (n : ℕ) (R₁ : ℝ) : Type _ :=
  DiscreteChannel (Fin n → U) (Fin (msgCard n R₁))

/-- Relay coding strategy
$\mu : \{1, \dots, 2^{\lfloor n R_1 \rfloor}\} \to \Delta(\{1, \dots, 2^{\lfloor n R_2 \rfloor}\})$
(Definition 1). -/
abbrev RelayStrategy (n : ℕ) (R₁ R₂ : ℝ) : Type _ :=
  DiscreteChannel (Fin (msgCard n R₁)) (Fin (msgCard n R₂))

/-- Decoder coding strategy
$\tau : \{1, \dots, 2^{\lfloor n R_2 \rfloor}\} \to \Delta(\mathcal{V}^n)$ (Definition 1). -/
abbrev DecoderStrategy (V : Type*) (n : ℕ) (R₂ : ℝ) : Type _ :=
  DiscreteChannel (Fin (msgCard n R₂)) (Fin n → V)

/-- Joint block probability distribution $\mathcal{P}^{\sigma\mu\tau}$ over
$\mathcal{U}^n \times \mathcal{M}_1 \times \mathcal{M}_2 \times \mathcal{V}^n$
(equation (4)). -/
@[expose] noncomputable def jointBlockPMF {U V : Type*} (P_U : PMF U) {n : ℕ} {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    PMF ((Fin n → U) × Fin (msgCard n R₁) × Fin (msgCard n R₂) × (Fin n → V)) :=
  (PMF.pi (fun _ : Fin n ↦ P_U)).bind fun u ↦
    (σ u).bind fun m₁ ↦
      (μ m₁).bind fun m₂ ↦
        (τ m₂).map fun v ↦ (u, m₁, m₂, v)

/-- Definitional equation for `jointBlockPMF`. -/
theorem jointBlockPMF_def {U V : Type*} (P_U : PMF U) {n : ℕ} {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    jointBlockPMF P_U σ μ τ =
      (PMF.pi (fun _ : Fin n ↦ P_U)).bind fun u ↦
        (σ u).bind fun m₁ ↦
          (μ m₁).bind fun m₂ ↦
            (τ m₂).map fun v ↦ (u, m₁, m₂, v) :=
  rfl

/-- Pointwise evaluation of the joint block PMF `jointBlockPMF`. -/
@[simp]
theorem jointBlockPMF_apply {U V : Type*} (P_U : PMF U) {n : ℕ} {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂)
    (u : Fin n → U) (m₁ : Fin (msgCard n R₁)) (m₂ : Fin (msgCard n R₂)) (v : Fin n → V) :
    jointBlockPMF P_U σ μ τ (u, m₁, m₂, v) =
      (∏ t : Fin n, P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v := by
  classical
  rw [jointBlockPMF_def, PMF.bind_apply, tsum_eq_single u]
  · rw [PMF.pi_apply, PMF.bind_apply, tsum_eq_single m₁]
    · rw [PMF.bind_apply, tsum_eq_single m₂]
      · rw [PMF.map_apply, tsum_eq_single v] <;>
          [simp [mul_assoc]; (intro v' hv'; simp [hv'.symm])]
      · intro m₂' hm₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hm₂'.symm], mul_zero]
    · intro m₁' hm₁'
      have h1 : ((μ m₁').bind fun m₂' ↦ (τ m₂').map fun v' ↦ (u, m₁', m₂', v'))
          (u, m₁, m₂, v) = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
        intro m₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hm₁'.symm], mul_zero]
      simp [h1]
  · intro u' hu'
    have h0 : ((σ u').bind fun m₁' ↦ (μ m₁').bind fun m₂' ↦
        (τ m₂').map fun v' ↦ (u', m₁', m₂', v')) (u, m₁, m₂, v) = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
      intro m₁'
      have h1 : ((μ m₁').bind fun m₂' ↦ (τ m₂').map fun v' ↦ (u', m₁', m₂', v'))
          (u, m₁, m₂, v) = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
        intro m₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hu'.symm], mul_zero]
      simp [h1]
    simp [h0]

/-- Marginal joint distribution $\mathcal{P}_{U^n V^n}^{\sigma,\mu,\tau}$ on source and action
sequences. -/
@[expose] noncomputable def jointSourceActionPMF {U V : Type*} (P_U : PMF U) {n : ℕ} {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) : PMF ((Fin n → U) × (Fin n → V)) :=
  (jointBlockPMF P_U σ μ τ).map fun x ↦ (x.1, x.2.2.2)

/-- Definitional equation for `jointSourceActionPMF`. -/
theorem jointSourceActionPMF_def {U V : Type*} (P_U : PMF U) {n : ℕ} {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    jointSourceActionPMF P_U σ μ τ =
      (jointBlockPMF P_U σ μ τ).map fun x ↦ (x.1, x.2.2.2) :=
  rfl

/-- Pointwise evaluation of the marginal source-action PMF `jointSourceActionPMF`. -/
@[simp]
theorem jointSourceActionPMF_apply {U V : Type*} [Finite U] [Finite V] (P_U : PMF U)
    {n : ℕ} {R₁ R₂ : ℝ} (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) (u : Fin n → U) (v : Fin n → V) :
    jointSourceActionPMF P_U σ μ τ (u, v) =
      ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
        (∏ t : Fin n, P_U (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have : Fintype V := Fintype.ofFinite V
  rw [jointSourceActionPMF_def, PMF.map_apply, tsum_fintype]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'
      simp [hv'.symm]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [hu'.symm]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- Long-run average cost $c^n(\sigma, \mu, \tau)$ (Definition 2). -/
@[expose] noncomputable def longRunCost {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c : U → V → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) : ℝ :=
  ∑ u : Fin n → U, ∑ v : Fin n → V,
    (jointSourceActionPMF P_U σ μ τ (u, v)).toReal *
      ((1 / (n : ℝ)) * ∑ t : Fin n, c (u t) (v t))

/-- Definitional equation for `longRunCost`. -/
theorem longRunCost_def {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c : U → V → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    longRunCost n P_U c σ μ τ =
      ∑ u : Fin n → U, ∑ v : Fin n → V,
        (jointSourceActionPMF P_U σ μ τ (u, v)).toReal *
          ((1 / (n : ℝ)) * ∑ t : Fin n, c (u t) (v t)) :=
  rfl

/-- Decoder best-response set
$\mathbb{A}_3(\sigma, \mu) = \arg\min_\tau c_3^n(\sigma, \mu, \tau)$ (Definition 3). -/
@[expose] def decoderBestResponse {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c₃ : U → V → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂) :
    Set (DecoderStrategy V n R₂) :=
  { τ | ∀ τ' : DecoderStrategy V n R₂,
    longRunCost n P_U c₃ σ μ τ ≤ longRunCost n P_U c₃ σ μ τ' }

/-- Membership characterization for the decoder best-response set `decoderBestResponse`. -/
@[simp]
theorem mem_decoderBestResponse_iff {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c₃ : U → V → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    τ ∈ decoderBestResponse n P_U c₃ σ μ ↔
      ∀ τ' : DecoderStrategy V n R₂,
        longRunCost n P_U c₃ σ μ τ ≤ longRunCost n P_U c₃ σ μ τ' :=
  Iff.rfl

/-- Relay best-response set
$\mathbb{A}_2(\sigma) =
\arg\min_{(\mu,\tau) : \tau \in \mathbb{A}_3(\sigma,\mu)} c_2^n(\sigma,\mu,\tau)$
(Definition 3). -/
@[expose] def relayBestResponse {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c₂ c₃ : U → V → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) :
    Set (RelayStrategy n R₁ R₂ × DecoderStrategy V n R₂) :=
  { p | p.2 ∈ decoderBestResponse n P_U c₃ σ p.1 ∧
    ∀ q : RelayStrategy n R₁ R₂ × DecoderStrategy V n R₂,
      q.2 ∈ decoderBestResponse n P_U c₃ σ q.1 →
        longRunCost n P_U c₂ σ p.1 p.2 ≤ longRunCost n P_U c₂ σ q.1 q.2 }

/-- Membership characterization for the relay best-response set `relayBestResponse`. -/
@[simp]
theorem mem_relayBestResponse_iff {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c₂ c₃ : U → V → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (p : RelayStrategy n R₁ R₂ × DecoderStrategy V n R₂) :
    p ∈ relayBestResponse n P_U c₂ c₃ σ ↔
      p.2 ∈ decoderBestResponse n P_U c₃ σ p.1 ∧
        ∀ q : RelayStrategy n R₁ R₂ × DecoderStrategy V n R₂,
          q.2 ∈ decoderBestResponse n P_U c₃ σ q.1 →
            longRunCost n P_U c₂ σ p.1 p.2 ≤ longRunCost n P_U c₂ σ q.1 q.2 :=
  Iff.rfl

/-- Encoder $n$-block optimal cost
$\Gamma_e^n(R_1, R_2) =
\inf_\sigma \max_{(\mu,\tau) \in \mathbb{A}_2(\sigma)} c_1^n(\sigma, \mu, \tau)$
(equation (7)). -/
@[expose] noncomputable def encoderBlockCost {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) : ℝ :=
  sInf (Set.range fun σ : EncoderStrategy U n R₁ ↦
    sSup ((fun p : RelayStrategy n R₁ R₂ × DecoderStrategy V n R₂ ↦
      longRunCost n P_U c₁ σ p.1 p.2) '' relayBestResponse n P_U c₂ c₃ σ))

/-- Definitional equation for `encoderBlockCost`. -/
theorem encoderBlockCost_def {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) :
    encoderBlockCost n P_U c₁ c₂ c₃ R₁ R₂ =
      sInf (Set.range fun σ : EncoderStrategy U n R₁ ↦
        sSup ((fun p : RelayStrategy n R₁ R₂ × DecoderStrategy V n R₂ ↦
          longRunCost n P_U c₁ σ p.1 p.2) '' relayBestResponse n P_U c₂ c₃ σ)) :=
  rfl

/-! ## Single-Letter Chains and Objective Functions (Sections III–VI) -/

/-- Two-step single-letter joint distribution
$\mathcal{P}_U \mathcal{Q}_{W_2|U} \mathcal{Q}_{V|W_2}$. -/
@[expose] noncomputable def twoStepJointPMF {U W₂ V : Type*} (P_U : PMF U)
    (Q_W2 : DiscreteChannel U W₂) (Q_V : DiscreteChannel W₂ V) :
    PMF (U × W₂ × V) :=
  P_U.bind fun u ↦ (Q_W2 u).bind fun w₂ ↦ (Q_V w₂).map fun v ↦ (u, w₂, v)

/-- Definitional equation for `twoStepJointPMF`. -/
theorem twoStepJointPMF_def {U W₂ V : Type*} (P_U : PMF U)
    (Q_W2 : DiscreteChannel U W₂) (Q_V : DiscreteChannel W₂ V) :
    twoStepJointPMF P_U Q_W2 Q_V =
      P_U.bind fun u ↦ (Q_W2 u).bind fun w₂ ↦ (Q_V w₂).map fun v ↦ (u, w₂, v) :=
  rfl

/-- Pointwise evaluation of the two-step single-letter PMF `twoStepJointPMF`. -/
@[simp]
theorem twoStepJointPMF_apply {U W₂ V : Type*} (P_U : PMF U)
    (Q_W2 : DiscreteChannel U W₂) (Q_V : DiscreteChannel W₂ V) (u : U) (w₂ : W₂) (v : V) :
    twoStepJointPMF P_U Q_W2 Q_V (u, w₂, v) = P_U u * Q_W2 u w₂ * Q_V w₂ v := by
  classical
  rw [twoStepJointPMF_def, PMF.bind_apply, tsum_eq_single u]
  · rw [PMF.bind_apply, tsum_eq_single w₂]
    · rw [PMF.map_apply, tsum_eq_single v] <;>
        [simp [mul_assoc]; (intro v' hv'; simp [hv'.symm])]
    · intro w₂' hw₂'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hw₂'.symm], mul_zero]
  · intro u' hu'
    have h0 : ((Q_W2 u').bind fun w₂' ↦ (Q_V w₂').map fun v' ↦ (u', w₂', v'))
        (u, w₂, v) = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
      intro w₂'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hu'.symm], mul_zero]
    simp [h0]

/-- Expected single-letter cost under $\mathcal{P}_U \mathcal{Q}_{W_2|U} \mathcal{Q}_{V|W_2}$. -/
@[expose] noncomputable def twoStepExpectedCost {U W₂ V : Type*}
    [Fintype U] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c : U → V → ℝ)
    (Q_W2 : DiscreteChannel U W₂) (Q_V : DiscreteChannel W₂ V) : ℝ :=
  ∑ u : U, ∑ w₂ : W₂, ∑ v : V,
    (P_U u).toReal * (Q_W2 u w₂).toReal * (Q_V w₂ v).toReal * c u v

/-- Definitional equation for `twoStepExpectedCost`. -/
theorem twoStepExpectedCost_def {U W₂ V : Type*} [Fintype U] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c : U → V → ℝ)
    (Q_W2 : DiscreteChannel U W₂) (Q_V : DiscreteChannel W₂ V) :
    twoStepExpectedCost P_U c Q_W2 Q_V =
      ∑ u : U, ∑ w₂ : W₂, ∑ v : V,
        (P_U u).toReal * (Q_W2 u w₂).toReal * (Q_V w₂ v).toReal * c u v :=
  rfl

/-- Three-step single-letter joint distribution
$\mathcal{P}_U \mathcal{Q}_{W_1|U} \mathcal{Q}_{W_2|W_1} \mathcal{Q}_{V|W_2}$. -/
@[expose] noncomputable def threeStepJointPMF {U W₁ W₂ V : Type*} (P_U : PMF U)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) : PMF (U × W₁ × W₂ × V) :=
  P_U.bind fun u ↦
    (Q_W1 u).bind fun w₁ ↦
      (Q_W2 w₁).bind fun w₂ ↦
        (Q_V w₂).map fun v ↦ (u, w₁, w₂, v)

/-- Definitional equation for `threeStepJointPMF`. -/
theorem threeStepJointPMF_def {U W₁ W₂ V : Type*} (P_U : PMF U)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) :
    threeStepJointPMF P_U Q_W1 Q_W2 Q_V =
      P_U.bind fun u ↦
        (Q_W1 u).bind fun w₁ ↦
          (Q_W2 w₁).bind fun w₂ ↦
            (Q_V w₂).map fun v ↦ (u, w₁, w₂, v) :=
  rfl

/-- Pointwise evaluation of the three-step single-letter PMF `threeStepJointPMF`. -/
@[simp]
theorem threeStepJointPMF_apply {U W₁ W₂ V : Type*} (P_U : PMF U)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) (u : U) (w₁ : W₁) (w₂ : W₂) (v : V) :
    threeStepJointPMF P_U Q_W1 Q_W2 Q_V (u, w₁, w₂, v) =
      P_U u * Q_W1 u w₁ * Q_W2 w₁ w₂ * Q_V w₂ v := by
  classical
  rw [threeStepJointPMF_def, PMF.bind_apply, tsum_eq_single u]
  · rw [PMF.bind_apply, tsum_eq_single w₁]
    · rw [PMF.bind_apply, tsum_eq_single w₂]
      · rw [PMF.map_apply, tsum_eq_single v] <;>
          [simp [mul_assoc]; (intro v' hv'; simp [hv'.symm])]
      · intro w₂' hw₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hw₂'.symm], mul_zero]
    · intro w₁' hw₁'
      have h1 : ((Q_W2 w₁').bind fun w₂' ↦ (Q_V w₂').map fun v' ↦ (u, w₁', w₂', v'))
          (u, w₁, w₂, v) = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
        intro w₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hw₁'.symm], mul_zero]
      simp [h1]
  · intro u' hu'
    have h0 : ((Q_W1 u').bind fun w₁' ↦ (Q_W2 w₁').bind fun w₂' ↦
        (Q_V w₂').map fun v' ↦ (u', w₁', w₂', v')) (u, w₁, w₂, v) = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
      intro w₁'
      have h1 : ((Q_W2 w₁').bind fun w₂' ↦ (Q_V w₂').map fun v' ↦ (u', w₁', w₂', v'))
          (u, w₁, w₂, v) = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr]
        intro w₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun v' ↦ by simp [hu'.symm], mul_zero]
      simp [h1]
    simp [h0]

/-- Expected single-letter cost under
$\mathcal{P}_U \mathcal{Q}_{W_1|U} \mathcal{Q}_{W_2|W_1} \mathcal{Q}_{V|W_2}$. -/
@[expose] noncomputable def threeStepExpectedCost {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c : U → V → ℝ)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) : ℝ :=
  ∑ u : U, ∑ w₁ : W₁, ∑ w₂ : W₂, ∑ v : V,
    (P_U u).toReal * (Q_W1 u w₁).toReal * (Q_W2 w₁ w₂).toReal * (Q_V w₂ v).toReal * c u v

/-- Definitional equation for `threeStepExpectedCost`. -/
theorem threeStepExpectedCost_def {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c : U → V → ℝ)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) :
    threeStepExpectedCost P_U c Q_W1 Q_W2 Q_V =
      ∑ u : U, ∑ w₁ : W₁, ∑ w₂ : W₂, ∑ v : V,
        (P_U u).toReal * (Q_W1 u w₁).toReal * (Q_W2 w₁ w₂).toReal *
          (Q_V w₂ v).toReal * c u v :=
  rfl

/-! ### Section III: Cooperative Cascade Multiple-Description Coding -/

/-- Target distribution set
$\mathbb{Q}_0^c(R_1, R_2) = \{ \mathcal{Q}_{W_2|U} : \min(R_1, R_2) \ge I(U; W_2) \}$
(equation (8)). -/
@[expose] def cooperativeTargetSet {U W₂ : Type*} [Fintype U] [Fintype W₂]
    (P_U : PMF U) (R₁ R₂ : ℝ) : Set (DiscreteChannel U W₂) :=
  { Q_W2 | channelMutualInfo P_U Q_W2 ≤ min R₁ R₂ }

/-- Membership characterization for the cooperative target set `cooperativeTargetSet`. -/
@[simp]
theorem mem_cooperativeTargetSet_iff {U W₂ : Type*} [Fintype U] [Fintype W₂]
    (P_U : PMF U) (R₁ R₂ : ℝ) (Q_W2 : DiscreteChannel U W₂) :
    Q_W2 ∈ cooperativeTargetSet P_U R₁ R₂ ↔ channelMutualInfo P_U Q_W2 ≤ min R₁ R₂ :=
  Iff.rfl

/-- Single-letter decoder best response $\mathbb{Q}_3^c(\mathcal{Q}_{W_2|U})$ (equation (9)). -/
@[expose] def cooperativeDecoderBR {U W₂ V : Type*} [Fintype U] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₃ : U → V → ℝ) (Q_W2 : DiscreteChannel U W₂) :
    Set (DiscreteChannel W₂ V) :=
  { Q_V | ∀ Q_V' : DiscreteChannel W₂ V,
    twoStepExpectedCost P_U c₃ Q_W2 Q_V ≤ twoStepExpectedCost P_U c₃ Q_W2 Q_V' }

/-- Membership characterization for the cooperative decoder best-response set. -/
@[simp]
theorem mem_cooperativeDecoderBR_iff {U W₂ V : Type*} [Fintype U] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₃ : U → V → ℝ) (Q_W2 : DiscreteChannel U W₂)
    (Q_V : DiscreteChannel W₂ V) :
    Q_V ∈ cooperativeDecoderBR P_U c₃ Q_W2 ↔
      ∀ Q_V' : DiscreteChannel W₂ V,
        twoStepExpectedCost P_U c₃ Q_W2 Q_V ≤ twoStepExpectedCost P_U c₃ Q_W2 Q_V' :=
  Iff.rfl

/-- Single-letter cooperative optimal cost $\Gamma_e^c(R_1, R_2)$ with
$|\mathcal{W}| = |\mathcal{U}|$ (equation (10)). -/
@[expose] noncomputable def cooperativeSingleLetterCost {U V : Type*} [Fintype U] [Fintype V]
    (P_U : PMF U) (c₁ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) : ℝ :=
  sInf ((fun Q_W2 : DiscreteChannel U U ↦
    sSup ((fun Q_V : DiscreteChannel U V ↦ twoStepExpectedCost P_U c₁ Q_W2 Q_V) ''
      cooperativeDecoderBR P_U c₃ Q_W2)) '' cooperativeTargetSet P_U R₁ R₂)

/-- Definitional equation for `cooperativeSingleLetterCost`. -/
theorem cooperativeSingleLetterCost_def {U V : Type*} [Fintype U] [Fintype V]
    (P_U : PMF U) (c₁ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) :
    cooperativeSingleLetterCost P_U c₁ c₃ R₁ R₂ =
      sInf ((fun Q_W2 : DiscreteChannel U U ↦
        sSup ((fun Q_V : DiscreteChannel U V ↦ twoStepExpectedCost P_U c₁ Q_W2 Q_V) ''
          cooperativeDecoderBR P_U c₃ Q_W2)) '' cooperativeTargetSet P_U R₁ R₂) :=
  rfl

/-! ### Section IV: Bayesian Persuasion with No Information Constraint -/

/-- Single-letter decoder best response
$\mathbb{Q}_3(\mathcal{Q}_{W_1|U}, \mathcal{Q}_{W_2|W_1})$. -/
@[expose] def unconstrainedDecoderBR {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₃ : U → V → ℝ)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂) :
    Set (DiscreteChannel W₂ V) :=
  { Q_V | ∀ Q_V' : DiscreteChannel W₂ V,
    threeStepExpectedCost P_U c₃ Q_W1 Q_W2 Q_V ≤ threeStepExpectedCost P_U c₃ Q_W1 Q_W2 Q_V' }

/-- Membership characterization for the unconstrained decoder best-response set. -/
@[simp]
theorem mem_unconstrainedDecoderBR_iff {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₃ : U → V → ℝ)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) :
    Q_V ∈ unconstrainedDecoderBR P_U c₃ Q_W1 Q_W2 ↔
      ∀ Q_V' : DiscreteChannel W₂ V,
        threeStepExpectedCost P_U c₃ Q_W1 Q_W2 Q_V ≤
          threeStepExpectedCost P_U c₃ Q_W1 Q_W2 Q_V' :=
  Iff.rfl

/-- Single-letter relay best response $\mathbb{Q}_2(\mathcal{Q}_{W_1|U})$. -/
@[expose] def unconstrainedRelayBR {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₂ c₃ : U → V → ℝ) (Q_W1 : DiscreteChannel U W₁) :
    Set (DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V) :=
  { p | p.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 p.1 ∧
    ∀ q : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V,
      q.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 q.1 →
        threeStepExpectedCost P_U c₂ Q_W1 p.1 p.2 ≤
          threeStepExpectedCost P_U c₂ Q_W1 q.1 q.2 }

/-- Membership characterization for the unconstrained relay best-response set. -/
@[simp]
theorem mem_unconstrainedRelayBR_iff {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₂ c₃ : U → V → ℝ) (Q_W1 : DiscreteChannel U W₁)
    (p : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V) :
    p ∈ unconstrainedRelayBR P_U c₂ c₃ Q_W1 ↔
      p.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 p.1 ∧
        ∀ q : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V,
          q.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 q.1 →
            threeStepExpectedCost P_U c₂ Q_W1 p.1 p.2 ≤
              threeStepExpectedCost P_U c₂ Q_W1 q.1 q.2 :=
  Iff.rfl

/-- Unconstrained single-letter optimal cost $\Gamma_e$ with
$|\mathcal{W}_1| = |\mathcal{W}_2| = |\mathcal{U}|$ (Section IV). -/
@[expose] noncomputable def unconstrainedSingleLetterCost {U V : Type*} [Fintype U] [Fintype V]
    (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) : ℝ :=
  sInf (Set.range fun Q_W1 : DiscreteChannel U U ↦
    sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
      threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
        unconstrainedRelayBR P_U c₂ c₃ Q_W1))

/-- Definitional equation for `unconstrainedSingleLetterCost`. -/
theorem unconstrainedSingleLetterCost_def {U V : Type*} [Fintype U] [Fintype V]
    (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) :
    unconstrainedSingleLetterCost P_U c₁ c₂ c₃ =
      sInf (Set.range fun Q_W1 : DiscreteChannel U U ↦
        sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
          threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
            unconstrainedRelayBR P_U c₂ c₃ Q_W1)) :=
  rfl

/-! ### Section V: Locally Restricted Communication -/

/-- Rate-constrained relay best response $\mathbb{Q}_2^r(\mathcal{Q}_{W_1|U})$ (Section V.A). -/
@[expose] def relayRestrictedBR {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₂ c₃ : U → V → ℝ) (R₂ : ℝ) (Q_W1 : DiscreteChannel U W₁) :
    Set (DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V) :=
  { p | channelMutualInfo (channelOutputPMF P_U Q_W1) p.1 ≤ R₂ ∧
    p.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 p.1 ∧
    ∀ q : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V,
      channelMutualInfo (channelOutputPMF P_U Q_W1) q.1 ≤ R₂ →
      q.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 q.1 →
        threeStepExpectedCost P_U c₂ Q_W1 p.1 p.2 ≤
          threeStepExpectedCost P_U c₂ Q_W1 q.1 q.2 }

/-- Membership characterization for the rate-constrained relay best-response set. -/
@[simp]
theorem mem_relayRestrictedBR_iff {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c₂ c₃ : U → V → ℝ) (R₂ : ℝ) (Q_W1 : DiscreteChannel U W₁)
    (p : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V) :
    p ∈ relayRestrictedBR P_U c₂ c₃ R₂ Q_W1 ↔
      channelMutualInfo (channelOutputPMF P_U Q_W1) p.1 ≤ R₂ ∧
      p.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 p.1 ∧
      ∀ q : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V,
        channelMutualInfo (channelOutputPMF P_U Q_W1) q.1 ≤ R₂ →
        q.2 ∈ unconstrainedDecoderBR P_U c₃ Q_W1 q.1 →
          threeStepExpectedCost P_U c₂ Q_W1 p.1 p.2 ≤
            threeStepExpectedCost P_U c₂ Q_W1 q.1 q.2 :=
  Iff.rfl

/-- Literal $\Gamma_e^r(R_2)$ as printed in `main.tex:828` (using $\mathbb{Q}_2$ rather than
$\mathbb{Q}_2^r$). -/
@[expose] noncomputable def relayRestrictedSingleLetterCostLiteral {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (_R₂ : ℝ) : ℝ :=
  unconstrainedSingleLetterCost P_U c₁ c₂ c₃

/-- Repaired $\Gamma_e^r(R_2)$ using $\mathbb{Q}_2^r(\mathcal{Q}_{W_1|U})$. -/
@[expose] noncomputable def relayRestrictedSingleLetterCost {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₂ : ℝ) : ℝ :=
  sInf (Set.range fun Q_W1 : DiscreteChannel U U ↦
    sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
      threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
        relayRestrictedBR P_U c₂ c₃ R₂ Q_W1))

/-- Definitional equation for `relayRestrictedSingleLetterCost`. -/
theorem relayRestrictedSingleLetterCost_def {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₂ : ℝ) :
    relayRestrictedSingleLetterCost P_U c₁ c₂ c₃ R₂ =
      sInf (Set.range fun Q_W1 : DiscreteChannel U U ↦
        sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
          threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
            relayRestrictedBR P_U c₂ c₃ R₂ Q_W1)) :=
  rfl

/-- Encoder target set
$\mathbb{Q}_0^e(R_1) = \{ \mathcal{Q}_{W_1|U} : R_1 \ge I(U; W_1) \}$ (Section V.B). -/
@[expose] def encoderRestrictedTargetSet {U W₁ : Type*} [Fintype U] [Fintype W₁]
    (P_U : PMF U) (R₁ : ℝ) : Set (DiscreteChannel U W₁) :=
  { Q_W1 | channelMutualInfo P_U Q_W1 ≤ R₁ }

/-- Membership characterization for the encoder-restricted target set. -/
@[simp]
theorem mem_encoderRestrictedTargetSet_iff {U W₁ : Type*} [Fintype U] [Fintype W₁]
    (P_U : PMF U) (R₁ : ℝ) (Q_W1 : DiscreteChannel U W₁) :
    Q_W1 ∈ encoderRestrictedTargetSet P_U R₁ ↔ channelMutualInfo P_U Q_W1 ≤ R₁ :=
  Iff.rfl

/-- Encoder-restricted single-letter cost $\tilde{\Gamma}_e(R_1)$ (Section V.B). -/
@[expose] noncomputable def encoderRestrictedSingleLetterCost {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ : ℝ) : ℝ :=
  sInf ((fun Q_W1 : DiscreteChannel U U ↦
    sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
      threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
        unconstrainedRelayBR P_U c₂ c₃ Q_W1)) '' encoderRestrictedTargetSet P_U R₁)

/-- Definitional equation for `encoderRestrictedSingleLetterCost`. -/
theorem encoderRestrictedSingleLetterCost_def {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ : ℝ) :
    encoderRestrictedSingleLetterCost P_U c₁ c₂ c₃ R₁ =
      sInf ((fun Q_W1 : DiscreteChannel U U ↦
        sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
          threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
            unconstrainedRelayBR P_U c₂ c₃ Q_W1)) '' encoderRestrictedTargetSet P_U R₁) :=
  rfl

/-! ### Section VI: Locally Cooperating Agents -/

/-- Encoder-relay cooperation single-letter cost $\Gamma_e^s(R_1, R_2)$ (Section VI.A, equations
(24)–(26)). -/
@[expose] noncomputable def encoderCoopSingleLetterCost {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) : ℝ :=
  sInf ((fun Q_W1 : DiscreteChannel U U ↦
    sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
      threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
        relayRestrictedBR P_U c₂ c₃ R₂ Q_W1)) '' encoderRestrictedTargetSet P_U R₁)

/-- Definitional equation for `encoderCoopSingleLetterCost`. -/
theorem encoderCoopSingleLetterCost_def {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) :
    encoderCoopSingleLetterCost P_U c₁ c₂ c₃ R₁ R₂ =
      sInf ((fun Q_W1 : DiscreteChannel U U ↦
        sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
          threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
            relayRestrictedBR P_U c₂ c₃ R₂ Q_W1)) '' encoderRestrictedTargetSet P_U R₁) :=
  rfl

/-- Relay-decoder cooperation single-letter cost $\Gamma_e^d(R_1, R_2)$ (Section VI.B, equations
(28)–(30)). -/
@[expose] noncomputable def decoderCoopSingleLetterCost {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) : ℝ :=
  sInf ((fun Q_W1 : DiscreteChannel U U ↦
    sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
      threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
        relayRestrictedBR P_U c₂ c₃ R₂ Q_W1)) '' encoderRestrictedTargetSet P_U R₁)

/-- Definitional equation for `decoderCoopSingleLetterCost`. -/
theorem decoderCoopSingleLetterCost_def {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₁ R₂ : ℝ) :
    decoderCoopSingleLetterCost P_U c₁ c₂ c₃ R₁ R₂ =
      sInf ((fun Q_W1 : DiscreteChannel U U ↦
        sSup ((fun p : DiscreteChannel U U × DiscreteChannel U V ↦
          threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
            relayRestrictedBR P_U c₂ c₃ R₂ Q_W1)) '' encoderRestrictedTargetSet P_U R₁) :=
  rfl

/-! ### Section IV.B: Converse Time-Sharing Joint Distribution and Conditionals -/

/-- Converse joint distribution $\mathcal{P}_{U W_1 W_2 V}^{\sigma\mu\tau}$ where
$W_1 = (M_1, T)$, $W_2 = M_2$, $(U, V) = (U_T, V_T)$ with $T \sim \mathrm{Unif}(\mathrm{Fin}\,n)$
independent of $(U^n, M_1, M_2, V^n)$ (`main.tex:673-677`). -/
@[expose] noncomputable def converseJointPMF {U V : Type*} (P_U : PMF U) {n : ℕ} [NeZero n]
    {R₁ R₂ : ℝ} (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    PMF (U × (Fin (msgCard n R₁) × Fin n) × Fin (msgCard n R₂) × V) :=
  (jointBlockPMF P_U σ μ τ).bind fun x ↦
    (PMF.uniformFintype (Fin n)).map fun t ↦
      (x.1 t, (x.2.1, t), x.2.2.1, x.2.2.2 t)

/-- Definitional equation for `converseJointPMF`. -/
theorem converseJointPMF_def {U V : Type*} (P_U : PMF U) {n : ℕ} [NeZero n]
    {R₁ R₂ : ℝ} (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    converseJointPMF P_U σ μ τ =
      (jointBlockPMF P_U σ μ τ).bind fun x ↦
        (PMF.uniformFintype (Fin n)).map fun t ↦
          (x.1 t, (x.2.1, t), x.2.2.1, x.2.2.2 t) :=
  rfl

/-- Conditional discrete channel extracted from a joint distribution via Bayes' rule on
`PMF.fiberCond`, defaulting to uniform on zero-probability inputs. -/
@[expose] noncomputable def condChannelOfJoint {A B : Type*} [Fintype B] [Nonempty B]
    (π : PMF (A × B)) : DiscreteChannel A B :=
  fun a ↦
    if h : π.map Prod.fst a ≠ 0 then
      (π.fiberCond Prod.fst a h).map Prod.snd
    else
      PMF.uniformFintype B

/-- Definitional equation for `condChannelOfJoint`. -/
theorem condChannelOfJoint_def {A B : Type*} [Fintype B] [Nonempty B]
    (π : PMF (A × B)) :
    condChannelOfJoint π =
      fun a ↦
        if h : π.map Prod.fst a ≠ 0 then
          (π.fiberCond Prod.fst a h).map Prod.snd
        else
          PMF.uniformFintype B :=
  rfl

/-- Induced conditional channel $\mathcal{P}_{W_1|U}^{\sigma}$ from `converseJointPMF`. -/
@[expose] noncomputable def inducedEncoderChannel {U V : Type*}
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    DiscreteChannel U (Fin (msgCard n R₁) × Fin n) :=
  condChannelOfJoint ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.1, x.2.1))

/-- Definitional equation for `inducedEncoderChannel`. -/
theorem inducedEncoderChannel_def {U V : Type*}
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    inducedEncoderChannel P_U σ μ τ =
      condChannelOfJoint ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.1, x.2.1)) :=
  rfl

/-- Induced conditional channel $\mathcal{P}_{W_2|W_1}^{\mu}$ from `converseJointPMF`. -/
@[expose] noncomputable def inducedRelayChannel {U V : Type*}
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    DiscreteChannel (Fin (msgCard n R₁) × Fin n) (Fin (msgCard n R₂)) :=
  condChannelOfJoint ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.2.1, x.2.2.1))

/-- Definitional equation for `inducedRelayChannel`. -/
theorem inducedRelayChannel_def {U V : Type*}
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    inducedRelayChannel P_U σ μ τ =
      condChannelOfJoint ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.2.1, x.2.2.1)) :=
  rfl

/-- Induced conditional channel $\mathcal{P}_{V|W_2}^{\tau}$ from `converseJointPMF`. -/
@[expose] noncomputable def inducedDecoderChannel {U V : Type*} [Fintype V] [Nonempty V]
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    DiscreteChannel (Fin (msgCard n R₂)) V :=
  condChannelOfJoint ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.2.2.1, x.2.2.2))

/-- Definitional equation for `inducedDecoderChannel`. -/
theorem inducedDecoderChannel_def {U V : Type*} [Fintype V] [Nonempty V]
    (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) :
    inducedDecoderChannel P_U σ μ τ =
      condChannelOfJoint ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.2.2.1, x.2.2.2)) :=
  rfl

/-- Markov chain condition $X \multimap Y \multimap Z$ on a joint distribution
$\pi \in \Delta(\mathcal{X} \times \mathcal{Y} \times \mathcal{Z})$:
$\mathcal{P}(x, y, z) \cdot \mathcal{P}_Y(y) =
\mathcal{P}_{X,Y}(x, y) \cdot \mathcal{P}_{Y,Z}(y, z)$. -/
@[expose] def IsPMFMarkovChain {X Y Z : Type*} (π : PMF (X × Y × Z)) : Prop :=
  ∀ x y z, π (x, y, z) * (π.map fun t ↦ t.2.1) y =
    (π.map fun t ↦ (t.1, t.2.1)) (x, y) * (π.map fun t ↦ (t.2.1, t.2.2)) (y, z)

/-- Equivalence characterization for the Markov chain predicate `IsPMFMarkovChain`. -/
@[simp]
theorem isPMFMarkovChain_iff {X Y Z : Type*} (π : PMF (X × Y × Z)) :
    IsPMFMarkovChain π ↔
      ∀ x y z, π (x, y, z) * (π.map fun t ↦ t.2.1) y =
        (π.map fun t ↦ (t.1, t.2.1)) (x, y) * (π.map fun t ↦ (t.2.1, t.2.2)) (y, z) :=
  Iff.rfl

/-! ### Section VII: Binary Example Posteriors -/

/-- Binary PMF on `Fin 2` assigning probability `p` to `1` and `1 - p` to `0`. -/
@[expose] noncomputable def finTwoPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ ENNReal.ofReal (if i = 1 then p else 1 - p)) (by
    rw [Fin.sum_univ_two]
    simp [← ENNReal.ofReal_add, hp₀, sub_nonneg.mpr hp₁])

/-- Pointwise evaluation of the binary PMF `finTwoPMF`. -/
@[simp]
theorem finTwoPMF_apply (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i : Fin 2) :
    finTwoPMF p hp₀ hp₁ i = ENNReal.ofReal (if i = 1 then p else 1 - p) := by
  simp [finTwoPMF]

/-- Binary example joint distribution over $(U, X^1, X^2, V) \in (\mathrm{Fin}\,2)^4$
parameterized by $p_0, \alpha, \beta, \gamma, \delta, \varepsilon, \eta \in [0, 1]$
(Figure 2, `main.tex:1490-1554`). -/
@[expose] noncomputable def binaryExampleJointPMF (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  let P_U : PMF (Fin 2) := finTwoPMF p₀ hp₀.1 hp₀.2
  let Q_1 : DiscreteChannel (Fin 2) (Fin 2) := fun u ↦
    if u = 0 then finTwoPMF α hα.1 hα.2
    else finTwoPMF (1 - β) (sub_nonneg.mpr hβ.2) (sub_le_self 1 hβ.1)
  let Q_2 : DiscreteChannel (Fin 2) (Fin 2) := fun x₁ ↦
    if x₁ = 0 then finTwoPMF γ hγ.1 hγ.2
    else finTwoPMF (1 - δ) (sub_nonneg.mpr hδ.2) (sub_le_self 1 hδ.1)
  let Q_3 : DiscreteChannel (Fin 2) (Fin 2) := fun x₂ ↦
    if x₂ = 0 then finTwoPMF ε hε.1 hε.2
    else finTwoPMF (1 - η) (sub_nonneg.mpr hη.2) (sub_le_self 1 hη.1)
  threeStepJointPMF P_U Q_1 Q_2 Q_3

/-- Definitional equation for `binaryExampleJointPMF`. -/
theorem binaryExampleJointPMF_def (p₀ α β γ δ ε η : ℝ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hε : 0 ≤ ε ∧ ε ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    binaryExampleJointPMF p₀ α β γ δ ε η hp₀ hα hβ hγ hδ hε hη =
      threeStepJointPMF (finTwoPMF p₀ hp₀.1 hp₀.2)
        (fun u ↦ if u = 0 then finTwoPMF α hα.1 hα.2
          else finTwoPMF (1 - β) (sub_nonneg.mpr hβ.2) (sub_le_self 1 hβ.1))
        (fun x₁ ↦ if x₁ = 0 then finTwoPMF γ hγ.1 hγ.2
          else finTwoPMF (1 - δ) (sub_nonneg.mpr hδ.2) (sub_le_self 1 hδ.1))
        (fun x₂ ↦ if x₂ = 0 then finTwoPMF ε hε.1 hε.2
          else finTwoPMF (1 - η) (sub_nonneg.mpr hη.2) (sub_le_self 1 hη.1)) :=
  rfl

/-- Closed-form posterior $q_0^1 = \mathcal{P}(u_1 \mid x_0^2)$ (equation (32)). -/
@[expose] noncomputable def binaryPosteriorU1Zero (p₀ α β γ δ : ℝ) : ℝ :=
  ((β * (1 - γ) + (1 - β) * δ) * p₀) /
    ((β * (1 - γ) + (1 - β) * δ) * p₀ + ((1 - α) * (1 - γ) + α * δ) * (1 - p₀))

/-- Definitional equation for `binaryPosteriorU1Zero`. -/
theorem binaryPosteriorU1Zero_def (p₀ α β γ δ : ℝ) :
    binaryPosteriorU1Zero p₀ α β γ δ =
      ((β * (1 - γ) + (1 - β) * δ) * p₀) /
        ((β * (1 - γ) + (1 - β) * δ) * p₀ + ((1 - α) * (1 - γ) + α * δ) * (1 - p₀)) :=
  rfl

/-- Relay prior $p_1(\alpha, \beta) = \mathcal{P}_{X^1}(x_1^1) = (1 - p_0)\alpha + p_0(1 - \beta)$
(`main.tex:1571`). -/
@[expose] def binaryRelayPrior (p₀ α β : ℝ) : ℝ :=
  (1 - p₀) * α + p₀ * (1 - β)

/-- Definitional equation for `binaryRelayPrior`. -/
theorem binaryRelayPrior_def (p₀ α β : ℝ) :
    binaryRelayPrior p₀ α β = (1 - p₀) * α + p₀ * (1 - β) :=
  rfl

end Papers.arxiv_2210_00533

end
