module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Learning Based Joint Coding-Modulation for Digital Semantic Communication Systems",
   arXiv:2208.05704 (v2), https://arxiv.org/abs/2208.05704. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Digital Semantic Communication System Model and Information-Theoretic Objectives

This module defines the mathematical model of the BPSK digital semantic communication system
from Section II and Section III-A of Bo, Duan, Shao, and Tao (`arXiv:2208.05704v2`):

- The BPSK constellation `{-1, +1}^n` (`bpskVal`, `bpskVec`) and the Bernoulli product encoder
  probability mass function `bpskEncoderPMF` (`bpskCoordFactor`, matching Eq. (9)).
- The BPSK additive white Gaussian noise (AWGN) channel kernel `bpskAwgnChannel` (`Z_hat = Z + eps`,
  `eps ~ N(0, sigma^2 I_n)`).
- The Markov chain `S -> X -> Z -> Z_hat` (`jointSystemMeasure`) and the marginal law expansion
  for `Z_hat` (Eq. (8)).
- Reference-measure differential entropy (`refDiffEntropy`), cross-entropy (`refCrossEntropy`),
  and the mutual information objective `miObj` (`I(S; Z_hat) + lam * I(X; Z_hat)`, Eq. (1)).

## Main declarations

- `Papers.arxiv_2208_05704.bpskVal` / `bpskVec`: BPSK constellation mapping `Bool -> {-1, +1}`.
- `Papers.arxiv_2208_05704.bpskCoordFactor`: single-coordinate BPSK Bernoulli factor
  `p^((1 + z)/2) * (1 - p)^((1 - z)/2)`.
- `Papers.arxiv_2208_05704.bpskEncoderPMF` / `bpskEncoderKernel`: product BPSK stochastic
  encoder-modulator `p_en(z | x, theta)` (Eq. (9)).
- `Papers.arxiv_2208_05704.bpskAwgnChannel`: n-dimensional BPSK AWGN channel kernel
  `p(z_hat | z)`.
- `Papers.arxiv_2208_05704.jointSystemMeasure`: joint distribution of `(S, X, Z, Z_hat)` under
  the Markov chain `S -> X -> Z -> Z_hat`.
- `Papers.arxiv_2208_05704.refCrossEntropy`: reference-measure cross-entropy
  `CE_mu(p || q)`.
- `Papers.arxiv_2208_05704.miObj`: mutual information objective `I(S; Z_hat) + lam * I(X; Z_hat)`
  (Eq. (1)).

## Source correspondence

- `conference_101719.tex` Section II (Eq. (1)) and Section III-A (Eqs. (8)–(9)).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2208_05704

section BpskConstellation

/-- BPSK constellation symbol value in `{-1, +1} \subset \mathbb{R}`, encoding `true` as `+1`
and `false` as `-1`. -/
def bpskVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `bpskVal`. -/
lemma bpskVal_def (b : Bool) : bpskVal b = if b then 1 else -1 := by rw [bpskVal]

@[simp]
lemma bpskVal_true : bpskVal true = 1 := by simp [bpskVal]

@[simp]
lemma bpskVal_false : bpskVal false = -1 := by simp [bpskVal]

lemma bpskVal_mem_pair (b : Bool) : bpskVal b ∈ ({-1, 1} : Set ℝ) := by
  cases b <;> simp

lemma bpskVal_injective : Function.Injective bpskVal := by
  intro a b h
  cases a <;> cases b <;> simp at h ⊢ <;> norm_num at h

/-- Vector of `n` BPSK constellation symbols in `{-1, +1}^n`. -/
def bpskVec {n : ℕ} (z : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ bpskVal (z i)

/-- Definitional unfolding of `bpskVec`. -/
lemma bpskVec_def {n : ℕ} (z : Fin n → Bool) : bpskVec z = fun i ↦ bpskVal (z i) := by
  funext i
  rw [bpskVec]

@[simp]
lemma bpskVec_apply {n : ℕ} (z : Fin n → Bool) (i : Fin n) : bpskVec z i = bpskVal (z i) := by
  rw [bpskVec]

/-- Single-coordinate BPSK Bernoulli factor `p^((1 + z_i)/2) * (1 - p)^((1 - z_i)/2)` from
Eq. (9). -/
noncomputable def bpskCoordFactor (p : ℝ) (b : Bool) : ℝ :=
  p ^ ((1 + bpskVal b) / 2) * (1 - p) ^ ((1 - bpskVal b) / 2)

/-- Definitional unfolding of `bpskCoordFactor`. -/
lemma bpskCoordFactor_def (p : ℝ) (b : Bool) :
    bpskCoordFactor p b = p ^ ((1 + bpskVal b) / 2) * (1 - p) ^ ((1 - bpskVal b) / 2) := by
  rw [bpskCoordFactor]

@[simp]
lemma bpskCoordFactor_true (p : ℝ) : bpskCoordFactor p true = p := by
  simp [bpskCoordFactor_def]

@[simp]
lemma bpskCoordFactor_false (p : ℝ) : bpskCoordFactor p false = 1 - p := by
  simp [bpskCoordFactor_def]

lemma bpskCoordFactor_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bpskCoordFactor p b := by
  cases b <;> simp <;> linarith

lemma bpskCoordFactor_true_add_false (p : ℝ) :
    bpskCoordFactor p true + bpskCoordFactor p false = 1 := by
  simp

/-- Joint BPSK product probability weight `prod_{i=1}^n p_i^((1+z_i)/2) (1-p_i)^((1-z_i)/2)`
from Eq. (9). -/
noncomputable def bpskJointWeight {n : ℕ} (p : Fin n → ℝ) (z : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, bpskCoordFactor (p i) (z i)

/-- Definitional unfolding of `bpskJointWeight`. -/
lemma bpskJointWeight_def {n : ℕ} (p : Fin n → ℝ) (z : Fin n → Bool) :
    bpskJointWeight p z = ∏ i : Fin n, bpskCoordFactor (p i) (z i) := by
  rw [bpskJointWeight]

lemma bpskJointWeight_nonneg {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (z : Fin n → Bool) : 0 ≤ bpskJointWeight p z :=
  Finset.prod_nonneg fun i _ ↦ bpskCoordFactor_nonneg (hp0 i) (hp1 i) (z i)

lemma sum_bpskJointWeight_eq_one {n : ℕ} (p : Fin n → ℝ) :
    ∑ z : Fin n → Bool, bpskJointWeight p z = 1 := by
  simp_rw [bpskJointWeight_def]
  rw [← Fintype.prod_sum]
  simp

/-- Product Bernoulli probability mass function `p_en(z | x, theta)` on BPSK sequences
`Fin n -> Bool` with marginal probabilities `p : Fin n -> ℝ` in `[0, 1]` (Eq. (9)). -/
noncomputable def bpskEncoderPMF {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (bpskJointWeight p z)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ bpskJointWeight_nonneg hp0 hp1 z),
      sum_bpskJointWeight_eq_one, ENNReal.ofReal_one]

@[simp]
lemma bpskEncoderPMF_apply {n : ℕ} (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (z : Fin n → Bool) :
    bpskEncoderPMF p hp0 hp1 z = ENNReal.ofReal (bpskJointWeight p z) := by
  simp [bpskEncoderPMF]

/-- Stochastic joint encoder-modulator Markov kernel `p_en(z | x, theta)` mapping observable
source data `x : X` to a BPSK codeword distribution on `Fin n -> Bool` (Eq. (9)). -/
noncomputable def bpskEncoderKernel {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (p : 𝒳 → Fin n → ℝ) (hp_meas : Measurable p)
    (hp0 : ∀ x i, 0 ≤ p x i) (hp1 : ∀ x i, p x i ≤ 1) :
    Kernel 𝒳 (Fin n → Bool) where
  toFun x := (bpskEncoderPMF (p x) (hp0 x) (hp1 x)).toMeasure
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hsum : ∀ x : 𝒳,
        (bpskEncoderPMF (p x) (hp0 x) (hp1 x)).toMeasure s =
          ∑ z ∈ Finset.univ.filter (· ∈ s), ENNReal.ofReal (bpskJointWeight (p x) z) := by
      intro x
      rw [PMF.toMeasure_apply_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hz
      · simp [hz]
      · exact Set.indicator_of_notMem hz _
    simp_rw [hsum]
    refine Finset.measurable_sum _ fun z _ ↦ ENNReal.measurable_ofReal.comp ?_
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    cases z i <;> simp only [bpskCoordFactor_true, bpskCoordFactor_false]
    · exact measurable_const.sub ((measurable_pi_apply i).comp hp_meas)
    · exact (measurable_pi_apply i).comp hp_meas

@[simp]
lemma bpskEncoderKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (p : 𝒳 → Fin n → ℝ) (hp_meas : Measurable p)
    (hp0 : ∀ x i, 0 ≤ p x i) (hp1 : ∀ x i, p x i ≤ 1) (x : 𝒳) :
    bpskEncoderKernel p hp_meas hp0 hp1 x =
      (bpskEncoderPMF (p x) (hp0 x) (hp1 x)).toMeasure := by
  dsimp [bpskEncoderKernel]

instance instIsMarkovKernel_bpskEncoderKernel {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (p : 𝒳 → Fin n → ℝ) (hp_meas : Measurable p)
    (hp0 : ∀ x i, 0 ≤ p x i) (hp1 : ∀ x i, p x i ≤ 1) :
    IsMarkovKernel (bpskEncoderKernel p hp_meas hp0 hp1) where
  isProbabilityMeasure x := by
    rw [bpskEncoderKernel_apply]
    infer_instance

end BpskConstellation

section AwgnChannelAndSystem

/-- `n`-dimensional BPSK additive white Gaussian noise (AWGN) channel kernel
`p(z_hat | z) = N(bpskVec z, v I_n)` with per-coordinate noise variance `v = sigma^2`
(Section II, `Z_hat = Z + eps`, `eps ~ N(0, sigma^2 I_n)`). -/
noncomputable def bpskAwgnChannel (n : ℕ) (v : ℝ≥0) : Kernel (Fin n → Bool) (Fin n → ℝ) where
  toFun z := Measure.pi fun i ↦ gaussianReal (bpskVal (z i)) v
  measurable' := measurable_of_finite _

@[simp]
lemma bpskAwgnChannel_apply (n : ℕ) (v : ℝ≥0) (z : Fin n → Bool) :
    bpskAwgnChannel n v z = Measure.pi fun i ↦ gaussianReal (bpskVal (z i)) v := by
  dsimp [bpskAwgnChannel]

instance instIsMarkovKernel_bpskAwgnChannel (n : ℕ) (v : ℝ≥0) :
    IsMarkovKernel (bpskAwgnChannel n v) where
  isProbabilityMeasure z := by
    rw [bpskAwgnChannel_apply]
    infer_instance

/-- Joint distribution of `(S, X, Z, Z_hat)` induced by source law `P_SX` on `S x X`,
stochastic encoder-modulator kernel `kappa_en : Kernel X Z`, and channel kernel
`kappa_ch : Kernel Z Z_hat` under the Markov chain `S -> X -> Z -> Z_hat`. -/
noncomputable def jointSystemMeasure {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) (κ_en : Kernel 𝒳 𝒵) (κ_ch : Kernel 𝒵 𝒵hat) :
    Measure ((𝒮 × 𝒳) × (𝒵 × 𝒵hat)) :=
  P_SX ⊗ₘ ((κ_en ⊗ₖ (κ_ch.comap Prod.snd measurable_snd)).comap Prod.snd measurable_snd)

/-- Definitional unfolding of `jointSystemMeasure`. -/
lemma jointSystemMeasure_def {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) (κ_en : Kernel 𝒳 𝒵) (κ_ch : Kernel 𝒵 𝒵hat) :
    jointSystemMeasure P_SX κ_en κ_ch =
      P_SX ⊗ₘ ((κ_en ⊗ₖ (κ_ch.comap Prod.snd measurable_snd)).comap Prod.snd measurable_snd) := by
  rw [jointSystemMeasure]

instance instIsProbabilityMeasure_jointSystemMeasure {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch] :
    IsProbabilityMeasure (jointSystemMeasure P_SX κ_en κ_ch) :=
  inferInstanceAs (IsProbabilityMeasure
    (P_SX ⊗ₘ ((κ_en ⊗ₖ (κ_ch.comap Prod.snd measurable_snd)).comap Prod.snd measurable_snd)))

/-- Marginal law of `(S, X)` under `jointSystemMeasure` equals `P_SX`. -/
@[simp]
theorem jointSystemMeasure_fst {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch] :
    (jointSystemMeasure P_SX κ_en κ_ch).fst = P_SX :=
  @Measure.fst_compProd _ _ _ _ P_SX _
    ((κ_en ⊗ₖ (κ_ch.comap (Prod.snd : 𝒳 × 𝒵 → 𝒵) measurable_snd)).comap
      (Prod.snd : 𝒮 × 𝒳 → 𝒳) measurable_snd) _

/-- Marginal law of `S` under `jointSystemMeasure` equals `P_SX.fst`. -/
@[simp]
theorem jointSystemMeasure_map_S {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch] :
    (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ ω.1.1) = P_SX.fst := by
  have h : (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.1) = Prod.fst ∘ Prod.fst := rfl
  rw [h, ← Measure.map_map measurable_fst measurable_fst]
  exact congrArg (Measure.map Prod.fst) (jointSystemMeasure_fst P_SX κ_en κ_ch)

/-- Marginal law of `X` under `jointSystemMeasure` equals `P_SX.snd`. -/
@[simp]
theorem jointSystemMeasure_map_X {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch] :
    (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ ω.1.2) = P_SX.snd := by
  have h : (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.2) = Prod.snd ∘ Prod.fst := rfl
  rw [h, ← Measure.map_map measurable_snd measurable_fst]
  exact congrArg (Measure.map Prod.snd) (jointSystemMeasure_fst P_SX κ_en κ_ch)

/-- Marginal law of the channel output `Z_hat` under `jointSystemMeasure`, corresponding to
Eq. (8): `p(z_hat) = int p(s, x) p_en(z | x, theta) p(z_hat | z)`. -/
@[expose] noncomputable def channelOutputMarginal {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) (κ_en : Kernel 𝒳 𝒵) (κ_ch : Kernel 𝒵 𝒵hat) :
    Measure 𝒵hat :=
  (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ ω.2.2)

/-- Definitional unfolding of `channelOutputMarginal`. -/
lemma channelOutputMarginal_def {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) (κ_en : Kernel 𝒳 𝒵) (κ_ch : Kernel 𝒵 𝒵hat) :
    channelOutputMarginal P_SX κ_en κ_ch =
      (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ ω.2.2) := by
  rw [channelOutputMarginal]

/-- Marginal expansion of `channelOutputMarginal` as the nested composition of `P_SX.snd`,
`κ_en`, and `κ_ch`, formalizing Eq. (8). -/
theorem channelOutputMarginal_eq_comp {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch] :
    channelOutputMarginal P_SX κ_en κ_ch = κ_ch ∘ₘ (κ_en ∘ₘ P_SX.snd) := by
  ext s hs
  rw [channelOutputMarginal, Measure.map_apply measurable_snd.snd hs,
    jointSystemMeasure_def, Measure.compProd_apply (measurable_snd.snd hs),
    Measure.bind_apply hs κ_ch.measurable.aemeasurable,
    Measure.lintegral_bind κ_en.measurable.aemeasurable
      (Kernel.measurable_coe κ_ch hs).aemeasurable]
  have h_inner : ∀ sx : 𝒮 × 𝒳,
      (κ_en ⊗ₖ (κ_ch.comap Prod.snd measurable_snd)) sx.2
          (Prod.mk sx ⁻¹' ((fun a ↦ a.2.2) ⁻¹' s)) =
        ∫⁻ z, κ_ch z s ∂κ_en sx.2 := by
    intro sx
    have hpre : Prod.mk sx ⁻¹' ((fun a : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ a.2.2) ⁻¹' s) =
        Prod.snd ⁻¹' s := rfl
    rw [hpre, Kernel.compProd_apply (measurable_snd hs)]
    simp only [Kernel.comap_apply]
    rfl
  simp_rw [Kernel.comap_apply, h_inner]
  have hmeas : Measurable (fun a : 𝒳 ↦ ∫⁻ z, κ_ch z s ∂κ_en a) := by
    simpa only [← Kernel.comp_apply' κ_ch κ_en _ hs] using
      Kernel.measurable_coe (κ_ch ∘ₖ κ_en) hs
  rw [Measure.snd, lintegral_map hmeas measurable_snd]

/-- Expectation against `channelOutputMarginal` expands as the triple integral over
`P_SX`, `κ_en`, and `κ_ch`, formalizing the expectation operator in Eq. (2). -/
theorem integral_channelOutputMarginal_eq {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch]
    {f : 𝒵hat → ℝ} (hf : Integrable f (channelOutputMarginal P_SX κ_en κ_ch)) :
    ∫ zhat, f zhat ∂channelOutputMarginal P_SX κ_en κ_ch =
      ∫ sx, (∫ z, (∫ zhat, f zhat ∂κ_ch z) ∂κ_en sx.2) ∂P_SX := by
  have hcomp_eq : channelOutputMarginal P_SX κ_en κ_ch =
      (κ_ch ∘ₖ κ_en) ∘ₘ P_SX.snd := by
    rw [channelOutputMarginal_eq_comp, Measure.comp_assoc]
  rw [hcomp_eq]
  have hf_comp : Integrable f ((κ_ch ∘ₖ κ_en) ∘ₘ P_SX.snd) := hcomp_eq ▸ hf
  rw [Measure.snd, Measure.comp_eq_comp_const_apply] at hf_comp ⊢
  rw [Kernel.integral_comp hf_comp, Kernel.const_apply,
    integral_map measurable_snd.aemeasurable hf_comp.integral_comp.aestronglyMeasurable]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ sx ∂P_SX, Integrable f ((κ_ch ∘ₖ κ_en) sx.2) :=
    ae_of_ae_map measurable_snd.aemeasurable (by simpa using hf_comp.ae_of_comp)
  filter_upwards [hae] with sx hsx
  exact Kernel.integral_comp hsx

end AwgnChannelAndSystem

section EntropyAndObjective

/-- Reference-measure differential / Shannon entropy `H_mu(P) = (relDiffEntropy mu P).toReal`.
When `mu = Measure.count` on a finite type, this equals discrete Shannon entropy; when
`mu = volume` on `R^m`, this equals Lebesgue differential entropy. -/
noncomputable def refDiffEntropy {𝒰 : Type*} [MeasurableSpace 𝒰]
    (μ : Measure 𝒰) (P : Measure 𝒰) : ℝ :=
  (relDiffEntropy μ P).toReal

/-- Definitional unfolding of `refDiffEntropy`. -/
lemma refDiffEntropy_def {𝒰 : Type*} [MeasurableSpace 𝒰] (μ : Measure 𝒰) (P : Measure 𝒰) :
    refDiffEntropy μ P = (relDiffEntropy μ P).toReal := by rw [refDiffEntropy]

/-- Reference-measure cross-entropy `CE_mu(p || q) = -int u, log(dq/dmu(u)) dp(u)` between
two probability measures `p` and `q` with respect to a reference measure `mu`. -/
noncomputable def refCrossEntropy {𝒰 : Type*} [MeasurableSpace 𝒰]
    (μ : Measure 𝒰) (p q : Measure 𝒰) : ℝ :=
  -∫ u, Real.log ((q.rnDeriv μ u).toReal) ∂p

/-- Definitional unfolding of `refCrossEntropy`. -/
lemma refCrossEntropy_def {𝒰 : Type*} [MeasurableSpace 𝒰] (μ : Measure 𝒰) (p q : Measure 𝒰) :
    refCrossEntropy μ p q = -∫ u, Real.log ((q.rnDeriv μ u).toReal) ∂p := by
  rw [refCrossEntropy]

/-- Mutual information objective `MI-OBJ = I(S; Z_hat) + lam * I(X; Z_hat)` from Eq. (1),
evaluated on the joint system measure. -/
noncomputable def miObj {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) (κ_en : Kernel 𝒳 𝒵) (κ_ch : Kernel 𝒵 𝒵hat) (lam : ℝ) : ℝ :=
  let P := jointSystemMeasure P_SX κ_en κ_ch
  (mutualInfoRV (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2) P).toReal +
    lam * (mutualInfoRV (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2) P).toReal

/-- Definitional unfolding of `miObj`. -/
lemma miObj_def {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) (κ_en : Kernel 𝒳 𝒵) (κ_ch : Kernel 𝒵 𝒵hat) (lam : ℝ) :
    miObj P_SX κ_en κ_ch lam =
      (mutualInfoRV (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2) (jointSystemMeasure P_SX κ_en κ_ch)).toReal +
        lam * (mutualInfoRV (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2)
          (jointSystemMeasure P_SX κ_en κ_ch)).toReal := by
  rw [miObj]

end EntropyAndObjective

end Papers.arxiv_2208_05704
