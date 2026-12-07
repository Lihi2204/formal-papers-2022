module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
public import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Mutual Information Decoding Principle: Core Definitions and Criteria

Core definitions and decoding criteria from Section 2 of
*MIND: Maximum Mutual Information Based Neural Decoder* (`arXiv:2205.07061v2`), formalized in Lean
under standard Lean axioms: binary-to-symbol block encoders, codebooks, code rates, channel transfer
functions, causal discrete-time LTI additive convolution channels, pointwise mutual information,
self-information, a-posteriori information, and the equivalence of log-MAP decoding, minimum
a-posteriori information decoding, maximum pointwise mutual information decoding, and maximum
likelihood decoding under uniform priors.

## Main declarations & source correspondence (`MIND.tex`, `arXiv:2205.07061v2`)

* Section 2, block codes & rate:
  `Papers.arxiv_2205_07061.BlockEncoder`, `Papers.arxiv_2205_07061.BlockEncoder.codebook`,
  `Papers.arxiv_2205_07061.BlockEncoder.codebookFinset`,
  `Papers.arxiv_2205_07061.BlockEncoder.card_codebookFinset`,
  `Papers.arxiv_2205_07061.BlockEncoder.binaryCodebook`,
  `Papers.arxiv_2205_07061.logb_card_codebookFinset_eq`,
  `Papers.arxiv_2205_07061.logb_card_codebookFinset_div_eq_codeRate`,
  `Papers.arxiv_2205_07061.codeRate`.
* Section 2, channel transfer, induced kernel, and LTI convolution:
  `Papers.arxiv_2205_07061.ChannelTransfer`, `Papers.arxiv_2205_07061.ChannelTransfer.toKernel`,
  `Papers.arxiv_2205_07061.discreteConv`, `Papers.arxiv_2205_07061.discreteConv_comm`,
  `Papers.arxiv_2205_07061.discreteConv_unitImpulse`,
  `Papers.arxiv_2205_07061.ltiAdditiveChannel`,
  `Papers.arxiv_2205_07061.ltiAdditiveChannel_unitImpulse`.
* Section 2, Eqs. (1)–(3) & Bayes decoding equivalences:
  `Papers.arxiv_2205_07061.selfInfo`, `Papers.arxiv_2205_07061.posteriorInfo`,
  `Papers.arxiv_2205_07061.posteriorInfoFromJoint`,
  `Papers.arxiv_2205_07061.pointwiseMutualInfo`,
  `Papers.arxiv_2205_07061.pointwiseMutualInfo_eq_selfInfo_sub_posteriorInfo`,
  `Papers.arxiv_2205_07061.pointwiseMutualInfo_comm`,
  `Papers.arxiv_2205_07061.IsLogMAPDecoder`,
  `Papers.arxiv_2205_07061.IsMinPosteriorInfoDecoder`,
  `Papers.arxiv_2205_07061.isLogMAPDecoder_tfae`,
  `Papers.arxiv_2205_07061.isLogMAPDecoder_tfae_of_uniform`,
  `Papers.arxiv_2205_07061.exists_isLogMAPDecoder`.
* Section 6.1 & Section 6.3a, concrete encoders:
  `Papers.arxiv_2205_07061.fourPAMEncoder`,
  `Papers.arxiv_2205_07061.repetitionBlockEncoder`,
  `Papers.arxiv_2205_07061.codeRate_repetitionFive`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07061

/-! ### Block encoders, codebooks, and code rate -/

section BlockCodes

/-- A binary-to-symbol block encoder mapping `k`-bit messages `b : Fin k → ZMod 2` injectively
into `n`-symbol codewords `x : Fin n → α` (forming a codebook of size $M = 2^k$). -/
@[ext]
structure BlockEncoder (k n : ℕ) (α : Type*) where
  /-- Encoding map from `k`-bit binary messages to `n`-symbol codewords. -/
  encode : (Fin k → ZMod 2) → (Fin n → α)
  /-- Injectivity of the encoding map. -/
  injective : Function.Injective encode

namespace BlockEncoder

/-- Injectivity equivalence for `E.encode`. -/
@[simp, grind =]
theorem encode_inj {k n : ℕ} {α : Type*} (E : BlockEncoder k n α)
    {b₁ b₂ : Fin k → ZMod 2} :
    E.encode b₁ = E.encode b₂ ↔ b₁ = b₂ :=
  E.injective.eq_iff

/-- The codebook $\mathcal{A}_x \subseteq \alpha^n$ of `E` as the set range of `E.encode`. -/
def codebook {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) : Set (Fin n → α) :=
  Set.range E.encode

/-- Definitional unfolding of `BlockEncoder.codebook`. -/
theorem codebook_def {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) :
    E.codebook = Set.range E.encode :=
  rfl

/-- Membership characterization for `BlockEncoder.codebook`. -/
@[simp, grind =]
theorem mem_codebook_iff {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) (x : Fin n → α) :
    x ∈ E.codebook ↔ ∃ b : Fin k → ZMod 2, E.encode b = x :=
  Iff.rfl

/-- The finite codebook of `E` as a `Finset (Fin n → α)`. -/
def codebookFinset {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) [DecidableEq α] :
    Finset (Fin n → α) :=
  Finset.univ.image E.encode

/-- Definitional unfolding of `BlockEncoder.codebookFinset`. -/
theorem codebookFinset_def {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) [DecidableEq α] :
    E.codebookFinset = Finset.univ.image E.encode :=
  rfl

/-- Membership characterization for `BlockEncoder.codebookFinset`. -/
@[simp, grind =]
theorem mem_codebookFinset_iff {k n : ℕ} {α : Type*} (E : BlockEncoder k n α)
    [DecidableEq α] (x : Fin n → α) :
    x ∈ E.codebookFinset ↔ ∃ b : Fin k → ZMod 2, E.encode b = x := by
  simp [codebookFinset]

/-- Coercion of `E.codebookFinset` to `Set (Fin n → α)` equals `E.codebook`. -/
@[simp, grind =]
theorem coe_codebookFinset {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) [DecidableEq α] :
    (E.codebookFinset : Set (Fin n → α)) = E.codebook := by
  ext x
  simp

/-- The cardinality of the codebook of a `k`-bit block encoder equals $M = 2^k$. -/
theorem card_codebookFinset {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) [DecidableEq α] :
    E.codebookFinset.card = 2 ^ k := by
  rw [codebookFinset_def, Finset.card_image_of_injective Finset.univ E.injective,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Canonical equivalence between message indices `Fin (2 ^ k)` and `k`-bit binary vectors
`Fin k → ZMod 2`. -/
noncomputable def binaryMessageEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin k → ZMod 2) = 2 ^ k)).symm

/-- Indexed codebook `Fin (2 ^ k) → (Fin n → α)` induced by a binary-to-symbol
`BlockEncoder k n α` via `binaryMessageEquiv k`, compatible with `InformationTheory.IsMLDecoder`
and `InformationTheory.avgDecoderErrProb`. -/
noncomputable def binaryCodebook {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) :
    Fin (2 ^ k) → (Fin n → α) :=
  E.encode ∘ binaryMessageEquiv k

/-- Definitional unfolding of `BlockEncoder.binaryCodebook`. -/
theorem binaryCodebook_def {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) :
    E.binaryCodebook = E.encode ∘ binaryMessageEquiv k :=
  rfl

/-- Pointwise evaluation of `BlockEncoder.binaryCodebook`. -/
@[simp]
theorem binaryCodebook_apply {k n : ℕ} {α : Type*} (E : BlockEncoder k n α)
    (m : Fin (2 ^ k)) :
    E.binaryCodebook m = E.encode (binaryMessageEquiv k m) :=
  rfl

/-- Injectivity of `BlockEncoder.binaryCodebook`. -/
theorem binaryCodebook_injective {k n : ℕ} {α : Type*} (E : BlockEncoder k n α) :
    Function.Injective E.binaryCodebook :=
  E.injective.comp (binaryMessageEquiv k).injective

/-- Any ML decoder for `E.binaryCodebook` achieves average decoding error probability at most
`InformationTheory.avgMlErrProb W E.binaryCodebook`. -/
theorem avgDecoderErrProb_binaryCodebook_le_avgMlErrProb {k n : ℕ} {α Y : Type*}
    [Fintype Y] (E : BlockEncoder k n α) (W : (Fin n → α) → PMF Y) (g : Y → Fin (2 ^ k))
    (hg : InformationTheory.IsMLDecoder W E.binaryCodebook g) :
    InformationTheory.avgDecoderErrProb W E.binaryCodebook g ≤
      InformationTheory.avgMlErrProb W E.binaryCodebook :=
  hg.avgDecoderErrProb_le_avgMlErrProb

end BlockEncoder

/-- The code rate $R = k / n$ (in bits per channel use) of a `(k, n)` block code. -/
noncomputable def codeRate (k n : ℕ) : ℝ :=
  (k : ℝ) / (n : ℝ)

/-- Definitional unfolding of `codeRate`. -/
theorem codeRate_def : codeRate = fun (k n : ℕ) ↦ (k : ℝ) / (n : ℝ) :=
  rfl

/-- Pointwise evaluation of `codeRate`. -/
@[simp, grind =]
theorem codeRate_apply (k n : ℕ) : codeRate k n = (k : ℝ) / (n : ℝ) :=
  rfl

/-- The base-2 logarithm of the codebook cardinality equals `k`. -/
theorem logb_card_codebookFinset_eq {k n : ℕ} {α : Type*}
    (E : BlockEncoder k n α) [DecidableEq α] :
    Real.logb 2 E.codebookFinset.card = k := by
  rw [E.card_codebookFinset, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  simp

/-- Dividing the base-2 logarithm of the codebook cardinality by the blocklength `n > 0`
recovers the code rate $R = \frac{1}{n}\log_2 |\mathcal{A}_x| = k / n$. -/
theorem logb_card_codebookFinset_div_eq_codeRate {k n : ℕ} {α : Type*}
    (E : BlockEncoder k n α) [DecidableEq α] (hn : 0 < n) :
    Real.logb 2 E.codebookFinset.card / n = codeRate k n := by
  rw [codeRate_apply, div_eq_div_iff (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hn.ne'),
    logb_card_codebookFinset_eq]

private lemma zmod_two_val_eq_zero_or_one (x : ZMod 2) : x.val = 0 ∨ x.val = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  omega

/-- Concrete 4-PAM constellation encoder mapping `2`-bit messages to `1`-symbol real codewords in
`{-3, -1, 1, 3}` via `(1 - 2 * (b 0).val) * (1 + 2 * (b 1).val)`. -/
def fourPAMEncoder : BlockEncoder 2 1 ℝ where
  encode b _ := (1 - 2 * ((b 0).val : ℝ)) * (1 + 2 * ((b 1).val : ℝ))
  injective := by
    intro b₁ b₂ h
    have h0 : (1 - 2 * ((b₁ 0).val : ℝ)) * (1 + 2 * ((b₁ 1).val : ℝ)) =
        (1 - 2 * ((b₂ 0).val : ℝ)) * (1 + 2 * ((b₂ 1).val : ℝ)) :=
      congrFun h 0
    rcases zmod_two_val_eq_zero_or_one (b₁ 0) with hu₁ | hu₁ <;>
      rcases zmod_two_val_eq_zero_or_one (b₂ 0) with hu₂ | hu₂ <;>
      rcases zmod_two_val_eq_zero_or_one (b₁ 1) with hv₁ | hv₁ <;>
      rcases zmod_two_val_eq_zero_or_one (b₂ 1) with hv₂ | hv₂ <;>
      simp only [hu₁, hu₂, hv₁, hv₂, Nat.cast_zero, Nat.cast_one] at h0 <;>
      first
      | (norm_num at h0; done)
      | (ext i; fin_cases i
         · exact ZMod.val_injective 2 (hu₁.trans hu₂.symm)
         · exact ZMod.val_injective 2 (hv₁.trans hv₂.symm))

/-- Injectivity of `fourPAMEncoder.encode`. -/
theorem fourPAMEncoder_injective : Function.Injective fourPAMEncoder.encode :=
  fourPAMEncoder.injective

/-- Definitional unfolding of `fourPAMEncoder`. -/
theorem fourPAMEncoder_def :
    fourPAMEncoder =
      ⟨fun b _ ↦ (1 - 2 * ((b 0).val : ℝ)) * (1 + 2 * ((b 1).val : ℝ)),
        fourPAMEncoder_injective⟩ :=
  rfl

/-- Pointwise evaluation of `fourPAMEncoder.encode`. -/
@[simp, grind =]
theorem fourPAMEncoder_apply (b : Fin 2 → ZMod 2) (i : Fin 1) :
    fourPAMEncoder.encode b i = (1 - 2 * ((b 0).val : ℝ)) * (1 + 2 * ((b 1).val : ℝ)) :=
  rfl

/-- The symbol-level range of `fourPAMEncoder` is the 4-PAM constellation `{-3, -1, 1, 3}`. -/
theorem fourPAMEncoder_symbol_range :
    Set.range (fun b : Fin 2 → ZMod 2 ↦ fourPAMEncoder.encode b 0) =
      ({-3, -1, 1, 3} : Set ℝ) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, fourPAMEncoder_apply]
  constructor
  · rintro ⟨b, rfl⟩
    rcases zmod_two_val_eq_zero_or_one (b 0) with h1 | h1 <;>
      rcases zmod_two_val_eq_zero_or_one (b 1) with h2 | h2 <;>
      simp [h1, h2] <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨fun _ ↦ 1, ?_⟩
      simp only [ZMod.val_one, Nat.cast_one]; norm_num
    · refine ⟨![1, 0], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_one, ZMod.val_zero,
        Nat.cast_one, Nat.cast_zero]; norm_num
    · refine ⟨fun _ ↦ 0, ?_⟩
      simp only [ZMod.val_zero, Nat.cast_zero]; norm_num
    · refine ⟨![0, 1], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_one, ZMod.val_zero,
        Nat.cast_one, Nat.cast_zero]; norm_num

/-- The range of `fourPAMEncoder.encode` in `Fin 1 → ℝ` consists of the four constant vectors
with entries in `{-3, -1, 1, 3}`. -/
theorem fourPAMEncoder_range :
    Set.range fourPAMEncoder.encode =
      ({fun _ ↦ -3, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 3} : Set (Fin 1 → ℝ)) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    have hmem : fourPAMEncoder.encode b 0 ∈ ({-3, -1, 1, 3} : Set ℝ) :=
      fourPAMEncoder_symbol_range ▸ ⟨b, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h
    · left; ext i; fin_cases i; exact h
    · right; left; ext i; fin_cases i; exact h
    · right; right; left; ext i; fin_cases i; exact h
    · right; right; right; ext i; fin_cases i; exact h
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨fun _ ↦ 1, ?_⟩
      ext i; fin_cases i; simp only [fourPAMEncoder_apply, ZMod.val_one, Nat.cast_one]; norm_num
    · refine ⟨![1, 0], ?_⟩
      ext i; fin_cases i
      simp only [fourPAMEncoder_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_one,
        ZMod.val_zero, Nat.cast_one, Nat.cast_zero]
      norm_num
    · refine ⟨fun _ ↦ 0, ?_⟩
      ext i; fin_cases i; simp only [fourPAMEncoder_apply, ZMod.val_zero, Nat.cast_zero]; norm_num
    · refine ⟨![0, 1], ?_⟩
      ext i; fin_cases i
      simp only [fourPAMEncoder_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_one,
        ZMod.val_zero, Nat.cast_one, Nat.cast_zero]
      norm_num

/-- Binary repetition block encoder of length `n > 0`, repeating the single input bit `b 0`
across all `n` coordinates. -/
def repetitionBlockEncoder (n : ℕ) (hn : 0 < n) : BlockEncoder 1 n (ZMod 2) where
  encode b _ := b 0
  injective b₁ b₂ h := funext fun i ↦ by fin_cases i; exact congrFun h ⟨0, hn⟩

/-- Injectivity of `(repetitionBlockEncoder n hn).encode`. -/
theorem repetitionBlockEncoder_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (repetitionBlockEncoder n hn).encode :=
  (repetitionBlockEncoder n hn).injective

/-- Definitional unfolding of `repetitionBlockEncoder`. -/
theorem repetitionBlockEncoder_def (n : ℕ) (hn : 0 < n) :
    repetitionBlockEncoder n hn =
      ⟨fun b _ ↦ b 0, repetitionBlockEncoder_injective n hn⟩ :=
  rfl

/-- Pointwise evaluation of `(repetitionBlockEncoder n hn).encode`. -/
@[simp, grind =]
theorem repetitionBlockEncoder_apply (n : ℕ) (hn : 0 < n) (b : Fin 1 → ZMod 2) (i : Fin n) :
    (repetitionBlockEncoder n hn).encode b i = b 0 :=
  rfl

/-- The length-`5` binary repetition code has code rate `1 / 5`. -/
theorem codeRate_repetitionFive : codeRate 1 5 = 1 / 5 := by
  simp

end BlockCodes

/-! ### Channel transfer model and LTI additive convolution channel -/

section ChannelModel

/-- General channel transfer function `y = H(x, h, n)` mapping transmitted codeword `x : X`,
internal channel state `h : H`, and noise `n : N` to received signal `y : Y`. -/
def ChannelTransfer (X H N Y : Type*) : Type _ :=
  X → H → N → Y

/-- Definitional unfolding of `ChannelTransfer`. -/
theorem channelTransfer_def (X H N Y : Type*) :
    ChannelTransfer X H N Y = (X → H → N → Y) :=
  rfl

/-- Pointwise evaluation of a `ChannelTransfer` map cast along `channelTransfer_def`. -/
theorem channelTransfer_apply {X H N Y : Type*} (f : ChannelTransfer X H N Y)
    (x : X) (h : H) (n : N) :
    (cast (channelTransfer_def X H N Y) f) x h n = f x h n :=
  rfl

/-- Stochastic channel kernel `ProbabilityTheory.Kernel X Y` induced by a jointly measurable
channel transfer function `y = H(x, h, n)` and s-finite joint state-noise measure `P_HN` on
`H × N`. -/
noncomputable def ChannelTransfer.toKernel {X H N Y : Type*}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace N] [MeasurableSpace Y]
    (f : ChannelTransfer X H N Y)
    (hf : Measurable (Function.uncurry fun x (hn : H × N) ↦ f x hn.1 hn.2))
    (P_HN : MeasureTheory.Measure (H × N)) [MeasureTheory.SFinite P_HN] :
    ProbabilityTheory.Kernel X Y where
  toFun x := P_HN.map (fun hn : H × N ↦ f x hn.1 hn.2)
  measurable' := TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hf

/-- Definitional unfolding of `ChannelTransfer.toKernel`. -/
theorem ChannelTransfer.toKernel_def {X H N Y : Type*}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace N] [MeasurableSpace Y]
    (f : ChannelTransfer X H N Y)
    (hf : Measurable (Function.uncurry fun x (hn : H × N) ↦ f x hn.1 hn.2))
    (P_HN : MeasureTheory.Measure (H × N)) [MeasureTheory.SFinite P_HN] :
    f.toKernel hf P_HN =
      ⟨fun x ↦ P_HN.map (fun hn : H × N ↦ f x hn.1 hn.2),
        TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry hf⟩ :=
  rfl

/-- Pointwise evaluation of `ChannelTransfer.toKernel` pushes `P_HN` forward along
`(h, n) ↦ f x h n`. -/
@[simp, grind =]
theorem ChannelTransfer.toKernel_apply {X H N Y : Type*}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace N] [MeasurableSpace Y]
    (f : ChannelTransfer X H N Y)
    (hf : Measurable (Function.uncurry fun x (hn : H × N) ↦ f x hn.1 hn.2))
    (P_HN : MeasureTheory.Measure (H × N)) [MeasureTheory.SFinite P_HN] (x : X) :
    f.toKernel hf P_HN x = P_HN.map (fun hn : H × N ↦ f x hn.1 hn.2) :=
  rfl

/-- When `P_HN` is a probability measure, `f.toKernel hf P_HN` is a Markov kernel. -/
instance instIsMarkovKernelChannelTransferToKernel {X H N Y : Type*}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace N] [MeasurableSpace Y]
    (f : ChannelTransfer X H N Y)
    (hf : Measurable (Function.uncurry fun x (hn : H × N) ↦ f x hn.1 hn.2))
    (P_HN : MeasureTheory.Measure (H × N)) [MeasureTheory.IsProbabilityMeasure P_HN] :
    ProbabilityTheory.IsMarkovKernel (f.toKernel hf P_HN) where
  isProbabilityMeasure x := ⟨by
    rw [ChannelTransfer.toKernel_apply,
      MeasureTheory.Measure.map_apply hf.of_uncurry_left MeasurableSet.univ,
      Set.preimage_univ, MeasureTheory.measure_univ]⟩

/-- Causal discrete-time linear convolution $(\mathbf{h} * \mathbf{x})_i =
\sum_{j \le i} h_{i - j} x_j$ on length-`n` vectors over a semiring `R`. -/
def discreteConv {R : Type*} [Semiring R] {n : ℕ} (h x : Fin n → R) : Fin n → R :=
  fun i ↦ ∑ j : Fin n,
    if j ≤ i then
      h ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.isLt⟩ * x j
    else 0

/-- Definitional unfolding of `discreteConv`. -/
theorem discreteConv_def {R : Type*} [Semiring R] {n : ℕ} (h x : Fin n → R) :
    discreteConv h x = fun i ↦ ∑ j : Fin n,
      if j ≤ i then
        h ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.isLt⟩ * x j
      else 0 :=
  rfl

/-- Pointwise evaluation of `discreteConv`. -/
@[simp, grind =]
theorem discreteConv_apply {R : Type*} [Semiring R] {n : ℕ} (h x : Fin n → R) (i : Fin n) :
    discreteConv h x i = ∑ j : Fin n,
      if j ≤ i then
        h ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.isLt⟩ * x j
      else 0 :=
  rfl

/-- Convolution with the unit impulse ($h_0 = 1$ and $h_k = 0$ for $k > 0$) is the identity. -/
theorem discreteConv_unitImpulse {R : Type*} [Semiring R] {n : ℕ}
    (h x : Fin n → R) (h0 : ∀ hn : 0 < n, h ⟨0, hn⟩ = 1)
    (hk : ∀ k : Fin n, 0 < k.1 → h k = 0) :
    discreteConv h x = x := by
  ext i
  rw [discreteConv_apply, Finset.sum_eq_single i]
  · rw [ite_eq_left le_rfl]
    have hi0 : (⟨i.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 i.1) i.isLt⟩ : Fin n) =
        ⟨0, i.pos⟩ := by
      ext
      exact Nat.sub_self i.1
    rw [hi0, h0 i.pos, one_mul]
  · intro j _ hji_ne
    split_ifs with hji
    · have hjlt : j.1 < i.1 := lt_of_le_of_ne hji (Fin.val_ne_iff.mpr hji_ne)
      rw [hk _ (Nat.sub_pos_of_lt hjlt), zero_mul]
    · rfl
  · intro hi_mem
    exact False.elim (hi_mem (Finset.mem_univ i))

/-- Commutativity of causal discrete-time linear convolution over a commutative semiring:
`h * x = x * h`. -/
theorem discreteConv_comm {R : Type*} [CommSemiring R] {n : ℕ} (h x : Fin n → R) :
    discreteConv h x = discreteConv x h := by
  ext i
  simp only [discreteConv_apply, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : Fin n) _ ↦
    ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.isLt⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le i.1 j.1⟩) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁.1 ≤ i.1 := (Finset.mem_filter.mp hj₁).2
    have h2 : j₂.1 ≤ i.1 := (Finset.mem_filter.mp hj₂).2
    have hval : i.1 - j₁.1 = i.1 - j₂.1 := congrArg Fin.val heq
    ext; omega
  · intro k hk
    have hk' : k.1 ≤ i.1 := (Finset.mem_filter.mp hk).2
    refine ⟨⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 k.1) i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le i.1 k.1⟩, ?_⟩
    ext; dsimp; omega
  · intro j hj
    have hj' : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
    have hidx : (⟨i.1 - (i.1 - j.1),
        Nat.lt_of_le_of_lt (Nat.sub_le i.1 (i.1 - j.1)) i.isLt⟩ : Fin n) = j := by
      ext; dsimp; omega
    rw [hidx, mul_comm]

/-- Discrete-time linear time-invariant (LTI) additive noise channel
$\mathbf{y} = \mathbf{h} * \mathbf{x} + \mathbf{n}$. -/
def ltiAdditiveChannel {R : Type*} [Semiring R] {n : ℕ} (h x noise : Fin n → R) : Fin n → R :=
  discreteConv h x + noise

/-- Definitional unfolding of `ltiAdditiveChannel`. -/
theorem ltiAdditiveChannel_def {R : Type*} [Semiring R] {n : ℕ} (h x noise : Fin n → R) :
    ltiAdditiveChannel h x noise = discreteConv h x + noise :=
  rfl

/-- Pointwise evaluation of `ltiAdditiveChannel`. -/
@[simp, grind =]
theorem ltiAdditiveChannel_apply {R : Type*} [Semiring R] {n : ℕ}
    (h x noise : Fin n → R) (i : Fin n) :
    ltiAdditiveChannel h x noise i = discreteConv h x i + noise i :=
  rfl

/-- When the channel impulse response `h` is the unit impulse ($h_0 = 1$ and $h_k = 0$ for
$k > 0$), `ltiAdditiveChannel h x noise` reduces to the memoryless additive channel
`x + noise`. -/
theorem ltiAdditiveChannel_unitImpulse {R : Type*} [Semiring R] {n : ℕ}
    (h x noise : Fin n → R) (h0 : ∀ hn : 0 < n, h ⟨0, hn⟩ = 1)
    (hk : ∀ k : Fin n, 0 < k.1 → h k = 0) :
    ltiAdditiveChannel h x noise = x + noise := by
  rw [ltiAdditiveChannel_def, discreteConv_unitImpulse h x h0 hk]

/-- Unit-impulse specialization of `ltiAdditiveChannel` for `[NeZero n]`. -/
theorem ltiAdditiveChannel_unitImpulse_of_neZero {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (h x noise : Fin n → R) (h0 : h 0 = 1) (hk : ∀ k : Fin n, k ≠ 0 → h k = 0) :
    ltiAdditiveChannel h x noise = x + noise :=
  ltiAdditiveChannel_unitImpulse h x noise (fun _ ↦ h0)
    (fun k hkpos ↦ hk k (Fin.ne_of_val_ne (Nat.ne_of_gt hkpos)))

end ChannelModel

/-! ### Self-information, a-posteriori information, and pointwise mutual information -/

section InformationQuantities

/-- Self-information $i(\mathbf{x}) = -\log_2 p_X(\mathbf{x})$ of transmitted codeword `x`. -/
noncomputable def selfInfo {α : Type*} (pX : α → ℝ) (x : α) : ℝ :=
  -Real.logb 2 (pX x)

/-- Definitional unfolding of `selfInfo`. -/
theorem selfInfo_def {α : Type*} (pX : α → ℝ) :
    selfInfo pX = fun x ↦ -Real.logb 2 (pX x) :=
  rfl

/-- Pointwise evaluation of `selfInfo`. -/
@[simp, grind =]
theorem selfInfo_apply {α : Type*} (pX : α → ℝ) (x : α) :
    selfInfo pX x = -Real.logb 2 (pX x) :=
  rfl

/-- A-posteriori information
$i(\mathbf{x} \mid \mathbf{y}) = -\log_2 p_{X|Y}(\mathbf{x} \mid \mathbf{y})$
(residual uncertainty observing `y`). -/
noncomputable def posteriorInfo {α β : Type*} (pXgivenY : α → β → ℝ) (x : α) (y : β) : ℝ :=
  -Real.logb 2 (pXgivenY x y)

/-- Definitional unfolding of `posteriorInfo`. -/
theorem posteriorInfo_def {α β : Type*} (pXgivenY : α → β → ℝ) :
    posteriorInfo pXgivenY = fun x y ↦ -Real.logb 2 (pXgivenY x y) :=
  rfl

/-- Pointwise evaluation of `posteriorInfo`. -/
@[simp, grind =]
theorem posteriorInfo_apply {α β : Type*} (pXgivenY : α → β → ℝ) (x : α) (y : β) :
    posteriorInfo pXgivenY x y = -Real.logb 2 (pXgivenY x y) :=
  rfl

/-- A-posteriori information expressed from joint and output densities as
$-\log_2 (p_{XY}(\mathbf{x}, \mathbf{y}) / p_Y(\mathbf{y}))$. -/
noncomputable def posteriorInfoFromJoint {α β : Type*}
    (pXY : α → β → ℝ) (pY : β → ℝ) (x : α) (y : β) : ℝ :=
  -Real.logb 2 (pXY x y / pY y)

/-- Definitional unfolding of `posteriorInfoFromJoint`. -/
theorem posteriorInfoFromJoint_def {α β : Type*} (pXY : α → β → ℝ) (pY : β → ℝ) :
    posteriorInfoFromJoint pXY pY = fun x y ↦ -Real.logb 2 (pXY x y / pY y) :=
  rfl

/-- Pointwise evaluation of `posteriorInfoFromJoint`. -/
@[simp, grind =]
theorem posteriorInfoFromJoint_apply {α β : Type*}
    (pXY : α → β → ℝ) (pY : β → ℝ) (x : α) (y : β) :
    posteriorInfoFromJoint pXY pY x y = -Real.logb 2 (pXY x y / pY y) :=
  rfl

/-- Pointwise mutual information
$i(\mathbf{x}; \mathbf{y}) =
\log_2 \frac{p_{XY}(\mathbf{x}, \mathbf{y})}{p_X(\mathbf{x}) p_Y(\mathbf{y})}$. -/
noncomputable def pointwiseMutualInfo {α β : Type*}
    (pXY : α → β → ℝ) (pX : α → ℝ) (pY : β → ℝ) (x : α) (y : β) : ℝ :=
  Real.logb 2 (pXY x y / (pX x * pY y))

/-- Definitional unfolding of `pointwiseMutualInfo`. -/
theorem pointwiseMutualInfo_def {α β : Type*}
    (pXY : α → β → ℝ) (pX : α → ℝ) (pY : β → ℝ) :
    pointwiseMutualInfo pXY pX pY = fun x y ↦ Real.logb 2 (pXY x y / (pX x * pY y)) :=
  rfl

/-- Pointwise evaluation of `pointwiseMutualInfo`. -/
@[simp, grind =]
theorem pointwiseMutualInfo_apply {α β : Type*}
    (pXY : α → β → ℝ) (pX : α → ℝ) (pY : β → ℝ) (x : α) (y : β) :
    pointwiseMutualInfo pXY pX pY x y = Real.logb 2 (pXY x y / (pX x * pY y)) :=
  rfl

/-- Equivalence between conditional-density and joint-ratio forms of a-posteriori information. -/
theorem posteriorInfo_eq_fromJoint {α β : Type*} {pXgivenY pXY : α → β → ℝ} {pY : β → ℝ}
    {x : α} {y : β} (h : pXgivenY x y = pXY x y / pY y) :
    posteriorInfo pXgivenY x y = posteriorInfoFromJoint pXY pY x y := by
  rw [posteriorInfo_apply, posteriorInfoFromJoint_apply, h]

/-- Bayes rule for the a-posteriori probability
$p_{X|Y}(\mathbf{x} \mid \mathbf{y}) =
p_{Y|X}(\mathbf{y} \mid \mathbf{x}) p_X(\mathbf{x}) / p_Y(\mathbf{y})$. -/
theorem bayesPosterior_eq {α β : Type*} {pXgivenY pXY : α → β → ℝ} {pYgivenX : β → α → ℝ}
    {pX : α → ℝ} {pY : β → ℝ} {x : α} {y : β}
    (hcond : pXgivenY x y * pY y = pXY x y)
    (hjoint : pXY x y = pYgivenX y x * pX x)
    (hpY : pY y ≠ 0) :
    pXgivenY x y = pYgivenX y x * pX x / pY y :=
  eq_div_of_mul_eq hpY (hcond.trans hjoint)

/-- Bayes formula for the a-posteriori information:
$i(\mathbf{x} \mid \mathbf{y}) =
-\log_2 (p_{Y|X}(\mathbf{y} \mid \mathbf{x}) p_X(\mathbf{x}) / p_Y(\mathbf{y}))$. -/
theorem posteriorInfo_eq_bayes {α β : Type*} {pXgivenY pXY : α → β → ℝ} {pYgivenX : β → α → ℝ}
    {pX : α → ℝ} {pY : β → ℝ} {x : α} {y : β}
    (hcond : pXgivenY x y * pY y = pXY x y)
    (hjoint : pXY x y = pYgivenX y x * pX x)
    (hpY : pY y ≠ 0) :
    posteriorInfo pXgivenY x y = -Real.logb 2 (pYgivenX y x * pX x / pY y) := by
  rw [posteriorInfo_apply, bayesPosterior_eq hcond hjoint hpY]

/-- Fundamental identity $i(\mathbf{x}; \mathbf{y}) = i(\mathbf{x}) - i(\mathbf{x} \mid \mathbf{y})$
relating pointwise mutual information, self-information, and a-posteriori information. -/
theorem pointwiseMutualInfo_eq_selfInfo_sub_posteriorInfo {α β : Type*}
    {pXY pXgivenY : α → β → ℝ} {pX : α → ℝ} {pY : β → ℝ} {x : α} {y : β}
    (hpX : 0 < pX x) (hpY : 0 < pY y) (hpXY : 0 < pXY x y)
    (hcond : pXgivenY x y = pXY x y / pY y) :
    pointwiseMutualInfo pXY pX pY x y = selfInfo pX x - posteriorInfo pXgivenY x y := by
  rw [pointwiseMutualInfo_apply, selfInfo_apply, posteriorInfo_apply, hcond,
    Real.logb_div hpXY.ne' (mul_pos hpX hpY).ne',
    Real.logb_mul hpX.ne' hpY.ne',
    Real.logb_div hpXY.ne' hpY.ne']
  ring

/-- Symmetry of pointwise mutual information:
$i(\mathbf{y}; \mathbf{x}) = i(\mathbf{x}; \mathbf{y})$
whenever $p_{YX}(\mathbf{y}, \mathbf{x}) = p_{XY}(\mathbf{x}, \mathbf{y})$. -/
theorem pointwiseMutualInfo_comm {α β : Type*}
    {pXY : α → β → ℝ} {pYX : β → α → ℝ} {pX : α → ℝ} {pY : β → ℝ} {x : α} {y : β}
    (h : pYX y x = pXY x y) :
    pointwiseMutualInfo pYX pY pX y x = pointwiseMutualInfo pXY pX pY x y := by
  rw [pointwiseMutualInfo_apply, pointwiseMutualInfo_apply, h, mul_comm (pY y) (pX x)]

end InformationQuantities

/-! ### Decoding criteria and equivalence under uniform priors -/

section DecodingCriteria

/-- A decoder `g : β → Fin M` is a **MAP decoder** for conditional density `pXgivenY` and
codebook `c : Fin M → α` if for every received signal `y` and every message index `m`,
`pXgivenY (c m) y ≤ pXgivenY (c (g y)) y`. -/
def IsLogMAPDecoder {α β : Type*} {M : ℕ} (pXgivenY : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) : Prop :=
  ∀ (y : β) (m : Fin M), pXgivenY (c m) y ≤ pXgivenY (c (g y)) y

/-- Definitional unfolding of `IsLogMAPDecoder`. -/
theorem isLogMAPDecoder_def {α β : Type*} {M : ℕ} (pXgivenY : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) :
    IsLogMAPDecoder pXgivenY c g =
      ∀ (y : β) (m : Fin M), pXgivenY (c m) y ≤ pXgivenY (c (g y)) y :=
  rfl

/-- Pointwise characterization of `IsLogMAPDecoder`. -/
@[simp, grind =]
theorem isLogMAPDecoder_iff {α β : Type*} {M : ℕ} (pXgivenY : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) :
    IsLogMAPDecoder pXgivenY c g ↔
      ∀ (y : β) (m : Fin M), pXgivenY (c m) y ≤ pXgivenY (c (g y)) y :=
  Iff.rfl

/-- A decoder `g : β → Fin M` is a **minimum a-posteriori information decoder** for `iPost` and
codebook `c : Fin M → α` if for every received signal `y` and every message index `m`,
`iPost (c (g y)) y ≤ iPost (c m) y`. -/
def IsMinPosteriorInfoDecoder {α β : Type*} {M : ℕ} (iPost : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) : Prop :=
  ∀ (y : β) (m : Fin M), iPost (c (g y)) y ≤ iPost (c m) y

/-- Definitional unfolding of `IsMinPosteriorInfoDecoder`. -/
theorem isMinPosteriorInfoDecoder_def {α β : Type*} {M : ℕ} (iPost : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) :
    IsMinPosteriorInfoDecoder iPost c g =
      ∀ (y : β) (m : Fin M), iPost (c (g y)) y ≤ iPost (c m) y :=
  rfl

/-- Pointwise characterization of `IsMinPosteriorInfoDecoder`. -/
@[simp, grind =]
theorem isMinPosteriorInfoDecoder_iff {α β : Type*} {M : ℕ} (iPost : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) :
    IsMinPosteriorInfoDecoder iPost c g ↔
      ∀ (y : β) (m : Fin M), iPost (c (g y)) y ≤ iPost (c m) y :=
  Iff.rfl

/-- A decoder `g : β → Fin M` is a **maximum log-posterior decoder** if for every received signal
`y` and every message index `m`,
`Real.logb 2 (pXgivenY (c m) y) ≤ Real.logb 2 (pXgivenY (c (g y)) y)`. -/
def IsMaxLogPosteriorDecoder {α β : Type*} {M : ℕ} (pXgivenY : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) : Prop :=
  ∀ (y : β) (m : Fin M), Real.logb 2 (pXgivenY (c m) y) ≤ Real.logb 2 (pXgivenY (c (g y)) y)

/-- Definitional unfolding of `IsMaxLogPosteriorDecoder`. -/
theorem isMaxLogPosteriorDecoder_def {α β : Type*} {M : ℕ} (pXgivenY : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) :
    IsMaxLogPosteriorDecoder pXgivenY c g =
      ∀ (y : β) (m : Fin M),
        Real.logb 2 (pXgivenY (c m) y) ≤ Real.logb 2 (pXgivenY (c (g y)) y) :=
  rfl

/-- Pointwise characterization of `IsMaxLogPosteriorDecoder`. -/
@[simp, grind =]
theorem isMaxLogPosteriorDecoder_iff {α β : Type*} {M : ℕ} (pXgivenY : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) :
    IsMaxLogPosteriorDecoder pXgivenY c g ↔
      ∀ (y : β) (m : Fin M),
        Real.logb 2 (pXgivenY (c m) y) ≤ Real.logb 2 (pXgivenY (c (g y)) y) :=
  Iff.rfl

private lemma logb_two_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb 2 x ≤ Real.logb 2 y ↔ x ≤ y :=
  ⟨fun h ↦ le_of_not_gt fun hyx ↦ (Real.logb_lt_logb one_lt_two hy hyx).not_ge h,
    Real.logb_le_logb_of_le one_lt_two hx⟩

/-- Equivalence of minimizing a-posteriori information $i(\mathbf{x} \mid \mathbf{y})$,
maximizing $\log_2 p_{X|Y}(\mathbf{x} \mid \mathbf{y})$, and maximizing
$p_{X|Y}(\mathbf{x} \mid \mathbf{y})$ whenever $p_{X|Y}(c_m, y) > 0$. -/
theorem isLogMAPDecoder_tfae {α β : Type*} {M : ℕ} (pXgivenY : α → β → ℝ)
    (c : Fin M → α) (g : β → Fin M) (hpos : ∀ (y : β) (m : Fin M), 0 < pXgivenY (c m) y) :
    List.TFAE
      [IsMinPosteriorInfoDecoder (posteriorInfo pXgivenY) c g,
       IsMaxLogPosteriorDecoder pXgivenY c g,
       IsLogMAPDecoder pXgivenY c g] := by
  tfae_have 1 ↔ 2 := by
    simp only [isMinPosteriorInfoDecoder_iff, posteriorInfo_apply, isMaxLogPosteriorDecoder_iff,
      neg_le_neg_iff]
  tfae_have 2 ↔ 3 := by
    simp only [isMaxLogPosteriorDecoder_iff, isLogMAPDecoder_iff]
    refine forall₂_congr fun y m ↦ ?_
    exact logb_two_le_iff (hpos y m) (hpos y (g y))
  tfae_finish

/-- Direct equivalence between `IsLogMAPDecoder` and
`IsMinPosteriorInfoDecoder (posteriorInfo pXgivenY)` when `pXgivenY (c m) y > 0`. -/
theorem isLogMAPDecoder_iff_isMinPosteriorInfoDecoder {α β : Type*} {M : ℕ}
    (pXgivenY : α → β → ℝ) (c : Fin M → α) (g : β → Fin M)
    (hpos : ∀ (y : β) (m : Fin M), 0 < pXgivenY (c m) y) :
    IsLogMAPDecoder pXgivenY c g ↔ IsMinPosteriorInfoDecoder (posteriorInfo pXgivenY) c g :=
  (isLogMAPDecoder_tfae pXgivenY c g hpos).out 3 1

/-- Four-way equivalence under Bayes rule and a uniform codeword prior $p_X(c_m) = p_0 > 0$:
minimizing $i(c_m \mid y)$, maximizing $i(y; c_m)$, log-MAP decoding, and maximum-likelihood
decoding `InformationTheory.IsMLDecoder W c g` all coincide. -/
theorem isLogMAPDecoder_tfae_of_uniform {α β : Type*} {M : ℕ}
    (W : α → PMF β) (c : Fin M → α) (g : β → Fin M)
    (pXgivenY pXY : α → β → ℝ) (pYX : β → α → ℝ) (pX : α → ℝ) (pY : β → ℝ) (p₀ : ℝ)
    (hp₀ : 0 < p₀) (hunif : ∀ m : Fin M, pX (c m) = p₀)
    (hpY : ∀ y : β, 0 < pY y)
    (hWpos : ∀ (y : β) (m : Fin M), 0 < (W (c m) y).toReal)
    (hjoint : ∀ (y : β) (m : Fin M), pXY (c m) y = (W (c m) y).toReal * pX (c m))
    (hcomm : ∀ (y : β) (m : Fin M), pYX y (c m) = pXY (c m) y)
    (hbayes : ∀ (y : β) (m : Fin M), pXgivenY (c m) y = pXY (c m) y / pY y) :
    List.TFAE
      [IsMinPosteriorInfoDecoder (posteriorInfo pXgivenY) c g,
       ∀ (y : β) (m : Fin M),
         pointwiseMutualInfo pYX pY pX y (c m) ≤ pointwiseMutualInfo pYX pY pX y (c (g y)),
       IsLogMAPDecoder pXgivenY c g,
       InformationTheory.IsMLDecoder W c g] := by
  have hposPost : ∀ (y : β) (m : Fin M), 0 < pXgivenY (c m) y := fun y m ↦ by
    rw [hbayes y m, hjoint y m, hunif m]
    exact div_pos (mul_pos (hWpos y m) hp₀) (hpY y)
  tfae_have 1 ↔ 3 := (isLogMAPDecoder_iff_isMinPosteriorInfoDecoder pXgivenY c g hposPost).symm
  tfae_have 3 ↔ 4 := by
    simp only [isLogMAPDecoder_iff, InformationTheory.isMLDecoder_iff]
    refine forall₂_congr fun y m ↦ ?_
    rw [hbayes y m, hbayes y (g y), hjoint y m, hjoint y (g y), hunif m, hunif (g y),
      div_le_div_iff_of_pos_right (hpY y), mul_le_mul_iff_left₀ hp₀]
    exact ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  tfae_have 2 ↔ 4 := by
    simp only [pointwiseMutualInfo_apply, InformationTheory.isMLDecoder_iff]
    refine forall₂_congr fun y m ↦ ?_
    have hpmi : ∀ k : Fin M,
        pYX y (c k) / (pY y * pX (c k)) = (W (c k) y).toReal / pY y := fun k ↦ by
      rw [hcomm y k, hjoint y k, hunif k, mul_div_mul_right _ _ hp₀.ne']
    rw [hpmi m, hpmi (g y),
      logb_two_le_iff (div_pos (hWpos y m) (hpY y)) (div_pos (hWpos y (g y)) (hpY y)),
      div_le_div_iff_of_pos_right (hpY y)]
    exact ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  tfae_finish

/-- Under Bayes rule and a uniform codeword prior $p_X(c_m) = p_0 > 0$, minimizing a-posteriori
information $i(c_m \mid y)$ is equivalent to maximizing pointwise mutual information
$i(y; c_m)$ and equivalent to maximum-likelihood decoding `InformationTheory.IsMLDecoder W c g`. -/
theorem isLogMAPDecoder_iff_isMaxPointwiseMutualInfo_of_uniform {α β : Type*} {M : ℕ}
    (W : α → PMF β) (c : Fin M → α) (g : β → Fin M)
    (pXgivenY pXY : α → β → ℝ) (pYX : β → α → ℝ) (pX : α → ℝ) (pY : β → ℝ) (p₀ : ℝ)
    (hp₀ : 0 < p₀) (hunif : ∀ m : Fin M, pX (c m) = p₀)
    (hpY : ∀ y : β, 0 < pY y)
    (hWpos : ∀ (y : β) (m : Fin M), 0 < (W (c m) y).toReal)
    (hjoint : ∀ (y : β) (m : Fin M), pXY (c m) y = (W (c m) y).toReal * pX (c m))
    (hcomm : ∀ (y : β) (m : Fin M), pYX y (c m) = pXY (c m) y)
    (hbayes : ∀ (y : β) (m : Fin M), pXgivenY (c m) y = pXY (c m) y / pY y) :
    (IsMinPosteriorInfoDecoder (posteriorInfo pXgivenY) c g ↔
      ∀ (y : β) (m : Fin M),
        pointwiseMutualInfo pYX pY pX y (c m) ≤ pointwiseMutualInfo pYX pY pX y (c (g y))) ∧
    (IsMinPosteriorInfoDecoder (posteriorInfo pXgivenY) c g ↔
      InformationTheory.IsMLDecoder W c g) :=
  have ht := isLogMAPDecoder_tfae_of_uniform W c g pXgivenY pXY pYX pX pY p₀
    hp₀ hunif hpY hWpos hjoint hcomm hbayes
  ⟨ht.out 1 2, ht.out 1 4⟩

/-- Existence of an optimal minimum a-posteriori information decoder whenever the message set
`Fin M` is nonempty. -/
theorem exists_isMinPosteriorInfoDecoder {α β : Type*} {M : ℕ} [Nonempty (Fin M)]
    (iPost : α → β → ℝ) (c : Fin M → α) :
    ∃ g : β → Fin M, IsMinPosteriorInfoDecoder iPost c g := by
  classical
  choose g hg using fun y : β ↦
    Finset.exists_min_image Finset.univ (fun m : Fin M ↦ iPost (c m) y) Finset.univ_nonempty
  exact ⟨g, fun y m ↦ (hg y).2 m (Finset.mem_univ m)⟩

/-- Existence of an optimal log-MAP decoder whenever the message set `Fin M` is nonempty. -/
theorem exists_isLogMAPDecoder {α β : Type*} {M : ℕ} [Nonempty (Fin M)]
    (pXgivenY : α → β → ℝ) (c : Fin M → α) :
    ∃ g : β → Fin M, IsLogMAPDecoder pXgivenY c g := by
  classical
  choose g hg using fun y : β ↦
    Finset.exists_max_image Finset.univ (fun m : Fin M ↦ pXgivenY (c m) y) Finset.univ_nonempty
  exact ⟨g, fun y m ↦ (hg y).2 m (Finset.mem_univ m)⟩

end DecodingCriteria

end Papers.arxiv_2205_07061
