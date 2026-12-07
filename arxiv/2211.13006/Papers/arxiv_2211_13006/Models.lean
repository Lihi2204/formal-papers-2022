module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangming Meng, Yoshiyuki Kabashima,
   "Quantized Compressed Sensing with Score-based Generative Models", arXiv:2211.13006 (v4),
   https://arxiv.org/abs/2211.13006. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Measurement Models, Memoryless Scalar Quantizers, and Structural Assumptions

This module formalizes the noisy linear and quantized compressed sensing measurement models,
memoryless scalar quantizers (including the uniform `Q`-bit quantizer and the 1-bit sign
quantizer), and the two structural assumptions (uninformative prior and row-orthogonal sensing
matrix) used in quantized compressed sensing with score-based generative models.

## Main declarations

* `Papers.arxiv_2211_13006.ScalarQuantizer`: a memoryless scalar quantizer assigning
  extended-real interval thresholds `[lower q, upper q)` to each codeword `q`.
* `Papers.arxiv_2211_13006.uniformCodeword`: the `2^Q` reconstruction codewords of a uniform
  `Q`-bit quantizer with step size `Δ`.
* `Papers.arxiv_2211_13006.uniformQuantizer`: the uniform `Q`-bit scalar quantizer with
  interval thresholds `[l_{q_r}, u_{q_r})`.
* `Papers.arxiv_2211_13006.SignBit` and `Papers.arxiv_2211_13006.signQuantizer`: the 1-bit
  sign quantizer with codewords `{-1, +1}` and thresholds `(-∞, 0)` and `[0, +∞)`.
* `Papers.arxiv_2211_13006.IsUninformativePrior` and
  `isUninformativePrior_eq_gaussianPDF_of_integral_eq_one`: proportionality `p(x ∣ x̃) ∝ p(x̃ ∣ x)`
  of the conditional prior to the isotropic Gaussian perturbation kernel and normalization
  uniqueness.
* `Papers.arxiv_2211_13006.IsRowOrthogonal`: row-orthogonality of a sensing matrix `A`, i.e.,
  `Matrix.IsDiag (A * Aᵀ)`.

## Source correspondence

* `iclr2023_conference.tex` (`arXiv:2211.13006v4`):
  linear model (`iclr2023_conference.tex:106-109`), quantized model
  (`iclr2023_conference.tex:136-139`), uniform `Q`-bit quantizer
  (`iclr2023_conference.tex:141-155`), 1-bit sign model (`iclr2023_conference.tex:160-164`),
  Assumption 1 (`iclr2023_conference.tex:201-204`), and Assumption 2
  (`iclr2023_conference.tex:209-212`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_13006

section Quantizer

/-- A memoryless scalar quantizer with codeword alphabet `α`, assigning to each codeword `q : α`
extended-real lower and upper interval thresholds `lower q ≤ upper q` representing the half-open
quantization cell `[lower q, upper q)`. -/
@[ext]
structure ScalarQuantizer (α : Type*) where
  /-- Lower threshold `l_q ∈ [-∞, +∞]` associated with codeword `q`. -/
  lower : α → EReal
  /-- Upper threshold `u_q ∈ [-∞, +∞]` associated with codeword `q`. -/
  upper : α → EReal
  /-- Ordering `l_q ≤ u_q` ensuring well-formed interval thresholds. -/
  lower_le_upper : ∀ q, lower q ≤ upper q

/-- Membership predicate `s ∈ [Q.lower q, Q.upper q)` stating that a real scalar `s` maps to
codeword `q` under the scalar quantizer `Q`. -/
def ScalarQuantizer.quantizesTo {α : Type*} (Q : ScalarQuantizer α) (s : ℝ) (q : α) : Prop :=
  Q.lower q ≤ (s : EReal) ∧ (s : EReal) < Q.upper q

/-- Unfolding lemma for `ScalarQuantizer.quantizesTo`. -/
theorem ScalarQuantizer.quantizesTo_def {α : Type*} (Q : ScalarQuantizer α) (s : ℝ) (q : α) :
    Q.quantizesTo s q ↔ Q.lower q ≤ (s : EReal) ∧ (s : EReal) < Q.upper q := by rfl

/-- Element-wise quantization relation `y_m ∈ [Q.lower (y m), Q.upper (y m))` for vector
measurements `y : M → α` of `z + n : EuclideanSpace ℝ M`. -/
def ScalarQuantizer.quantizesVec {M α : Type*} (Q : ScalarQuantizer α)
    (v : EuclideanSpace ℝ M) (y : M → α) : Prop :=
  ∀ m, Q.quantizesTo (v m) (y m)

/-- Unfolding lemma for `ScalarQuantizer.quantizesVec`. -/
theorem ScalarQuantizer.quantizesVec_def {M α : Type*} (Q : ScalarQuantizer α)
    (v : EuclideanSpace ℝ M) (y : M → α) :
    Q.quantizesVec v y ↔ ∀ m, Q.quantizesTo (v m) (y m) := by rfl

/-- Partition condition on a scalar quantizer `Q`: every real scalar `s : ℝ` falls into the
half-open quantization cell `[Q.lower q, Q.upper q)` of a unique codeword `q : α`. -/
def ScalarQuantizer.IsPartition {α : Type*} (Q : ScalarQuantizer α) : Prop :=
  ∀ s : ℝ, ∃! q : α, Q.quantizesTo s q

/-- Functional evaluation `s ↦ Q(s)` of a partitioning scalar quantizer `Q`, mapping each real
input `s : ℝ` to its unique codeword `q : α` satisfying `Q.quantizesTo s q`. -/
noncomputable def ScalarQuantizer.quantize {α : Type*} (Q : ScalarQuantizer α)
    (hQ : Q.IsPartition) (s : ℝ) : α :=
  Classical.choose (hQ s).exists

/-- Characterization of `Q.quantize hQ s = q` via `Q.quantizesTo s q`. -/
@[simp]
theorem ScalarQuantizer.quantize_eq_iff {α : Type*} (Q : ScalarQuantizer α)
    (hQ : Q.IsPartition) (s : ℝ) (q : α) : Q.quantize hQ s = q ↔ Q.quantizesTo s q :=
  ⟨fun h ↦ h ▸ Classical.choose_spec (hQ s).exists,
    fun h ↦ (hQ s).unique (Classical.choose_spec (hQ s).exists) h⟩

/-- Element-wise vector quantizer `v ↦ Q(v)` mapping `v : EuclideanSpace ℝ M` to
`fun m ↦ Q.quantize hQ (v m)`. -/
noncomputable def ScalarQuantizer.quantizeVec {M α : Type*} (Q : ScalarQuantizer α)
    (hQ : Q.IsPartition) (v : EuclideanSpace ℝ M) : M → α :=
  fun m ↦ Q.quantize hQ (v m)

/-- Characterization of element-wise vector quantization `Q.quantizeVec hQ v = y` via
`Q.quantizesVec v y`. -/
@[simp]
theorem ScalarQuantizer.quantizeVec_eq_iff {M α : Type*} (Q : ScalarQuantizer α)
    (hQ : Q.IsPartition) (v : EuclideanSpace ℝ M) (y : M → α) :
    Q.quantizeVec hQ v = y ↔ Q.quantizesVec v y := by
  simp [funext_iff, ScalarQuantizer.quantizeVec, Q.quantizesVec_def]

/-- Reconstruction codeword `q_r = (2 r - 2^Q - 1) Δ / 2` (for 1-indexed `r = r₀ + 1`, with
`r₀ : Fin (2 ^ Q)`) of a uniform `Q`-bit quantizer with step size `Δ`. -/
noncomputable def uniformCodeword (Q : ℕ) (Δ : ℝ) (r : Fin (2 ^ Q)) : ℝ :=
  (2 * ((r.1 : ℝ) + 1) - (2 ^ Q : ℝ) - 1) * Δ / 2

/-- Unfolding lemma for `uniformCodeword`. -/
theorem uniformCodeword_def (Q : ℕ) (Δ : ℝ) (r : Fin (2 ^ Q)) :
    uniformCodeword Q Δ r = (2 * ((r.1 : ℝ) + 1) - (2 ^ Q : ℝ) - 1) * Δ / 2 := by
  rfl

/-- Lower threshold of bin `r : Fin (2 ^ Q)` of a uniform `Q`-bit quantizer with step size `Δ`:
`-∞` for the bottom bin `r = 0`, and `(r - 2^(Q - 1)) Δ` for `r ≥ 1` (corresponding to
`(r' - 2^(Q - 1) - 1) Δ` for 1-indexed `r' = r + 1 ∈ {2, ..., 2^Q}`). -/
noncomputable def uniformLower (Q : ℕ) (Δ : ℝ) (r : Fin (2 ^ Q)) : EReal :=
  if r.1 = 0 then (⊥ : EReal) else (((r.1 : ℝ) - (2 ^ (Q - 1) : ℝ)) * Δ : ℝ)

/-- Upper threshold of bin `r : Fin (2 ^ Q)` of a uniform `Q`-bit quantizer with step size `Δ`:
`+∞` for the top bin `r + 1 = 2^Q`, and `(r + 1 - 2^(Q - 1)) Δ` for `r + 1 < 2^Q`. -/
noncomputable def uniformUpper (Q : ℕ) (Δ : ℝ) (r : Fin (2 ^ Q)) : EReal :=
  if r.1 + 1 = 2 ^ Q then (⊤ : EReal) else ((((r.1 : ℝ) + 1) - (2 ^ (Q - 1) : ℝ)) * Δ : ℝ)

/-- Unfolding lemma for `uniformLower`. -/
theorem uniformLower_def (Q : ℕ) (Δ : ℝ) (r : Fin (2 ^ Q)) :
    uniformLower Q Δ r =
      if r.1 = 0 then (⊥ : EReal) else (((r.1 : ℝ) - (2 ^ (Q - 1) : ℝ)) * Δ : ℝ) := by
  rfl

/-- Unfolding lemma for `uniformUpper`. -/
theorem uniformUpper_def (Q : ℕ) (Δ : ℝ) (r : Fin (2 ^ Q)) :
    uniformUpper Q Δ r =
      if r.1 + 1 = 2 ^ Q then (⊤ : EReal) else ((((r.1 : ℝ) + 1) - (2 ^ (Q - 1) : ℝ)) * Δ : ℝ) := by
  rfl

/-- For positive step size `Δ > 0`, the lower threshold of each uniform `Q`-bit quantization bin is
strictly below its upper threshold. -/
theorem uniformLower_lt_uniformUpper (Q : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (r : Fin (2 ^ Q)) :
    uniformLower Q Δ r < uniformUpper Q Δ r := by
  rw [uniformLower_def, uniformUpper_def]
  split_ifs with h0 htop
  · exact bot_lt_top
  · exact EReal.bot_lt_coe _
  · exact EReal.coe_lt_top _
  · rw [EReal.coe_lt_coe_iff]
    nlinarith

/-- The uniform `Q`-bit memoryless scalar quantizer with step size `Δ > 0`. -/
noncomputable def uniformQuantizer (Q : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ScalarQuantizer (Fin (2 ^ Q)) where
  lower := uniformLower Q Δ
  upper := uniformUpper Q Δ
  lower_le_upper r := (uniformLower_lt_uniformUpper Q hΔ r).le

@[simp]
theorem uniformQuantizer_lower (Q : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (r : Fin (2 ^ Q)) :
    (uniformQuantizer Q hΔ).lower r = uniformLower Q Δ r := by
  rfl

@[simp]
theorem uniformQuantizer_upper (Q : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (r : Fin (2 ^ Q)) :
    (uniformQuantizer Q hΔ).upper r = uniformUpper Q Δ r := by
  rfl

/-- For `1 ≤ Q`, the codeword `uniformCodeword Q Δ r` is the exact midpoint of the finite
thresholds `(r - 2^(Q - 1)) Δ` and `(r + 1 - 2^(Q - 1)) Δ`. -/
theorem uniformCodeword_eq_midpoint {Q : ℕ} (hQ : 1 ≤ Q) (Δ : ℝ) (r : Fin (2 ^ Q)) :
    uniformCodeword Q Δ r =
      ((((r.1 : ℝ) - (2 ^ (Q - 1) : ℝ)) * Δ) +
        (((r.1 : ℝ) + 1) - (2 ^ (Q - 1) : ℝ)) * Δ) / 2 := by
  have hpow : (2 : ℝ) ^ Q = 2 * (2 : ℝ) ^ (Q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hQ, pow_succ']
  rw [uniformCodeword_def, hpow]
  ring

/-- Adjacent bins of `uniformQuantizer Q hΔ` share their boundary threshold: the upper threshold of
bin `r` equals the lower threshold of bin `r + 1`. -/
theorem uniformUpper_eq_uniformLower_succ (Q : ℕ) (Δ : ℝ) (r : Fin (2 ^ Q))
    (hr : r.1 + 1 < 2 ^ Q) :
    uniformUpper Q Δ r = uniformLower Q Δ ⟨r.1 + 1, hr⟩ := by
  rw [uniformUpper_def, uniformLower_def, ite_eq_right hr.ne, ite_eq_right (Nat.succ_ne_zero _)]
  push_cast
  rfl

/-- Every real number `s : ℝ` falls into a unique quantization bin of `uniformQuantizer Q hΔ`. -/
theorem existsUnique_uniformQuantizer_quantizesTo (Q : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℝ) :
    ∃! r : Fin (2 ^ Q), (uniformQuantizer Q hΔ).quantizesTo s r := by
  have hpow_pos : 0 < 2 ^ Q := Nat.two_pow_pos Q
  let k : ℤ := ⌊s / Δ⌋ + (2 ^ (Q - 1) : ℤ)
  let idx : ℕ := min (2 ^ Q - 1) k.toNat
  have hidx_lt : idx < 2 ^ Q :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hpow_pos one_pos)
  let r₀ : Fin (2 ^ Q) := ⟨idx, hidx_lt⟩
  have hmem : (uniformQuantizer Q hΔ).quantizesTo s r₀ := by
    rw [ScalarQuantizer.quantizesTo_def, uniformQuantizer_lower, uniformQuantizer_upper,
      uniformLower_def, uniformUpper_def]
    constructor
    · split_ifs with h0
      · exact bot_le
      · rw [EReal.coe_le_coe_iff]
        have hidx_le_k : (idx : ℤ) ≤ k := by
          have hk_pos : 0 < k := by
            by_contra hk_nonpos
            push Not at hk_nonpos
            have : k.toNat = 0 := Int.toNat_of_nonpos hk_nonpos
            simp [idx, r₀, this] at h0
          have h1 : (idx : ℤ) ≤ (k.toNat : ℤ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
          rwa [Int.toNat_of_nonneg hk_pos.le] at h1
        have hreal : (idx : ℝ) - (2 ^ (Q - 1) : ℝ) ≤ ⌊s / Δ⌋ := by
          have h1 : (idx : ℝ) ≤ (k : ℝ) := by exact_mod_cast hidx_le_k
          have h2 : (k : ℝ) = (⌊s / Δ⌋ : ℝ) + (2 ^ (Q - 1) : ℝ) := by simp [k]
          linarith
        have hfloor : ((⌊s / Δ⌋ : ℤ) : ℝ) ≤ s / Δ := Int.floor_le (s / Δ)
        have hmul := mul_le_mul_of_nonneg_right (hreal.trans hfloor) hΔ.le
        rwa [div_mul_cancel₀ s hΔ.ne'] at hmul
    · split_ifs with htop
      · exact EReal.coe_lt_top _
      · rw [EReal.coe_lt_coe_iff]
        have hne : idx ≠ 2 ^ Q - 1 := by
          intro heq
          apply htop
          change idx + 1 = 2 ^ Q
          omega
        have hidx_eq : idx = k.toNat := by
          rcases le_total (2 ^ Q - 1) k.toNat with hle | hle
          · exact absurd (Nat.min_eq_left hle) hne
          · exact Nat.min_eq_right hle
        have hk_le_idx : (k : ℝ) ≤ (idx : ℝ) := by
          have : k ≤ (idx : ℤ) := by
            rw [hidx_eq]
            exact Int.self_le_toNat k
          exact_mod_cast this
        have hreal : (⌊s / Δ⌋ : ℝ) + 1 ≤ ((idx : ℝ) + 1) - (2 ^ (Q - 1) : ℝ) := by
          have h2 : (k : ℝ) = (⌊s / Δ⌋ : ℝ) + (2 ^ (Q - 1) : ℝ) := by simp [k]
          linarith
        have hlt_floor : s / Δ < (⌊s / Δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (s / Δ)
        have hmul := mul_lt_mul_of_pos_right (hlt_floor.trans_le hreal) hΔ
        rwa [div_mul_cancel₀ s hΔ.ne'] at hmul
  have hstep : ∀ a b : Fin (2 ^ Q), a.1 < b.1 →
      (uniformQuantizer Q hΔ).upper a ≤ (uniformQuantizer Q hΔ).lower b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    induction d generalizing b with
    | zero =>
        have ha1 : a.1 + 1 < 2 ^ Q := by omega
        rw [show b = ⟨a.1 + 1, ha1⟩ from Fin.ext (by omega)]
        exact (uniformUpper_eq_uniformLower_succ Q Δ a ha1).le
    | succ d ih =>
        have hb_lt : a.1 + d + 1 + 1 < 2 ^ Q := by omega
        have hmid : a.1 + d + 1 < 2 ^ Q := by omega
        rw [show b = ⟨a.1 + d + 1 + 1, hb_lt⟩ from Fin.ext (by omega)]
        exact (ih ⟨a.1 + d + 1, hmid⟩ (by dsimp; omega) rfl).trans
          ((uniformQuantizer Q hΔ).lower_le_upper _ |>.trans
            (uniformUpper_eq_uniformLower_succ Q Δ ⟨a.1 + d + 1, hmid⟩ hb_lt).le)
  refine ⟨r₀, hmem, ?_⟩
  intro r hr
  ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt.mpr ((hstep r r₀ hlt).trans hmem.1) hr.2
  · exact not_lt.mpr ((hstep r₀ r hgt).trans hr.1) hmem.2

/-- For any bit-width `Q : ℕ` and positive step size `Δ > 0`, `uniformQuantizer Q hΔ` partitions
`ℝ` into half-open cells. -/
theorem uniformQuantizer_isPartition (Q : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (uniformQuantizer Q hΔ).IsPartition :=
  existsUnique_uniformQuantizer_quantizesTo Q hΔ

/-- Binary sign codeword alphabet `{-1, +1}` for 1-bit quantized compressed sensing. -/
inductive SignBit : Type
  | neg : SignBit
  | pos : SignBit
  deriving DecidableEq

/-- Real numerical value `-1` or `+1` associated with a 1-bit sign codeword. -/
def SignBit.toReal : SignBit → ℝ
  | .neg => -1
  | .pos => 1

@[simp]
theorem SignBit.toReal_neg : SignBit.neg.toReal = -1 := by
  rfl

@[simp]
theorem SignBit.toReal_pos : SignBit.pos.toReal = 1 := by
  rfl

/-- Lower threshold of the 1-bit sign quantizer: `-∞` for `-1` and `0` for `+1`. -/
noncomputable def signLower : SignBit → EReal
  | .neg => (⊥ : EReal)
  | .pos => (0 : ℝ)

/-- Upper threshold of the 1-bit sign quantizer: `0` for `-1` and `+∞` for `+1`. -/
noncomputable def signUpper : SignBit → EReal
  | .neg => (0 : ℝ)
  | .pos => (⊤ : EReal)

/-- The 1-bit memoryless sign quantizer `y = sign(z + n)` with thresholds `(-∞, 0)` for `-1` and
`[0, +∞)` for `+1`. -/
noncomputable def signQuantizer : ScalarQuantizer SignBit where
  lower := signLower
  upper := signUpper
  lower_le_upper
    | .neg => bot_le
    | .pos => le_top

@[simp]
theorem signQuantizer_lower_neg : signQuantizer.lower .neg = (⊥ : EReal) := by
  rfl

@[simp]
theorem signQuantizer_upper_neg : signQuantizer.upper .neg = (0 : ℝ) := by
  rfl

@[simp]
theorem signQuantizer_lower_pos : signQuantizer.lower .pos = (0 : ℝ) := by
  rfl

@[simp]
theorem signQuantizer_upper_pos : signQuantizer.upper .pos = (⊤ : EReal) := by
  rfl

/-- A real scalar `s` quantizes to `+1` under `signQuantizer` iff `0 ≤ s`. -/
@[simp]
theorem signQuantizer_quantizesTo_pos_iff (s : ℝ) :
    signQuantizer.quantizesTo s .pos ↔ 0 ≤ s := by
  simp [ScalarQuantizer.quantizesTo_def, EReal.coe_lt_top]

/-- A real scalar `s` quantizes to `-1` under `signQuantizer` iff `s < 0`. -/
@[simp]
theorem signQuantizer_quantizesTo_neg_iff (s : ℝ) :
    signQuantizer.quantizesTo s .neg ↔ s < 0 := by
  simp [ScalarQuantizer.quantizesTo_def]

/-- Every real scalar `s : ℝ` falls into a unique quantization cell of `signQuantizer`. -/
theorem existsUnique_signQuantizer_quantizesTo (s : ℝ) :
    ∃! q : SignBit, signQuantizer.quantizesTo s q := by
  rcases lt_or_ge s 0 with hs | hs
  · refine ⟨.neg, (signQuantizer_quantizesTo_neg_iff s).mpr hs, fun q hq ↦ ?_⟩
    cases q
    · rfl
    · exact absurd ((signQuantizer_quantizesTo_pos_iff s).mp hq) (not_le_of_gt hs)
  · refine ⟨.pos, (signQuantizer_quantizesTo_pos_iff s).mpr hs, fun q hq ↦ ?_⟩
    cases q
    · exact absurd ((signQuantizer_quantizesTo_neg_iff s).mp hq) (not_lt_of_ge hs)
    · rfl

/-- The 1-bit sign quantizer `signQuantizer` partitions `ℝ` into `(-∞, 0)` and `[0, +∞)`. -/
theorem signQuantizer_isPartition : signQuantizer.IsPartition :=
  existsUnique_signQuantizer_quantizesTo

/-- Functional 1-bit sign quantization outputs `+1` iff `0 ≤ s`. -/
theorem signQuantizer_quantize_pos_iff (s : ℝ) :
    signQuantizer.quantize signQuantizer_isPartition s = .pos ↔ 0 ≤ s := by
  rw [ScalarQuantizer.quantize_eq_iff, signQuantizer_quantizesTo_pos_iff]

/-- Functional 1-bit sign quantization outputs `-1` iff `s < 0`. -/
theorem signQuantizer_quantize_neg_iff (s : ℝ) :
    signQuantizer.quantize signQuantizer_isPartition s = .neg ↔ s < 0 := by
  rw [ScalarQuantizer.quantize_eq_iff, signQuantizer_quantizesTo_neg_iff]

/-- For `Q = 1` and any positive step size `Δ > 0`, the uniform 1-bit quantizer has the exact
same threshold intervals `(-∞, 0)` and `[0, +∞)` as `signQuantizer`. -/
theorem uniformQuantizer_one_thresholds {Δ : ℝ} (hΔ : 0 < Δ) :
    (uniformQuantizer 1 hΔ).lower ⟨0, by norm_num⟩ = signQuantizer.lower .neg ∧
      (uniformQuantizer 1 hΔ).upper ⟨0, by norm_num⟩ = signQuantizer.upper .neg ∧
      (uniformQuantizer 1 hΔ).lower ⟨1, by norm_num⟩ = signQuantizer.lower .pos ∧
      (uniformQuantizer 1 hΔ).upper ⟨1, by norm_num⟩ = signQuantizer.upper .pos := by
  simp [uniformQuantizer, uniformLower, uniformUpper, signQuantizer, signLower, signUpper]

end Quantizer

section Assumptions

/-- Symmetry of the isotropic multivariate Gaussian density:
`N(x̃; x, β² I_N) = N(x; x̃, β² I_N)`. -/
theorem multivariateGaussianPDFReal_isotropic_symm {N : Type*} [Fintype N] [DecidableEq N]
    (β : ℝ) (x xTilde : EuclideanSpace ℝ N) :
    TauCeti.Probability.multivariateGaussianPDFReal x (β ^ 2 • (1 : Matrix N N ℝ)) xTilde =
      TauCeti.Probability.multivariateGaussianPDFReal xTilde (β ^ 2 • (1 : Matrix N N ℝ)) x := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hsub : xTilde - x = -(x - xTilde) := by abel
  rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Uninformative-prior proportionality condition: at noise scale `β` and state
`x̃ : EuclideanSpace ℝ N`, the conditional prior density `pCond : EuclideanSpace ℝ N → ℝ` is
proportional (`c > 0`) to the forward isotropic Gaussian perturbation density
`p(x̃ ∣ x) = N(x̃; x, β² I_N)`. -/
def IsUninformativePrior {N : Type*} [Fintype N] [DecidableEq N]
    (pCond : EuclideanSpace ℝ N → ℝ) (β : ℝ) (xTilde : EuclideanSpace ℝ N) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ N,
    pCond x = c * TauCeti.Probability.multivariateGaussianPDFReal x
      (β ^ 2 • (1 : Matrix N N ℝ)) xTilde

/-- Unfolding lemma for `IsUninformativePrior`. -/
theorem isUninformativePrior_iff {N : Type*} [Fintype N] [DecidableEq N]
    (pCond : EuclideanSpace ℝ N → ℝ) (β : ℝ) (xTilde : EuclideanSpace ℝ N) :
    IsUninformativePrior pCond β xTilde ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ N,
        pCond x = c * TauCeti.Probability.multivariateGaussianPDFReal x
          (β ^ 2 • (1 : Matrix N N ℝ)) xTilde := by
  rfl

/-- The exact isotropic Gaussian posterior density `N(x; x̃, β² I_N)` satisfies
`IsUninformativePrior` with proportionality constant `c = 1`. -/
theorem isUninformativePrior_gaussianPDF {N : Type*} [Fintype N] [DecidableEq N]
    (β : ℝ) (xTilde : EuclideanSpace ℝ N) :
    IsUninformativePrior
      (TauCeti.Probability.multivariateGaussianPDFReal xTilde (β ^ 2 • (1 : Matrix N N ℝ)))
      β xTilde :=
  ⟨1, one_pos, fun x ↦ by
    rw [one_mul, multivariateGaussianPDFReal_isotropic_symm]⟩

private theorem integral_multivariateGaussianPDFReal_isotropic {N : Type*} [Fintype N]
    [DecidableEq N] {β : ℝ} (hβ : β ≠ 0) (xTilde : EuclideanSpace ℝ N) :
    ∫ y : EuclideanSpace ℝ N,
      TauCeti.Probability.multivariateGaussianPDFReal xTilde
        (β ^ 2 • (1 : Matrix N N ℝ)) y ∂(volume : Measure (EuclideanSpace ℝ N)) = 1 := by
  let S := β ^ 2 • (1 : Matrix N N ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hβ)
  have hmp := TauCeti.Probability.multivariateGaussian_eq_withDensity hS xTilde
  have hlin : ∫⁻ y : EuclideanSpace ℝ N,
      TauCeti.Probability.multivariateGaussianPDF xTilde S y = 1 := by
    rw [← MeasureTheory.setLIntegral_univ, ← MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      ← hmp, MeasureTheory.measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg xTilde S))
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal xTilde S).aestronglyMeasurable]
  simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
  rw [hlin, ENNReal.toReal_one]

/-- Normalization pins the proportionality constant to `1`: any probability density `pCond`
(with `∫ x, pCond x ∂volume = 1`) satisfying `IsUninformativePrior pCond β xTilde` for `β ≠ 0`
coincides pointwise with the isotropic Gaussian density `N(x; x̃, β² I_N)`. -/
theorem isUninformativePrior_eq_gaussianPDF_of_integral_eq_one {N : Type*} [Fintype N]
    [DecidableEq N] {pCond : EuclideanSpace ℝ N → ℝ} {β : ℝ} (hβ : β ≠ 0)
    (xTilde : EuclideanSpace ℝ N) (hpri : IsUninformativePrior pCond β xTilde)
    (hint : ∫ x : EuclideanSpace ℝ N, pCond x ∂(volume : Measure (EuclideanSpace ℝ N)) = 1)
    (x : EuclideanSpace ℝ N) :
    pCond x =
      TauCeti.Probability.multivariateGaussianPDFReal xTilde (β ^ 2 • (1 : Matrix N N ℝ)) x := by
  obtain ⟨c, _, hc⟩ := hpri
  have hc' : pCond = fun y ↦
      c * TauCeti.Probability.multivariateGaussianPDFReal xTilde (β ^ 2 • (1 : Matrix N N ℝ)) y :=
    funext fun y ↦ by rw [hc y, multivariateGaussianPDFReal_isotropic_symm]
  have hc1 : c = 1 := by
    rw [hc', integral_const_mul, integral_multivariateGaussianPDFReal_isotropic hβ xTilde,
      mul_one] at hint
    exact hint
  rw [hc', hc1]
  exact one_mul _

/-- Normalized Bayesian posterior density
`p(x ∣ x̃) = p(x̃ ∣ x) p(x) / ∫ p(x̃ ∣ u) p(u) du` (Appendix A, eq. (20)). -/
noncomputable def bayesPosteriorDensity {N : Type*} [Fintype N]
    (pLik pPrior : EuclideanSpace ℝ N → ℝ) (x : EuclideanSpace ℝ N) : ℝ :=
  pLik x * pPrior x /
    ∫ u : EuclideanSpace ℝ N, pLik u * pPrior u ∂(volume : Measure (EuclideanSpace ℝ N))

/-- Unfolding lemma for `bayesPosteriorDensity`. -/
theorem bayesPosteriorDensity_def {N : Type*} [Fintype N]
    (pLik pPrior : EuclideanSpace ℝ N → ℝ) (x : EuclideanSpace ℝ N) :
    bayesPosteriorDensity pLik pPrior x =
      pLik x * pPrior x /
        ∫ u : EuclideanSpace ℝ N, pLik u * pPrior u
          ∂(volume : Measure (EuclideanSpace ℝ N)) := by
  rfl

/-- Under a flat prior `p(x) = c₀ > 0` and isotropic Gaussian perturbation likelihood
`p(x̃ ∣ x) = N(x̃; x, β² I_N)` (`β ≠ 0`), the normalized Bayesian posterior density equals
`N(x; x̃, β² I_N)` (Appendix A, eq. (20)). -/
theorem bayesPosteriorDensity_flatPrior {N : Type*} [Fintype N] [DecidableEq N]
    {β c₀ : ℝ} (hβ : β ≠ 0) (hc₀ : 0 < c₀) (xTilde x : EuclideanSpace ℝ N) :
    bayesPosteriorDensity
        (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal u
          (β ^ 2 • (1 : Matrix N N ℝ)) xTilde)
        (fun _ ↦ c₀) x =
      TauCeti.Probability.multivariateGaussianPDFReal xTilde (β ^ 2 • (1 : Matrix N N ℝ)) x := by
  have hfun :
      (fun u : EuclideanSpace ℝ N ↦
        TauCeti.Probability.multivariateGaussianPDFReal u
          (β ^ 2 • (1 : Matrix N N ℝ)) xTilde * c₀) =
        fun u ↦ c₀ * TauCeti.Probability.multivariateGaussianPDFReal xTilde
          (β ^ 2 • (1 : Matrix N N ℝ)) u :=
    funext fun u ↦ by rw [multivariateGaussianPDFReal_isotropic_symm β u xTilde, mul_comm]
  rw [bayesPosteriorDensity, multivariateGaussianPDFReal_isotropic_symm β x xTilde,
    mul_comm _ c₀, hfun, integral_const_mul,
    integral_multivariateGaussianPDFReal_isotropic hβ xTilde, mul_one,
    mul_div_cancel_left₀ _ hc₀.ne']

/-- The normalized Bayesian posterior under a flat prior `c₀ > 0` satisfies
`IsUninformativePrior`. -/
theorem bayesPosteriorDensity_flatPrior_isUninformativePrior {N : Type*} [Fintype N]
    [DecidableEq N] {β c₀ : ℝ} (hβ : β ≠ 0) (hc₀ : 0 < c₀) (xTilde : EuclideanSpace ℝ N) :
    IsUninformativePrior
      (bayesPosteriorDensity
        (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal u
          (β ^ 2 • (1 : Matrix N N ℝ)) xTilde)
        (fun _ ↦ c₀))
      β xTilde :=
  ⟨1, one_pos, fun x ↦ by
    rw [bayesPosteriorDensity_flatPrior hβ hc₀ xTilde x, one_mul,
      multivariateGaussianPDFReal_isotropic_symm]⟩

/-- Row-orthogonality condition: a sensing matrix `A : Matrix M N ℝ` has mutually orthogonal rows,
i.e., `A * Aᵀ` is a diagonal matrix (`Matrix.IsDiag (A * Aᵀ)`). -/
def IsRowOrthogonal {M N : Type*} [Fintype N] (A : Matrix M N ℝ) : Prop :=
  (A * Aᵀ).IsDiag

/-- Unfolding lemma for `IsRowOrthogonal`. -/
theorem isRowOrthogonal_iff {M N : Type*} [Fintype N] (A : Matrix M N ℝ) :
    IsRowOrthogonal A ↔ (A * Aᵀ).IsDiag := by
  rfl

/-- Row-orthogonality holds iff distinct rows of `A` have zero Euclidean inner product. -/
theorem isRowOrthogonal_iff_dotProduct {M N : Type*} [Fintype N] (A : Matrix M N ℝ) :
    IsRowOrthogonal A ↔ ∀ i j : M, i ≠ j → dotProduct (A i) (A j) = 0 := by
  rw [isRowOrthogonal_iff]
  exact ⟨fun h i j hij ↦ by simpa [Matrix.mul_apply, dotProduct] using h hij,
    fun h i j hij ↦ by simpa [Matrix.mul_apply, dotProduct] using h i j hij⟩

/-- The `m`-th row vector of `A : Matrix M N ℝ` viewed in `EuclideanSpace ℝ N`. -/
noncomputable def rowVec {M N : Type*} (A : Matrix M N ℝ) (m : M) :
    EuclideanSpace ℝ N :=
  WithLp.toLp 2 (A m)

/-- Unfolding lemma for `rowVec`. -/
theorem rowVec_def {M N : Type*} (A : Matrix M N ℝ) (m : M) :
    rowVec A m = WithLp.toLp 2 (A m) := by
  rfl

@[simp]
theorem rowVec_apply {M N : Type*} (A : Matrix M N ℝ) (m : M) (n : N) :
    rowVec A m n = A m n := by
  rfl

/-- The squared Euclidean norm of the `m`-th row of `A` equals `(A * Aᵀ) m m`. -/
theorem mul_transpose_diag_eq_rowNormSq {M N : Type*} [Fintype N] (A : Matrix M N ℝ) (m : M) :
    (A * Aᵀ) m m = ‖rowVec A m‖ ^ 2 := by
  rw [rowVec, EuclideanSpace.real_norm_sq_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [sq]

/-- For a row-orthogonal matrix `A`, `A * Aᵀ` equals the diagonal matrix of squared row norms. -/
theorem IsRowOrthogonal.mul_transpose_eq_diagonal {M N : Type*} [Fintype N] [DecidableEq M]
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A) :
    A * Aᵀ = Matrix.diagonal (fun m ↦ ‖rowVec A m‖ ^ 2) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [mul_transpose_diag_eq_rowNormSq, Matrix.diagonal_apply_eq]
  · rw [hA hij, Matrix.diagonal_apply_ne _ hij]

/-- Concrete intended-domain witness: the `2 × 3` compressed sensing matrix with orthogonal rows
`(1, 1, 0)` and `(1, -1, 1)` is row-orthogonal with distinct non-unit squared row norms `2` and
`3`. -/
theorem example_compressedSensingMatrix_isRowOrthogonal :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 1, -1, 1]
    IsRowOrthogonal A ∧ ‖rowVec A (0 : Fin 2)‖ ^ 2 = 2 ∧ ‖rowVec A (1 : Fin 2)‖ ^ 2 = 3 := by
  intro A
  refine ⟨(isRowOrthogonal_iff_dotProduct A).mpr fun i j hij ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [A, dotProduct, Fin.sum_univ_three]
  · rw [← mul_transpose_diag_eq_rowNormSq]; norm_num [A, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [← mul_transpose_diag_eq_rowNormSq]; norm_num [A, Matrix.mul_apply, Fin.sum_univ_three]

end Assumptions

end Papers.arxiv_2211_13006
