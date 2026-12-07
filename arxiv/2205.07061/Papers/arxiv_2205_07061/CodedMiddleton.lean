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

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2205_07061.Defs
public import Papers.arxiv_2205_07061.MiddletonChannel
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Hamming

/-!
# Block-Coded BPSK Transmission over the Truncated Middleton Noise Channel

Formalization under standard Lean axioms of the first two block-coded transmission systems over
truncated Middleton noise from Section 6.3 (, `MIND.tex:430-436`,
`arXiv:2205.07061v2`): the length-5 repetition code and the `(7, 4)` binary Hamming code. The
rate-1/2 memory-2 block-length-18 convolutional code is formalized in `ConvMiddleton.lean`.

## Formalization notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2205_07061
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. BPSK Bit Mapping & Binary Indexing -/
section BpskIndexing
/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide
/-- An element of `ZMod 2` is nonzero if and only if it equals `1`. -/
theorem zmod2_ne_zero_iff (b : ZMod 2) : b ≠ 0 ↔ b = 1 := by revert b; decide
/-- Antipodal BPSK bit mapping sending `0 ↦ 1` and `1 ↦ -1`. -/
def zmod2ToBpsk (b : ZMod 2) : ℝ := if b = 0 then 1 else -1
/-- Definitional unfolding of `zmod2ToBpsk`. -/
theorem zmod2ToBpsk_def : zmod2ToBpsk = fun b : ZMod 2 ↦ if b = 0 then (1 : ℝ) else -1 := rfl
/-- Pointwise evaluation of `zmod2ToBpsk`. -/
theorem zmod2ToBpsk_apply (b : ZMod 2) : zmod2ToBpsk b = if b = 0 then 1 else -1 := rfl
/-- `zmod2ToBpsk` maps `0` to `1`. -/
@[simp, grind =] theorem zmod2ToBpsk_zero : zmod2ToBpsk 0 = 1 := rfl
/-- `zmod2ToBpsk` maps `1` to `-1`. -/
@[simp, grind =] theorem zmod2ToBpsk_one : zmod2ToBpsk 1 = -1 := by simp [zmod2ToBpsk]
/-- Every output of `zmod2ToBpsk` is either `1` or `-1`. -/
theorem zmod2ToBpsk_eq_one_or_neg_one (b : ZMod 2) :
    zmod2ToBpsk b = 1 ∨ zmod2ToBpsk b = -1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num [zmod2ToBpsk]
/-- `zmod2ToBpsk b = -1` holds if and only if `b = 1`. -/
@[simp, grind =] theorem zmod2ToBpsk_eq_neg_one_iff (b : ZMod 2) :
    zmod2ToBpsk b = -1 ↔ b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num [zmod2ToBpsk]
/-- Explicit binary-expansion equivalence `Fin (2 ^ k) ≃ (Fin k → ZMod 2)`. -/
noncomputable def bitsEquivFin (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  Equiv.ofBijective (fun m i ↦ if Nat.testBit m.1 i.1 then 1 else 0)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun m₁ m₂ h ↦ by
      ext; refine Nat.eq_of_testBit_eq fun i ↦ ?_
      by_cases hi : i < k
      · have hfi := congrFun h ⟨i, hi⟩; dsimp only at hfi
        cases h1 : Nat.testBit m₁.1 i <;> cases h2 : Nat.testBit m₂.1 i <;>
          simp_all [show (1 : ZMod 2) ≠ 0 by decide]
      · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
        rw [Nat.testBit_lt_two_pow (m₁.2.trans_le hpow),
          Nat.testBit_lt_two_pow (m₂.2.trans_le hpow)], by simp [ZMod.card]⟩)
/-- Pointwise formula for `bitsEquivFin`. -/
theorem bitsEquivFin_apply (k : ℕ) (m : Fin (2 ^ k)) (i : Fin k) :
    bitsEquivFin k m i = if Nat.testBit m.1 i.1 then 1 else 0 := rfl
/-- `bitsEquivFin k` sends `0` to the all-zero bit vector. -/
@[simp, grind =] theorem bitsEquivFin_zero (k : ℕ) : bitsEquivFin k 0 = 0 := by
  ext i; simp [bitsEquivFin_apply]
/-- For `0 < k`, `bitsEquivFin k` sends `1` to `Pi.single ⟨0, hk⟩ 1`. -/
theorem bitsEquivFin_one {k : ℕ} (hk : 0 < k) : bitsEquivFin k 1 = Pi.single ⟨0, hk⟩ 1 := by
  let _ : NeZero k := ⟨hk.ne'⟩; rw [show (⟨0, hk⟩ : Fin k) = 0 from Fin.ext rfl]; ext i
  have h1 : (1 : Fin (2 ^ k)).1 = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow hk.ne')
  rw [bitsEquivFin_apply, h1]
  by_cases hi : i = 0
  · subst hi; simp
  · have hge : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    rw [Pi.single_eq_of_ne hi, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.ne_of_gt hge))]
    simp
/-- `bitsEquivFin k m = 0` holds if and only if `m = 0`. -/
@[simp, grind =] theorem bitsEquivFin_eq_zero_iff (k : ℕ) (m : Fin (2 ^ k)) :
    bitsEquivFin k m = 0 ↔ m = 0 := by
  rw [← bitsEquivFin_zero k, (bitsEquivFin k).injective.eq_iff]
/-- Map a binary `BlockEncoder k n (ZMod 2)` to its antipodal BPSK codebook in `Fin n → ℝ`. -/
noncomputable def encodeToBpskCodeword {k n : ℕ} (E : BlockEncoder k n (ZMod 2)) :
    Fin (2 ^ k) → (Fin n → ℝ) := fun m i ↦ zmod2ToBpsk (E.encode (bitsEquivFin k m) i)
/-- Definitional unfolding of `encodeToBpskCodeword`. -/
theorem encodeToBpskCodeword_def {k n : ℕ} (E : BlockEncoder k n (ZMod 2)) :
    encodeToBpskCodeword E = fun m i ↦ zmod2ToBpsk (E.encode (bitsEquivFin k m) i) := rfl
/-- Pointwise evaluation of `encodeToBpskCodeword`. -/
@[simp, grind =] theorem encodeToBpskCodeword_apply {k n : ℕ} (E : BlockEncoder k n (ZMod 2))
    (m : Fin (2 ^ k)) (i : Fin n) :
    encodeToBpskCodeword E m i = zmod2ToBpsk (E.encode (bitsEquivFin k m) i) := rfl
/-- Every coordinate of a BPSK-mapped block codeword equals `1` or `-1`. -/
theorem encodeToBpskCodeword_eq_one_or_neg_one {k n : ℕ} (E : BlockEncoder k n (ZMod 2))
    (m : Fin (2 ^ k)) (i : Fin n) :
    encodeToBpskCodeword E m i = 1 ∨ encodeToBpskCodeword E m i = -1 :=
  zmod2ToBpsk_eq_one_or_neg_one _
/-- If `E.encode 0 = 0`, message `0` maps to the all-`+1` BPSK codeword. -/
theorem encodeToBpskCodeword_zero {k n : ℕ} (E : BlockEncoder k n (ZMod 2))
    (h0 : E.encode 0 = 0) : encodeToBpskCodeword E 0 = fun _ ↦ 1 := by ext i; simp [h0]
end BpskIndexing

section SharedHelpers
/-- The constant `1 / 2` discriminator is strictly suboptimal for any `M ≥ 2` vector BPSK
codebook over the `(1 / 20, 1, 5)` Middleton channel. -/
theorem coded_half_lt_opt {n M : ℕ} [NeZero M] (hM2 : 2 ≤ M)
    (c : Fin M → (Fin n → ℝ)) :
    supervisedVectorValue (PMF.uniformFintype (Fin M))
        (vectorBpskMiddletonOutputMeasure n M (1 / 20) 1 5 c)
        (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5 (c m)) (fun _ _ ↦ (1 / 2 : ℝ)) <
      supervisedVectorValue (PMF.uniformFintype (Fin M))
        (vectorBpskMiddletonOutputMeasure n M (1 / 20) 1 5 c)
        (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5 (c m))
        (vectorBpskMiddletonOptimalDiscriminator (1 / 20) 1 5 c) := by
  have hP : (1 / 20 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero; have hB : (5 : ℝ≥0) ≠ 0 := by norm_num
  let u := PMF.uniformFintype (Fin M)
  let k m y := vectorMiddletonChannelPDFReal (1 / 20) 1 5 (c m) y
  have hpdf : supervisedMarginalDensity u k = vectorBpskMiddletonOutputPDF (1 / 20) 1 5 c := by
    ext y; simp [supervisedMarginalDensity_apply, vectorBpskMiddletonOutputPDF_apply, u, k]
  have hmeas : supervisedMarginalMeasure volume u k =
      vectorBpskMiddletonOutputMeasure n M (1 / 20) 1 5 c := by
    rw [supervisedMarginalMeasure_def, hpdf]; rfl
  have hch : (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5 (c m)) =
      fun m ↦ volume.withDensity fun y ↦ ENNReal.ofReal (k m y) := rfl
  have hdisc : vectorBpskMiddletonOptimalDiscriminator (1 / 20) 1 5 c =
      optimalSupervisedDiscriminator (vectorBpskMiddletonOutputPDF (1 / 20) 1 5 c)
        (fun _ : Fin M ↦ (M : ℝ)⁻¹) k := rfl
  have hp : ∀ m, IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (k m y)) :=
    fun m ↦ isProbabilityMeasure_vectorMiddletonChannelMeasure hP hv hB (c m)
  have : IsProbabilityMeasure (vectorBpskMiddletonOutputMeasure n M (1 / 20) 1 5 c) :=
    isProbabilityMeasure_vectorBpskMiddletonOutputMeasure hP hv hB c
  have : IsProbabilityMeasure (supervisedMarginalMeasure volume u k) := hmeas ▸ this
  have : ∀ m, IsFiniteMeasure (vectorMiddletonChannelMeasure (1 / 20) 1 5 (c m)) := fun m ↦
    let _ := isProbabilityMeasure_vectorMiddletonChannelMeasure hP hv hB (c m); inferInstance
  have hle := vectorBpskMiddleton_supervisedVectorValue_le_optimal hP hv hB c
    (D := fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [← hmeas, hch, hdisc] at heq
  have hpos : ∀ y, 0 < vectorBpskMiddletonOutputPDF (1 / 20) 1 5 c y := fun y ↦ Finset.sum_pos
    (fun m _ ↦ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M)))
      (vectorMiddletonChannelPDFReal_pos hP hv hB (c m) y)) Finset.univ_nonempty
  have hpri : (fun m ↦ (u m).toReal) = fun _ : Fin M ↦ (M : ℝ)⁻¹ :=
    funext fun _ ↦ by simp [u]
  have hae := ((supervisedVectorValue_eq_optimal_iff_of_marginal (μ_Y := volume) u k
    (fun _ ↦ measurable_vectorMiddletonChannelPDFReal (1 / 20) 1 5 _)
    (fun _ _ ↦ (vectorMiddletonChannelPDFReal_pos hP hv hB _ _).le) hp
    (D := fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ integrable_const _) (fun _ ↦ integrable_const _)).mp
      (by simpa only [hpdf, hpri] using heq)) 0
  rw [show {y : Fin n → ℝ | 0 < supervisedMarginalDensity u k y} = univ from
      eq_univ_of_forall fun y ↦ hpdf ▸ hpos y, Measure.restrict_univ, hpdf, hpri] at hae
  let S : Set (Fin n → ℝ) := univ.pi fun _ ↦ Ioo (0 : ℝ) 1
  have hS : volume S = 1 := by simp [S, volume_pi_Ioo]
  have hS0 : volume S = 0 := by
    refine measure_mono_null (fun y _ ↦ ?_) (ae_iff.mp hae); intro hy
    change (1 / 2 : ℝ) =
      optimalSupervisedDiscriminator (vectorBpskMiddletonOutputPDF (1 / 20) 1 5 c)
      (fun _ : Fin M ↦ (M : ℝ)⁻¹) k 0 y at hy
    rw [optimalSupervisedDiscriminator_apply] at hy
    have hMpos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))
    have h0 : 0 < (M : ℝ)⁻¹ * k 0 y :=
      mul_pos hMpos (vectorMiddletonChannelPDFReal_pos hP hv hB _ _)
    have h1 : 0 < (M : ℝ)⁻¹ * k 1 y :=
      mul_pos hMpos (vectorMiddletonChannelPDFReal_pos hP hv hB _ _)
    have hne : (1 : Fin M) ≠ 0 := fun h ↦ by
      have hv1 := congrArg Fin.val h
      change 1 % M = 0 at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : Fin M ↦ (M : ℝ)⁻¹ * k m y)
      (show ({0, 1} : Finset (Fin M)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun m _ _ ↦ mul_nonneg hMpos.le (vectorMiddletonChannelPDFReal_pos hP hv hB _ _).le)
    rw [Finset.sum_pair hne.symm] at hsub
    have hlt : (M : ℝ)⁻¹ * k 0 y < vectorBpskMiddletonOutputPDF (1 / 20) 1 5 c y :=
      lt_of_lt_of_le (lt_add_of_pos_right _ h1) hsub
    have hden : 0 < vectorBpskMiddletonOutputPDF (1 / 20) 1 5 c y + (M : ℝ)⁻¹ * k 0 y := by linarith
    linarith [(div_eq_div_iff (by norm_num) hden.ne').mp hy]
  rw [hS] at hS0; exact one_ne_zero hS0
end SharedHelpers

/-! ### 2. Code (a): Length-5 Binary Repetition Code (`MIND.tex:434`) -/
section RepetitionCode
/-- Range of `repetitionBlockEncoder n hn` equals `TauCeti.repetitionCode (ZMod 2) (Fin n)`. -/
theorem repetitionBlockEncoder_range_eq_repetitionCode (n : ℕ) (hn : 0 < n) :
    Set.range (repetitionBlockEncoder n hn).encode =
      (TauCeti.repetitionCode (ZMod 2) (Fin n) : Set (Fin n → ZMod 2)) := by
  ext x; simp only [Set.mem_range, SetLike.mem_coe, TauCeti.mem_repetitionCode]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b 0, hb⟩, fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, ha⟩⟩
/-- The length-5 binary repetition code has exact minimum Hamming distance `5`. -/
theorem hammingMinDist_repetitionFive :
    Set.hammingMinDist (TauCeti.repetitionCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)) = 5 := by
  let C := TauCeti.repetitionCode (ZMod 2) (Fin 5)
  have h1mem : (1 : Fin 5 → ZMod 2) ∈ C := by rw [TauCeti.mem_repetitionCode]; exact ⟨1, rfl⟩
  have h1ne : (1 : Fin 5 → ZMod 2) ≠ 0 := by decide
  refine le_antisymm ?_ ?_
  · have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem h1mem h1ne
    rwa [show hammingNorm (1 : Fin 5 → ZMod 2) = 5 by decide] at hle
  · have hne : C.toAddSubgroup ≠ ⊥ := fun h ↦
      h1ne (AddSubgroup.mem_bot.mp (h ▸ (h1mem : (1 : Fin 5 → ZMod 2) ∈ C.toAddSubgroup)))
    refine (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hne).mpr fun x hx hx0 ↦ ?_
    change x ∈ C at hx; rw [TauCeti.mem_repetitionCode] at hx; obtain ⟨a, rfl⟩ := hx
    have ha : a ≠ 0 := fun h ↦ hx0 (by simp [h])
    simp [hammingNorm, ha]
/-- Antipodal BPSK codebook of the length-5 binary repetition code. -/
def repFiveBpskCodeword : Fin 2 → (Fin 5 → ℝ) := fun m _ ↦ bpskCodeword m
/-- Definitional unfolding of `repFiveBpskCodeword`. -/
theorem repFiveBpskCodeword_def :
    repFiveBpskCodeword = fun (m : Fin 2) (_ : Fin 5) ↦ bpskCodeword m := rfl
/-- Pointwise evaluation of `repFiveBpskCodeword`. -/
@[simp, grind =] theorem repFiveBpskCodeword_apply (m : Fin 2) (k : Fin 5) :
    repFiveBpskCodeword m k = bpskCodeword m := rfl
/-- `repFiveBpskCodeword` matches `encodeToBpskCodeword (repetitionBlockEncoder 5 _)`. -/
theorem repFiveBpskCodeword_eq_encodeToBpsk (m : Fin 2) (k : Fin 5) :
    repFiveBpskCodeword m k =
      encodeToBpskCodeword (repetitionBlockEncoder 5 (by norm_num)) m k := by
  fin_cases m
  · change (1 : ℝ) = zmod2ToBpsk ((repetitionBlockEncoder 5 (by norm_num)).encode
      (bitsEquivFin 1 0) k); rw [bitsEquivFin_zero]; simp
  · change (-1 : ℝ) = zmod2ToBpsk ((repetitionBlockEncoder 5 (by norm_num)).encode
      (bitsEquivFin 1 1) k); rw [bitsEquivFin_one (by norm_num)]; simp
private lemma repFive_witness : repFiveBpskCodeword 0 = (fun _ ↦ 1) ∧
    (∀ m k, repFiveBpskCodeword m k = 1 ∨ repFiveBpskCodeword m k = -1) ∧
    repFiveBpskCodeword 1 0 = -1 ∧
    (Finset.univ.filter fun k : Fin 4 ↦ repFiveBpskCodeword 1 k.succ = -1).card ≤ 4 ∧
    (∀ m : Fin 2, m ≠ 0 →
      2 ≤ (Finset.univ.filter fun k : Fin 4 ↦ repFiveBpskCodeword m k.succ = -1).card) := by
  refine ⟨rfl, fun m _ ↦ by fin_cases m <;> simp, rfl,
    (Finset.card_filter_le _ _).trans (by simp), fun m hm ↦ ?_⟩
  fin_cases m
  · exact absurd rfl hm
  · simp
section
variable {P : ℝ} (hP : P ∈ Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0)
include hP hv hB
/-- Global optimality of `vectorBpskMiddletonOptimalDiscriminator` for length-5 repetition. -/
theorem repFiveBpskMiddleton_supervisedVectorValue_le_optimal {D : Fin 2 → (Fin 5 → ℝ) → ℝ}
    (hD_Ioo : ∀ m y, D m y ∈ Ioo (0 : ℝ) 1)
    (hint1 : ∀ m, Integrable (fun y ↦ Real.log (D m y))
      (vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword))
    (hint2 : ∀ m, Integrable (fun y ↦ Real.log (1 - D m y))
      (vectorMiddletonChannelMeasure P v B (repFiveBpskCodeword m))) :
    supervisedVectorValue (PMF.uniformFintype (Fin 2))
        (vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword)
        (fun m ↦ vectorMiddletonChannelMeasure P v B (repFiveBpskCodeword m)) D ≤
      supervisedVectorValue (PMF.uniformFintype (Fin 2))
        (vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword)
        (fun m ↦ vectorMiddletonChannelMeasure P v B (repFiveBpskCodeword m))
        (vectorBpskMiddletonOptimalDiscriminator P v B repFiveBpskCodeword) :=
  vectorBpskMiddleton_supervisedVectorValue_le_optimal hP hv hB _ hD_Ioo hint1 hint2
/-- Four-way MIND/MAP decoding equivalence for length-5 repetition over Middleton. -/
theorem repFiveBpskMiddleton_isSupervisedMINDDecoder_tfae (g : (Fin 5 → ℝ) → Fin 2) : List.TFAE
    [IsSupervisedMINDDecoder (vectorBpskMiddletonOptimalDiscriminator P v B repFiveBpskCodeword) g,
     IsMinPosteriorInfoDecoder
       (posteriorInfo (vectorBpskMiddletonPosterior P v B repFiveBpskCodeword)) id g,
     IsMaxLogPosteriorDecoder (vectorBpskMiddletonPosterior P v B repFiveBpskCodeword) id g,
     IsLogMAPDecoder (vectorBpskMiddletonPosterior P v B repFiveBpskCodeword) id g] :=
  vectorBpskMiddleton_isSupervisedMINDDecoder_tfae hP hv hB repFiveBpskCodeword g
/-- MaxL Middleton decoder is a supervised MIND decoder for length-5 repetition. -/
theorem isSupervisedMINDDecoder_repFiveMaxLMiddleton : IsSupervisedMINDDecoder
    (vectorBpskMiddletonOptimalDiscriminator P v B repFiveBpskCodeword)
    (vectorBpskMaxLMiddletonDecoder P v B repFiveBpskCodeword) :=
  isSupervisedMINDDecoder_vectorBpskMaxLMiddletonDecoder hP hv hB repFiveBpskCodeword
/-- Almost-sure convergence of `mcCondEntropyEst` for length-5 repetition over Middleton. -/
theorem repFiveBpskMiddleton_tendsto_mcCondEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword), Tendsto (fun N : ℕ ↦
      mcCondEntropyEst (discriminatorPosterior
        (vectorBpskMiddletonOptimalDiscriminator P v B repFiveBpskCodeword)) N ys) atTop
    (𝓝 (conditionalEntropyBits (vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword)
      (vectorBpskMiddletonPosterior P v B repFiveBpskCodeword))) :=
  vectorBpskMiddleton_tendsto_mcCondEntropyEst_ae hP hv hB repFiveBpskCodeword
/-- Almost-sure convergence of `mcErrorProbEst` for length-5 repetition over Middleton. -/
theorem repFiveBpskMiddleton_tendsto_mcErrorProbEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword), Tendsto (fun N : ℕ ↦
      mcErrorProbEst (discriminatorPosterior
        (vectorBpskMiddletonOptimalDiscriminator P v B repFiveBpskCodeword)) N ys) atTop
    (𝓝 (posteriorDecodingErrorProb (vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword)
      (vectorBpskMiddletonPosterior P v B repFiveBpskCodeword)
      (vectorBpskMaxLMiddletonDecoder P v B repFiveBpskCodeword))) :=
  vectorBpskMiddleton_tendsto_mcErrorProbEst_ae hP hv hB repFiveBpskCodeword
/-- Almost-sure convergence of `mcSourceEntropyEst` for length-5 repetition over Middleton. -/
theorem repFiveBpskMiddleton_tendsto_mcSourceEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 5 2 P v B repFiveBpskCodeword), Tendsto (fun N : ℕ ↦
      mcSourceEntropyEst (discriminatorPosterior
        (vectorBpskMiddletonOptimalDiscriminator P v B repFiveBpskCodeword)) N ys) atTop
    (𝓝 (sourceEntropyBits fun _ : Fin 2 ↦ (2 : ℝ)⁻¹)) :=
  vectorBpskMiddleton_tendsto_mcSourceEntropyEst_ae hP hv hB repFiveBpskCodeword
end
/-- MaxL Middleton strictly beats naive AWGN for length-5 repetition (`P=1/20, v=1, B=5`). -/
theorem repFiveBpskMiddleton_maxL_errorProb_lt_naiveAwgn : posteriorDecodingErrorProb
      (vectorBpskMiddletonOutputMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword)
      (vectorBpskMiddletonPosterior (1 / 20) 1 5 repFiveBpskCodeword)
      (vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 repFiveBpskCodeword) <
    posteriorDecodingErrorProb
      (vectorBpskMiddletonOutputMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword)
      (vectorBpskMiddletonPosterior (1 / 20) 1 5 repFiveBpskCodeword)
      (vectorBpskNaiveAwgnDecoder repFiveBpskCodeword) :=
  let ⟨h0, hpm, h10, h4, hwt⟩ := repFive_witness
  vectorBpskMiddleton_maxL_errorProb_lt_of_witness repFiveBpskCodeword h0 hpm 1 h10 h4 hwt
/-- Genie-aided MAP strictly beats blind decoders for length-5 repetition (`P=1/20, v=1, B=5`). -/
theorem repFiveBpskMiddleton_genie_errorProb_lt_of_blind (g : (Fin 5 → ℝ) → Fin 2) :
    posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword)
        (vectorBpskGeniePosterior 1 5 repFiveBpskCodeword)
        (vectorBpskGenieDecoder 1 5 repFiveBpskCodeword) <
      posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword)
        (vectorBpskGeniePosterior 1 5 repFiveBpskCodeword) (fun z ↦ g z.2) :=
  let ⟨h0, hpm, h10, h4, hwt⟩ := repFive_witness
  vectorBpskMiddleton_genie_errorProb_lt_of_witness repFiveBpskCodeword h0 hpm 1 h10 h4 hwt g
/-- Genie-aided MAP strictly beats blind MaxL Middleton for length-5 repetition. -/
theorem repFiveBpskMiddleton_genie_errorProb_lt_maxL :
    posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword)
        (vectorBpskGeniePosterior 1 5 repFiveBpskCodeword)
        (vectorBpskGenieDecoder 1 5 repFiveBpskCodeword) <
      posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword)
        (vectorBpskGeniePosterior 1 5 repFiveBpskCodeword)
        (fun z ↦ vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 repFiveBpskCodeword z.2) :=
  repFiveBpskMiddleton_genie_errorProb_lt_of_blind _
/-- Joint benchmark summary for length-5 repetition over Middleton (`P = 1/20, v = 1, B = 5`). -/
theorem repFiveBpskMiddleton_benchmark_joint_summary :
    let μ := vectorBpskMiddletonOutputMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword
    let gJ := vectorBpskGenieJointMeasure 5 2 (1 / 20) 1 5 repFiveBpskCodeword
    let p := vectorBpskMiddletonPosterior (1 / 20) 1 5 repFiveBpskCodeword
    let pG := vectorBpskGeniePosterior 1 5 repFiveBpskCodeword
    let D := vectorBpskMiddletonOptimalDiscriminator (1 / 20) 1 5 repFiveBpskCodeword
    let gM := vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 repFiveBpskCodeword
    let gG := vectorBpskGenieDecoder 1 5 repFiveBpskCodeword
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure gJ ∧ supervisedVectorValue
      (PMF.uniformFintype (Fin 2)) μ (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5
        (repFiveBpskCodeword m)) (fun _ _ ↦ (1 / 2 : ℝ)) < supervisedVectorValue
      (PMF.uniformFintype (Fin 2)) μ (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5
        (repFiveBpskCodeword m)) D ∧ IsSupervisedMINDDecoder D gM ∧ IsLogMAPDecoder p id gM ∧
    posteriorDecodingErrorProb μ p gM < posteriorDecodingErrorProb μ p (vectorBpskNaiveAwgnDecoder
      repFiveBpskCodeword) ∧ posteriorDecodingErrorProb gJ pG gG < posteriorDecodingErrorProb gJ pG
      (fun z ↦ gM z.2) ∧ (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦
      mcCondEntropyEst (discriminatorPosterior D) N ys) atTop (𝓝 (conditionalEntropyBits μ p))) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcErrorProbEst
      (discriminatorPosterior D) N ys) atTop (𝓝 (posteriorDecodingErrorProb μ p gM))) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcSourceEntropyEst
      (discriminatorPosterior D) N ys) atTop (𝓝 (sourceEntropyBits fun _ : Fin 2 ↦ (2 : ℝ)⁻¹))) :=
  have hP : (1 / 20 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  ⟨isProbabilityMeasure_vectorBpskMiddletonOutputMeasure hP one_ne_zero (by norm_num) _,
    isProbabilityMeasure_vectorBpskGenieJointMeasure hP one_ne_zero (by norm_num) _,
    coded_half_lt_opt (by decide) _, isSupervisedMINDDecoder_repFiveMaxLMiddleton hP one_ne_zero
    (by norm_num), isLogMAPDecoder_vectorBpskMaxLMiddletonDecoder hP one_ne_zero (by norm_num) _,
    repFiveBpskMiddleton_maxL_errorProb_lt_naiveAwgn, repFiveBpskMiddleton_genie_errorProb_lt_maxL,
    repFiveBpskMiddleton_tendsto_mcCondEntropyEst_ae hP one_ne_zero (by norm_num),
    repFiveBpskMiddleton_tendsto_mcErrorProbEst_ae hP one_ne_zero (by norm_num),
    repFiveBpskMiddleton_tendsto_mcSourceEntropyEst_ae hP one_ne_zero (by norm_num)⟩
end RepetitionCode

/-! ### 3. Code (b): `(7, 4)` Binary Hamming Code (`MIND.tex:434`) -/
section Hamming74Code
/-- Standard `3 × 7` binary Hamming parity-check matrix whose `j`-th column is the `3`-bit
binary representation of `j + 1`. -/
def hamming743Matrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ if Nat.testBit (j.1 + 1) i.1 then 1 else 0
/-- Definitional unfolding of `hamming743Matrix`. -/
theorem hamming743Matrix_def :
    hamming743Matrix = Matrix.of fun i j ↦ if Nat.testBit (j.1 + 1) i.1 then 1 else 0 := rfl
/-- Pointwise evaluation of `hamming743Matrix`. -/
@[simp] theorem hamming743Matrix_apply (i : Fin 3) (j : Fin 7) :
    hamming743Matrix i j = if Nat.testBit (j.1 + 1) i.1 then 1 else 0 := rfl
private lemma nonzeroBitVec3_pos (v : TauCeti.NonzeroBitVec 3) :
    0 < (v.1 0).val + 2 * (v.1 1).val + 4 * (v.1 2).val := by
  by_contra h0
  have hv0 : (v.1 0).val = 0 := by omega
  have hv1 : (v.1 1).val = 0 := by omega
  have hv2 : (v.1 2).val = 0 := by omega
  exact v.2 (funext fun i ↦ ZMod.val_injective 2 (by fin_cases i <;> simp [hv0, hv1, hv2]))
/-- Coordinate bijection `Fin 7 ≃ TauCeti.NonzeroBitVec 3` matching `hamming743Matrix` columns. -/
def hamming7IndexEquiv : Fin 7 ≃ TauCeti.NonzeroBitVec 3 where
  toFun j := ⟨fun i ↦ hamming743Matrix i j, by fin_cases j <;> decide⟩
  invFun v := ⟨(v.1 0).val + 2 * (v.1 1).val + 4 * (v.1 2).val - 1, by
    have h0 := nonzeroBitVec3_pos v
    have hlt0 := ZMod.val_lt (v.1 0); have hlt1 := ZMod.val_lt (v.1 1)
    have hlt2 := ZMod.val_lt (v.1 2); omega⟩
  left_inv j := by fin_cases j <;> decide
  right_inv v := by
    apply TauCeti.NonzeroBitVec.ext; ext i
    rcases zmod2_eq_zero_or_one (v.1 0) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (v.1 1) with hb | hb <;>
      rcases zmod2_eq_zero_or_one (v.1 2) with hc | hc
    · exact absurd (funext fun k ↦ by fin_cases k <;> assumption) v.2
    all_goals
      simp only [hamming743Matrix_apply]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ha, hb, hc] <;> decide
/-- `hamming743Matrix` agrees entrywise with `TauCeti.hammingParityCheckMatrix 3` reindexed via
`hamming7IndexEquiv`. -/
theorem hamming743Matrix_eq_hammingParityCheckMatrix (i : Fin 3) (j : Fin 7) :
    hamming743Matrix i j = TauCeti.hammingParityCheckMatrix 3 i (hamming7IndexEquiv j) := rfl
private lemma hamming7IndexEquiv_val (j : Fin 7) (i : Fin 3) :
    (hamming7IndexEquiv j).1 i = hamming743Matrix i j := rfl
/-- Linear isomorphism between `hamming743Matrix.checkedBy` and `TauCeti.binaryHammingCode 3`. -/
def hamming743CheckedByEquivBinaryHamming3 :
    hamming743Matrix.checkedBy ≃ₗ[ZMod 2] TauCeti.binaryHammingCode 3 where
  toFun x := ⟨fun v ↦ x.1 (hamming7IndexEquiv.symm v), by
    rw [TauCeti.mem_binaryHammingCode_iff]; ext i
    have hsyn := congrFun (Matrix.mem_checkedBy_iff.mp x.2) i
    rw [Matrix.mulVec, dotProduct] at hsyn
    rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hamming7IndexEquiv.sum_comp]; simpa [hamming7IndexEquiv_val, mul_comm] using hsyn⟩
  invFun y := ⟨fun j ↦ y.1 (hamming7IndexEquiv j), by
    rw [Matrix.mem_checkedBy_iff]; ext i
    have hy := congrFun ((TauCeti.mem_binaryHammingCode_iff).mp y.2) i
    rw [Finset.sum_apply] at hy; simp only [Pi.smul_apply, smul_eq_mul] at hy
    rw [← hamming7IndexEquiv.sum_comp] at hy; rw [Matrix.mulVec, dotProduct]
    simpa [hamming7IndexEquiv_val, mul_comm] using hy⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv x := Subtype.ext (funext fun j ↦ congrArg x.1 (hamming7IndexEquiv.symm_apply_apply j))
  right_inv y := Subtype.ext (funext fun v ↦ congrArg y.1 (hamming7IndexEquiv.apply_symm_apply v))
/-- Every nonzero codeword of `hamming743Matrix.checkedBy` has Hamming weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix {x : Fin 7 → ZMod 2}
    (hx : x ∈ hamming743Matrix.checkedBy) (hx0 : x ≠ 0) : 3 ≤ hammingNorm x := by
  let y := hamming743CheckedByEquivBinaryHamming3 ⟨x, hx⟩
  have hy0 : y.1 ≠ 0 := fun h ↦ hx0 (funext fun j ↦ by
    have hj := congrFun h (hamming7IndexEquiv j)
    simpa [y, hamming743CheckedByEquivBinaryHamming3] using hj)
  have hw := TauCeti.three_le_hammingNorm_of_mem_binaryHammingCode y.2 hy0
  rwa [show y.1 = x ∘ hamming7IndexEquiv.symm from rfl,
    Equiv.hammingNorm_comp hamming7IndexEquiv.symm x] at hw
/-- The dimension of `hamming743Matrix.checkedBy` over `ZMod 2` equals `4`. -/
theorem finrank_checkedBy_hamming743Matrix :
    Module.finrank (ZMod 2) hamming743Matrix.checkedBy = 4 := by
  rw [hamming743CheckedByEquivBinaryHamming3.finrank_eq,
    TauCeti.parameters_binaryHammingCode_three.2.1]
/-- The minimum Hamming distance of `hamming743Matrix.checkedBy` equals `3`. -/
theorem hammingMinDist_checkedBy_hamming743Matrix :
    Set.hammingMinDist (hamming743Matrix.checkedBy : Set (Fin 7 → ZMod 2)) = 3 := by
  let w : Fin 7 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0]
  have hw_mem : w ∈ hamming743Matrix.checkedBy :=
    Matrix.mem_checkedBy_iff.mpr (by ext i; fin_cases i <;> decide)
  have hw0 : w ≠ 0 := by decide
  refine le_antisymm ?_ ?_
  · have hle := Set.hammingMinDist_le_hammingNorm hamming743Matrix.checkedBy.zero_mem hw_mem hw0
    rwa [show hammingNorm w = 3 by decide] at hle
  · have hne : hamming743Matrix.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦
      hw0 (AddSubgroup.mem_bot.mp (h ▸ (hw_mem : w ∈ hamming743Matrix.checkedBy.toAddSubgroup)))
    exact (Set.le_hammingMinDist_iff_hammingNorm
      (E := hamming743Matrix.checkedBy.toAddSubgroup) hne).mpr fun x hx hx0 ↦
      three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix hx hx0
/-- Explicit `4 × 7` generator matrix for `hamming743Matrix.checkedBy`. -/
def hamming74GeneratorMatrix : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  ![![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 0],
    ![0, 1, 0, 1, 0, 1, 0], ![1, 1, 0, 1, 0, 0, 1]]
/-- Parity-check orthogonality `H * Gᵀ = 0` for `hamming743Matrix` and
`hamming74GeneratorMatrix`. -/
theorem hamming743Matrix_mul_generator_transpose :
    hamming743Matrix * hamming74GeneratorMatrix.transpose = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Linear independence of the `4` rows of `hamming74GeneratorMatrix` over `ZMod 2`. -/
theorem linearIndependent_hamming74GeneratorMatrix_row :
    LinearIndependent (ZMod 2) hamming74GeneratorMatrix.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hc (k : Fin 7) : ∑ j : Fin 4, g j * hamming74GeneratorMatrix j k = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg k
  have h2 : g 0 = 0 := by simpa [hamming74GeneratorMatrix, Fin.sum_univ_four] using hc 2
  have h4 : g 1 = 0 := by simpa [hamming74GeneratorMatrix, Fin.sum_univ_four] using hc 4
  have h5 : g 2 = 0 := by simpa [hamming74GeneratorMatrix, Fin.sum_univ_four] using hc 5
  have h6 : g 3 = 0 := by simpa [hamming74GeneratorMatrix, Fin.sum_univ_four] using hc 6
  fin_cases i <;> assumption
/-- `hamming74GeneratorMatrix` is a generator matrix of `hamming743Matrix.checkedBy`. -/
theorem isGeneratorMatrix_hamming74GeneratorMatrix :
    hamming743Matrix.checkedBy.IsGeneratorMatrix hamming74GeneratorMatrix := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]
  refine Submodule.eq_of_le_of_finrank_eq
    (Matrix.generatedBy_le_checkedBy_iff.mpr hamming743Matrix_mul_generator_transpose) ?_
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy hamming74GeneratorMatrix)
    linearIndependent_hamming74GeneratorMatrix_row
  rw [Fintype.card_fin] at hcard
  rw [← hcard, finrank_checkedBy_hamming743Matrix]
/-- Length, dimension, and minimum distance match `TauCeti.parameters_binaryHammingCode_three`. -/
theorem hamming743CheckedBy_parameters_eq_binaryHamming3 :
    Fintype.card (Fin 7) = Fintype.card (TauCeti.NonzeroBitVec 3) ∧
    Module.finrank (ZMod 2) hamming743Matrix.checkedBy =
      Module.finrank (ZMod 2) (TauCeti.binaryHammingCode 3) ∧
    Set.hammingMinDist (hamming743Matrix.checkedBy : Set (Fin 7 → ZMod 2)) =
      Set.hammingMinDist (TauCeti.binaryHammingCode 3 : Set (TauCeti.NonzeroBitVec 3 →
        ZMod 2)) := by
  have hp := TauCeti.parameters_binaryHammingCode_three
  rw [Fintype.card_fin, hamming743CheckedByEquivBinaryHamming3.finrank_eq,
    hammingMinDist_checkedBy_hamming743Matrix, hp.1, hp.2.2.1]
  exact ⟨rfl, rfl, rfl⟩
/-- `(7, 4)` binary Hamming block encoder `b ↦ b ᵥ* hamming74GeneratorMatrix`. -/
def hamming74BlockEncoder : BlockEncoder 4 7 (ZMod 2) where
  encode b := b ᵥ* hamming74GeneratorMatrix
  injective b₁ b₂ h := by
    have hdiff : (b₁ - b₂) ᵥ* hamming74GeneratorMatrix = 0 := by
      rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr h
    rw [Matrix.vecMul_eq_sum] at hdiff
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp
      linearIndependent_hamming74GeneratorMatrix_row (b₁ - b₂) hdiff))
/-- The `(7, 4)` binary Hamming code has code rate `4 / 7`. -/
theorem codeRate_hamming74 : codeRate 4 7 = 4 / 7 := by simp
/-- The range of `hamming74BlockEncoder.encode` equals `hamming743Matrix.checkedBy`. -/
theorem hamming74BlockEncoder_range_eq :
    Set.range hamming74BlockEncoder.encode =
      (hamming743Matrix.checkedBy : Set (Fin 7 → ZMod 2)) := by
  ext x; have hgen := isGeneratorMatrix_hamming74GeneratorMatrix
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hgen
  simp only [Set.mem_range, SetLike.mem_coe]; rw [← hgen, Matrix.mem_generatedBy_iff]; rfl
/-- Antipodal BPSK codebook of the `(7, 4)` binary Hamming code. -/
noncomputable def hamming74BpskCodeword : Fin 16 → (Fin 7 → ℝ) :=
  encodeToBpskCodeword hamming74BlockEncoder
/-- The all-zero message encodes to the all-`+1` BPSK codeword. -/
theorem hamming74BpskCodeword_zero : hamming74BpskCodeword 0 = fun _ ↦ 1 :=
  encodeToBpskCodeword_zero hamming74BlockEncoder (by simp [hamming74BlockEncoder])
/-- Message `1` has `-1` in coordinate `0`. -/
theorem hamming74BpskCodeword_one_zero : hamming74BpskCodeword 1 0 = -1 := by
  rw [hamming74BpskCodeword, encodeToBpskCodeword_apply, zmod2ToBpsk_eq_neg_one_iff]
  change (hamming74BlockEncoder.encode (bitsEquivFin 4 1)) 0 = 1
  rw [bitsEquivFin_one (by norm_num)]; change (Pi.single 0 1 ᵥ* hamming74GeneratorMatrix) 0 = 1
  rw [Matrix.single_vecMul, one_smul]; decide
/-- Message `1` has at most `4` entries equal to `-1` in coordinates `1, ..., 6`. -/
theorem hamming74BpskCodeword_one_succ_card_le :
    (Finset.univ.filter fun k : Fin 6 ↦ hamming74BpskCodeword 1 k.succ = -1).card ≤ 4 := by
  have hb : bitsEquivFin 4 1 = Pi.single 0 1 := bitsEquivFin_one (by norm_num)
  have hsub : (Finset.univ.filter fun k : Fin 6 ↦ hamming74BpskCodeword 1 k.succ = -1) ⊆
      ({0, 1} : Finset (Fin 6)) := by
    intro k hk; have hk' := (Finset.mem_filter.mp hk).2
    simp only [hamming74BpskCodeword, encodeToBpskCodeword_apply, zmod2ToBpsk_eq_neg_one_iff,
      hamming74BlockEncoder, hb, Matrix.single_vecMul, one_smul, Matrix.row_apply] at hk'
    fin_cases k <;> simp_all [hamming74GeneratorMatrix]
  exact (Finset.card_le_card hsub).trans (by decide)
/-- Every nonzero message in `(7, 4)` Hamming has `≥ 2` entries `-1` in coordinates `1, ..., 6`. -/
theorem two_le_hamming74BpskCodeword_succ_card (m : Fin 16) (hm : m ≠ 0) :
    2 ≤ (Finset.univ.filter fun k : Fin 6 ↦ hamming74BpskCodeword m k.succ = -1).card := by
  let u := bitsEquivFin 4 m; have hu : u ≠ 0 := fun h ↦ hm ((bitsEquivFin_eq_zero_iff 4 m).mp h)
  let y := hamming74BlockEncoder.encode u
  have hy_mem : y ∈ hamming743Matrix.checkedBy :=
    show y ∈ (hamming743Matrix.checkedBy : Set _) from
      hamming74BlockEncoder_range_eq ▸ ⟨u, rfl⟩
  have hy0 : y ≠ 0 := fun h ↦ hu (hamming74BlockEncoder.injective
    (h.trans (by simp [hamming74BlockEncoder] : hamming74BlockEncoder.encode 0 = 0).symm))
  have hw3 := three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix hy_mem hy0
  have hsub : (Finset.univ.filter fun i : Fin 7 ↦ y i ≠ 0) ⊆
      insert 0 ((Finset.univ.filter fun k : Fin 6 ↦ y k.succ ≠ 0).image Fin.succ) := by
    intro i hi; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact Finset.mem_insert_self 0 _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
  have hle : hammingNorm y ≤ 1 + (Finset.univ.filter fun k : Fin 6 ↦ y k.succ ≠ 0).card := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.succ_inj.mp h), add_comm]
  have heq : (Finset.univ.filter fun k : Fin 6 ↦ y k.succ ≠ 0) =
      (Finset.univ.filter fun k : Fin 6 ↦ hamming74BpskCodeword m k.succ = -1) := by
    ext k; simp [y, u, hamming74BpskCodeword, zmod2_ne_zero_iff]
  have hcard := congrArg Finset.card heq; omega
section
variable {P : ℝ} (hP : P ∈ Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0)
include hP hv hB
/-- Global optimality of `vectorBpskMiddletonOptimalDiscriminator` for `(7, 4)` Hamming. -/
theorem hamming74BpskMiddleton_supervisedVectorValue_le_optimal {D : Fin 16 → (Fin 7 → ℝ) → ℝ}
    (hD_Ioo : ∀ m y, D m y ∈ Ioo (0 : ℝ) 1)
    (hint1 : ∀ m, Integrable (fun y ↦ Real.log (D m y))
      (vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword))
    (hint2 : ∀ m, Integrable (fun y ↦ Real.log (1 - D m y))
      (vectorMiddletonChannelMeasure P v B (hamming74BpskCodeword m))) :
    supervisedVectorValue (PMF.uniformFintype (Fin 16))
        (vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword)
        (fun m ↦ vectorMiddletonChannelMeasure P v B (hamming74BpskCodeword m)) D ≤
      supervisedVectorValue (PMF.uniformFintype (Fin 16))
        (vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword)
        (fun m ↦ vectorMiddletonChannelMeasure P v B (hamming74BpskCodeword m))
        (vectorBpskMiddletonOptimalDiscriminator P v B hamming74BpskCodeword) :=
  vectorBpskMiddleton_supervisedVectorValue_le_optimal hP hv hB _ hD_Ioo hint1 hint2
/-- Four-way MIND/MAP decoding equivalence for `(7, 4)` Hamming over Middleton. -/
theorem hamming74BpskMiddleton_isSupervisedMINDDecoder_tfae (g : (Fin 7 → ℝ) → Fin 16) : List.TFAE
    [IsSupervisedMINDDecoder
       (vectorBpskMiddletonOptimalDiscriminator P v B hamming74BpskCodeword) g,
     IsMinPosteriorInfoDecoder
       (posteriorInfo (vectorBpskMiddletonPosterior P v B hamming74BpskCodeword)) id g,
     IsMaxLogPosteriorDecoder (vectorBpskMiddletonPosterior P v B hamming74BpskCodeword) id g,
     IsLogMAPDecoder (vectorBpskMiddletonPosterior P v B hamming74BpskCodeword) id g] :=
  vectorBpskMiddleton_isSupervisedMINDDecoder_tfae hP hv hB hamming74BpskCodeword g
/-- MaxL Middleton decoder is a supervised MIND decoder for `(7, 4)` Hamming. -/
theorem isSupervisedMINDDecoder_hamming74MaxLMiddleton : IsSupervisedMINDDecoder
    (vectorBpskMiddletonOptimalDiscriminator P v B hamming74BpskCodeword)
    (vectorBpskMaxLMiddletonDecoder P v B hamming74BpskCodeword) :=
  isSupervisedMINDDecoder_vectorBpskMaxLMiddletonDecoder hP hv hB hamming74BpskCodeword
/-- Almost-sure convergence of `mcCondEntropyEst` for `(7, 4)` Hamming over Middleton. -/
theorem hamming74BpskMiddleton_tendsto_mcCondEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword), Tendsto (fun N : ℕ ↦
      mcCondEntropyEst (discriminatorPosterior
        (vectorBpskMiddletonOptimalDiscriminator P v B hamming74BpskCodeword)) N ys) atTop
    (𝓝 (conditionalEntropyBits (vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword)
      (vectorBpskMiddletonPosterior P v B hamming74BpskCodeword))) :=
  vectorBpskMiddleton_tendsto_mcCondEntropyEst_ae hP hv hB hamming74BpskCodeword
/-- Almost-sure convergence of `mcErrorProbEst` for `(7, 4)` Hamming over Middleton. -/
theorem hamming74BpskMiddleton_tendsto_mcErrorProbEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword), Tendsto (fun N : ℕ ↦
      mcErrorProbEst (discriminatorPosterior
        (vectorBpskMiddletonOptimalDiscriminator P v B hamming74BpskCodeword)) N ys) atTop
    (𝓝 (posteriorDecodingErrorProb
      (vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword)
      (vectorBpskMiddletonPosterior P v B hamming74BpskCodeword)
      (vectorBpskMaxLMiddletonDecoder P v B hamming74BpskCodeword))) :=
  vectorBpskMiddleton_tendsto_mcErrorProbEst_ae hP hv hB hamming74BpskCodeword
/-- Almost-sure convergence of `mcSourceEntropyEst` for `(7, 4)` Hamming over Middleton. -/
theorem hamming74BpskMiddleton_tendsto_mcSourceEntropyEst_ae :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
      vectorBpskMiddletonOutputMeasure 7 16 P v B hamming74BpskCodeword), Tendsto (fun N : ℕ ↦
        mcSourceEntropyEst (discriminatorPosterior
          (vectorBpskMiddletonOptimalDiscriminator P v B hamming74BpskCodeword)) N ys) atTop
      (𝓝 (sourceEntropyBits fun _ : Fin 16 ↦ (16 : ℝ)⁻¹)) :=
  vectorBpskMiddleton_tendsto_mcSourceEntropyEst_ae hP hv hB hamming74BpskCodeword
end
/-- MaxL Middleton strictly beats naive AWGN for `(7, 4)` Hamming (`P=1/20, v=1, B=5`). -/
theorem hamming74BpskMiddleton_maxL_errorProb_lt_naiveAwgn : posteriorDecodingErrorProb
      (vectorBpskMiddletonOutputMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword)
      (vectorBpskMiddletonPosterior (1 / 20) 1 5 hamming74BpskCodeword)
      (vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 hamming74BpskCodeword) <
    posteriorDecodingErrorProb
      (vectorBpskMiddletonOutputMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword)
      (vectorBpskMiddletonPosterior (1 / 20) 1 5 hamming74BpskCodeword)
      (vectorBpskNaiveAwgnDecoder hamming74BpskCodeword) :=
  vectorBpskMiddleton_maxL_errorProb_lt_of_witness hamming74BpskCodeword
    hamming74BpskCodeword_zero (encodeToBpskCodeword_eq_one_or_neg_one hamming74BlockEncoder) 1
    hamming74BpskCodeword_one_zero hamming74BpskCodeword_one_succ_card_le
    two_le_hamming74BpskCodeword_succ_card
/-- Genie-aided MAP strictly beats blind decoders for `(7, 4)` Hamming (`P=1/20, v=1, B=5`). -/
theorem hamming74BpskMiddleton_genie_errorProb_lt_of_blind (g : (Fin 7 → ℝ) → Fin 16) :
    posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword)
        (vectorBpskGeniePosterior 1 5 hamming74BpskCodeword)
        (vectorBpskGenieDecoder 1 5 hamming74BpskCodeword) <
      posteriorDecodingErrorProb
        (vectorBpskGenieJointMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword)
        (vectorBpskGeniePosterior 1 5 hamming74BpskCodeword) (fun z ↦ g z.2) :=
  vectorBpskMiddleton_genie_errorProb_lt_of_witness hamming74BpskCodeword
    hamming74BpskCodeword_zero (encodeToBpskCodeword_eq_one_or_neg_one hamming74BlockEncoder) 1
    hamming74BpskCodeword_one_zero hamming74BpskCodeword_one_succ_card_le
    two_le_hamming74BpskCodeword_succ_card g
/-- Genie-aided MAP strictly beats blind MaxL Middleton for `(7, 4)` Hamming. -/
theorem hamming74BpskMiddleton_genie_errorProb_lt_maxL :
    posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword)
        (vectorBpskGeniePosterior 1 5 hamming74BpskCodeword)
        (vectorBpskGenieDecoder 1 5 hamming74BpskCodeword) <
      posteriorDecodingErrorProb
        (vectorBpskGenieJointMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword)
        (vectorBpskGeniePosterior 1 5 hamming74BpskCodeword)
        (fun z ↦ vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 hamming74BpskCodeword z.2) :=
  hamming74BpskMiddleton_genie_errorProb_lt_of_blind _
/-- Joint benchmark summary for `(7, 4)` Hamming over Middleton (`P = 1/20, v = 1, B = 5`). -/
theorem hamming74BpskMiddleton_benchmark_joint_summary :
    let μ := vectorBpskMiddletonOutputMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword
    let gJ := vectorBpskGenieJointMeasure 7 16 (1 / 20) 1 5 hamming74BpskCodeword
    let p := vectorBpskMiddletonPosterior (1 / 20) 1 5 hamming74BpskCodeword
    let pG := vectorBpskGeniePosterior 1 5 hamming74BpskCodeword
    let D := vectorBpskMiddletonOptimalDiscriminator (1 / 20) 1 5 hamming74BpskCodeword
    let gM := vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 hamming74BpskCodeword
    let gG := vectorBpskGenieDecoder 1 5 hamming74BpskCodeword
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure gJ ∧ supervisedVectorValue
      (PMF.uniformFintype (Fin 16)) μ (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5
        (hamming74BpskCodeword m)) (fun _ _ ↦ (1 / 2 : ℝ)) < supervisedVectorValue
      (PMF.uniformFintype (Fin 16)) μ (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5
        (hamming74BpskCodeword m)) D ∧ IsSupervisedMINDDecoder D gM ∧ IsLogMAPDecoder p id gM ∧
    posteriorDecodingErrorProb μ p gM < posteriorDecodingErrorProb μ p (vectorBpskNaiveAwgnDecoder
      hamming74BpskCodeword) ∧ posteriorDecodingErrorProb gJ pG gG < posteriorDecodingErrorProb gJ
      pG (fun z ↦ gM z.2) ∧ (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦
      mcCondEntropyEst (discriminatorPosterior D) N ys) atTop (𝓝 (conditionalEntropyBits μ p))) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcErrorProbEst
      (discriminatorPosterior D) N ys) atTop (𝓝 (posteriorDecodingErrorProb μ p gM))) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcSourceEntropyEst
      (discriminatorPosterior D) N ys) atTop (𝓝 (sourceEntropyBits fun _ : Fin 16 ↦ (16 : ℝ)⁻¹))) :=
  have hP : (1 / 20 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  ⟨isProbabilityMeasure_vectorBpskMiddletonOutputMeasure hP one_ne_zero (by norm_num) _,
    isProbabilityMeasure_vectorBpskGenieJointMeasure hP one_ne_zero (by norm_num) _,
    coded_half_lt_opt (by decide) _, isSupervisedMINDDecoder_hamming74MaxLMiddleton hP one_ne_zero
    (by norm_num), isLogMAPDecoder_vectorBpskMaxLMiddletonDecoder hP one_ne_zero (by norm_num) _,
    hamming74BpskMiddleton_maxL_errorProb_lt_naiveAwgn,
    hamming74BpskMiddleton_genie_errorProb_lt_maxL,
    hamming74BpskMiddleton_tendsto_mcCondEntropyEst_ae hP one_ne_zero (by norm_num),
    hamming74BpskMiddleton_tendsto_mcErrorProbEst_ae hP one_ne_zero (by norm_num),
    hamming74BpskMiddleton_tendsto_mcSourceEntropyEst_ae hP one_ne_zero (by norm_num)⟩
end Hamming74Code
end Papers.arxiv_2205_07061

