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

public import Papers.arxiv_2205_07061.CodedMiddleton
public import Papers.arxiv_2205_07061.Defs
public import Papers.arxiv_2205_07061.MiddletonChannel
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Rate-1/2 Memory-2 Convolutional Code over the Truncated Middleton Noise Channel

Formalization under standard Lean axioms of the third coded system from Section 6.3
(, `MIND.tex:430-436`, `arXiv:2205.07061v2`): the rate-1/2 memory-2
block-length-18 binary convolutional code with generator polynomials `(1 + D + D^2, 1 + D^2)`
(octal `(7, 5)`) over the truncated Middleton (Bernoulli–Gaussian) noise channel.

## Formalization notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2205_07061

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Rate-1/2 Memory-2 Convolutional Encoder & Linear Code Bridge -/

/-- Rate-1/2 memory-2 convolutional encoder of block length `18` with generator polynomials
`(1 + D + D^2, 1 + D^2)` (octal `(7, 5)`). -/
def convRateHalfMem2Encode (u : Fin 9 → ZMod 2) : Fin 18 → ZMod 2 := fun i ↦
  let t : ℕ := i.1 / 2; have ht : t < 9 := Nat.div_lt_of_lt_mul i.2
  if i.1 % 2 = 0 then u ⟨t, ht⟩ + (if _ : 0 < t then u ⟨t - 1, by omega⟩ else 0) +
    (if _ : 2 ≤ t then u ⟨t - 2, by omega⟩ else 0)
  else u ⟨t, ht⟩ + (if _ : 2 ≤ t then u ⟨t - 2, by omega⟩ else 0)
/-- Definitional unfolding of `convRateHalfMem2Encode`. -/
theorem convRateHalfMem2Encode_def :
    convRateHalfMem2Encode = fun (u : Fin 9 → ZMod 2) (i : Fin 18) ↦
      let t : ℕ := i.1 / 2; have ht : t < 9 := Nat.div_lt_of_lt_mul i.2
      if i.1 % 2 = 0 then u ⟨t, ht⟩ + (if _ : 0 < t then u ⟨t - 1, by omega⟩ else 0) +
        (if _ : 2 ≤ t then u ⟨t - 2, by omega⟩ else 0)
      else u ⟨t, ht⟩ + (if _ : 2 ≤ t then u ⟨t - 2, by omega⟩ else 0) := rfl
/-- Pointwise evaluation of `convRateHalfMem2Encode`. -/
@[simp, grind =] theorem convRateHalfMem2Encode_apply (u : Fin 9 → ZMod 2) (i : Fin 18) :
    convRateHalfMem2Encode u i =
      let t : ℕ := i.1 / 2; have ht : t < 9 := Nat.div_lt_of_lt_mul i.2
      if i.1 % 2 = 0 then u ⟨t, ht⟩ + (if _ : 0 < t then u ⟨t - 1, by omega⟩ else 0) +
        (if _ : 2 ≤ t then u ⟨t - 2, by omega⟩ else 0)
      else u ⟨t, ht⟩ + (if _ : 2 ≤ t then u ⟨t - 2, by omega⟩ else 0) := rfl
private lemma convRateHalfMem2Encode_even (u : Fin 9 → ZMod 2) (t : Fin 9) :
    convRateHalfMem2Encode u ⟨2 * t.1, by omega⟩ = u t +
      (if _ : 0 < t.1 then u ⟨t.1 - 1, by omega⟩ else 0) +
      (if _ : 2 ≤ t.1 then u ⟨t.1 - 2, by omega⟩ else 0) := by
  simp [convRateHalfMem2Encode_apply]
private lemma convRateHalfMem2Encode_odd (u : Fin 9 → ZMod 2) (t : Fin 9) :
    convRateHalfMem2Encode u ⟨2 * t.1 + 1, by omega⟩ =
      u t + (if _ : 2 ≤ t.1 then u ⟨t.1 - 2, by omega⟩ else 0) := by
  rw [convRateHalfMem2Encode_apply]
  simp [show (2 * t.1 + 1) / 2 = t.1 by omega, show (2 * t.1 + 1) % 2 = 1 by omega]
/-- `convRateHalfMem2Encode` maps the all-zero message to `0`. -/
theorem convRateHalfMem2Encode_zero : convRateHalfMem2Encode 0 = 0 := by
  ext i; simp only [convRateHalfMem2Encode_apply, Pi.zero_apply]; split_ifs <;> simp
/-- `convRateHalfMem2Encode` as a `ZMod 2`-linear map. -/
def convRateHalfMem2LinearMap : (Fin 9 → ZMod 2) →ₗ[ZMod 2] (Fin 18 → ZMod 2) where
  toFun := convRateHalfMem2Encode
  map_add' _ _ := by
    ext i; simp only [convRateHalfMem2Encode_apply, Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext i; simp only [convRateHalfMem2Encode_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
/-- Pointwise evaluation of `convRateHalfMem2LinearMap`. -/
@[simp, grind =] theorem convRateHalfMem2LinearMap_apply (u : Fin 9 → ZMod 2) :
    convRateHalfMem2LinearMap u = convRateHalfMem2Encode u := rfl
/-- `convRateHalfMem2Encode` is injective by causal strong induction on odd coordinates. -/
theorem convRateHalfMem2Encode_injective : Function.Injective convRateHalfMem2Encode := by
  intro u₁ u₂ h
  have haux : ∀ t : ℕ, ∀ ht : t < 9, u₁ ⟨t, ht⟩ = u₂ ⟨t, ht⟩ := fun t ↦
    Nat.strong_induction_on t fun t ih ht ↦ by
      have hodd := congrFun h ⟨2 * t + 1, by omega⟩
      rw [convRateHalfMem2Encode_odd u₁ ⟨t, ht⟩, convRateHalfMem2Encode_odd u₂ ⟨t, ht⟩] at hodd
      dsimp only at hodd; split_ifs at hodd with h2
      · have hp := ih (t - 2) (by omega) (by omega); rw [hp] at hodd; exact add_right_cancel hodd
      · simpa using hodd
  exact funext fun i ↦ haux i.1 i.2
/-- Binary block encoder for the `(18, 9)` rate-1/2 memory-2 convolutional code. -/
def convRateHalfMem2BlockEncoder : BlockEncoder 9 18 (ZMod 2) where
  encode := convRateHalfMem2Encode
  injective := convRateHalfMem2Encode_injective
/-- Pointwise evaluation of `convRateHalfMem2BlockEncoder.encode`. -/
@[simp, grind =] theorem convRateHalfMem2BlockEncoder_apply (u : Fin 9 → ZMod 2) (i : Fin 18) :
    convRateHalfMem2BlockEncoder.encode u i = convRateHalfMem2Encode u i := rfl
/-- The `(18, 9)` convolutional code has code rate `1 / 2`. -/
theorem codeRate_conv18 : codeRate 9 18 = 1 / 2 := by norm_num [codeRate_apply]
/-- The `(18, 9)` rate-1/2 memory-2 convolutional code as a binary linear code. -/
def convRateHalfMem2Code : TauCeti.LinearCode (ZMod 2) (Fin 18) :=
  LinearMap.range convRateHalfMem2LinearMap
/-- Membership characterization for `convRateHalfMem2Code`. -/
@[simp, grind =] theorem mem_convRateHalfMem2Code_iff (y : Fin 18 → ZMod 2) :
    y ∈ convRateHalfMem2Code ↔ ∃ u : Fin 9 → ZMod 2, convRateHalfMem2Encode u = y := Iff.rfl
/-- Explicit `9 × 18` generator matrix of `convRateHalfMem2Code`. -/
def convRateHalfMem2GeneratorMatrix : Matrix (Fin 9) (Fin 18) (ZMod 2) :=
  Matrix.of fun r c ↦ convRateHalfMem2Encode (Pi.single r 1) c
/-- Entrywise evaluation of `convRateHalfMem2GeneratorMatrix`. -/
@[simp, grind =] theorem convRateHalfMem2GeneratorMatrix_apply (r : Fin 9) (c : Fin 18) :
    convRateHalfMem2GeneratorMatrix r c = convRateHalfMem2Encode (Pi.single r 1) c := rfl
private lemma vecMul_convRateHalfMem2GeneratorMatrix (u : Fin 9 → ZMod 2) :
    u ᵥ* convRateHalfMem2GeneratorMatrix = convRateHalfMem2Encode u := by
  rw [Matrix.vecMul_eq_sum]
  change (∑ r : Fin 9, u r • convRateHalfMem2LinearMap (Pi.single r 1)) =
    convRateHalfMem2LinearMap u
  simp_rw [← map_smul]; rw [← map_sum]; congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
/-- `convRateHalfMem2GeneratorMatrix` is a generator matrix of `convRateHalfMem2Code`. -/
theorem isGeneratorMatrix_convRateHalfMem2GeneratorMatrix :
    convRateHalfMem2Code.IsGeneratorMatrix convRateHalfMem2GeneratorMatrix := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  refine ⟨fun x hx ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (mem_convRateHalfMem2Code_iff x).mp hx
    exact ⟨u, vecMul_convRateHalfMem2GeneratorMatrix u⟩
  · rw [vecMul_convRateHalfMem2GeneratorMatrix, mem_convRateHalfMem2Code_iff]; exact ⟨u, rfl⟩
/-- The `(18, 9)` convolutional code has dimension `9` over `ZMod 2`. -/
theorem finrank_convRateHalfMem2Code : Module.finrank (ZMod 2) convRateHalfMem2Code = 9 := by
  have heq := (LinearEquiv.ofInjective convRateHalfMem2LinearMap
    convRateHalfMem2Encode_injective).finrank_eq
  rw [convRateHalfMem2Code, ← heq, Module.finrank_fin_fun]

/-! ### 2. BPSK Codebook & Structural Weight Bounds -/

/-- Antipodal BPSK codebook of the `(18, 9)` convolutional code. -/
noncomputable def conv18BpskCodeword : Fin 512 → (Fin 18 → ℝ) :=
  encodeToBpskCodeword convRateHalfMem2BlockEncoder
/-- Pointwise evaluation of `conv18BpskCodeword`. -/
@[simp, grind =] theorem conv18BpskCodeword_apply (m : Fin 512) (i : Fin 18) :
    conv18BpskCodeword m i = zmod2ToBpsk (convRateHalfMem2Encode (bitsEquivFin 9 m) i) := rfl
/-- The all-zero message encodes to the all-`+1` BPSK codeword. -/
theorem conv18BpskCodeword_zero : conv18BpskCodeword 0 = fun _ ↦ 1 :=
  encodeToBpskCodeword_zero convRateHalfMem2BlockEncoder convRateHalfMem2Encode_zero
/-- Message `1` has `-1` in coordinate `0`. -/
theorem conv18BpskCodeword_one_zero : conv18BpskCodeword 1 0 = -1 := by
  rw [conv18BpskCodeword, encodeToBpskCodeword_apply, zmod2ToBpsk_eq_neg_one_iff]
  change convRateHalfMem2Encode (bitsEquivFin 9 1) 0 = 1
  rw [bitsEquivFin_one (by norm_num)]; simp [convRateHalfMem2Encode_apply]
private lemma convRateHalfMem2Encode_single_zero (i : Fin 18) (hi : 6 ≤ i.1) :
    convRateHalfMem2Encode (Pi.single 0 1) i = 0 := by
  rw [convRateHalfMem2Encode_apply]; dsimp only
  have h0 : (Pi.single 0 (1 : ZMod 2) : Fin 9 → ZMod 2) ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩ = 0 :=
    Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)) 1
  have h1 : (Pi.single 0 (1 : ZMod 2) : Fin 9 → ZMod 2) ⟨i.1 / 2 - 1, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)) 1
  have h2 : (Pi.single 0 (1 : ZMod 2) : Fin 9 → ZMod 2) ⟨i.1 / 2 - 2, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)) 1
  rw [h0]; split_ifs <;> first | omega | (try rw [h1]); rw [h2]; ring
/-- Message `1` has at most `4` entries equal to `-1` in coordinates `1, ..., 17`. -/
theorem conv18BpskCodeword_one_succ_card_le :
    (Finset.univ.filter fun k : Fin 17 ↦ conv18BpskCodeword 1 k.succ = -1).card ≤ 4 := by
  have hb : bitsEquivFin 9 1 = Pi.single 0 1 := bitsEquivFin_one (by norm_num)
  have hsub : (Finset.univ.filter fun k : Fin 17 ↦ conv18BpskCodeword 1 k.succ = -1) ⊆
      ({0, 1, 3, 4} : Finset (Fin 17)) := by
    intro k hk
    have hk' : convRateHalfMem2Encode (Pi.single 0 1) k.succ = 1 := by
      simpa only [conv18BpskCodeword_apply, zmod2ToBpsk_eq_neg_one_iff, hb] using
        (Finset.mem_filter.mp hk).2
    have hk5 : k.1 < 5 := by
      by_contra hge
      rw [convRateHalfMem2Encode_single_zero k.succ (by simp [Fin.val_succ]; omega)] at hk'
      exact zero_ne_one hk'
    have hk2 : k.1 ≠ 2 := by
      intro hk2
      have hkval : k.succ = ⟨2 * (1 : Fin 9).1 + 1, by omega⟩ := by ext; simp [Fin.val_succ, hk2]
      rw [hkval, convRateHalfMem2Encode_odd] at hk'; simp at hk'
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 3 ∨ k.1 = 4) with h | h | h | h <;>
      simp [Fin.ext_iff, h]
  exact (Finset.card_le_card hsub).trans (by decide)
/-- Every nonzero message in the `(18, 9)` convolutional code has `≥ 2` entries equal to `-1`
in coordinates `1, ..., 17`. -/
theorem two_le_conv18BpskCodeword_succ_card (m : Fin 512) (hm : m ≠ 0) :
    2 ≤ (Finset.univ.filter fun k : Fin 17 ↦ conv18BpskCodeword m k.succ = -1).card := by
  let u := bitsEquivFin 9 m
  have hu : u ≠ 0 := fun h ↦ hm ((bitsEquivFin_eq_zero_iff 9 m).mp h)
  let S : Finset (Fin 9) := Finset.univ.filter fun t ↦ u t ≠ 0
  have hS : S.Nonempty :=
    let ⟨t, ht⟩ := Function.ne_iff.mp hu; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t₀ := S.min' hS
  have ht₀_one : u t₀ = 1 :=
    (zmod2_ne_zero_iff (u t₀)).mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hmin : ∀ s : Fin 9, s < t₀ → u s = 0 := fun s hs ↦ by
    by_contra hne
    exact (Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)).not_gt hs
  let F := Finset.univ.filter fun k : Fin 17 ↦ conv18BpskCodeword m k.succ = -1
  have memF : ∀ k : Fin 17, convRateHalfMem2Encode u k.succ = 1 → k ∈ F := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
      simp only [conv18BpskCodeword_apply, zmod2ToBpsk_eq_neg_one_iff]; exact hk⟩
  have hpair : ∀ k₁ k₂ : Fin 17, k₁ ≠ k₂ → k₁ ∈ F → k₂ ∈ F → 2 ≤ F.card := fun k₁ k₂ hne h1 h2 ↦
    (Finset.card_pair hne).symm.trans_le (Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨h1, Finset.singleton_subset_iff.mpr h2⟩))
  by_cases ht₀_pos : 0 < t₀.1
  · let k₁ : Fin 17 := ⟨2 * t₀.1 - 1, by omega⟩; let k₂ : Fin 17 := ⟨2 * t₀.1, by omega⟩
    have h0 : u ⟨t₀.1 - 1, by omega⟩ = 0 :=
      hmin _ (Fin.mk_lt_mk.mpr (Nat.sub_lt ht₀_pos Nat.zero_lt_one))
    have hk1s : k₁.succ = ⟨2 * t₀.1, by omega⟩ := by ext; simp [k₁]; omega
    have hk2s : k₂.succ = ⟨2 * t₀.1 + 1, by omega⟩ := rfl
    refine hpair k₁ k₂ (Fin.ne_of_val_ne (by simp [k₁, k₂]; omega)) (memF k₁ ?_) (memF k₂ ?_)
    · rw [hk1s, convRateHalfMem2Encode_even]; by_cases ht2 : 2 ≤ t₀.1
      · have h2 : u ⟨t₀.1 - 2, by omega⟩ = 0 :=
          hmin _ (Fin.mk_lt_mk.mpr (Nat.sub_lt ht₀_pos zero_lt_two))
        simp [ht₀_pos, ht2, h0, h2, ht₀_one]
      · simp [ht₀_pos, ht2, h0, ht₀_one]
    · rw [hk2s, convRateHalfMem2Encode_odd]; by_cases ht2 : 2 ≤ t₀.1
      · have h2 : u ⟨t₀.1 - 2, by omega⟩ = 0 :=
          hmin _ (Fin.mk_lt_mk.mpr (Nat.sub_lt ht₀_pos zero_lt_two))
        simp [ht2, h2, ht₀_one]
      · simp [ht2, ht₀_one]
  · have ht0 : t₀ = 0 := Fin.ext (by omega); have hu0 : u 0 = 1 := ht0 ▸ ht₀_one
    have hmem0 : (0 : Fin 17) ∈ F := memF 0 (by
      rw [show (0 : Fin 17).succ = ⟨2 * (0 : Fin 9).1 + 1, by omega⟩ from rfl,
        convRateHalfMem2Encode_odd]; simp [hu0])
    by_cases hu1 : u 1 = 0
    · refine hpair 0 1 (by decide) hmem0 (memF 1 (by
        rw [show (1 : Fin 17).succ = ⟨2 * (1 : Fin 9).1, by omega⟩ from rfl,
          convRateHalfMem2Encode_even]; simp [hu0, hu1]))
    · have hu1' : u 1 = 1 := (zmod2_ne_zero_iff (u 1)).mp hu1
      refine hpair 0 2 (by decide) hmem0 (memF 2 (by
        rw [show (2 : Fin 17).succ = ⟨2 * (1 : Fin 9).1 + 1, by omega⟩ from rfl,
          convRateHalfMem2Encode_odd]; simp [hu1']))

/-! ### 3. Supervised MIND, Monte Carlo Convergence & Error-Probability Separations -/

section
variable {P : ℝ} (hP : P ∈ Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0)
include hP hv hB
/-- Global optimality of `vectorBpskMiddletonOptimalDiscriminator` for the `(18, 9)` code. -/
theorem conv18BpskMiddleton_supervisedVectorValue_le_optimal {D : Fin 512 → (Fin 18 → ℝ) → ℝ}
    (hD_Ioo : ∀ m y, D m y ∈ Ioo (0 : ℝ) 1) (hint1 : ∀ m, Integrable (fun y ↦ Real.log (D m y))
      (vectorBpskMiddletonOutputMeasure 18 512 P v B conv18BpskCodeword)) (hint2 : ∀ m, Integrable
      (fun y ↦ Real.log (1 - D m y)) (vectorMiddletonChannelMeasure P v B (conv18BpskCodeword m))) :
    supervisedVectorValue (PMF.uniformFintype (Fin 512)) (vectorBpskMiddletonOutputMeasure 18
      512 P v B conv18BpskCodeword) (fun m ↦ vectorMiddletonChannelMeasure P v B
      (conv18BpskCodeword m)) D ≤ supervisedVectorValue (PMF.uniformFintype (Fin 512))
      (vectorBpskMiddletonOutputMeasure 18 512 P v B conv18BpskCodeword) (fun m ↦
      vectorMiddletonChannelMeasure P v B (conv18BpskCodeword m))
      (vectorBpskMiddletonOptimalDiscriminator P v B conv18BpskCodeword) :=
  vectorBpskMiddleton_supervisedVectorValue_le_optimal hP hv hB _ hD_Ioo hint1 hint2
/-- Four-way MIND/MAP decoding equivalence for the `(18, 9)` code over Middleton. -/
theorem conv18BpskMiddleton_isSupervisedMINDDecoder_tfae (g : (Fin 18 → ℝ) → Fin 512) : List.TFAE
    [IsSupervisedMINDDecoder (vectorBpskMiddletonOptimalDiscriminator P v B conv18BpskCodeword) g,
     IsMinPosteriorInfoDecoder (posteriorInfo (vectorBpskMiddletonPosterior P v B
      conv18BpskCodeword)) id g,
     IsMaxLogPosteriorDecoder (vectorBpskMiddletonPosterior P v B conv18BpskCodeword) id g,
     IsLogMAPDecoder (vectorBpskMiddletonPosterior P v B conv18BpskCodeword) id g] :=
  vectorBpskMiddleton_isSupervisedMINDDecoder_tfae hP hv hB conv18BpskCodeword g
/-- MaxL Middleton decoder is a supervised MIND decoder for the `(18, 9)` code. -/
theorem isSupervisedMINDDecoder_conv18MaxLMiddleton : IsSupervisedMINDDecoder
    (vectorBpskMiddletonOptimalDiscriminator P v B conv18BpskCodeword)
    (vectorBpskMaxLMiddletonDecoder P v B conv18BpskCodeword) :=
  isSupervisedMINDDecoder_vectorBpskMaxLMiddletonDecoder hP hv hB conv18BpskCodeword
/-- Almost-sure convergence of `mcCondEntropyEst` for the `(18, 9)` code over Middleton. -/
theorem conv18BpskMiddleton_tendsto_mcCondEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 18 512 P v B conv18BpskCodeword), Tendsto (fun N : ℕ ↦
    mcCondEntropyEst (discriminatorPosterior (vectorBpskMiddletonOptimalDiscriminator P v B
    conv18BpskCodeword)) N ys) atTop (𝓝 (conditionalEntropyBits
    (vectorBpskMiddletonOutputMeasure 18 512 P v B conv18BpskCodeword)
    (vectorBpskMiddletonPosterior P v B conv18BpskCodeword))) :=
  vectorBpskMiddleton_tendsto_mcCondEntropyEst_ae hP hv hB conv18BpskCodeword
/-- Almost-sure convergence of `mcErrorProbEst` for the `(18, 9)` code over Middleton. -/
theorem conv18BpskMiddleton_tendsto_mcErrorProbEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 18 512 P v B conv18BpskCodeword), Tendsto (fun N : ℕ ↦
    mcErrorProbEst (discriminatorPosterior (vectorBpskMiddletonOptimalDiscriminator P v B
    conv18BpskCodeword)) N ys) atTop (𝓝 (posteriorDecodingErrorProb
    (vectorBpskMiddletonOutputMeasure 18 512 P v B conv18BpskCodeword)
    (vectorBpskMiddletonPosterior P v B conv18BpskCodeword) (vectorBpskMaxLMiddletonDecoder P v B
    conv18BpskCodeword))) :=
  vectorBpskMiddleton_tendsto_mcErrorProbEst_ae hP hv hB conv18BpskCodeword
/-- Almost-sure convergence of `mcSourceEntropyEst` for the `(18, 9)` code over Middleton. -/
theorem conv18BpskMiddleton_tendsto_mcSourceEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
    vectorBpskMiddletonOutputMeasure 18 512 P v B conv18BpskCodeword), Tendsto (fun N : ℕ ↦
    mcSourceEntropyEst (discriminatorPosterior (vectorBpskMiddletonOptimalDiscriminator P v B
    conv18BpskCodeword)) N ys) atTop (𝓝 (sourceEntropyBits fun _ : Fin 512 ↦ (512 : ℝ)⁻¹)) :=
  vectorBpskMiddleton_tendsto_mcSourceEntropyEst_ae hP hv hB conv18BpskCodeword
end
/-- MaxL Middleton strictly beats naive AWGN for the `(18, 9)` code (`P=1/20, v=1, B=5`). -/
theorem conv18BpskMiddleton_maxL_errorProb_lt_naiveAwgn : posteriorDecodingErrorProb
    (vectorBpskMiddletonOutputMeasure 18 512 (1 / 20) 1 5 conv18BpskCodeword)
    (vectorBpskMiddletonPosterior (1 / 20) 1 5 conv18BpskCodeword) (vectorBpskMaxLMiddletonDecoder
    (1 / 20) 1 5 conv18BpskCodeword) < posteriorDecodingErrorProb (vectorBpskMiddletonOutputMeasure
    18 512 (1 / 20) 1 5 conv18BpskCodeword) (vectorBpskMiddletonPosterior (1 / 20) 1 5
    conv18BpskCodeword) (vectorBpskNaiveAwgnDecoder conv18BpskCodeword) :=
  vectorBpskMiddleton_maxL_errorProb_lt_of_witness conv18BpskCodeword conv18BpskCodeword_zero
    (encodeToBpskCodeword_eq_one_or_neg_one convRateHalfMem2BlockEncoder) 1
    conv18BpskCodeword_one_zero conv18BpskCodeword_one_succ_card_le
    two_le_conv18BpskCodeword_succ_card
/-- Genie-aided MAP strictly beats blind decoders for `(18, 9)` (`P=1/20, v=1, B=5`). -/
theorem conv18BpskMiddleton_genie_errorProb_lt_of_blind (g : (Fin 18 → ℝ) → Fin 512) :
    posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 18 512 (1 / 20) 1 5 conv18BpskCodeword)
      (vectorBpskGeniePosterior 1 5 conv18BpskCodeword) (vectorBpskGenieDecoder 1 5
      conv18BpskCodeword) < posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 18 512
      (1 / 20) 1 5 conv18BpskCodeword) (vectorBpskGeniePosterior 1 5 conv18BpskCodeword)
      (fun z ↦ g z.2) :=
  vectorBpskMiddleton_genie_errorProb_lt_of_witness conv18BpskCodeword conv18BpskCodeword_zero
    (encodeToBpskCodeword_eq_one_or_neg_one convRateHalfMem2BlockEncoder) 1
    conv18BpskCodeword_one_zero conv18BpskCodeword_one_succ_card_le
    two_le_conv18BpskCodeword_succ_card g
/-- Genie-aided MAP strictly beats blind MaxL Middleton for the `(18, 9)` code. -/
theorem conv18BpskMiddleton_genie_errorProb_lt_maxL : posteriorDecodingErrorProb
    (vectorBpskGenieJointMeasure 18 512 (1 / 20) 1 5 conv18BpskCodeword) (vectorBpskGeniePosterior 1
    5 conv18BpskCodeword) (vectorBpskGenieDecoder 1 5 conv18BpskCodeword) <
    posteriorDecodingErrorProb (vectorBpskGenieJointMeasure 18 512 (1 / 20) 1 5 conv18BpskCodeword)
    (vectorBpskGeniePosterior 1 5 conv18BpskCodeword) (fun z ↦ vectorBpskMaxLMiddletonDecoder (1 /
    20) 1 5 conv18BpskCodeword z.2) := conv18BpskMiddleton_genie_errorProb_lt_of_blind _
/-- Joint benchmark summary for the `(18, 9)` code over Middleton (`P = 1/20, v = 1, B = 5`). -/
theorem conv18BpskMiddleton_benchmark_joint_summary :
    let μ := vectorBpskMiddletonOutputMeasure 18 512 (1 / 20) 1 5 conv18BpskCodeword
    let gJ := vectorBpskGenieJointMeasure 18 512 (1 / 20) 1 5 conv18BpskCodeword
    let p := vectorBpskMiddletonPosterior (1 / 20) 1 5 conv18BpskCodeword
    let pG := vectorBpskGeniePosterior 1 5 conv18BpskCodeword
    let D := vectorBpskMiddletonOptimalDiscriminator (1 / 20) 1 5 conv18BpskCodeword
    let gM := vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 conv18BpskCodeword
    let gG := vectorBpskGenieDecoder 1 5 conv18BpskCodeword
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure gJ ∧ supervisedVectorValue (PMF.uniformFintype
      (Fin 512)) μ (fun m ↦ vectorMiddletonChannelMeasure (1 / 20) 1 5 (conv18BpskCodeword m))
      (fun _ _ ↦ (1 / 2 : ℝ)) < supervisedVectorValue (PMF.uniformFintype (Fin 512)) μ (fun m ↦
      vectorMiddletonChannelMeasure (1 / 20) 1 5 (conv18BpskCodeword m)) D ∧
    IsSupervisedMINDDecoder D gM ∧ IsLogMAPDecoder p id gM ∧ posteriorDecodingErrorProb μ p gM <
      posteriorDecodingErrorProb μ p (vectorBpskNaiveAwgnDecoder conv18BpskCodeword) ∧
    posteriorDecodingErrorProb gJ pG gG < posteriorDecodingErrorProb gJ pG (fun z ↦ gM z.2) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcCondEntropyEst
      (discriminatorPosterior D) N ys) atTop (𝓝 (conditionalEntropyBits μ p))) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcErrorProbEst
      (discriminatorPosterior D) N ys) atTop (𝓝 (posteriorDecodingErrorProb μ p gM))) ∧
    (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ μ), Tendsto (fun N : ℕ ↦ mcSourceEntropyEst
      (discriminatorPosterior D) N ys) atTop (𝓝 (sourceEntropyBits fun _ : Fin 512 ↦
      (512 : ℝ)⁻¹))) :=
  have hP : (1 / 20 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  ⟨isProbabilityMeasure_vectorBpskMiddletonOutputMeasure hP one_ne_zero (by norm_num) _,
    isProbabilityMeasure_vectorBpskGenieJointMeasure hP one_ne_zero (by norm_num) _,
    coded_half_lt_opt (by decide) _, isSupervisedMINDDecoder_conv18MaxLMiddleton hP one_ne_zero
    (by norm_num), isLogMAPDecoder_vectorBpskMaxLMiddletonDecoder hP one_ne_zero (by norm_num) _,
    conv18BpskMiddleton_maxL_errorProb_lt_naiveAwgn, conv18BpskMiddleton_genie_errorProb_lt_maxL,
    conv18BpskMiddleton_tendsto_mcCondEntropyEst_ae hP one_ne_zero (by norm_num),
    conv18BpskMiddleton_tendsto_mcErrorProbEst_ae hP one_ne_zero (by norm_num),
    conv18BpskMiddleton_tendsto_mcSourceEntropyEst_ae hP one_ne_zero (by norm_num)⟩
end Papers.arxiv_2205_07061
