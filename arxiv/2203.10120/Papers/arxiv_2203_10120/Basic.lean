module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Y. Sukmadji, Umberto Martínez-Peñas,
   Frank R. Kschischang, "Zipper Codes", arXiv:2203.10120 (v2),
   https://arxiv.org/abs/2203.10120, DOI: https://doi.org/10.1109/JLT.2022.3193635. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2203_10120.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zipper Codes: Systematic Encoding and Asymptotic Code Rate

This module formalizes Subsections 2.3–2.4 of Sukmadji, Martínez-Peñas, and Kschischang
(`arXiv:2203.10120v2`):

1. **Recursive systematic encoding**:
   - Encoding `encodeOfCausal`, unique codeword extension
     `existsUnique_isZipperCodeword_of_causalEncodable`, and $\mathbb{F}_2$-linear equivalence
     `encodeCausalLinearEquiv` for causally encodable zipper codes (`IsCausalEncodable`), together
     with the strictly causal specializations `encode`, `existsUnique_isZipperCodeword_of_message`,
     and `encodeLinearEquiv`.
   - Genuine-carrier counterexample `causal_not_encodable_counterexample` on the `[3, 2, 2]_2`
     single-parity-check code showing that a causal interleaver targeting a current-row parity
     position (`φ(i, 0) = (i, 2) ∈ B_i \ I_i`) fails to admit valid codewords for arbitrary
     message sequences unless same-row copies land in `I_i`.
2. **Asymptotic code rate**:
   - Row dimension `rowDim`, virtual symbol count `virtualCount`, finite-window rate `windowRate`,
     the Cesàro limit formula `tendsto_windowRate_eq` (Eq. (1)), and specializations to
     $\nu$-periodic (`tendsto_windowRate_of_periodic`) and constant-parameter
     (`tendsto_windowRate_of_const`) zipper codes.

## Main declarations

- `Papers.arxiv_2203_10120.ZipperCode.MessageSeq`,
  `Papers.arxiv_2203_10120.ZipperCode.encodeOfCausal`,
  `Papers.arxiv_2203_10120.ZipperCode.existsUnique_isZipperCodeword_of_causalEncodable`,
  `Papers.arxiv_2203_10120.ZipperCode.encodeCausalLinearEquiv`,
  `Papers.arxiv_2203_10120.ZipperCode.encode`,
  `Papers.arxiv_2203_10120.ZipperCode.existsUnique_isZipperCodeword_of_message`,
  `Papers.arxiv_2203_10120.ZipperCode.encodeLinearEquiv`.
- `Papers.arxiv_2203_10120.parityCheck32Code`,
  `Papers.arxiv_2203_10120.causalParityZipper`,
  `Papers.arxiv_2203_10120.causal_not_encodable_counterexample`.
- `Papers.arxiv_2203_10120.ZipperCode.rowDim`,
  `Papers.arxiv_2203_10120.ZipperCode.virtualCount`,
  `Papers.arxiv_2203_10120.ZipperCode.windowRate`,
  `Papers.arxiv_2203_10120.ZipperCode.tendsto_windowRate_eq`,
  `Papers.arxiv_2203_10120.ZipperCode.tendsto_windowRate_of_periodic`,
  `Papers.arxiv_2203_10120.ZipperCode.tendsto_windowRate_of_const`.

## Source correspondence

- `main.tex` (Section 2, lines 264–315):
  - Subsection 2.3 (lines 264–290): `encodeOfCausal`,
    `existsUnique_isZipperCodeword_of_causalEncodable`, `encodeCausalLinearEquiv`, `encode`,
    `existsUnique_isZipperCodeword_of_message`, `encodeLinearEquiv`,
    `causal_not_encodable_counterexample`.
  - Subsection 2.4 & Eq. (1) (lines 291–315): `rowDim`, `virtualCount`,
    `windowRate`, `tendsto_windowRate_eq`, `tendsto_windowRate_of_periodic`,
    `tendsto_windowRate_of_const`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function

namespace ZipperCode

/-! ### Systematic Encoding -/

/-- A message sequence assigns binary symbols to the real information coordinates
`B_i ∩ I_i` of each row `i : ℕ`. -/
abbrev MessageSeq (Z : ZipperCode) : Type :=
  ∀ i : ℕ, {j : Fin (Z.rowLen i) // j ∈ Z.infoSet i ∧ j ∉ Z.virtualPos i} → ZMod 2

/-- Under `IsCausalEncodable`, any virtual position `(i, j)` whose interleaver row equals `i`
targets a real information position `c ∈ B_i ∩ I_i` of row `i`. -/
lemma same_row_target_spec {Z : ZipperCode} (hc : Z.IsCausalEncodable)
    {i : ℕ} {j : Fin (Z.rowLen i)} (hjv : j ∈ Z.virtualPos i)
    (heq_i : (Z.interleaver i j.1).1 = (i : ℤ)) :
    ∃ hlen : (Z.interleaver i j.1).2 < Z.rowLen i,
      (⟨(Z.interleaver i j.1).2, hlen⟩ : Fin (Z.rowLen i)) ∈ Z.infoSet i ∧
      (⟨(Z.interleaver i j.1).2, hlen⟩ : Fin (Z.rowLen i)) ∉ Z.virtualPos i := by
  rcases Z.interleaver_maps_to_real i j hjv with hneg | ⟨r, c, hrc, hc_nv⟩
  · rw [heq_i] at hneg
    exact absurd hneg (not_lt.mpr (Int.natCast_nonneg i))
  · have hr_eq : r = i := Nat.cast_injective ((Prod.ext_iff.mp hrc).1.symm.trans heq_i)
    subst hr_eq
    have hc_val : (Z.interleaver r j.1).2 = c.1 := (Prod.ext_iff.mp hrc).2
    have hlen : (Z.interleaver r j.1).2 < Z.rowLen r := hc_val ▸ c.2
    have hfin_eq : (⟨(Z.interleaver r j.1).2, hlen⟩ : Fin (Z.rowLen r)) = c := Fin.ext hc_val
    refine ⟨hlen, ?_⟩
    rw [hfin_eq]
    exact ⟨hc.2 r j c hjv hrc, hc_nv⟩

/-- Single-row encoding step for a causally encodable zipper code: real information positions take
`msg i`, virtual positions copy either from an already-encoded earlier row `< i`, from `0` if the
target row is negative, or from `msg i` if the target lies in `B_i ∩ I_i` of row `i`, and parity
positions are uniquely completed by `(Z.isInfoSet i).equiv.symm`. -/
noncomputable def encodeCausalStep (Z : ZipperCode) (hc : Z.IsCausalEncodable)
    (msg : Z.MessageSeq) (i : ℕ) (ih : ∀ k < i, Fin (Z.rowLen k) → ZMod 2) :
    Fin (Z.rowLen i) → ZMod 2 :=
  let _ := Classical.propDecidable
  let infoInput : Z.infoSet i → ZMod 2 := fun j ↦
    if hjv : j.1 ∈ Z.virtualPos i then
      if h0 : 0 ≤ (Z.interleaver i j.1.1).1 then
        if hlt : (Z.interleaver i j.1.1).1 < (i : ℤ) then
          if hlen : (Z.interleaver i j.1.1).2 < Z.rowLen (Z.interleaver i j.1.1).1.toNat then
            ih (Z.interleaver i j.1.1).1.toNat ((Int.toNat_lt h0).mpr hlt)
              ⟨(Z.interleaver i j.1.1).2, hlen⟩
          else 0
        else
          have heq_i : (Z.interleaver i j.1.1).1 = (i : ℤ) :=
            le_antisymm (hc.1 i j.1 hjv) (not_lt.mp hlt)
          let hspec := same_row_target_spec hc hjv heq_i
          msg i ⟨⟨(Z.interleaver i j.1.1).2, hspec.choose⟩,
            hspec.choose_spec.1, hspec.choose_spec.2⟩
      else 0
    else msg i ⟨j.1, j.2, hjv⟩
  ((Z.isInfoSet i).equiv.symm infoInput : Fin (Z.rowLen i) → ZMod 2)

/-- Recursively encodes a message sequence `msg` into a valid zipper codeword when `Z` is causally
encodable (`IsCausalEncodable`). -/
noncomputable def encodeOfCausal (Z : ZipperCode) (hc : Z.IsCausalEncodable)
    (msg : Z.MessageSeq) : Z.Buffer :=
  WellFounded.fix Nat.lt_wfRel.wf (encodeCausalStep Z hc msg)

private theorem encodeOfCausal_eq_step (Z : ZipperCode) (hc : Z.IsCausalEncodable)
    (msg : Z.MessageSeq) (i : ℕ) :
    Z.encodeOfCausal hc msg i =
      encodeCausalStep Z hc msg i (fun k _ ↦ Z.encodeOfCausal hc msg k) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (encodeCausalStep Z hc msg) i

@[simp]
theorem encodeOfCausal_apply_real_info (Z : ZipperCode) (hc : Z.IsCausalEncodable)
    (msg : Z.MessageSeq) (i : ℕ) (j : Fin (Z.rowLen i))
    (hji : j ∈ Z.infoSet i) (hjv : j ∉ Z.virtualPos i) :
    Z.encodeOfCausal hc msg i j = msg i ⟨j, hji, hjv⟩ := by
  rw [encodeOfCausal_eq_step]
  dsimp only [encodeCausalStep]
  rw [(Z.isInfoSet i).equiv_symm_apply _ ⟨j, hji⟩]
  exact dite_eq_right hjv

/-- `encodeOfCausal` produces a valid zipper codeword for every message sequence. -/
theorem isZipperCodeword_encodeOfCausal (Z : ZipperCode) (hc : Z.IsCausalEncodable)
    (msg : Z.MessageSeq) :
    Z.IsZipperCodeword (Z.encodeOfCausal hc msg) := by
  refine ⟨fun i j hjv ↦ ?_, fun i ↦ ?_⟩
  · conv_lhs => rw [encodeOfCausal_eq_step]
    dsimp only [encodeCausalStep]
    rw [(Z.isInfoSet i).equiv_symm_apply _ ⟨j, Z.virtual_subset_info i hjv⟩, dite_eq_left hjv]
    by_cases h0 : 0 ≤ (Z.interleaver i j.1).1
    · rw [dite_eq_left h0]
      by_cases hlt : (Z.interleaver i j.1).1 < (i : ℤ)
      · rw [dite_eq_left hlt, evalExtended_def, ite_eq_left h0]
        split_ifs with hlen <;> rfl
      · rw [dite_eq_right hlt]
        have heq_i : (Z.interleaver i j.1).1 = (i : ℤ) :=
          le_antisymm (hc.1 i j hjv) (not_lt.mp hlt)
        let hspec := same_row_target_spec hc hjv heq_i
        let c' : Fin (Z.rowLen i) := ⟨(Z.interleaver i j.1).2, hspec.choose⟩
        have hpair : Z.interleaver i j.1 = ((i : ℤ), c'.1) := Prod.ext heq_i rfl
        conv_rhs =>
          rw [hpair, Z.evalExtended_nat _ i c',
            Z.encodeOfCausal_apply_real_info hc msg i c' hspec.choose_spec.1 hspec.choose_spec.2]
    · rw [dite_eq_right h0, evalExtended_def, ite_eq_right h0]
  · rw [encodeOfCausal_eq_step]
    exact Submodule.coe_mem _

/-- Any valid zipper codeword agreeing with `msg` on real information coordinates `B_i ∩ I_i`
equals `Z.encodeOfCausal hc msg`. -/
theorem eq_encodeOfCausal_of_isZipperCodeword (Z : ZipperCode) (hc : Z.IsCausalEncodable)
    (msg : Z.MessageSeq) {c : Z.Buffer} (hcw : Z.IsZipperCodeword c)
    (hmsg : ∀ i (j : Fin (Z.rowLen i)) (hji : j ∈ Z.infoSet i) (hjv : j ∉ Z.virtualPos i),
      c i j = msg i ⟨j, hji, hjv⟩) :
    c = Z.encodeOfCausal hc msg := by
  funext i
  induction i using Nat.strongRec with
  | ind i ih =>
    have hrow_eq : (⟨c i, hcw.row_mem i⟩ : Z.code i) = ⟨Z.encodeOfCausal hc msg i,
        (Z.isZipperCodeword_encodeOfCausal hc msg).row_mem i⟩ := by
      apply (Z.isInfoSet i).ext
      rintro ⟨j, hji⟩
      dsimp only
      by_cases hjv : j ∈ Z.virtualPos i
      · rw [hcw.virtual_eq hjv, (Z.isZipperCodeword_encodeOfCausal hc msg).virtual_eq hjv]
        by_cases h0 : 0 ≤ (Z.interleaver i j.1).1
        · by_cases hlt : (Z.interleaver i j.1).1 < (i : ℤ)
          · simp only [evalExtended_def, h0, ↓reduceIte]
            split_ifs with hlen
            · rw [ih _ ((Int.toNat_lt h0).mpr hlt)]
            · rfl
          · have heq_i : (Z.interleaver i j.1).1 = (i : ℤ) :=
              le_antisymm (hc.1 i j hjv) (not_lt.mp hlt)
            obtain ⟨hlen, hc_info, hc_nv⟩ := same_row_target_spec hc hjv heq_i
            let c' : Fin (Z.rowLen i) := ⟨(Z.interleaver i j.1).2, hlen⟩
            have hpair : Z.interleaver i j.1 = ((i : ℤ), c'.1) := Prod.ext heq_i rfl
            rw [hpair, Z.evalExtended_nat c i c', Z.evalExtended_nat _ i c',
              hmsg i c' hc_info hc_nv,
              Z.encodeOfCausal_apply_real_info hc msg i c' hc_info hc_nv]
        · simp [evalExtended_def, h0]
      · rw [hmsg i j hji hjv, Z.encodeOfCausal_apply_real_info hc msg i j hji hjv]
    exact congrArg Subtype.val hrow_eq

/-- Every message sequence extends uniquely to a valid zipper codeword when `Z` is causally
encodable (`IsCausalEncodable`). -/
theorem existsUnique_isZipperCodeword_of_causalEncodable (Z : ZipperCode)
    (hc : Z.IsCausalEncodable) (msg : Z.MessageSeq) :
    ∃! c : Z.Buffer, Z.IsZipperCodeword c ∧
      ∀ i (j : Fin (Z.rowLen i)) (hji : j ∈ Z.infoSet i) (hjv : j ∉ Z.virtualPos i),
        c i j = msg i ⟨j, hji, hjv⟩ := by
  refine ⟨Z.encodeOfCausal hc msg,
    ⟨Z.isZipperCodeword_encodeOfCausal hc msg, Z.encodeOfCausal_apply_real_info hc msg⟩, ?_⟩
  rintro c ⟨hcw, hmsg⟩
  exact Z.eq_encodeOfCausal_of_isZipperCodeword hc msg hcw hmsg

/-- The systematic encoder as an $\mathbb{F}_2$-linear equivalence between message sequences and
valid zipper codewords for a causally encodable zipper code. -/
noncomputable def encodeCausalLinearEquiv (Z : ZipperCode) (hc : Z.IsCausalEncodable) :
    Z.MessageSeq ≃ₗ[ZMod 2] Z.zipperCodewordSubmodule where
  toFun msg := ⟨Z.encodeOfCausal hc msg, Z.isZipperCodeword_encodeOfCausal hc msg⟩
  invFun c i j := c.1 i j.1
  left_inv msg := by
    ext i ⟨j, hji, hjv⟩
    exact Z.encodeOfCausal_apply_real_info hc msg i j hji hjv
  right_inv c := by
    ext i j
    have h := Z.eq_encodeOfCausal_of_isZipperCodeword hc (fun i k ↦ c.1 i k.1) c.2
      (fun _ _ _ _ ↦ rfl)
    exact congrFun (congrFun h.symm i) j
  map_add' msg₁ msg₂ := by
    ext i j
    have h := Z.eq_encodeOfCausal_of_isZipperCodeword hc (msg₁ + msg₂)
      ((Z.isZipperCodeword_encodeOfCausal hc msg₁).add
        (Z.isZipperCodeword_encodeOfCausal hc msg₂))
      (fun i k hki hkv ↦ by
        simp only [Pi.add_apply]
        rw [Z.encodeOfCausal_apply_real_info hc msg₁ i k hki hkv,
          Z.encodeOfCausal_apply_real_info hc msg₂ i k hki hkv])
    exact (congrFun (congrFun h i) j).symm
  map_smul' a msg := by
    ext i j
    have h := Z.eq_encodeOfCausal_of_isZipperCodeword hc (a • msg)
      ((Z.isZipperCodeword_encodeOfCausal hc msg).smul a)
      (fun i k hki hkv ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Z.encodeOfCausal_apply_real_info hc msg i k hki hkv])
    exact (congrFun (congrFun h i) j).symm

/-- Recursively encodes a message sequence `msg` into a valid zipper codeword when `Z` is
strictly causal. -/
noncomputable def encode (Z : ZipperCode) (hsc : Z.IsStrictlyCausal)
    (msg : Z.MessageSeq) : Z.Buffer :=
  Z.encodeOfCausal hsc.isCausalEncodable msg

@[simp]
theorem encode_apply_real_info (Z : ZipperCode) (hsc : Z.IsStrictlyCausal)
    (msg : Z.MessageSeq) (i : ℕ) (j : Fin (Z.rowLen i))
    (hji : j ∈ Z.infoSet i) (hjv : j ∉ Z.virtualPos i) :
    Z.encode hsc msg i j = msg i ⟨j, hji, hjv⟩ :=
  Z.encodeOfCausal_apply_real_info hsc.isCausalEncodable msg i j hji hjv

theorem isZipperCodeword_encode (Z : ZipperCode) (hsc : Z.IsStrictlyCausal)
    (msg : Z.MessageSeq) :
    Z.IsZipperCodeword (Z.encode hsc msg) :=
  Z.isZipperCodeword_encodeOfCausal hsc.isCausalEncodable msg

/-- Any valid zipper codeword agreeing with `msg` on real information coordinates `B_i ∩ I_i`
equals `Z.encode hsc msg`. -/
theorem eq_encode_of_isZipperCodeword (Z : ZipperCode) (hsc : Z.IsStrictlyCausal)
    (msg : Z.MessageSeq) {c : Z.Buffer} (hc : Z.IsZipperCodeword c)
    (hmsg : ∀ i (j : Fin (Z.rowLen i)) (hji : j ∈ Z.infoSet i) (hjv : j ∉ Z.virtualPos i),
      c i j = msg i ⟨j, hji, hjv⟩) :
    c = Z.encode hsc msg :=
  Z.eq_encodeOfCausal_of_isZipperCodeword hsc.isCausalEncodable msg hc hmsg

/-- Every message sequence extends uniquely to a valid zipper codeword under a strictly causal
interleaver map. -/
theorem existsUnique_isZipperCodeword_of_message (Z : ZipperCode) (hsc : Z.IsStrictlyCausal)
    (msg : Z.MessageSeq) :
    ∃! c : Z.Buffer, Z.IsZipperCodeword c ∧
      ∀ i (j : Fin (Z.rowLen i)) (hji : j ∈ Z.infoSet i) (hjv : j ∉ Z.virtualPos i),
        c i j = msg i ⟨j, hji, hjv⟩ :=
  Z.existsUnique_isZipperCodeword_of_causalEncodable hsc.isCausalEncodable msg

/-- The systematic encoder as an $\mathbb{F}_2$-linear equivalence between message sequences and
valid zipper codewords for a strictly causal zipper code. -/
noncomputable def encodeLinearEquiv (Z : ZipperCode) (hsc : Z.IsStrictlyCausal) :
    Z.MessageSeq ≃ₗ[ZMod 2] Z.zipperCodewordSubmodule :=
  Z.encodeCausalLinearEquiv hsc.isCausalEncodable

/-! ### Code Rate -/

/-- Dimension $k_i = \dim_{\mathbb{F}_2}(\mathcal{C}_i)$ of row `i`. -/
noncomputable def rowDim (Z : ZipperCode) (i : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (Z.code i)

/-- Number of virtual symbols $m_i = |A_i|$ in row `i`. -/
noncomputable def virtualCount (Z : ZipperCode) (i : ℕ) : ℕ :=
  (Z.virtualPos i).ncard

theorem rowDim_eq_ncard_infoSet (Z : ZipperCode) (i : ℕ) :
    Z.rowDim i = (Z.infoSet i).ncard := by
  classical
  have hfin := (Z.isInfoSet i).equiv.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, ← Set.toFinset_card,
    ← Set.ncard_eq_toFinset_card'] at hfin
  exact hfin

theorem virtualCount_le_rowDim (Z : ZipperCode) (i : ℕ) :
    Z.virtualCount i ≤ Z.rowDim i := by
  rw [virtualCount, Z.rowDim_eq_ncard_infoSet]
  exact Set.ncard_le_ncard (Z.virtual_subset_info i)

theorem virtualCount_le_rowLen (Z : ZipperCode) (i : ℕ) :
    Z.virtualCount i ≤ Z.rowLen i := by
  rw [virtualCount]
  calc (Z.virtualPos i).ncard
      ≤ (Set.univ : Set (Fin (Z.rowLen i))).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Z.rowLen i := by simp

/-- Finite-window code rate over the first `L` rows:
$\frac{\sum_{i=0}^{L-1}(k_i - m_i)}{\sum_{i=0}^{L-1}(n_i - m_i)}$. -/
noncomputable def windowRate (Z : ZipperCode) (L : ℕ) : ℝ :=
  (∑ i ∈ Finset.range L, ((Z.rowDim i : ℝ) - Z.virtualCount i)) /
    (∑ i ∈ Finset.range L, ((Z.rowLen i : ℝ) - Z.virtualCount i))

theorem windowRate_def (Z : ZipperCode) (L : ℕ) :
    Z.windowRate L =
      (∑ i ∈ Finset.range L, ((Z.rowDim i : ℝ) - Z.virtualCount i)) /
        (∑ i ∈ Finset.range L, ((Z.rowLen i : ℝ) - Z.virtualCount i)) := rfl

/-- Cesàro limit formula for the zipper code rate: if the average constituent dimension
$\overline{k}$, average block length $\overline{n}$, and average virtual symbol count $\overline{m}$
exist with $\overline{n} - \overline{m} \neq 0$, then `windowRate` converges to
$\frac{\overline{k} - \overline{m}}{\overline{n} - \overline{m}}$. -/
theorem tendsto_windowRate_eq (Z : ZipperCode) {kBar nBar mBar : ℝ}
    (hk : Filter.Tendsto (fun L : ℕ ↦ (∑ i ∈ Finset.range L, (Z.rowDim i : ℝ)) / L)
      Filter.atTop (nhds kBar))
    (hn : Filter.Tendsto (fun L : ℕ ↦ (∑ i ∈ Finset.range L, (Z.rowLen i : ℝ)) / L)
      Filter.atTop (nhds nBar))
    (hm : Filter.Tendsto (fun L : ℕ ↦ (∑ i ∈ Finset.range L, (Z.virtualCount i : ℝ)) / L)
      Filter.atTop (nhds mBar))
    (hne : nBar - mBar ≠ 0) :
    Filter.Tendsto Z.windowRate Filter.atTop (nhds ((kBar - mBar) / (nBar - mBar))) := by
  have hdiv := (hk.sub hm).div (hn.sub hm) hne
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply, windowRate_def, Finset.sum_sub_distrib]
  field_simp [hL_ne]

private lemma tendsto_cesaro_periodic (f : ℕ → ℝ) (ν : ℕ) (hν : 0 < ν)
    (hper : ∀ i : ℕ, f (ν + i) = f i) :
    Filter.Tendsto (fun L : ℕ ↦ (∑ i ∈ Finset.range L, f i) / L)
      Filter.atTop (nhds ((∑ i ∈ Finset.range ν, f i) / ν)) := by
  have hper_mul : ∀ q i : ℕ, f (q * ν + i) = f i := by
    intro q i
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * ν + i = ν + (q * ν + i) by ring, hper, ih]
  have hblock : ∀ q : ℕ, (∑ i ∈ Finset.range (q * ν), f i) = q * (∑ i ∈ Finset.range ν, f i) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hshift : (∑ x ∈ Finset.range ν, f (q * ν + x)) = ∑ x ∈ Finset.range ν, f x :=
        Finset.sum_congr rfl fun x _ ↦ hper_mul q x
      rw [hshift, Nat.cast_add, Nat.cast_one]
      ring
  let B : ℝ := ∑ i ∈ Finset.range ν, |f i|
  have hrem_bound : ∀ r : ℕ, r < ν → |∑ i ∈ Finset.range r, f i| ≤ B := by
    intro r hr
    calc |∑ i ∈ Finset.range r, f i|
        ≤ ∑ i ∈ Finset.range r, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range ν, |f i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr.le)
          fun _ _ _ ↦ abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max N 1, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right N 1) hL
  have hLN : N ≤ L := le_trans (le_max_left N 1) hL
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  let q := L / ν
  let r := L % ν
  have hr_lt : r < ν := Nat.mod_lt L hν
  have hL_eq : L = q * ν + r := by rw [mul_comm, Nat.div_add_mod]
  have hsum_L : (∑ i ∈ Finset.range L, f i) =
      q * (∑ i ∈ Finset.range ν, f i) + ∑ i ∈ Finset.range r, f i := by
    conv_lhs => rw [hL_eq, Finset.sum_range_add, hblock q]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ hper_mul q x
  have hdiff : (∑ i ∈ Finset.range L, f i) / L - (∑ i ∈ Finset.range ν, f i) / ν =
      (ν * (∑ i ∈ Finset.range r, f i) - r * (∑ i ∈ Finset.range ν, f i)) / (L * ν) := by
    rw [hsum_L]
    have hL_real : (L : ℝ) = q * ν + r := by exact_mod_cast hL_eq
    have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
    have hν_ne : (ν : ℝ) ≠ 0 := hν_pos.ne'
    field_simp [hL_ne, hν_ne]
    rw [hL_real]
    ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hL_pos hν_pos)]
  have hS_le : |∑ i ∈ Finset.range ν, f i| ≤ B := Finset.abs_sum_le_sum_abs _ _
  have hr_le : (r : ℝ) ≤ ν := by exact_mod_cast hr_lt.le
  have hnum_le : |ν * (∑ i ∈ Finset.range r, f i) - r * (∑ i ∈ Finset.range ν, f i)| ≤
      2 * ν * B := by
    calc |ν * (∑ i ∈ Finset.range r, f i) - r * (∑ i ∈ Finset.range ν, f i)|
        ≤ |ν * (∑ i ∈ Finset.range r, f i)| + |r * (∑ i ∈ Finset.range ν, f i)| :=
          abs_sub _ _
      _ = ν * |∑ i ∈ Finset.range r, f i| + r * |∑ i ∈ Finset.range ν, f i| := by
          rw [abs_mul (ν : ℝ), abs_mul (r : ℝ), abs_of_pos hν_pos,
            abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      _ ≤ ν * B + ν * B := by
          gcongr
          exact hrem_bound r hr_lt
      _ = 2 * ν * B := by ring
  have hN_gt : 2 * B / ε < L := lt_of_lt_of_le hN (by exact_mod_cast hLN)
  have hB_lt : 2 * B < ε * L := mul_comm (L : ℝ) ε ▸ (div_lt_iff₀ hε).mp hN_gt
  calc |ν * (∑ i ∈ Finset.range r, f i) - r * (∑ i ∈ Finset.range ν, f i)| / (L * ν)
      ≤ (2 * ν * B) / (L * ν) := by gcongr
    _ = (2 * B) / L := by
        have hν_ne : (ν : ℝ) ≠ 0 := hν_pos.ne'
        field_simp [hν_ne]
    _ < (ε * L) / L := by gcongr
    _ = ε := mul_div_cancel_right₀ ε hL_pos.ne'

/-- Code rate of a `ν`-periodic zipper code whose constituent dimensions are `ν`-periodic. -/
theorem tendsto_windowRate_of_periodic (Z : ZipperCode) {ν : ℕ}
    (hper : Z.IsPeriodicZippingPair ν) (hdim : ∀ i, Z.rowDim (ν + i) = Z.rowDim i)
    (hdenom : (∑ i ∈ Finset.range ν, ((Z.rowLen i : ℝ) - Z.virtualCount i)) ≠ 0) :
    Filter.Tendsto Z.windowRate Filter.atTop
      (nhds ((∑ i ∈ Finset.range ν, ((Z.rowDim i : ℝ) - Z.virtualCount i)) /
        (∑ i ∈ Finset.range ν, ((Z.rowLen i : ℝ) - Z.virtualCount i)))) := by
  have hvirt_per : ∀ i, Z.virtualCount (ν + i) = Z.virtualCount i := by
    intro i
    simp only [virtualCount]
    have h1 := (Set.ncard_image_of_injective (Z.virtualPos (ν + i)) Fin.val_injective).symm
    have h2 := (Set.ncard_image_of_injective (Z.virtualPos i) Fin.val_injective).symm
    rw [h1, h2, (hper.2 i).2]
  have hk := tendsto_cesaro_periodic (fun i ↦ (Z.rowDim i : ℝ)) ν hper.pos
    fun i ↦ by exact_mod_cast hdim i
  have hn := tendsto_cesaro_periodic (fun i ↦ (Z.rowLen i : ℝ)) ν hper.pos
    fun i ↦ by exact_mod_cast (hper.2 i).1
  have hm := tendsto_cesaro_periodic (fun i ↦ (Z.virtualCount i : ℝ)) ν hper.pos
    fun i ↦ by exact_mod_cast hvirt_per i
  have hν_ne : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hper.pos.ne'
  have hne : (∑ i ∈ Finset.range ν, (Z.rowLen i : ℝ)) / ν -
      (∑ i ∈ Finset.range ν, (Z.virtualCount i : ℝ)) / ν ≠ 0 := by
    intro hzero
    apply hdenom
    simp only [Finset.sum_sub_distrib]
    rw [← sub_div, div_eq_zero_iff] at hzero
    exact hzero.resolve_right hν_ne
  have hlim := Z.tendsto_windowRate_eq hk hn hm hne
  have hval : ((∑ i ∈ Finset.range ν, (Z.rowDim i : ℝ)) / ν -
      (∑ i ∈ Finset.range ν, (Z.virtualCount i : ℝ)) / ν) /
      ((∑ i ∈ Finset.range ν, (Z.rowLen i : ℝ)) / ν -
      (∑ i ∈ Finset.range ν, (Z.virtualCount i : ℝ)) / ν) =
      (∑ i ∈ Finset.range ν, ((Z.rowDim i : ℝ) - Z.virtualCount i)) /
      (∑ i ∈ Finset.range ν, ((Z.rowLen i : ℝ) - Z.virtualCount i)) := by
    simp only [Finset.sum_sub_distrib]
    field_simp [hν_ne]
  rwa [hval] at hlim

/-- Code rate of a zipper code with constant parameters `(n, k, m)` (`m < n`):
`windowRate` converges to `(k - m) / (n - m)`. -/
theorem tendsto_windowRate_of_const (Z : ZipperCode) {n k m : ℕ}
    (hn : ∀ i, Z.rowLen i = n) (hk : ∀ i, Z.rowDim i = k) (hm : ∀ i, Z.virtualCount i = m)
    (hmn : m < n) :
    Filter.Tendsto Z.windowRate Filter.atTop (nhds (((k : ℝ) - m) / ((n : ℝ) - m))) := by
  have hne : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn.ne')
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [windowRate_def, hk, hn, hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hL_ne, hne]

end ZipperCode

/-! ### Counterexample: Causal Interleaver Targeting a Current-Row Parity Position -/

/-- The `[3, 2, 2]_2` binary single-parity-check constituent code
`{x : Fin 3 → ZMod 2 | x 2 = x 0 + x 1}` admitting systematic encoding on `I = {0, 1}`. -/
def parityCheck32Code : TauCeti.LinearCode (ZMod 2) (Fin 3) where
  carrier := {x | x 2 = x 0 + x 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hx' : x 2 = x 0 + x 1 := hx
    have hy' : y 2 = y 0 + y 1 := hy
    change x 2 + y 2 = (x 0 + y 0) + (x 1 + y 1)
    rw [hx', hy']
    ring
  smul_mem' a {x} hx := by
    have hx' : x 2 = x 0 + x 1 := hx
    change a * x 2 = a * x 0 + a * x 1
    rw [hx']
    ring

/-- Coordinates `{0, 1}` form an information set of `parityCheck32Code`. -/
theorem isInformationSet_parityCheck32Code :
    TauCeti.IsInformationSet parityCheck32Code {j : Fin 3 | j.1 < 2} := by
  rw [TauCeti.isInformationSet_iff_existsUnique]
  intro y
  let y₀ : ZMod 2 := y ⟨0, by decide⟩
  let y₁ : ZMod 2 := y ⟨1, by decide⟩
  let x : Fin 3 → ZMod 2 := ![y₀, y₁, y₀ + y₁]
  refine ⟨⟨x, rfl⟩, fun i ↦ ?_, fun x' hx' ↦ ?_⟩
  · rcases i with ⟨i, hi⟩
    fin_cases i <;> first | rfl | exact absurd hi (by decide)
  · apply Subtype.ext
    have hx'mem : (x' : Fin 3 → ZMod 2) 2 = x'.1 0 + x'.1 1 := x'.2
    have h0 : x'.1 0 = y₀ := hx' ⟨0, by decide⟩
    have h1 : x'.1 1 = y₁ := hx' ⟨1, by decide⟩
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact hx'mem.trans (by rw [h0, h1]; rfl)

/-- A `1`-periodic, causal zipper code over `parityCheck32Code` with `I_i = {0, 1}`,
`A_i = {0}`, `B_i = {1, 2}`, and `φ(i, 0) = (i, 2)`, where virtual coordinate `(i, 0)` copies
the current-row parity coordinate `(i, 2) ∈ B_i \ I_i`. -/
def causalParityZipper : ZipperCode where
  rowLen _ := 3
  code _ := parityCheck32Code
  infoSet _ := {j : Fin 3 | j.1 < 2}
  isInfoSet _ := isInformationSet_parityCheck32Code
  virtualPos _ := {j : Fin 3 | j.1 < 1}
  virtual_subset_info _ j hj := show j.1 < 2 from lt_trans hj (by decide)
  interleaver i _ := ((i : ℤ), 2)
  interleaver_maps_to_real i _ _ :=
    Or.inr ⟨i, ⟨2, by decide⟩, rfl, by change ¬ (2 < 1); decide⟩

/-- **Counterexample to bare causal encoding**: `causalParityZipper` has a `1`-periodic, causal
interleaver map (`φ₁(i, j) = i ≤ i`), yet for the constant-`1` message sequence on
`B_i ∩ I_i = {1}` there exists no valid zipper codeword agreeing with the message, because
`φ(0, 0) = (0, 2)` copies the current-row parity symbol rather than a message symbol from
`B_0 ∩ I_0`. -/
theorem causal_not_encodable_counterexample :
    causalParityZipper.IsCausal ∧
      causalParityZipper.IsPeriodicInterleaver 1 ∧
      ¬ causalParityZipper.IsCausalEncodable ∧
      ¬ ∃ c : causalParityZipper.Buffer,
          causalParityZipper.IsZipperCodeword c ∧
          ∀ i (j : Fin (causalParityZipper.rowLen i)),
            j ∈ causalParityZipper.infoSet i →
            j ∉ causalParityZipper.virtualPos i →
            c i j = (1 : ZMod 2) := by
  refine ⟨fun _ _ _ ↦ le_rfl,
    ⟨⟨Nat.one_pos, fun _ ↦ ⟨rfl, by rfl⟩⟩, fun i _ _ ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [causalParityZipper]
    ext <;> simp
  · intro hc
    have hmem := hc.2 0 ⟨0, by decide⟩ ⟨2, by decide⟩ (by change 0 < 1; decide) rfl
    change (2 : ℕ) < 2 at hmem
    omega
  · rintro ⟨c, hcw, hmsg⟩
    have hvirt : c 0 ⟨0, by decide⟩ = c 0 ⟨2, by decide⟩ := by
      have h := hcw.virtual_eq (i := 0) (j := ⟨0, by decide⟩) (by change 0 < 1; decide)
      have hinter :
          causalParityZipper.interleaver 0 0 =
            (((0 : ℕ) : ℤ), (⟨2, by decide⟩ : Fin (causalParityZipper.rowLen 0)).1) := rfl
      rw [hinter, causalParityZipper.evalExtended_nat c 0 ⟨2, by decide⟩] at h
      exact h
    have hmsg1 : c 0 ⟨1, by decide⟩ = 1 :=
      hmsg 0 ⟨1, by decide⟩ (by change 1 < 2; decide) (by change ¬ (1 < 1); decide)
    have hpar : c 0 ⟨2, by decide⟩ = c 0 ⟨0, by decide⟩ + c 0 ⟨1, by decide⟩ := hcw.row_mem 0
    rw [hvirt, hmsg1] at hpar
    have h2 : ∀ a : ZMod 2, a = a + 1 → False := by decide
    exact h2 (c 0 ⟨2, by decide⟩) hpar

end Papers.arxiv_2203_10120
