module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil Yorgov, "Derivatives of Complete
   Weight Enumerators and New Balance Principle of Binary Self-Dual Codes", arXiv:2207.00886
   (v1), https://arxiv.org/abs/2207.00886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00886.KrawtchoukSystems
public import Papers.arxiv_2207_00886.ExtendedQR48
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extremal Weight Distributions, 5-Designs, and Suffix Weight Counts for Lengths 24, 48, and 72

This module formalizes the weight-distribution uniqueness, Assmus–Mattson 5-design properties
(expressed both via `Set.splitWeightDistribution` and via the canonical block-design predicate
`Finset.IsTDesign`), and 5-coordinate suffix weight counts for `[24, 12, 8]`, `[48, 24, 12]`, and
`[72, 36, 16]` binary self-dual codes from Sections 4.2, 4.3, and 4.4 of Vassil Yorgov,
*Derivatives of Complete Weight Enumerators and New Balance Principle of Binary Self-Dual Codes*
(`arXiv:2207.00886v1`).

By the shadow MacWilliams certificates in `KrawtchoukSystems`, doubly-evenness is derived
automatically from self-duality and the minimum-weight bound, so every theorem takes strictly the
paper's hypotheses (`C.IsSelfDual` and minimum weight `d`). Both Section 4.2 and Section 4.3 are
specialized unconditionally to the concrete codes `TauCeti.BinaryGolay.code` and
`extendedQR48Code`.

## Main declarations

* `Papers.arxiv_2207_00886.weightSupports`,
  `Papers.arxiv_2207_00886.isTDesign_weightSupports_of_splitWeightDistribution`:
  the block family of supports of weight-$w$ codewords in a binary code and its bridge to
  `Finset.IsTDesign`.
* `Papers.arxiv_2207_00886.golay24WeightDist`,
  `Papers.arxiv_2207_00886.weightDistribution_eq_golay24WeightDist`,
  `Papers.arxiv_2207_00886.weightDistribution_binaryGolay_eq_golay24WeightDist`,
  `Papers.arxiv_2207_00886.splitWeightDistribution_five_eq_golay24WeightDist`,
  `Papers.arxiv_2207_00886.isTDesign_weightSupports_golay24`,
  `Papers.arxiv_2207_00886.isTDesign_weightSupports_binaryGolay`,
  `Papers.arxiv_2207_00886.suffixWeightCount_eq_golay24WeightDist`:
  Section 4.2 uniqueness, 5-designs, and suffix weight counts for `[24, 12, 8]` binary self-dual
  codes and `TauCeti.BinaryGolay.code`.
* `Papers.arxiv_2207_00886.qr48WeightDist`,
  `Papers.arxiv_2207_00886.weightDistribution_eq_qr48WeightDist`,
  `Papers.arxiv_2207_00886.weightDistribution_extendedQR48Code_eq_qr48WeightDist`,
  `Papers.arxiv_2207_00886.hammingMinDist_extendedQR48Code`,
  `Papers.arxiv_2207_00886.splitWeightDistribution_five_eq_qr48WeightDist`,
  `Papers.arxiv_2207_00886.isTDesign_weightSupports_qr48`,
  `Papers.arxiv_2207_00886.isTDesign_weightSupports_extendedQR48Code`,
  `Papers.arxiv_2207_00886.suffixWeightCount_eq_qr48WeightDist`:
  Section 4.3 uniqueness, 5-designs, and suffix weight counts for `[48, 24, 12]` binary self-dual
  codes and `extendedQR48Code`.
* `Papers.arxiv_2207_00886.putative72WeightDist`,
  `Papers.arxiv_2207_00886.weightDistribution_eq_putative72WeightDist`,
  `Papers.arxiv_2207_00886.splitWeightDistribution_five_eq_putative72WeightDist`,
  `Papers.arxiv_2207_00886.isTDesign_weightSupports_putative72`,
  `Papers.arxiv_2207_00886.suffixWeightCount_eq_putative72WeightDist`:
  Section 4.4 uniqueness, 5-designs, and suffix weight counts for putative `[72, 36, 16]` binary
  self-dual codes.

## Source correspondence

* Section 4.2 (`main.tex`, lines 399–418):
  `golay24WeightDist`, `weightDistribution_eq_golay24WeightDist`,
  `weightDistribution_binaryGolay_eq_golay24WeightDist`,
  `splitWeightDistribution_five_eq_golay24WeightDist`,
  `isTDesign_weightSupports_golay24`, `isTDesign_weightSupports_binaryGolay`,
  `suffixWeightCount_eq_golay24WeightDist`.
* Section 4.3 (`main.tex`, lines 452–458):
  `qr48WeightDist`, `weightDistribution_eq_qr48WeightDist`,
  `weightDistribution_extendedQR48Code_eq_qr48WeightDist`, `hammingMinDist_extendedQR48Code`,
  `splitWeightDistribution_five_eq_qr48WeightDist`,
  `isTDesign_weightSupports_qr48`, `isTDesign_weightSupports_extendedQR48Code`,
  `suffixWeightCount_eq_qr48WeightDist`.
* Section 4.4 (`main.tex`, lines 523–542):
  `putative72WeightDist`, `weightDistribution_eq_putative72WeightDist`,
  `splitWeightDistribution_five_eq_putative72WeightDist`,
  `isTDesign_weightSupports_putative72`, `suffixWeightCount_eq_putative72WeightDist`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00886

open Finset Matrix TauCeti

/-! ### 1. Constant-weight codeword supports and `Finset.IsTDesign` bridge -/

/-- The finite family of supports of all weight-$w$ codewords in a binary code $C \subseteq F^n$. -/
noncomputable def weightSupports {n : ℕ} (C : Set (Fin n → ZMod 2)) (w : ℕ) :
    Finset (Finset (Fin n)) :=
  let _ := Classical.decPred (· ∈ C)
  (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ C ∧ hammingNorm c = w).image
    (fun c ↦ Finset.univ.filter fun i : Fin n ↦ c i ≠ 0)

/-- Definitional expansion of `weightSupports`. -/
theorem weightSupports_def {n : ℕ} (C : Set (Fin n → ZMod 2)) (w : ℕ) :
    weightSupports C w =
      let _ := Classical.decPred (· ∈ C)
      (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ C ∧ hammingNorm c = w).image
        (fun c ↦ Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) := rfl

/-- Membership characterization of `weightSupports C w`. -/
@[simp]
theorem mem_weightSupports_iff {n : ℕ} (C : Set (Fin n → ZMod 2)) (w : ℕ)
    (β : Finset (Fin n)) :
    β ∈ weightSupports C w ↔
      ∃ c ∈ C, hammingNorm c = w ∧ Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0) = β := by
  classical
  simp [weightSupports_def, and_assoc]

/-- Every block in `weightSupports C w` has cardinality `w`. -/
theorem card_of_mem_weightSupports {n : ℕ} {C : Set (Fin n → ZMod 2)} {w : ℕ}
    {β : Finset (Fin n)} (hβ : β ∈ weightSupports C w) :
    #β = w := by
  obtain ⟨c, _, hwt, rfl⟩ := (mem_weightSupports_iff C w β).mp hβ
  exact hwt

private theorem support_injective {n : ℕ} :
    Function.Injective (fun c : Fin n → ZMod 2 ↦ Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) := by
  intro c₁ c₂ h
  dsimp only at h
  ext i
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ c₁ j ≠ 0) ↔
      i ∈ Finset.univ.filter (fun j : Fin n ↦ c₂ j ≠ 0) := by rw [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (by decide : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b) (c₁ i) (c₂ i) hi

/-- If every $t$-element subset $T \subseteq \mathrm{Fin}\, n$ has constant split weight
distribution `C.splitWeightDistribution T t (w - t) = l` with `0 < l` and `t ≤ w`, then the
supports of weight-$w$ codewords of $C$ form a $t$-$(n, w, l)$-design (`Finset.IsTDesign`). -/
theorem isTDesign_weightSupports_of_splitWeightDistribution {n t w l : ℕ}
    (C : Set (Fin n → ZMod 2)) (htw : t ≤ w) (hl : 0 < l)
    (hsplit : ∀ T : Finset (Fin n), #T = t → C.splitWeightDistribution T t (w - t) = l) :
    (weightSupports C w).IsTDesign t n w l := by
  classical
  rw [Finset.isTDesign_iff]
  refine ⟨Fintype.card_fin n, hl, fun β hβ ↦ card_of_mem_weightSupports hβ, fun T hT ↦ ?_⟩
  rw [← hsplit T hT, Set.splitWeightDistribution_def, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hfilt :
      (weightSupports C w).filter (T ⊆ ·) =
        (Finset.univ.filter fun c : Fin n → ZMod 2 ↦
          c ∈ C ∧ (T.filter fun i ↦ c i ≠ 0).card = t ∧
            (Tᶜ.filter fun i ↦ c i ≠ 0).card = w - t).image
          (fun c ↦ Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) := by
    ext β
    simp only [Finset.mem_filter, mem_weightSupports_iff, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨c, hcC, hwt, rfl⟩, hTsub⟩
      refine ⟨c, ⟨hcC, ?_, ?_⟩, rfl⟩
      · have hTeq : T.filter (fun i ↦ c i ≠ 0) = T := by
          ext i
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hi
          exact (Finset.mem_filter.mp (hTsub hi)).2
        rw [hTeq, hT]
      · have hpart :
            (T.filter fun i ↦ c i ≠ 0).card + (Tᶜ.filter fun i ↦ c i ≠ 0).card =
              hammingNorm c := by
          rw [hammingNorm, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
            (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1)]
          congr 1
          ext i
          by_cases hi : i ∈ T <;> simp [hi]
        have hTeq : T.filter (fun i ↦ c i ≠ 0) = T := by
          ext i
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hi
          exact (Finset.mem_filter.mp (hTsub hi)).2
        rw [hTeq, hT, hwt] at hpart
        omega
    · rintro ⟨c, ⟨hcC, hTc, hTcc⟩, rfl⟩
      have hpart :
          (T.filter fun i ↦ c i ≠ 0).card + (Tᶜ.filter fun i ↦ c i ≠ 0).card =
            hammingNorm c := by
        rw [hammingNorm, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
          (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1)]
        congr 1
        ext i
        by_cases hi : i ∈ T <;> simp [hi]
      refine ⟨⟨c, hcC, by omega, rfl⟩, ?_⟩
      have hTeq : T.filter (fun i ↦ c i ≠ 0) = T :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      intro i hi
      rw [← hTeq] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  rw [hfilt, Finset.card_image_of_injective _ support_injective]

/-! ### 2. Vandermonde–Krawtchouk elimination and general doubly-even self-dual support bounds -/

private def binKrawtchoukE (n w j : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (w + 1),
    (-1 : ℤ) ^ m * (j.choose m : ℤ) * ((n - j).choose (w - m) : ℤ)

private theorem krawtchouk_two_eq_binKrawtchoukE (n w j : ℕ) :
    TauCeti.krawtchouk 2 n w j = binKrawtchoukE n w j := by
  simp [TauCeti.krawtchouk_def, binKrawtchoukE]

private def lagrangeAt {r : ℕ} (x : Fin r → ℕ) (j : Fin r) (a : ℕ) : ℤ :=
  ∏ l ∈ Finset.univ.erase j, ((a : ℤ) - (x l : ℤ))

private def newtonCoeff {r : ℕ} (x : Fin r → ℕ) (j : Fin r) (m : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - a) * (m.choose a : ℤ) * lagrangeAt x j a

private def krawtchoukElimMatrix {r : ℕ} (t : ℕ) (x : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun k j ↦
    (-1 : ℤ) ^ k.1 * ∑ m ∈ Finset.Ico k.1 r,
      (2 : ℤ) ^ (r - 1 - m) * ((t - k.1).choose (m - k.1) : ℤ) * newtonCoeff x j m

private def activeKrawtchoukMatrix {r : ℕ} (t : ℕ) (x : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i k ↦ binKrawtchoukE t k.1 (x i)

private theorem eq_of_krawtchouk_sum_eq {r t : ℕ} {x : Fin r → ℕ}
    (hx_inj : Function.Injective x) (hx_lt : ∀ i : Fin r, x i < t + 1)
    (hML : ∀ i j : Fin r,
      (activeKrawtchoukMatrix t x * krawtchoukElimMatrix t x) i j =
        if i = j then (2 : ℤ) ^ (r - 1) * lagrangeAt x j (x j) else 0)
    (hd : ∀ j : Fin r, (2 : ℤ) ^ (r - 1) * lagrangeAt x j (x j) ≠ 0)
    {f g : ℕ → ℕ} (hfg_out : ∀ b, (∀ i : Fin r, b ≠ x i) → f b = g b)
    (hfg_sum : ∀ k : Fin r,
      ∑ b ∈ Finset.range (t + 1), (f b : ℤ) * TauCeti.krawtchouk 2 t k.1 b =
        ∑ b ∈ Finset.range (t + 1), (g b : ℤ) * TauCeti.krawtchouk 2 t k.1 b) :
    ∀ b, f b = g b := by
  have hvec : (fun i : Fin r ↦ (f (x i) : ℤ)) ᵥ* activeKrawtchoukMatrix t x =
      (fun i : Fin r ↦ (g (x i) : ℤ)) ᵥ* activeKrawtchoukMatrix t x := by
    ext k
    simp only [Matrix.vecMul, dotProduct, activeKrawtchoukMatrix, Matrix.of_apply,
      ← krawtchouk_two_eq_binKrawtchoukE]
    have hsub : Finset.image x Finset.univ ⊆ Finset.range (t + 1) := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (hx_lt i)
    have hdiff := sub_eq_zero.mpr (hfg_sum k)
    rw [← Finset.sum_sub_distrib] at hdiff
    simp_rw [← sub_mul] at hdiff
    rw [← Finset.sum_subset hsub (fun b _ hb ↦ by
      have hne : ∀ i : Fin r, b ≠ x i := fun i hbi ↦
        hb (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hbi.symm⟩)
      simp [hfg_out b hne])] at hdiff
    rw [Finset.sum_image (fun i _ j _ hij ↦ hx_inj hij)] at hdiff
    simp_rw [sub_mul] at hdiff
    rw [Finset.sum_sub_distrib] at hdiff
    exact sub_eq_zero.mp hdiff
  have hfg_in : ∀ j : Fin r, f (x j) = g (x j) := by
    intro j
    have h := congrFun (congrArg (· ᵥ* krawtchoukElimMatrix t x) hvec) j
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at h
    simp only [Matrix.vecMul, dotProduct, hML, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact Nat.cast_injective (mul_right_cancel₀ (hd j) h)
  intro b
  by_cases hb : ∃ i : Fin r, b = x i
  · obtain ⟨i, rfl⟩ := hb; exact hfg_in i
  · push Not at hb; exact hfg_out b hb

private theorem hammingNorm_eq_zero_or_card_or_internal {n d r : ℕ}
    (hd4 : 4 ∣ d) (hr : 0 < r) (hn : n = 2 * d + 4 * (r - 1))
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual)
    (hde : TauCeti.BinaryCode.IsDoublyEven C)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    {c : Fin n → ZMod 2} (hc : c ∈ C) :
    (c = 0 ∧ hammingNorm c = 0) ∨ (c = 1 ∧ hammingNorm c = n) ∨
      ∃ i : Fin r, hammingNorm c = d + 4 * i.1 := by
  by_cases hc0 : c = 0
  · exact .inl ⟨hc0, by simp [hc0]⟩
  · by_cases hc1 : c = 1
    · refine .inr (.inl ⟨hc1, ?_⟩)
      subst hc1
      simp [hammingNorm]
    · right; right
      have hmin : d ≤ hammingNorm c := hd c hc hc0
      have h1mem : (1 : Fin n → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
      have hc1_mem : c + 1 ∈ C := C.add_mem hc h1mem
      have hc1_ne : c + 1 ≠ 0 := by
        intro hsum
        apply hc1
        ext i
        have hi := congrFun hsum i
        have : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide
        exact this (c i) hi
      have hmin1 : d ≤ hammingNorm (c + 1) := hd (c + 1) hc1_mem hc1_ne
      have hcompl : hammingNorm (c + 1) + hammingNorm c = n := by
        rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm,
          ← Finset.sum_add_distrib]
        have hval (a : ZMod 2) : ((a + 1 : ZMod 2).val + a.val) = 1 := by
          fin_cases a <;> rfl
        simp [hval]
      have h4 : 4 ∣ hammingNorm c := TauCeti.BinaryCode.isDoublyEven_iff.mp hde c hc
      refine ⟨⟨(hammingNorm c - d) / 4, by omega⟩, ?_⟩
      dsimp only
      omega

private theorem weightDistribution_eq_zero_of_not_internal {n d r : ℕ}
    (hd4 : 4 ∣ d) (hr : 0 < r) (hn : n = 2 * d + 4 * (r - 1))
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual)
    (hde : TauCeti.BinaryCode.IsDoublyEven C)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    {w : ℕ} (hw0 : w ≠ 0) (hwn : w ≠ n) (hwi : ∀ i : Fin r, w ≠ d + 4 * i.1) :
    (C : Set (Fin n → ZMod 2)).weightDistribution w = 0 := by
  by_contra hne
  obtain ⟨c, hc, rfl⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
  rcases hammingNorm_eq_zero_or_card_or_internal hd4 hr hn hC hde hd hc with
    ⟨_, h0⟩ | ⟨_, hn'⟩ | ⟨i, hi⟩
  · exact hw0 h0
  · exact hwn hn'
  · exact hwi i hi

private theorem all_ones_of_hammingNorm_eq_card {m : ℕ} {x : Fin m → ZMod 2}
    (hx : hammingNorm x = m) : x = 1 := by
  ext i
  have hcard : (Finset.univ.filter fun j : Fin m ↦ x j ≠ 0).card =
      (Finset.univ : Finset (Fin m)).card := by simpa [hammingNorm] using hx
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
  have hi : i ∈ Finset.univ.filter fun j : Fin m ↦ x j ≠ 0 := by
    rw [heq]; exact Finset.mem_univ i
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (x i) (Finset.mem_filter.mp hi).2

private theorem weightDistribution_card_eq_one_of_isSelfDual {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) :
    (C : Set (Fin n → ZMod 2)).weightDistribution n = 1 := by
  rw [Set.weightDistribution_def, Nat.card_eq_one_iff_exists]
  have h1mem : (1 : Fin n → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
  have h1wt : hammingNorm (1 : Fin n → ZMod 2) = n := by simp [hammingNorm]
  exact ⟨⟨1, h1mem, h1wt⟩, fun x ↦ Subtype.ext (all_ones_of_hammingNorm_eq_card x.2.2)⟩

private theorem splitWeightDistribution_five_compl_eq_one {n : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual)
    (T : Finset (Fin n)) (hT : T.card = 5) :
    (C : Set (Fin n → ZMod 2)).splitWeightDistribution T 5 (n - 5) = 1 := by
  rw [Set.splitWeightDistribution_def, Nat.card_eq_one_iff_exists]
  have h1mem : (1 : Fin n → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
  have hTc : Tᶜ.card = n - 5 := by rw [Finset.card_compl, Fintype.card_fin, hT]
  refine ⟨⟨1, h1mem, by simp [hT], by simp [hTc]⟩, fun x ↦ Subtype.ext ?_⟩
  apply all_ones_of_hammingNorm_eq_card
  have hsum : hammingNorm x.1 =
      (T.filter fun j ↦ x.1 j ≠ 0).card + (Tᶜ.filter fun j ↦ x.1 j ≠ 0).card := by
    rw [hammingNorm, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 ↦
      (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1)]
    congr 1; ext j; by_cases hj : j ∈ T <;> simp [hj]
  rw [hsum, x.2.2.1, x.2.2.2]
  have : 5 ≤ n := by
    have := hT ▸ Finset.card_le_univ T
    simpa using this
  omega

private theorem splitWeightDistribution_five_eq_zero_of_not_internal {n d r : ℕ}
    (hd4 : 4 ∣ d) (hr : 0 < r) (hn : n = 2 * d + 4 * (r - 1))
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual)
    (hde : TauCeti.BinaryCode.IsDoublyEven C)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    (T : Finset (Fin n))
    {b : ℕ} (hbn : b ≠ n - 5) (hbi : ∀ i : Fin r, b ≠ d + 4 * i.1 - 5) :
    (C : Set (Fin n → ZMod 2)).splitWeightDistribution T 5 b = 0 := by
  by_contra hne
  obtain ⟨c, hc, h1, h2⟩ :=
    (Set.splitWeightDistribution_ne_zero_iff (Set.toFinite _) T).mp hne
  have hwt : hammingNorm c = 5 + b := by
    have hunion : T.filter (fun j ↦ c j ≠ 0) ∪ Tᶜ.filter (fun j ↦ c j ≠ 0) =
        Finset.univ.filter (fun j ↦ c j ≠ 0) := by
      ext j; by_cases hj : j ∈ T <;> simp [hj]
    rw [hammingNorm, ← hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp hj2).1) (Finset.mem_filter.mp hj1).1), h1, h2]
  rcases hammingNorm_eq_zero_or_card_or_internal hd4 hr hn hC hde hd hc with
    ⟨_, h0⟩ | ⟨_, hn'⟩ | ⟨i, hi⟩
  · omega
  · exact hbn (by omega)
  · exact hbi i (by omega)

private theorem suffixWeightCount_eq_zero_of_weightDistribution_eq_zero {n t : ℕ}
    {C : Set (Fin n → ZMod 2)} (ht : t ≤ n) (v : Fin (n - t) → ZMod 2) {b : ℕ}
    (hw0 : C.weightDistribution (b + hammingNorm v) = 0) :
    suffixWeightCount C ht v b = 0 := by
  rw [suffixWeightCount_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨u, huC, hub⟩ ↦ ?_⟩
  have hne : C.weightDistribution (b + hammingNorm v) ≠ 0 := by
    rw [Set.weightDistribution_ne_zero_iff (Set.toFinite _)]
    refine ⟨Fin.append u v ∘ Fin.cast (Nat.add_sub_of_le ht).symm, huC, ?_⟩
    rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm, ← hub,
      ← TauCeti.sum_val_eq_hammingNorm]
    simp only [Function.comp_apply]
    rw [← (Fin.castOrderIso (Nat.add_sub_of_le ht)).toEquiv.sum_comp, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp
  exact hne hw0

private theorem suffixWeightCount_zero_of_hammingNorm_eq_zero {n t : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (ht : t ≤ n)
    {v : Fin (n - t) → ZMod 2} (hv : hammingNorm v = 0) :
    suffixWeightCount (C : Set (Fin n → ZMod 2)) ht v 0 = 1 := by
  rw [suffixWeightCount_def, Nat.card_eq_one_iff_exists]
  have hv0 : v = 0 := hammingNorm_eq_zero.mp hv
  subst hv0
  have h0 : (Fin.append (0 : Fin t → ZMod 2) (0 : Fin (n - t) → ZMod 2) ∘
      Fin.cast (Nat.add_sub_of_le ht).symm) = 0 := by
    ext i
    simp only [Function.comp_apply, Pi.zero_apply]
    refine Fin.addCases (m := t) (n := n - t) (fun _ ↦ ?_) (fun _ ↦ ?_)
      (Fin.cast (Nat.add_sub_of_le ht).symm i) <;> simp
  refine ⟨⟨0, ?_, hammingNorm_zero⟩, fun u ↦ Subtype.ext (hammingNorm_eq_zero.mp u.2.2)⟩
  rw [h0]
  exact C.zero_mem

private theorem suffixWeightCount_self_of_hammingNorm_eq_sub {n t : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (ht : t ≤ n)
    {v : Fin (n - t) → ZMod 2} (hv : hammingNorm v = n - t) :
    suffixWeightCount (C : Set (Fin n → ZMod 2)) ht v t = 1 := by
  rw [suffixWeightCount_def, Nat.card_eq_one_iff_exists]
  have hv1 : v = 1 := all_ones_of_hammingNorm_eq_card hv
  subst hv1
  have h1 : (Fin.append (1 : Fin t → ZMod 2) (1 : Fin (n - t) → ZMod 2) ∘
      Fin.cast (Nat.add_sub_of_le ht).symm) = 1 := by
    ext i
    simp only [Function.comp_apply, Pi.one_apply]
    refine Fin.addCases (m := t) (n := n - t) (fun _ ↦ ?_) (fun _ ↦ ?_)
      (Fin.cast (Nat.add_sub_of_le ht).symm i) <;> simp
  refine ⟨⟨1, ?_, by simp [hammingNorm]⟩,
    fun u ↦ Subtype.ext (all_ones_of_hammingNorm_eq_card u.2.2)⟩
  rw [h1]
  exact TauCeti.BinaryCode.one_mem_of_isSelfDual hC

private theorem suffixWeightCount_eq_zero_of_lt {n t : ℕ}
    (C : Set (Fin n → ZMod 2)) (ht : t ≤ n) (v : Fin (n - t) → ZMod 2) {b : ℕ} (hb : t < b) :
    suffixWeightCount C ht v b = 0 := by
  rw [suffixWeightCount_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨u, _, hub⟩ ↦ ?_⟩
  have hle : hammingNorm u ≤ t := (Finset.card_le_univ _).trans (by simp)
  omega

private def activeNodes (d r s : ℕ) (i : Fin r) : ℕ := d + 4 * i.1 - s

private def targetSuffix (n : ℕ) (W : ℕ → ℕ) (s b : ℕ) : ℕ :=
  if b ≤ n - 5 then W (b + s) * (n - 5).choose b / n.choose (b + s) else 0

private theorem weightDistribution_eq_of_elim {n d r : ℕ} {W : ℕ → ℕ}
    (hd4 : 4 ∣ d) (hr : 0 < r) (hn : n = 2 * d + 4 * (r - 1)) (hrd : r ≤ d)
    (hW0 : W 0 = 1) (hWn : W n = 1) (hW_gt : ∀ b, n < b → W b = 0)
    (hW_fin : ∀ b : Fin (n + 1),
      b.1 ≠ 0 → b.1 ≠ n → (∀ i : Fin r, b.1 ≠ activeNodes d r 0 i) → W b.1 = 0)
    (hx_inj : Function.Injective (activeNodes d r 0))
    (hx_lt : ∀ i : Fin r, activeNodes d r 0 i < n + 1)
    (hML : ∀ i j : Fin r,
      (activeKrawtchoukMatrix n (activeNodes d r 0) *
        krawtchoukElimMatrix n (activeNodes d r 0)) i j =
        if i = j then
          (2 : ℤ) ^ (r - 1) * lagrangeAt (activeNodes d r 0) j (activeNodes d r 0 j)
        else 0)
    (hd_ne : ∀ j : Fin r,
      (2 : ℤ) ^ (r - 1) * lagrangeAt (activeNodes d r 0) j (activeNodes d r 0 j) ≠ 0)
    (hg_sum : ∀ k : Fin r,
      ∑ b ∈ Finset.range (n + 1), (W b : ℤ) * binKrawtchoukE n k.1 b =
        if k.1 = 0 then (2 ^ (n / 2) : ℤ) else 0)
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hde : TauCeti.BinaryCode.IsDoublyEven C)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) (w : ℕ) :
    (C : Set (Fin n → ZMod 2)).weightDistribution w = W w := by
  have hdim : Module.finrank (ZMod 2) C = n / 2 := by
    have h := hC.two_mul_finrank_eq_card; simp only [Fintype.card_fin] at h; omega
  have hout : ∀ b, (∀ i : Fin r, b ≠ activeNodes d r 0 i) →
      (C : Set (Fin n → ZMod 2)).weightDistribution b = W b := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0; rw [Set.weightDistribution_zero C.zero_mem, hW0]
    · by_cases hbn : b = n
      · subst hbn; rw [weightDistribution_card_eq_one_of_isSelfDual hC, hWn]
      · rw [weightDistribution_eq_zero_of_not_internal hd4 hr hn hC hde hd hb0 hbn hb]
        by_cases hle : b < n + 1
        · exact (hW_fin ⟨b, hle⟩ hb0 hbn hb).symm
        · exact (hW_gt b (by omega)).symm
  refine eq_of_krawtchouk_sum_eq (t := n) (x := activeNodes d r 0)
    hx_inj hx_lt hML hd_ne hout (fun k ↦ ?_) w
  simp_rw [krawtchouk_two_eq_binKrawtchoukE]
  rw [hg_sum k]
  have hmw := TauCeti.binary_macWilliams_identity C k.1
  simp only [Fintype.card_fin, hC.euclideanDual_eq, hdim,
    krawtchouk_two_eq_binKrawtchoukE] at hmw
  rw [← hmw]
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · simp [hk0, Set.weightDistribution_zero C.zero_mem]
  · have hk_ne : k.1 ≠ 0 := by omega
    have hkw0 : (C : Set (Fin n → ZMod 2)).weightDistribution k.1 = 0 := by
      have hk_lt : k.1 < d := by have := k.2; omega
      exact weightDistribution_eq_zero_of_not_internal hd4 hr hn hC hde hd
        hk_ne (by omega) (fun i ↦ by dsimp [activeNodes]; omega)
    simp [hk_ne, hkw0]

private theorem suffix_and_split_eq_of_elim {n d r : ℕ} {W : ℕ → ℕ}
    (hd4 : 4 ∣ d) (hr : 0 < r) (hn : n = 2 * d + 4 * (r - 1))
    (ht : n - 5 ≤ n) (hrd : r + 5 ≤ d)
    (hW_eq : ∀ (C : TauCeti.LinearCode (ZMod 2) (Fin n)), C.IsSelfDual →
      (∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) →
      ∀ w, (C : Set (Fin n → ZMod 2)).weightDistribution w = W w)
    (hW0 : targetSuffix n W 0 0 = 1)
    (hWn : targetSuffix n W 5 (n - 5) = 1)
    (hW_fin : ∀ (s : Fin 6) (m : Fin (n - 5 + 1)),
      m.1 + s.1 ≠ 0 → m.1 + s.1 ≠ n → (∀ i : Fin r, m.1 ≠ activeNodes d r s.1 i) →
      W (m.1 + s.1) = 0)
    (hx_inj : ∀ s : Fin 6, Function.Injective (activeNodes d r s.1))
    (hx_lt : ∀ (s : Fin 6) (i : Fin r), activeNodes d r s.1 i < n - 5 + 1)
    (hElim : ∀ s : Fin 6,
      (∀ i j : Fin r,
        (activeKrawtchoukMatrix (n - 5) (activeNodes d r s.1) *
          krawtchoukElimMatrix (n - 5) (activeNodes d r s.1)) i j =
          if i = j then
            (2 : ℤ) ^ (r - 1) * lagrangeAt (activeNodes d r s.1) j (activeNodes d r s.1 j)
          else 0) ∧
      (∀ j : Fin r,
        (2 : ℤ) ^ (r - 1) * lagrangeAt (activeNodes d r s.1) j (activeNodes d r s.1 j) ≠ 0) ∧
      (∀ k : Fin r,
        32 * ∑ b ∈ Finset.range (n - 5 + 1),
            (targetSuffix n W s.1 b : ℤ) * binKrawtchoukE (n - 5) k.1 b =
          if k.1 = 0 then (2 ^ (n / 2) : ℤ) else 0))
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hde : TauCeti.BinaryCode.IsDoublyEven C)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    (∀ (T : Finset (Fin n)), T.card = 5 → ∀ b,
      (C : Set (Fin n → ZMod 2)).splitWeightDistribution T 5 b = targetSuffix n W 5 b) ∧
    (∀ (v : Fin (n - (n - 5)) → ZMod 2) {b : ℕ}, b ≤ n - 5 →
      suffixWeightCount (C : Set (Fin n → ZMod 2)) ht v b =
        W (b + hammingNorm v) * (n - 5).choose b / n.choose (b + hammingNorm v)) := by
  constructor
  · intro T hT b
    obtain ⟨hML, hd_ne, hg_sum⟩ := hElim 5
    have hout : ∀ m, (∀ i : Fin r, m ≠ activeNodes d r 5 i) →
        (C : Set (Fin n → ZMod 2)).splitWeightDistribution T 5 m = targetSuffix n W 5 m := by
      intro m hm
      by_cases hmn : m = n - 5
      · subst hmn
        rw [splitWeightDistribution_five_compl_eq_one hC T hT, hWn]
      · rw [splitWeightDistribution_five_eq_zero_of_not_internal hd4 hr hn hC hde hd T hmn hm]
        by_cases hle : m < n - 5 + 1
        · have hw0 : W (m + 5) = 0 :=
            hW_fin 5 ⟨m, hle⟩ (by change m + 5 ≠ 0; omega) (by change m + 5 ≠ n; omega) hm
          simp [targetSuffix, hw0]
        · unfold targetSuffix
          split_ifs <;> omega
    refine eq_of_krawtchouk_sum_eq (t := n - 5) (x := activeNodes d r 5)
      (hx_inj 5) (hx_lt 5) hML hd_ne hout (fun k ↦ ?_) b
    simp_rw [krawtchouk_two_eq_binKrawtchoukE]
    have h5 := fiveDesign_krawtchouk_identity C hC hd T hT (k := k.1)
      (by have := k.2; omega)
    simp only [krawtchouk_two_eq_binKrawtchoukE] at h5
    exact mul_left_cancel₀ (by decide : (32 : ℤ) ≠ 0) (h5.trans (hg_sum k).symm)
  · intro v b hb
    have hn5 : n - (n - 5) = 5 := by omega
    have hs_lt : hammingNorm v < 6 := by
      have : hammingNorm v ≤ n - (n - 5) := (Finset.card_le_univ _).trans (by simp)
      omega
    let s : Fin 6 := ⟨hammingNorm v, hs_lt⟩
    have hs_val : s.1 = hammingNorm v := rfl
    obtain ⟨hML, hd_ne, hg_sum⟩ := hElim s
    have hout : ∀ m, (∀ i : Fin r, m ≠ activeNodes d r s.1 i) →
        suffixWeightCount (C : Set (Fin n → ZMod 2)) ht v m = targetSuffix n W s.1 m := by
      intro m hm
      by_cases hle : m < n - 5 + 1
      · by_cases hms0 : m + s.1 = 0
        · have hm0 : m = 0 := by omega
          have hs0 : hammingNorm v = 0 := by omega
          subst hm0
          rw [suffixWeightCount_zero_of_hammingNorm_eq_zero ht hs0]
          simpa [s, hs0] using hW0.symm
        · by_cases hmsn : m + s.1 = n
          · have hmt : m = n - 5 := by omega
            have hs5 : hammingNorm v = n - (n - 5) := by omega
            subst hmt
            rw [suffixWeightCount_self_of_hammingNorm_eq_sub hC ht hs5]
            have hs5' : s.1 = 5 := by omega
            simpa [hs5'] using hWn.symm
          · have hw0 : W (m + s.1) = 0 := hW_fin s ⟨m, hle⟩ hms0 hmsn hm
            have hCw0 : (C : Set (Fin n → ZMod 2)).weightDistribution (m + hammingNorm v) = 0 := by
              rw [hW_eq C hC hd]; exact hw0
            rw [suffixWeightCount_eq_zero_of_weightDistribution_eq_zero ht v hCw0]
            simp [targetSuffix, hw0]
      · rw [suffixWeightCount_eq_zero_of_lt _ ht v (by omega)]
        unfold targetSuffix
        split_ifs <;> omega
    have hall := eq_of_krawtchouk_sum_eq (t := n - 5) (x := activeNodes d r s.1)
      (hx_inj s) (hx_lt s) hML hd_ne hout (fun k ↦ ?_) b
    · rw [hall]; simp [targetSuffix, hb, s]
    · simp_rw [krawtchouk_two_eq_binKrawtchoukE]
      have h5 := suffixWeightCount_krawtchouk_identity C hC hd ht v (k := k.1)
        (by have := k.2; omega)
      simp only [krawtchouk_two_eq_binKrawtchoukE] at h5
      have hpow : (2 ^ (n - (n - 5)) : ℤ) = 32 := by rw [hn5]; rfl
      rw [hpow] at h5
      exact mul_left_cancel₀ (by decide : (32 : ℤ) ≠ 0) (h5.trans (hg_sum k).symm)

/-! ### 3. `[24, 12, 8]` binary self-dual codes (Section 4.2) -/

/-- The unique weight distribution of a `[24, 12, 8]` binary self-dual code
(the extended binary Golay code): `A_0 = A_24 = 1`, `A_8 = A_16 = 759`, `A_12 = 2576`, and `0`
otherwise. -/
def golay24WeightDist (w : ℕ) : ℕ :=
  if w = 0 ∨ w = 24 then 1
  else if w = 8 ∨ w = 16 then 759
  else if w = 12 then 2576
  else 0

private theorem golay24_weight_elim :
    (∀ i j : Fin 3,
      (activeKrawtchoukMatrix 24 (activeNodes 8 3 0) *
        krawtchoukElimMatrix 24 (activeNodes 8 3 0)) i j =
        if i = j then
          (2 : ℤ) ^ 2 * lagrangeAt (activeNodes 8 3 0) j (activeNodes 8 3 0 j)
        else 0) ∧
    (∀ j : Fin 3, (2 : ℤ) ^ 2 * lagrangeAt (activeNodes 8 3 0) j (activeNodes 8 3 0 j) ≠ 0) ∧
    (∀ k : Fin 3,
      ∑ b ∈ Finset.range 25, (golay24WeightDist b : ℤ) * binKrawtchoukE 24 k.1 b =
        if k.1 = 0 then (2 ^ 12 : ℤ) else 0) := by
  decide +kernel

/-- Every `[24, 12, 8]` binary self-dual code has weight distribution `golay24WeightDist`. -/
theorem weightDistribution_eq_golay24WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) (w : ℕ) :
    (C : Set (Fin 24 → ZMod 2)).weightDistribution w = golay24WeightDist w := by
  have hde := isDoublyEven_of_length24_isSelfDual_minWeight8 C hC hd
  obtain ⟨hML, hd_ne, hg_sum⟩ := golay24_weight_elim
  exact weightDistribution_eq_of_elim (n := 24) (d := 8) (r := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun b hb ↦ by unfold golay24WeightDist; split_ifs <;> omega)
    (by decide +kernel) (by decide) (by decide) hML hd_ne hg_sum C hC hde hd w

/-- The extended binary Golay code `TauCeti.BinaryGolay.code` has weight distribution
`golay24WeightDist`. -/
theorem weightDistribution_binaryGolay_eq_golay24WeightDist (w : ℕ) :
    (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)).weightDistribution w =
      golay24WeightDist w :=
  weightDistribution_eq_golay24WeightDist TauCeti.BinaryGolay.code
    TauCeti.BinaryGolay.isSelfDual_code
    (fun _ hc hc0 ↦ TauCeti.BinaryGolay.eight_le_hammingNorm hc hc0) w

private theorem golay24_suffix_elim :
    ∀ s : Fin 6,
      (∀ i j : Fin 3,
        (activeKrawtchoukMatrix 19 (activeNodes 8 3 s.1) *
          krawtchoukElimMatrix 19 (activeNodes 8 3 s.1)) i j =
          if i = j then
            (2 : ℤ) ^ 2 * lagrangeAt (activeNodes 8 3 s.1) j (activeNodes 8 3 s.1 j)
          else 0) ∧
      (∀ j : Fin 3,
        (2 : ℤ) ^ 2 * lagrangeAt (activeNodes 8 3 s.1) j (activeNodes 8 3 s.1 j) ≠ 0) ∧
      (∀ k : Fin 3,
        32 * ∑ b ∈ Finset.range 20,
            (targetSuffix 24 golay24WeightDist s.1 b : ℤ) * binKrawtchoukE 19 k.1 b =
          if k.1 = 0 then (2 ^ 12 : ℤ) else 0) := by
  decide +kernel

/-- **Assmus–Mattson 5-design split weight distribution for `[24, 12, 8]` binary self-dual codes**:
for every `5`-element coordinate subset `T : Finset (Fin 24)` and every internal weight
`w ∈ {8, 12, 16}`,
`splitWeightDistribution C T 5 (w - 5) = golay24WeightDist w * w.choose 5 / 24.choose 5`. -/
theorem splitWeightDistribution_five_eq_golay24WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (T : Finset (Fin 24)) (hT : T.card = 5) {w : ℕ}
    (hw : w ∈ ({8, 12, 16} : Finset ℕ)) :
    (C : Set (Fin 24 → ZMod 2)).splitWeightDistribution T 5 (w - 5) =
      golay24WeightDist w * w.choose 5 / (24 : ℕ).choose 5 := by
  have hde := isDoublyEven_of_length24_isSelfDual_minWeight8 C hC hd
  refine ((suffix_and_split_eq_of_elim (n := 24) (d := 8) (r := 3) (W := golay24WeightDist)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    weightDistribution_eq_golay24WeightDist (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    golay24_suffix_elim C hC hde hd).1 T hT (w - 5)).trans ?_
  revert w
  decide +kernel

/-- **5-designs of `[24, 12, 8]` binary self-dual codes** (`Finset.IsTDesign`):
the supports of all codewords of weight `w ∈ {8, 12, 16}` form a
`5-(24, w, golay24WeightDist w * w.choose 5 / 24.choose 5)`-design. -/
theorem isTDesign_weightSupports_golay24
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    {w : ℕ} (hw : w ∈ ({8, 12, 16} : Finset ℕ)) :
    (weightSupports (C : Set (Fin 24 → ZMod 2)) w).IsTDesign 5 24 w
      (golay24WeightDist w * w.choose 5 / (24 : ℕ).choose 5) :=
  isTDesign_weightSupports_of_splitWeightDistribution (C : Set (Fin 24 → ZMod 2))
    (by revert w; decide) (by revert w; decide +kernel)
    (fun T hT ↦ splitWeightDistribution_five_eq_golay24WeightDist C hC hd T hT hw)

/-- The supports of weight `8`, `12`, and `16` codewords of `TauCeti.BinaryGolay.code` form
5-designs. -/
theorem isTDesign_weightSupports_binaryGolay {w : ℕ} (hw : w ∈ ({8, 12, 16} : Finset ℕ)) :
    (weightSupports (TauCeti.BinaryGolay.code : Set (Fin 24 → ZMod 2)) w).IsTDesign 5 24 w
      (golay24WeightDist w * w.choose 5 / (24 : ℕ).choose 5) :=
  isTDesign_weightSupports_golay24 TauCeti.BinaryGolay.code TauCeti.BinaryGolay.isSelfDual_code
    (fun _ hc hc0 ↦ TauCeti.BinaryGolay.eight_le_hammingNorm hc hc0) hw

/-- **Suffix weight counts on the last `5` coordinates for `[24, 12, 8]` binary self-dual codes**:
for every suffix `v : Fin (24 - 19) → ZMod 2` and every `b ≤ 19`,
`suffixWeightCount C ht v b =
  golay24WeightDist (b + hammingNorm v) * 19.choose b / 24.choose (b + hammingNorm v)`. -/
theorem suffixWeightCount_eq_golay24WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (v : Fin (24 - 19) → ZMod 2) {b : ℕ} (hb : b ≤ 19) :
    suffixWeightCount (C : Set (Fin 24 → ZMod 2)) (by decide : 19 ≤ 24) v b =
      golay24WeightDist (b + hammingNorm v) * (19 : ℕ).choose b /
        (24 : ℕ).choose (b + hammingNorm v) := by
  have hde := isDoublyEven_of_length24_isSelfDual_minWeight8 C hC hd
  exact (suffix_and_split_eq_of_elim (n := 24) (d := 8) (r := 3) (W := golay24WeightDist)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    weightDistribution_eq_golay24WeightDist (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    golay24_suffix_elim C hC hde hd).2 v hb

/-! ### 4. `[48, 24, 12]` binary self-dual codes (Section 4.3) -/

/-- The unique weight distribution of a `[48, 24, 12]` binary self-dual code
(the extended quadratic residue code of length `48`):
`A_0 = A_48 = 1`, `A_12 = A_36 = 17296`, `A_16 = A_32 = 535095`, `A_20 = A_28 = 3995376`,
`A_24 = 7681680`, and `0` otherwise. -/
def qr48WeightDist (w : ℕ) : ℕ :=
  if w = 0 ∨ w = 48 then 1
  else if w = 12 ∨ w = 36 then 17296
  else if w = 16 ∨ w = 32 then 535095
  else if w = 20 ∨ w = 28 then 3995376
  else if w = 24 then 7681680
  else 0

private theorem qr48_weight_elim :
    (∀ i j : Fin 7,
      (activeKrawtchoukMatrix 48 (activeNodes 12 7 0) *
        krawtchoukElimMatrix 48 (activeNodes 12 7 0)) i j =
        if i = j then
          (2 : ℤ) ^ 6 * lagrangeAt (activeNodes 12 7 0) j (activeNodes 12 7 0 j)
        else 0) ∧
    (∀ j : Fin 7, (2 : ℤ) ^ 6 * lagrangeAt (activeNodes 12 7 0) j (activeNodes 12 7 0 j) ≠ 0) ∧
    (∀ k : Fin 7,
      ∑ b ∈ Finset.range 49, (qr48WeightDist b : ℤ) * binKrawtchoukE 48 k.1 b =
        if k.1 = 0 then (2 ^ 24 : ℤ) else 0) := by
  decide +kernel

/-- Every `[48, 24, 12]` binary self-dual code has weight distribution `qr48WeightDist`. -/
theorem weightDistribution_eq_qr48WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 48)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ hammingNorm c) (w : ℕ) :
    (C : Set (Fin 48 → ZMod 2)).weightDistribution w = qr48WeightDist w := by
  have hde := isDoublyEven_of_length48_isSelfDual_minWeight12 C hC hd
  obtain ⟨hML, hd_ne, hg_sum⟩ := qr48_weight_elim
  exact weightDistribution_eq_of_elim (n := 48) (d := 12) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun b hb ↦ by unfold qr48WeightDist; split_ifs <;> omega)
    (by decide +kernel) (by decide) (by decide) hML hd_ne hg_sum C hC hde hd w

/-- The extended quadratic residue code `extendedQR48Code` has weight distribution
`qr48WeightDist`. -/
theorem weightDistribution_extendedQR48Code_eq_qr48WeightDist (w : ℕ) :
    (extendedQR48Code : Set (Fin 48 → ZMod 2)).weightDistribution w = qr48WeightDist w :=
  weightDistribution_eq_qr48WeightDist extendedQR48Code isSelfDual_extendedQR48Code
    (fun _ hc hc0 ↦ twelve_le_hammingNorm_extendedQR48Code hc hc0) w

/-- The extended quadratic residue code `extendedQR48Code` has exact minimum Hamming distance
`12`. -/
theorem hammingMinDist_extendedQR48Code :
    (extendedQR48Code : Set (Fin 48 → ZMod 2)).hammingMinDist = 12 := by
  have h12 : (extendedQR48Code : Set (Fin 48 → ZMod 2)).weightDistribution 12 ≠ 0 := by
    rw [weightDistribution_extendedQR48Code_eq_qr48WeightDist]
    decide
  obtain ⟨c, hc, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp h12
  have hc0 : c ≠ 0 := by rintro rfl; simp at hwt
  apply le_antisymm
  · exact hwt ▸ Set.hammingMinDist_le_hammingNorm extendedQR48Code.zero_mem hc hc0
  · rw [Set.hammingMinDist_def]
    refine le_csInf ⟨12, c, hc, 0, extendedQR48Code.zero_mem, hc0,
      by simpa [hammingDist_zero_right] using hwt⟩ ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hxy_mem : x - y ∈ extendedQR48Code := extendedQR48Code.sub_mem hx hy
    have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hge := twelve_le_hammingNorm_extendedQR48Code hxy_mem hxy_ne
    simpa [hammingDist_eq_hammingNorm_sub] using hge

private theorem qr48_suffix_elim :
    ∀ s : Fin 6,
      (∀ i j : Fin 7,
        (activeKrawtchoukMatrix 43 (activeNodes 12 7 s.1) *
          krawtchoukElimMatrix 43 (activeNodes 12 7 s.1)) i j =
          if i = j then
            (2 : ℤ) ^ 6 * lagrangeAt (activeNodes 12 7 s.1) j (activeNodes 12 7 s.1 j)
          else 0) ∧
      (∀ j : Fin 7,
        (2 : ℤ) ^ 6 * lagrangeAt (activeNodes 12 7 s.1) j (activeNodes 12 7 s.1 j) ≠ 0) ∧
      (∀ k : Fin 7,
        32 * ∑ b ∈ Finset.range 44,
            (targetSuffix 48 qr48WeightDist s.1 b : ℤ) * binKrawtchoukE 43 k.1 b =
          if k.1 = 0 then (2 ^ 24 : ℤ) else 0) := by
  decide +kernel

/-- **Assmus–Mattson 5-design split weight distribution for `[48, 24, 12]` binary self-dual codes**:
for every `5`-element coordinate subset `T : Finset (Fin 48)` and every internal weight
`w ∈ {12, 16, 20, 24, 28, 32, 36}`,
`splitWeightDistribution C T 5 (w - 5) = qr48WeightDist w * w.choose 5 / 48.choose 5`. -/
theorem splitWeightDistribution_five_eq_qr48WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 48)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ hammingNorm c)
    (T : Finset (Fin 48)) (hT : T.card = 5) {w : ℕ}
    (hw : w ∈ ({12, 16, 20, 24, 28, 32, 36} : Finset ℕ)) :
    (C : Set (Fin 48 → ZMod 2)).splitWeightDistribution T 5 (w - 5) =
      qr48WeightDist w * w.choose 5 / (48 : ℕ).choose 5 := by
  have hde := isDoublyEven_of_length48_isSelfDual_minWeight12 C hC hd
  refine ((suffix_and_split_eq_of_elim (n := 48) (d := 12) (r := 7) (W := qr48WeightDist)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    weightDistribution_eq_qr48WeightDist (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    qr48_suffix_elim C hC hde hd).1 T hT (w - 5)).trans ?_
  revert w
  decide +kernel

/-- **5-designs of `[48, 24, 12]` binary self-dual codes** (`Finset.IsTDesign`):
the supports of all codewords of weight `w ∈ {12, 16, 20, 24, 28, 32, 36}` form a
`5-(48, w, qr48WeightDist w * w.choose 5 / 48.choose 5)`-design. -/
theorem isTDesign_weightSupports_qr48
    (C : TauCeti.LinearCode (ZMod 2) (Fin 48)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ hammingNorm c)
    {w : ℕ} (hw : w ∈ ({12, 16, 20, 24, 28, 32, 36} : Finset ℕ)) :
    (weightSupports (C : Set (Fin 48 → ZMod 2)) w).IsTDesign 5 48 w
      (qr48WeightDist w * w.choose 5 / (48 : ℕ).choose 5) :=
  isTDesign_weightSupports_of_splitWeightDistribution (C : Set (Fin 48 → ZMod 2))
    (by revert w; decide) (by revert w; decide +kernel)
    (fun T hT ↦ splitWeightDistribution_five_eq_qr48WeightDist C hC hd T hT hw)

/-- The supports of weight `12, 16, 20, 24, 28, 32, 36` codewords of `extendedQR48Code` form
5-designs. -/
theorem isTDesign_weightSupports_extendedQR48Code {w : ℕ}
    (hw : w ∈ ({12, 16, 20, 24, 28, 32, 36} : Finset ℕ)) :
    (weightSupports (extendedQR48Code : Set (Fin 48 → ZMod 2)) w).IsTDesign 5 48 w
      (qr48WeightDist w * w.choose 5 / (48 : ℕ).choose 5) :=
  isTDesign_weightSupports_qr48 extendedQR48Code isSelfDual_extendedQR48Code
    (fun _ hc hc0 ↦ twelve_le_hammingNorm_extendedQR48Code hc hc0) hw

/-- **Suffix weight counts on the last `5` coordinates for `[48, 24, 12]` binary self-dual codes**:
for every suffix `v : Fin (48 - 43) → ZMod 2` and every `b ≤ 43`,
`suffixWeightCount C ht v b =
  qr48WeightDist (b + hammingNorm v) * 43.choose b / 48.choose (b + hammingNorm v)`. -/
theorem suffixWeightCount_eq_qr48WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 48)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ hammingNorm c)
    (v : Fin (48 - 43) → ZMod 2) {b : ℕ} (hb : b ≤ 43) :
    suffixWeightCount (C : Set (Fin 48 → ZMod 2)) (by decide : 43 ≤ 48) v b =
      qr48WeightDist (b + hammingNorm v) * (43 : ℕ).choose b /
        (48 : ℕ).choose (b + hammingNorm v) := by
  have hde := isDoublyEven_of_length48_isSelfDual_minWeight12 C hC hd
  exact (suffix_and_split_eq_of_elim (n := 48) (d := 12) (r := 7) (W := qr48WeightDist)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    weightDistribution_eq_qr48WeightDist (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    qr48_suffix_elim C hC hde hd).2 v hb

/-! ### 5. Putative `[72, 36, 16]` binary self-dual codes (Section 4.4) -/

/-- The unique weight distribution of a putative `[72, 36, 16]` binary self-dual code:
`A_0 = A_72 = 1`, `A_16 = A_56 = 249849`, `A_20 = A_52 = 18106704`, `A_24 = A_48 = 462962955`,
`A_28 = A_44 = 4397342400`, `A_32 = A_40 = 16602715899`, `A_36 = 25756721120`, and `0`
otherwise. -/
def putative72WeightDist (w : ℕ) : ℕ :=
  if w = 0 ∨ w = 72 then 1
  else if w = 16 ∨ w = 56 then 249849
  else if w = 20 ∨ w = 52 then 18106704
  else if w = 24 ∨ w = 48 then 462962955
  else if w = 28 ∨ w = 44 then 4397342400
  else if w = 32 ∨ w = 40 then 16602715899
  else if w = 36 then 25756721120
  else 0

private theorem putative72_weight_elim :
    (∀ i j : Fin 11,
      (activeKrawtchoukMatrix 72 (activeNodes 16 11 0) *
        krawtchoukElimMatrix 72 (activeNodes 16 11 0)) i j =
        if i = j then
          (2 : ℤ) ^ 10 * lagrangeAt (activeNodes 16 11 0) j (activeNodes 16 11 0 j)
        else 0) ∧
    (∀ j : Fin 11, (2 : ℤ) ^ 10 * lagrangeAt (activeNodes 16 11 0) j (activeNodes 16 11 0 j) ≠ 0) ∧
    (∀ k : Fin 11,
      ∑ b ∈ Finset.range 73, (putative72WeightDist b : ℤ) * binKrawtchoukE 72 k.1 b =
        if k.1 = 0 then (2 ^ 36 : ℤ) else 0) := by
  decide +kernel

/-- Every `[72, 36, 16]` binary self-dual code has weight distribution `putative72WeightDist`. -/
theorem weightDistribution_eq_putative72WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c) (w : ℕ) :
    (C : Set (Fin 72 → ZMod 2)).weightDistribution w = putative72WeightDist w := by
  have hde := isDoublyEven_of_length72_isSelfDual_minWeight16 C hC hd
  obtain ⟨hML, hd_ne, hg_sum⟩ := putative72_weight_elim
  exact weightDistribution_eq_of_elim (n := 72) (d := 16) (r := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun b hb ↦ by unfold putative72WeightDist; split_ifs <;> omega)
    (by decide +kernel) (by decide) (by decide) hML hd_ne hg_sum C hC hde hd w

private theorem putative72_suffix_elim :
    ∀ s : Fin 6,
      (∀ i j : Fin 11,
        (activeKrawtchoukMatrix 67 (activeNodes 16 11 s.1) *
          krawtchoukElimMatrix 67 (activeNodes 16 11 s.1)) i j =
          if i = j then
            (2 : ℤ) ^ 10 * lagrangeAt (activeNodes 16 11 s.1) j (activeNodes 16 11 s.1 j)
          else 0) ∧
      (∀ j : Fin 11,
        (2 : ℤ) ^ 10 * lagrangeAt (activeNodes 16 11 s.1) j (activeNodes 16 11 s.1 j) ≠ 0) ∧
      (∀ k : Fin 11,
        32 * ∑ b ∈ Finset.range 68,
            (targetSuffix 72 putative72WeightDist s.1 b : ℤ) * binKrawtchoukE 67 k.1 b =
          if k.1 = 0 then (2 ^ 36 : ℤ) else 0) := by
  decide +kernel

/-- **Assmus–Mattson 5-design split weight distribution for `[72, 36, 16]` binary self-dual codes**:
for every `5`-element coordinate subset `T : Finset (Fin 72)` and every internal weight
`w ∈ {16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56}`,
`splitWeightDistribution C T 5 (w - 5) = putative72WeightDist w * w.choose 5 / 72.choose 5`. -/
theorem splitWeightDistribution_five_eq_putative72WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c)
    (T : Finset (Fin 72)) (hT : T.card = 5) {w : ℕ}
    (hw : w ∈ ({16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56} : Finset ℕ)) :
    (C : Set (Fin 72 → ZMod 2)).splitWeightDistribution T 5 (w - 5) =
      putative72WeightDist w * w.choose 5 / (72 : ℕ).choose 5 := by
  have hde := isDoublyEven_of_length72_isSelfDual_minWeight16 C hC hd
  refine ((suffix_and_split_eq_of_elim (n := 72) (d := 16) (r := 11) (W := putative72WeightDist)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    weightDistribution_eq_putative72WeightDist (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    putative72_suffix_elim C hC hde hd).1 T hT (w - 5)).trans ?_
  revert w
  decide +kernel

/-- **5-designs of putative `[72, 36, 16]` binary self-dual codes** (`Finset.IsTDesign`):
the supports of all codewords of weight `w ∈ {16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56}` form a
`5-(72, w, putative72WeightDist w * w.choose 5 / 72.choose 5)`-design. -/
theorem isTDesign_weightSupports_putative72
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c)
    {w : ℕ} (hw : w ∈ ({16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56} : Finset ℕ)) :
    (weightSupports (C : Set (Fin 72 → ZMod 2)) w).IsTDesign 5 72 w
      (putative72WeightDist w * w.choose 5 / (72 : ℕ).choose 5) :=
  isTDesign_weightSupports_of_splitWeightDistribution (C : Set (Fin 72 → ZMod 2))
    (by revert w; decide) (by revert w; decide +kernel)
    (fun T hT ↦ splitWeightDistribution_five_eq_putative72WeightDist C hC hd T hT hw)

/-- **Suffix weight counts on the last `5` coordinates for `[72, 36, 16]` binary self-dual codes**:
for every suffix `v : Fin (72 - 67) → ZMod 2` and every `b ≤ 67`,
`suffixWeightCount C ht v b =
  putative72WeightDist (b + hammingNorm v) * 67.choose b / 72.choose (b + hammingNorm v)`. -/
theorem suffixWeightCount_eq_putative72WeightDist
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c)
    (v : Fin (72 - 67) → ZMod 2) {b : ℕ} (hb : b ≤ 67) :
    suffixWeightCount (C : Set (Fin 72 → ZMod 2)) (by decide : 67 ≤ 72) v b =
      putative72WeightDist (b + hammingNorm v) * (67 : ℕ).choose b /
        (72 : ℕ).choose (b + hammingNorm v) := by
  have hde := isDoublyEven_of_length72_isSelfDual_minWeight16 C hC hd
  exact (suffix_and_split_eq_of_elim (n := 72) (d := 16) (r := 11) (W := putative72WeightDist)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    weightDistribution_eq_putative72WeightDist (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    putative72_suffix_elim C hC hde hd).2 v hb

end Papers.arxiv_2207_00886
