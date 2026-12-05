module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas and Arne Winterhof,
   "Quaternary Legendre Pairs", arXiv:2212.10953 (dated 2022-12-21),
   https://arxiv.org/abs/2212.10953. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10953.FourierBalance
public import Papers.arxiv_2212_10953.SeedSequences

import Mathlib.NumberTheory.SumTwoSquares

/-!
# Quaternary 2-Decompressions of `seedB`, Antisymmetric Reduction, and Obstructions

Formalization of quaternary $2$-decompressions of `seedB p` (Theorem 2, Parts 4–5), the
antisymmetric reduction with $b_0 = 1, b_p = i$, the cosine PSD criterion, and the prime-modulo-$4$
sum-of-two-squares obstruction (`p = 11, 17, 29, 47, ...`). Note that
`Papers.arxiv_2212_10953.SeedSequences` provides `compressTwo`, `seedA`, `seedB`, and
`decompressedA`.

## Main declarations

1. **Decompressions of `seedB` & Legendre pairs**: `isQuaternarySeq_compressTwo_eq_seedB_iff`,
   `ncard_quaternary_decompression_seedB`, `ncard_quaternary_decompression_seedB_eq_two_pow`,
   `paf_decompressedB_zero`, `paf_decompressedB_half`, `dftPos_decompressedB_two_mul`,
   `psd_decompressedB_two_mul`, `paf_decompressedB_Icc`, `psd_decompressedB_two_mul_sub_one`,
   `dftPos_decompressedB_half_eq_add_mul_I`.
2. **Antisymmetric reduction & obstructions**: `IsAntisymmetricDecompB`,
   `isAntisymmetricDecompB_def`, `isAntisymmetricDecompB_iff`, `decompressedB_sub_eq`,
   `dftPos_decompressedB_antisym`, `dftPos_decompressedB_symm`, `psd_decompressedB_symm`,
   `dftPos_decompressedB_general_symm`, `psd_decompressedB_general_symm`,
   `dftPos_decompressedB_half_b0_eq`, `dftPos_decompressedB_half_b0_modEq`,
   `dftPos_decompressedB_half_b0_lp`, `ncard_antisymmetric_b0_decompression_seedB`,
   `ncard_antisymmetric_b0_decompression_seedB_eq_two_pow`, `psd_decompressedB_odd_cos`,
   `not_exists_decompression_legendrePair_of_odd_padicVal`,
   `not_exists_decompression_legendrePair_11`, `not_exists_decompression_legendrePair_17`,
   `not_exists_decompression_legendrePair_29`, `not_exists_decompression_legendrePair_47`.

## Source correspondence

- `main.tex` (`arXiv:2212.10953`, Sections 3 and 5):
  - Lines 260–293: Parts 4–5 (`isQuaternarySeq_compressTwo_eq_seedB_iff`,
    `ncard_quaternary_decompression_seedB*`, `paf_decompressedB_*`, `dftPos_decompressedB_*`,
    `psd_decompressedB_*`).
  - Lines 331–360: `IsAntisymmetricDecompB`,
    `decompressedB_sub_eq`, `dftPos_decompressedB_antisym`, `dftPos_decompressedB_symm`,
    `psd_decompressedB_symm`, `dftPos_decompressedB_general_symm`,
    `psd_decompressedB_general_symm`, `dftPos_decompressedB_half_b0_*`,
    `not_exists_decompression_legendrePair_of_odd_padicVal`,
    `not_exists_decompression_legendrePair_11`, `not_exists_decompression_legendrePair_17`,
    `not_exists_decompression_legendrePair_29`, `not_exists_decompression_legendrePair_47`.
  - Lines 557–569: `ncard_quaternary_decompression_seedB*`,
    `ncard_antisymmetric_b0_decompression_seedB*`, `psd_decompressedB_odd_cos`.

## Formalization notes

In the proof of Theorem 2(5) (`main.tex`, lines 324–325), the
alternating factor `(-1) ^ j` is omitted in the intermediate formula
`DFT(B, p) = ∑_{j=0}^{p-1} (b_j - b_{j+p}) = b_0 - b_p + 2 ∑_{j=1}^{p-1} b_j`; inserting
`(-1) ^ j` inside both sums yields the exact identity and preserves the congruence
`DFT(B, p) ≡ 1 + i (mod 2)` and all stated results.
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod
open scoped BigOperators

/-! ### Private Helpers -/

section Helpers

private def quatFin : Fin 4 → ℂ | 0 => -1 | 1 => 1 | 2 => -Complex.I | 3 => Complex.I

private lemma quatFin_mem (k : Fin 4) :
    quatFin k = -1 ∨ quatFin k = 1 ∨ quatFin k = -Complex.I ∨ quatFin k = Complex.I := by
  fin_cases k <;> simp [quatFin]

private noncomputable def quatIdx (z : ℂ) : Fin 4 :=
  if z.re = -1 then 0 else if z.re = 1 then 1 else if z.im = -1 then 2 else 3

private lemma quatFin_quatIdx {z : ℂ}
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) : quatFin (quatIdx z) = z := by
  rcases hz with rfl | rfl | rfl | rfl <;> norm_num [quatIdx, quatFin]

private lemma quatIdx_quatFin (k : Fin 4) : quatIdx (quatFin k) = k := by
  fin_cases k <;> norm_num [quatFin, quatIdx]

private def quatGet {m : ℕ} (v : Fin m → Fin 4) (i : ℕ) : ℂ :=
  if h : i < m then quatFin (v ⟨i, h⟩) else 0

private lemma quatGet_lt {m : ℕ} (v : Fin m → Fin 4) {i : ℕ} (hi : i < m) :
    quatGet v i = quatFin (v ⟨i, hi⟩) := by simp [quatGet, hi]

private lemma quatGet_mem {m : ℕ} (v : Fin m → Fin 4) {i : ℕ} (hi : i < m) :
    quatGet v i = -1 ∨ quatGet v i = 1 ∨ quatGet v i = -Complex.I ∨ quatGet v i = Complex.I := by
  rw [quatGet_lt v hi]; exact quatFin_mem _

private lemma neg_mem_quat {z : ℂ} (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) :
    -z = -1 ∨ -z = 1 ∨ -z = -Complex.I ∨ -z = Complex.I := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma neg_one_pow_mul_mem_quat {z : ℂ} (j : ℕ)
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) :
    (-1 : ℂ) ^ j * z = -1 ∨ (-1 : ℂ) ^ j * z = 1 ∨
      (-1 : ℂ) ^ j * z = -Complex.I ∨ (-1 : ℂ) ^ j * z = Complex.I := by
  rcases Nat.even_or_odd j with hje | hjo
  · rw [hje.neg_one_pow, one_mul]; exact hz
  · rw [hjo.neg_one_pow, neg_one_mul]; exact neg_mem_quat hz

private lemma quat_mul_star_self {z : ℂ}
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) : z * star z = 1 := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma quat_add_quat_eq_one_add_I_iff {x y : ℂ}
    (hx : x = -1 ∨ x = 1 ∨ x = -Complex.I ∨ x = Complex.I)
    (hy : y = -1 ∨ y = 1 ∨ y = -Complex.I ∨ y = Complex.I) :
    x + y = 1 + Complex.I ↔ (x = 1 ∧ y = Complex.I) ∨ (x = Complex.I ∧ y = 1) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    norm_num [Complex.ext_iff]

private lemma exists_int_pair_sum_quat {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ j ∈ s, f j = -1 ∨ f j = 1 ∨ f j = -Complex.I ∨ f j = Complex.I) :
    ∃ u v : ℤ, ∑ j ∈ s, f j = (u : ℂ) + (v : ℂ) * Complex.I := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, 0, by simp⟩
  | insert a s ha ih =>
    have ha_pair : ∃ ua va : ℤ, f a = (ua : ℂ) + (va : ℂ) * Complex.I := by
      rcases hf a (Finset.mem_insert_self a s) with h | h | h | h <;> rw [h]
      exacts [⟨-1, 0, by simp⟩, ⟨1, 0, by simp⟩, ⟨0, -1, by simp⟩, ⟨0, 1, by simp⟩]
    obtain ⟨ua, va, ha_eq⟩ := ha_pair
    obtain ⟨us, vs, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact ⟨ua + us, va + vs, by rw [Finset.sum_insert ha, ha_eq, hs_eq]; push_cast; ring⟩

private lemma norm_sq_int_add_mul_I (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_intCast a, ← Complex.ofReal_intCast b,
    Complex.normSq_add_mul_I]; push_cast; ring

private lemma quatFin_quatIdx_natCast {n : ℕ} {B : ZMod n → ℂ} (hB : IsQuaternarySeq B)
    {k m : ℕ} (hm : k - 1 < m) (hk : 1 ≤ k) :
    quatGet (fun i : Fin m ↦ quatIdx (B ((i.1 + 1 : ℕ) : ZMod n))) (k - 1) = B (k : ZMod n) := by
  rw [quatGet_lt _ hm, quatFin_quatIdx ((isQuaternarySeq_iff B).mp hB _),
    show k - 1 + 1 = k by omega]

private lemma sum_range_split_zero {p : ℕ} (hp : 0 < p) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range p, f j = f 0 + ∑ j ∈ Finset.Icc 1 (p - 1), f j := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp,
    show Finset.Ico 1 p = Finset.Icc 1 (p - 1) by ext x; simp; omega]

private lemma sum_range_two_mul_split {p : ℕ} (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range (2 * p), f j = ∑ j ∈ Finset.range p, (f j + f (j + p)) := by
  rw [show 2 * p = p + p by ring, Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm p j]

private lemma sum_zmod_two_mul_split {p : ℕ} [NeZero p] (f : ZMod (2 * p) → ℂ) :
    ∑ j : ZMod (2 * p), f j = (f 0 + f (p : ZMod (2 * p))) +
      ∑ j ∈ Finset.Icc 1 (p - 1), (f (j : ZMod (2 * p)) + f ((j + p : ℕ) : ZMod (2 * p))) := by
  rw [sum_zmod_eq_sum_range, sum_range_two_mul_split, sum_range_split_zero (NeZero.pos p)]; simp

private lemma sum_zmod_two_mul_split_sub {p : ℕ} [NeZero p] (f : ZMod (2 * p) → ℂ) :
    ∑ j : ZMod (2 * p), f j = (f 0 + f (p : ZMod (2 * p))) +
      ∑ j ∈ Finset.Icc 1 (p - 1),
        (f (j : ZMod (2 * p)) + f ((2 * p - j : ℕ) : ZMod (2 * p))) := by
  rw [sum_zmod_two_mul_split]; congr 1; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 1
  exact Finset.sum_bij (fun j _ ↦ p - j) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ hj₁ _ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact ⟨p -
      k, Finset.mem_Icc.mpr (by omega), by omega⟩)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j + p = 2 * p - (p - j) by omega])

private lemma sum_Icc_pred_split_odd {p : ℕ} (hp : Odd p) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.Icc 1 (p - 1), f j = ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (f j + f (p - j)) := by
  obtain ⟨m, rfl⟩ := hp
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega, Finset.sum_add_distrib,
    show Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) by ext x; simp; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]
  congr 1
  exact Finset.sum_bij (fun k _ ↦ 2 * m + 1 - k)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ h1 _ h2 h ↦ by rw [Finset.mem_Icc] at h1 h2; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; exact ⟨2 * m + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)

private lemma exp_two_pi_I_half {p : ℕ} (hp : p ≠ 0) (j : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (p : ℂ) / ((2 * p : ℕ) : ℂ)) =
      (-1 : ℂ) ^ j := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [show 2 * Real.pi * Complex.I * (j : ℂ) * (p : ℂ) / ((2 * p : ℕ) : ℂ) =
      (j : ℂ) * (Real.pi * Complex.I) by push_cast; field_simp,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma stdAddChar_natCast_half_mul {p : ℕ} [NeZero p] (s : ℕ) :
    stdAddChar ((p : ZMod (2 * p)) * (s : ZMod (2 * p))) = (-1 : ℂ) ^ s := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [← show (((p * s : ℕ) : ℤ) : ZMod (2 * p)) = (p : ZMod (2 * p)) * (s : ZMod (2 * p)) by
    push_cast; rfl, stdAddChar_coe]; push_cast
  rw [show 2 * Real.pi * Complex.I * ((p : ℂ) * (s : ℂ)) / (2 * (p : ℂ)) =
      (s : ℂ) * (Real.pi * Complex.I) by field_simp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma stdAddChar_natCast_add_neg {p : ℕ} [NeZero p] (j k : ℕ) :
    stdAddChar ((j : ZMod (2 * p)) * (k : ZMod (2 * p))) +
        stdAddChar (-((j : ZMod (2 * p)) * (k : ZMod (2 * p)))) =
      2 * (Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (p : ℝ)) : ℂ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpos : stdAddChar ((j : ZMod (2 * p)) * (k : ZMod (2 * p))) =
      Complex.exp ((((k : ℝ) * j * Real.pi / p : ℝ) : ℂ) * Complex.I) := by
    rw [← show (((j * k : ℕ) : ℤ) : ZMod (2 * p)) = (j : ZMod (2 * p)) * (k : ZMod (2 * p)) by
      push_cast; rfl, stdAddChar_coe]; congr 1; push_cast; field_simp
  have hneg : stdAddChar (-((j : ZMod (2 * p)) * (k : ZMod (2 * p)))) =
      Complex.exp (-(((k : ℝ) * j * Real.pi / p : ℝ) : ℂ) * Complex.I) := by
    rw [← show ((-(j * k : ℕ) : ℤ) : ZMod (2 * p)) = -((j : ZMod (2 * p)) * (k : ZMod (2 * p))) by
      push_cast; rfl, stdAddChar_coe]; congr 1; push_cast; field_simp
  rw [hpos, hneg, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma natCast_zmod_ne_zero_of_Icc {p s : ℕ} (hs : s ∈ Finset.Icc 1 (p - 1)) :
    (s : ZMod p) ≠ 0 := fun h0 ↦ by
  rw [Finset.mem_Icc] at hs
  have hv := congrArg ZMod.val h0; rw [val_natCast_of_lt (by omega), val_zero] at hv; omega

private lemma natCast_zmod_two_mul_ne_zero_of_Icc {p s : ℕ} (hs : s ∈ Finset.Icc 1 (2 * p - 1)) :
    (s : ZMod (2 * p)) ≠ 0 := fun h0 ↦ by
  rw [Finset.mem_Icc] at hs
  have hv := congrArg ZMod.val h0; rw [val_natCast_of_lt (by omega), val_zero] at hv; omega

private lemma cast_sub_eq_neg {p j : ℕ} (hj : j ≤ 2 * p) :
    ((2 * p - j : ℕ) : ZMod (2 * p)) = -((j : ZMod (2 * p))) := by
  rw [Nat.cast_sub hj, natCast_self, zero_sub]

end Helpers

/-! ### Quaternary 2-Decompressions of `seedB` and Legendre Pairs (Theorem 2, Parts 4–5) -/

section DecompressedB

/-- Explicit characterization of all quaternary $2$-decompressions of `seedB p`. -/
theorem isQuaternarySeq_compressTwo_eq_seedB_iff {p : ℕ} [NeZero p] (B : ZMod (2 * p) → ℂ) :
    IsQuaternarySeq B ∧ compressTwo B = seedB p ↔
      (IsQuaternarySeq B ∧ B 0 + B (p : ZMod (2 * p)) = 1 + Complex.I ∧
        ∀ j ∈ Finset.Icc 1 (p - 1),
          B ((j + p : ℕ) : ZMod (2 * p)) = -B (j : ZMod (2 * p))) := by
  have hp_pos : 0 < p := NeZero.pos p
  constructor
  · rintro ⟨hB, hc⟩
    have hc0 := congrFun hc 0; rw [compressTwo_zero, seedB_zero] at hc0
    refine ⟨hB, hc0, fun j hj ↦ ?_⟩
    have hjp : (j : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_Icc hj
    have hcj := congrFun hc (j : ZMod p)
    rw [compressTwo_natCast, seedB_apply_ne_zero hjp] at hcj
    exact eq_neg_of_add_eq_zero_right hcj
  · rintro ⟨hB, h0p, hjall⟩
    refine ⟨hB, funext fun j ↦ ?_⟩
    by_cases hj : j = 0
    · subst hj; simpa [compressTwo_zero, seedB_zero] using h0p
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj ((val_eq_zero j).mp h)
      have hj_lt : j.val < p := j.val_lt
      rw [compressTwo_apply, seedB_apply_ne_zero hj,
        hjall j.val (Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩), add_neg_cancel]

/-- There are `2 * 4 ^ (p - 1)` quaternary $2$-decompressions of `seedB p`. -/
theorem ncard_quaternary_decompression_seedB (p : ℕ) [NeZero p] :
    {B : ZMod (2 * p) → ℂ | IsQuaternarySeq B ∧ compressTwo B = seedB p}.ncard =
      2 * 4 ^ (p - 1) := by
  have hp_pos : 0 < p := NeZero.pos p
  let mkB : Bool × (Fin (p - 1) → Fin 4) → ZMod (2 * p) → ℂ := fun ⟨b, v⟩ k ↦
    if k.val = 0 then (if b then 1 else Complex.I)
    else if k.val < p then quatGet v (k.val - 1)
    else if k.val = p then (if b then Complex.I else 1)
    else -quatGet v (k.val - p - 1)
  have hmkB_mem : ∀ p0, IsQuaternarySeq (mkB p0) ∧ compressTwo (mkB p0) = seedB p := by
    rintro ⟨b, v⟩; rw [isQuaternarySeq_compressTwo_eq_seedB_iff]
    refine ⟨(isQuaternarySeq_iff _).mpr fun k ↦ ?_, ?_, fun j hj ↦ ?_⟩
    · have hk := k.val_lt; dsimp only [mkB]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]; cases b <;> simp
      · by_cases hklt : k.val < p
        · simp only [hk0, hklt, ↓reduceIte]; refine quatGet_mem v ?_; omega
        · by_cases hkp : k.val = p
          · simp only [hkp, hp_pos.ne', lt_irrefl, ↓reduceIte]; cases b <;> simp
          · simp only [hk0, hklt, hkp, ↓reduceIte]
            refine neg_mem_quat (quatGet_mem v ?_); omega
    · have h0 : mkB (b, v) 0 = if b then 1 else Complex.I := by dsimp only [mkB]; simp
      have hp : mkB (b, v) (p : ZMod (2 * p)) = if b then Complex.I else 1 := by
        dsimp only [mkB]; rw [val_natCast_of_lt (by omega)]; simp [hp_pos.ne']
      rw [h0, hp]; cases b <;> simp [add_comm]
    · rw [Finset.mem_Icc] at hj; dsimp only [mkB]
      rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)]
      simp only [show j ≠ 0 by omega, ↓reduceIte, show j < p by omega, show j + p ≠ 0 by omega,
        show ¬ j + p < p by omega, show j + p ≠ p by omega, show j + p - p - 1 = j - 1 by omega]
  let invB : {B : ZMod (2 * p) → ℂ // IsQuaternarySeq B ∧ compressTwo B = seedB p} →
      Bool × (Fin (p - 1) → Fin 4) := fun B ↦
    (decide (B.1 0 = 1), fun i ↦ quatIdx (B.1 ((i.1 + 1 : ℕ) : ZMod (2 * p))))
  let e : Bool × (Fin (p - 1) → Fin 4) ≃
      {B : ZMod (2 * p) → ℂ // IsQuaternarySeq B ∧ compressTwo B = seedB p} :=
    { toFun := fun p0 ↦ ⟨mkB p0, hmkB_mem p0⟩, invFun := invB
      left_inv := fun ⟨b, v⟩ ↦ by
        refine Prod.ext ?_ (funext fun i ↦ ?_)
        · dsimp only [invB, mkB]; simp only [val_zero, ↓reduceIte]
          cases b <;> simp [Complex.ext_iff]
        · dsimp only [invB, mkB]; rw [val_natCast_of_lt (by omega)]
          simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceIte, show i.1 + 1 < p by omega,
            Nat.add_sub_cancel]
          rw [quatGet_lt v i.2, quatIdx_quatFin]
      right_inv := fun B ↦ by
        obtain ⟨hB, h0p, hjall⟩ := (isQuaternarySeq_compressTwo_eq_seedB_iff B.1).mp B.2
        have h0cases := (quat_add_quat_eq_one_add_I_iff ((isQuaternarySeq_iff B.1).mp hB 0)
          ((isQuaternarySeq_iff B.1).mp hB (p : ZMod (2 * p)))).mp h0p
        ext k; have hk_lt := k.val_lt; dsimp only [invB, mkB]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte]; rw [show k = 0 from (val_eq_zero k).mp hk0]
          rcases h0cases with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [h0, Complex.ext_iff]
        · by_cases hklt : k.val < p
          · simp only [hk0, hklt, ↓reduceIte]
            rw [quatFin_quatIdx_natCast hB (by omega) (by omega), natCast_zmod_val]
          · by_cases hkp : k.val = p
            · simp only [hkp, hp_pos.ne', lt_irrefl, ↓reduceIte]
              rw [show k = (p : ZMod (2 * p)) from by rw [← natCast_zmod_val k, hkp]]
              rcases h0cases with ⟨h0, hpv⟩ | ⟨h0, hpv⟩ <;> simp [h0, hpv, Complex.ext_iff]
            · simp only [hk0, hklt, hkp, ↓reduceIte]
              have hmem : k.val - p ∈ Finset.Icc 1 (p - 1) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [quatFin_quatIdx_natCast hB (by omega) (by omega), ← hjall (k.val - p) hmem,
                show k.val - p + p = k.val by omega, natCast_zmod_val] }
  rw [Set.ncard_ofPred, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Exact power-of-two count `2 ^ (2 * p - 1)` of quaternary $2$-decompressions of `seedB p`. -/
theorem ncard_quaternary_decompression_seedB_eq_two_pow (p : ℕ) [NeZero p] :
    {B : ZMod (2 * p) → ℂ | IsQuaternarySeq B ∧ compressTwo B = seedB p}.ncard =
      2 ^ (2 * p - 1) := by
  have hp_pos : 0 < p := NeZero.pos p
  rw [ncard_quaternary_decompression_seedB p, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
    ← pow_succ', show 2 * (p - 1) + 1 = 2 * p - 1 by omega]

/-- Zero-lag periodic autocorrelation of any quaternary $2$-decompression of `seedB p`:
`PAF(B, 0) = 2 * p`. -/
theorem paf_decompressedB_zero {p : ℕ} [NeZero p] {B : ZMod (2 * p) → ℂ}
    (hB : IsQuaternarySeq B) : paf B 0 = 2 * (p : ℂ) := by rw [hB.paf_zero]; push_cast; rfl

/-- Half-length lag periodic autocorrelation of any quaternary $2$-decompression of `seedB p`:
`PAF(B, p) = -2 * p + 2`. -/
theorem paf_decompressedB_half {p : ℕ} [NeZero p] {B : ZMod (2 * p) → ℂ}
    (hB : IsQuaternarySeq B) (hc : compressTwo B = seedB p) :
    paf B (p : ZMod (2 * p)) = -2 * (p : ℂ) + 2 := by
  obtain ⟨_, h0p, hjall⟩ := (isQuaternarySeq_compressTwo_eq_seedB_iff B).mp ⟨hB, hc⟩
  have h0cases := (quat_add_quat_eq_one_add_I_iff ((isQuaternarySeq_iff B).mp hB 0)
    ((isQuaternarySeq_iff B).mp hB (p : ZMod (2 * p)))).mp h0p
  rw [paf_def, sum_zmod_two_mul_split]
  have hp_add : (p : ZMod (2 * p)) + (p : ZMod (2 * p)) = 0 := by
    rw [← Nat.cast_add, show p + p = 2 * p by ring, natCast_self]
  have h0p_term : B 0 * star (B (0 + (p : ZMod (2 * p)))) +
      B (p : ZMod (2 * p)) * star (B ((p : ZMod (2 * p)) + (p : ZMod (2 * p)))) = 0 := by
    rw [zero_add, hp_add]; rcases h0cases with ⟨h0, hpv⟩ | ⟨h0, hpv⟩ <;> simp [h0, hpv]
  have hterm : ∀ j ∈ Finset.Icc 1 (p - 1),
      B (j : ZMod (2 * p)) * star (B ((j : ZMod (2 * p)) + (p : ZMod (2 * p)))) +
        B ((j + p : ℕ) : ZMod (2 * p)) *
          star (B (((j + p : ℕ) : ZMod (2 * p)) + (p : ZMod (2 * p)))) = -2 := fun j hj ↦ by
    have hcast1 : (j : ZMod (2 * p)) + (p : ZMod (2 * p)) = ((j + p : ℕ) : ZMod (2 * p)) := by
      push_cast; rfl
    have hcast2 : ((j + p : ℕ) : ZMod (2 * p)) + (p : ZMod (2 * p)) = (j : ZMod (2 * p)) := by
      rw [← Nat.cast_add, show j + p + p = 2 * p + j by ring, Nat.cast_add, natCast_self, zero_add]
    rw [hcast1, hcast2, hjall j hj, star_neg, mul_neg, neg_mul,
      quat_mul_star_self ((isQuaternarySeq_iff B).mp hB (j : ZMod (2 * p)))]; ring
  rw [h0p_term, zero_add, Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  ring

/-- Even-frequency discrete Fourier transform of any $2$-decompression of `seedB p`:
`DFT(B, 2s) = 1 + i` for all `s : ℕ`. -/
theorem dftPos_decompressedB_two_mul {p : ℕ} [NeZero p] {B : ZMod (2 * p) → ℂ}
    (hc : compressTwo B = seedB p) (s : ℕ) :
    dftPos B ((2 * s : ℕ) : ZMod (2 * p)) = 1 + Complex.I := by
  rw [dftPos_two_mul_compressTwo, hc, dftPos_seedB]

/-- Even-frequency power spectral density of any $2$-decompression of `seedB p`:
`PSD(B, 2s) = 2` for all `s : ℕ`. -/
theorem psd_decompressedB_two_mul {p : ℕ} [NeZero p] {B : ZMod (2 * p) → ℂ}
    (hc : compressTwo B = seedB p) (s : ℕ) : psd B ((2 * s : ℕ) : ZMod (2 * p)) = 2 := by
  rw [psd_def, dftPos_decompressedB_two_mul hc s, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  norm_num

/-- Nonzero non-half lag periodic autocorrelation of any sequence `B` forming a Legendre pair
`(A, B)` with a quaternary $2$-decompression `A` of `seedA p`:
`PAF(B, s) = PAF(B, 2p - s) = 0` for `1 ≤ s ≤ p - 1`. -/
theorem paf_decompressedB_Icc {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) (hcA : compressTwo A = seedA p) (hAB : IsLegendrePair A B)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (p - 1)) :
    paf B (s : ZMod (2 * p)) = 0 ∧ paf B ((2 * p - s : ℕ) : ZMod (2 * p)) = 0 := by
  have hs_mem := Finset.mem_Icc.mp hs
  have hall := (isLegendrePair_iff_forall_ne_zero A B).mp hAB
  have h1 := hall (s : ZMod (2 * p))
    (natCast_zmod_two_mul_ne_zero_of_Icc (Finset.mem_Icc.mpr ⟨hs_mem.1, by omega⟩))
  have h2 := hall ((2 * p - s : ℕ) : ZMod (2 * p))
    (natCast_zmod_two_mul_ne_zero_of_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  obtain ⟨ha1, ha2⟩ := paf_decompressedA_Icc hp2 hA hcA hs
  rw [ha1] at h1; rw [ha2] at h2; exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Odd-frequency power spectral density of any quaternary sequence `B` forming a Legendre pair
`(A, B)` with a quaternary $2$-decompression `A` of `seedA p`: `PSD(B, 2s - 1) = 4 * p - 2`
for `1 ≤ s ≤ p`. -/
theorem psd_decompressedB_two_mul_sub_one {p : ℕ} [Fact p.Prime] {A B : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) (hcA : compressTwo A = seedA p) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) {s : ℕ} (hs : s ∈ Finset.Icc 1 p) :
    psd B ((2 * s - 1 : ℕ) : ZMod (2 * p)) = 4 * (p : ℝ) - 2 := by
  have hs_mem := Finset.mem_Icc.mp hs
  have hne : ((2 * s - 1 : ℕ) : ZMod (2 * p)) ≠ 0 :=
    natCast_zmod_two_mul_ne_zero_of_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsum := hAB.psd_add_psd_eq hA.norm_eq_one hB.norm_eq_one hne
  rw [psd_decompressedA_two_mul_sub_one hA hcA hs] at hsum; push_cast at hsum; linarith

private lemma dftPos_decompressedB_half_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsQuaternarySeq B) (hcB : compressTwo B = seedB p) :
    dftPos B (p : ZMod (2 * p)) = (B 0 - B (p : ZMod (2 * p))) +
      2 * ∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ℂ) ^ j * B (j : ZMod (2 * p)) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h2s : 2 * ((p + 1) / 2) - 1 = p := by obtain ⟨m, rfl⟩ := hp_odd; omega
  obtain ⟨_, _, hjall⟩ := (isQuaternarySeq_compressTwo_eq_seedB_iff B).mp ⟨hB, hcB⟩
  have hdft_at : dftPos B ((2 * ((p + 1) / 2) - 1 : ℕ) : ZMod (2 * p)) =
      (B 0 - B (p : ZMod (2 * p))) +
        2 * ∑ j ∈ Finset.Icc 1 (p - 1), (-1 : ℂ) ^ j * B (j : ZMod (2 * p)) := by
    rw [dftPos_two_mul_sub_one_diff B (by omega), h2s, sum_range_split_zero hp_pos]
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hjall j hj, exp_two_pi_I_half hp_pos.ne' j]; ring
  rwa [h2s] at hdft_at

/-- Half-length discrete Fourier transform `DFT(B, p)` of a quaternary $2$-decompression `B` of
`seedB p` forming a Legendre pair `(A, B)` with a quaternary $2$-decompression `A` of `seedA p`:
`DFT(B, p) = a + i * b` with odd integers `a, b` satisfying `a ^ 2 + b ^ 2 = 4 * p - 2`. -/
theorem dftPos_decompressedB_half_eq_add_mul_I {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A B : ZMod (2 * p) → ℂ} (hA : IsQuaternarySeq A) (hcA : compressTwo A = seedA p)
    (hB : IsQuaternarySeq B) (hcB : compressTwo B = seedB p) (hAB : IsLegendrePair A B) :
    ∃ a b : ℤ, dftPos B (p : ZMod (2 * p)) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a ^ 2 + b ^ 2 = 4 * (p : ℤ) - 2 ∧ a % 2 = 1 ∧ b % 2 = 1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h2s : 2 * ((p + 1) / 2) - 1 = p := by obtain ⟨m, rfl⟩ := hp_odd; omega
  have hs_mem : (p + 1) / 2 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr (by omega)
  have hpsd := psd_decompressedB_two_mul_sub_one hA hcA hB hAB hs_mem; rw [h2s] at hpsd
  obtain ⟨_, h0p, _⟩ := (isQuaternarySeq_compressTwo_eq_seedB_iff B).mp ⟨hB, hcB⟩
  have h0cases := (quat_add_quat_eq_one_add_I_iff ((isQuaternarySeq_iff B).mp hB 0)
    ((isQuaternarySeq_iff B).mp hB (p : ZMod (2 * p)))).mp h0p
  have hdft := dftPos_decompressedB_half_eq hp2 hB hcB
  obtain ⟨u, v, huv⟩ := exists_int_pair_sum_quat (Finset.Icc 1 (p - 1))
    (fun j ↦ (-1 : ℂ) ^ j * B (j : ZMod (2 * p)))
    (fun j _ ↦ neg_one_pow_mul_mem_quat j ((isQuaternarySeq_iff B).mp hB (j : ZMod (2 * p))))
  have hex : ∃ a b : ℤ, dftPos B (p : ZMod (2 * p)) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a % 2 = 1 ∧ b % 2 = 1 := by
    rcases h0cases with ⟨h0, hpv⟩ | ⟨h0, hpv⟩
    · exact ⟨1 + 2 * u, -1 + 2 * v, by rw [hdft, h0, hpv, huv]; push_cast; ring, by omega, by omega⟩
    · exact ⟨-1 + 2 * u, 1 + 2 * v, by rw [hdft, h0, hpv, huv]; push_cast; ring, by omega, by omega⟩
  obtain ⟨a, b, hab_eq, ha_mod, hb_mod⟩ := hex
  have hnorm : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = ((4 * (p : ℤ) - 2 : ℤ) : ℝ) := by
    rw [← norm_sq_int_add_mul_I a b, ← hab_eq, ← psd_def, hpsd]; push_cast; ring
  exact ⟨a, b, hab_eq, Int.cast_injective hnorm, ha_mod, hb_mod⟩

end DecompressedB

/-! ### Antisymmetric Reduction, Cosine Criterion, and Obstructions -/

section AntisymmetricAndObstructions

/-- Antisymmetric quaternary $2$-decompression predicate for `seedB p`: `B` is a quaternary
$2$-decompression of `seedB p` satisfying `B (p - j) = -B j` for `1 ≤ j ≤ (p - 1) / 2`. -/
@[expose] def IsAntisymmetricDecompB (p : ℕ) (B : ZMod (2 * p) → ℂ) : Prop :=
  IsQuaternarySeq B ∧ compressTwo B = seedB p ∧
    ∀ j ∈ Finset.Icc 1 ((p - 1) / 2), B ((p - j : ℕ) : ZMod (2 * p)) = -B (j : ZMod (2 * p))

/-- Definitional unfolding of `IsAntisymmetricDecompB`. -/
theorem isAntisymmetricDecompB_def (p : ℕ) (B : ZMod (2 * p) → ℂ) :
    IsAntisymmetricDecompB p B =
      (IsQuaternarySeq B ∧ compressTwo B = seedB p ∧
        ∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
          B ((p - j : ℕ) : ZMod (2 * p)) = -B (j : ZMod (2 * p))) := rfl

/-- Characterization of `IsAntisymmetricDecompB`. -/
theorem isAntisymmetricDecompB_iff (p : ℕ) (B : ZMod (2 * p) → ℂ) :
    IsAntisymmetricDecompB p B ↔
      IsQuaternarySeq B ∧ compressTwo B = seedB p ∧
        ∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
          B ((p - j : ℕ) : ZMod (2 * p)) = -B (j : ZMod (2 * p)) := Iff.rfl

private lemma isAntisymmetricDecompB_sub_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (p - 1)) :
    B ((p - j : ℕ) : ZMod (2 * p)) = -B (j : ZMod (2 * p)) := by
  obtain ⟨m, rfl⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hj_mem := Finset.mem_Icc.mp hj
  have hasym := ((isAntisymmetricDecompB_iff (2 * m + 1) B).mp hB).2.2
  by_cases hle : j ≤ (2 * m + 1 - 1) / 2
  · exact hasym j (Finset.mem_Icc.mpr ⟨hj_mem.1, hle⟩)
  · have h := hasym (2 * m + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show 2 * m + 1 - (2 * m + 1 - j) = j by omega] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm

/-- Reflection identity `B (2p - j) = B j` for `1 ≤ j ≤ p - 1` under
`IsAntisymmetricDecompB`. -/
theorem decompressedB_sub_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {B : ZMod (2 * p) → ℂ}
    (hB : IsAntisymmetricDecompB p B) {j : ℕ} (hj : j ∈ Finset.Icc 1 (p - 1)) :
    B ((2 * p - j : ℕ) : ZMod (2 * p)) = B (j : ZMod (2 * p)) := by
  have hj_mem := Finset.mem_Icc.mp hj
  obtain ⟨_, _, hcomp⟩ := (isQuaternarySeq_compressTwo_eq_seedB_iff B).mp ⟨hB.1, hB.2.1⟩
  have h1 := hcomp (p - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h2 := isAntisymmetricDecompB_sub_half hp2 hB hj
  rw [show p - j + p = 2 * p - j by omega] at h1; rw [h1, h2, neg_neg]

/-- Trigonometric/character DFT expansion for antisymmetric $2$-decompressions of `seedB p`. -/
theorem dftPos_decompressedB_antisym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) (s : ℕ) :
    dftPos B (s : ZMod (2 * p)) = B 0 + (-1 : ℂ) ^ s * B (p : ZMod (2 * p)) +
      ∑ j ∈ Finset.Icc 1 (p - 1), B (j : ZMod (2 * p)) *
        (stdAddChar ((j : ZMod (2 * p)) * (s : ZMod (2 * p))) +
          stdAddChar (-((j : ZMod (2 * p)) * (s : ZMod (2 * p))))) := by
  rw [dftPos_def, sum_zmod_two_mul_split_sub]
  have h0_term : B 0 * stdAddChar (0 * (s : ZMod (2 * p))) +
      B (p : ZMod (2 * p)) * stdAddChar ((p : ZMod (2 * p)) * (s : ZMod (2 * p))) =
      B 0 + (-1 : ℂ) ^ s * B (p : ZMod (2 * p)) := by
    rw [zero_mul, AddChar.map_zero_eq_one, mul_one, stdAddChar_natCast_half_mul s]; ring
  have hrest : ∑ j ∈ Finset.Icc 1 (p - 1),
      (B (j : ZMod (2 * p)) * stdAddChar ((j : ZMod (2 * p)) * (s : ZMod (2 * p))) +
        B ((2 * p - j : ℕ) : ZMod (2 * p)) *
          stdAddChar (((2 * p - j : ℕ) : ZMod (2 * p)) * (s : ZMod (2 * p)))) =
      ∑ j ∈ Finset.Icc 1 (p - 1), B (j : ZMod (2 * p)) *
        (stdAddChar ((j : ZMod (2 * p)) * (s : ZMod (2 * p))) +
          stdAddChar (-((j : ZMod (2 * p)) * (s : ZMod (2 * p))))) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj_le : j ≤ 2 * p := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [decompressedB_sub_eq hp2 hB hj, cast_sub_eq_neg hj_le, neg_mul]; ring
  rw [h0_term, hrest]

/-- Frequency-reversal symmetry `DFT(B, s) = DFT(B, 2p - s)` under `IsAntisymmetricDecompB`. -/
theorem dftPos_decompressedB_symm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) {s : ℕ} (hs : s ≤ 2 * p) :
    dftPos B (s : ZMod (2 * p)) = dftPos B ((2 * p - s : ℕ) : ZMod (2 * p)) := by
  rw [dftPos_decompressedB_antisym hp2 hB s, dftPos_decompressedB_antisym hp2 hB (2 * p - s)]
  have hpow : (-1 : ℂ) ^ (2 * p - s) = (-1 : ℂ) ^ s := by
    rcases Nat.even_or_odd s with hs_e | hs_o
    · rw [hs_e.neg_one_pow, ((Nat.even_sub hs).mpr (iff_of_true ⟨p, by ring⟩ hs_e)).neg_one_pow]
    · have hso_pow : (-1 : ℂ) ^ s = -1 := hs_o.neg_one_pow
      obtain ⟨k, hk⟩ := hs_o
      rw [hso_pow, Odd.neg_one_pow ⟨p - k - 1, by omega⟩]
  rw [hpow]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cast_sub_eq_neg hs, mul_neg, neg_neg, add_comm]

/-- Power-spectral-density symmetry `PSD(B, s) = PSD(B, 2p - s)` under `IsAntisymmetricDecompB`.
-/
theorem psd_decompressedB_symm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) {s : ℕ} (hs : s ≤ 2 * p) :
    psd B (s : ZMod (2 * p)) = psd B ((2 * p - s : ℕ) : ZMod (2 * p)) := by
  rw [psd_def, psd_def, dftPos_decompressedB_symm hp2 hB hs]

/-- General conjugate-reversal identity `DFT(B, s) = star (DFT(star ∘ B, 2p - s))` without
antisymmetry. -/
theorem dftPos_decompressedB_general_symm {p : ℕ} [NeZero p] (B : ZMod (2 * p) → ℂ)
    {s : ℕ} (hs : s ≤ 2 * p) :
    dftPos B (s : ZMod (2 * p)) =
      star (dftPos (fun j ↦ star (B j)) ((2 * p - s : ℕ) : ZMod (2 * p))) := by
  rw [cast_sub_eq_neg hs]; exact dftPos_conj_neg B (s : ZMod (2 * p))

/-- General conjugate-reversal PSD identity `PSD(B, s) = PSD(star ∘ B, 2p - s)` without
antisymmetry. -/
theorem psd_decompressedB_general_symm {p : ℕ} [NeZero p] (B : ZMod (2 * p) → ℂ)
    {s : ℕ} (hs : s ≤ 2 * p) :
    psd B (s : ZMod (2 * p)) = psd (fun j ↦ star (B j)) ((2 * p - s : ℕ) : ZMod (2 * p)) := by
  rw [cast_sub_eq_neg hs, psd_conj_neg]

/-- Exact expansion of `DFT(B, p)` under `IsAntisymmetricDecompB` and `B 0 = 1, B p = i`. -/
theorem dftPos_decompressedB_half_b0_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) (hb0 : B 0 = 1)
    (hbp : B (p : ZMod (2 * p)) = Complex.I) :
    dftPos B (p : ZMod (2 * p)) = 1 - Complex.I +
      4 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (-1 : ℂ) ^ j * B (j : ZMod (2 * p)) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp_neg_one : (-1 : ℂ) ^ p = -1 := hp_odd.neg_one_pow
  rw [dftPos_decompressedB_half_eq hp2 hB.1 hB.2.1, hb0, hbp,
    sum_Icc_pred_split_odd hp_odd (fun j ↦ (-1 : ℂ) ^ j * B (j : ZMod (2 * p)))]
  have hpair : ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), ((-1 : ℂ) ^ j * B (j : ZMod (2 * p)) +
      (-1 : ℂ) ^ (p - j) * B ((p - j : ℕ) : ZMod (2 * p))) =
      2 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (-1 : ℂ) ^ j * B (j : ZMod (2 * p)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hpow : (-1 : ℂ) ^ (p - j) = -((-1 : ℂ) ^ j) := by
      have h1 : (-1 : ℂ) ^ (p - j) * (-1 : ℂ) ^ j = -1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), hp_neg_one]
      rcases Nat.even_or_odd j with hje | hjo
      · rw [hje.neg_one_pow, mul_one] at h1; rw [hje.neg_one_pow, h1]
      · rw [hjo.neg_one_pow] at h1 ⊢; linear_combination -h1
    rw [hB.2.2 j hj, hpow]; ring
  rw [hpair]; ring

/-- Congruence `a ≡ 1 [ZMOD 4]` and `-b ≡ 1 [ZMOD 4]` for `DFT(B, p) = a + i * b` under
`IsAntisymmetricDecompB` and `B 0 = 1, B p = i`. -/
theorem dftPos_decompressedB_half_b0_modEq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) (hb0 : B 0 = 1)
    (hbp : B (p : ZMod (2 * p)) = Complex.I) :
    ∃ a b : ℤ,
      dftPos B (p : ZMod (2 * p)) = (a : ℂ) + (b : ℂ) * Complex.I ∧
        a ≡ 1 [ZMOD 4] ∧ -b ≡ 1 [ZMOD 4] := by
  obtain ⟨u, v, huv⟩ := exists_int_pair_sum_quat (Finset.Icc 1 ((p - 1) / 2))
    (fun j ↦ (-1 : ℂ) ^ j * B (j : ZMod (2 * p)))
    (fun j _ ↦ neg_one_pow_mul_mem_quat j ((isQuaternarySeq_iff B).mp hB.1 (j : ZMod (2 * p))))
  refine ⟨1 + 4 * u, -1 + 4 * v, ?_,
    by rw [Int.modEq_iff_dvd]; exact ⟨-u, by ring⟩, by rw [Int.modEq_iff_dvd]; exact ⟨v, by ring⟩⟩
  rw [dftPos_decompressedB_half_b0_eq hp2 hB hb0 hbp, huv]; push_cast; ring

/-- Combined sum-of-squares and modulo-`4` characterization of `DFT(B, p) = a + i * b` when
`B` satisfies `IsAntisymmetricDecompB`, `B 0 = 1, B p = i`, and `(A, B)` is a Legendre pair. -/
theorem dftPos_decompressedB_half_b0_lp {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A B : ZMod (2 * p) → ℂ} (hA : IsQuaternarySeq A) (hcA : compressTwo A = seedA p)
    (hB : IsAntisymmetricDecompB p B) (hb0 : B 0 = 1) (hbp : B (p : ZMod (2 * p)) = Complex.I)
    (hAB : IsLegendrePair A B) :
    ∃ a b : ℤ,
      dftPos B (p : ZMod (2 * p)) = (a : ℂ) + (b : ℂ) * Complex.I ∧
        a ^ 2 + b ^ 2 = 4 * (p : ℤ) - 2 ∧ a ≡ 1 [ZMOD 4] ∧ -b ≡ 1 [ZMOD 4] := by
  obtain ⟨a, b, hab_eq, ha_mod, hb_mod⟩ := dftPos_decompressedB_half_b0_modEq hp2 hB hb0 hbp
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hs_mem : (p + 1) / 2 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr (by omega)
  have h2s : 2 * ((p + 1) / 2) - 1 = p := by obtain ⟨m, rfl⟩ := hp_odd; omega
  have hpsd := psd_decompressedB_two_mul_sub_one hA hcA hB.1 hAB hs_mem; rw [h2s] at hpsd
  have hnorm : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = ((4 * (p : ℤ) - 2 : ℤ) : ℝ) := by
    rw [← norm_sq_int_add_mul_I a b, ← hab_eq, ← psd_def, hpsd]; push_cast; ring
  exact ⟨a, b, hab_eq, Int.cast_injective hnorm, ha_mod, hb_mod⟩

/-- There are `4 ^ ((p - 1) / 2)` antisymmetric quaternary $2$-decompressions of `seedB p`
satisfying `B 0 = 1` and `B p = i`. -/
theorem ncard_antisymmetric_b0_decompression_seedB (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    {B : ZMod (2 * p) → ℂ |
      IsAntisymmetricDecompB p B ∧ B 0 = 1 ∧ B (p : ZMod (2 * p)) = Complex.I}.ncard =
      4 ^ ((p - 1) / 2) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hm_eq : 2 * ((p - 1) / 2) + 1 = p := by obtain ⟨m, rfl⟩ := hp_odd; omega
  let m := (p - 1) / 2
  let mkB : (Fin m → Fin 4) → ZMod (2 * p) → ℂ := fun v k ↦
    if k.val = 0 then 1 else if k.val ≤ m then quatGet v (k.val - 1)
    else if k.val < p then -quatGet v (p - k.val - 1) else if k.val = p then Complex.I
    else if k.val ≤ p + m then -quatGet v (k.val - p - 1) else quatGet v (2 * p - k.val - 1)
  have hmkB_mem : ∀ v, IsAntisymmetricDecompB p (mkB v) ∧ mkB v 0 = 1 ∧
      mkB v (p : ZMod (2 * p)) = Complex.I := fun v ↦ by
    have h0 : mkB v 0 = 1 := by dsimp only [mkB]; simp
    have hp : mkB v (p : ZMod (2 * p)) = Complex.I := by
      dsimp only [mkB]; rw [val_natCast_of_lt (by omega)]
      simp [show p ≠ 0 by omega, show ¬ p ≤ m by omega]
    have hquat : IsQuaternarySeq (mkB v) := (isQuaternarySeq_iff _).mpr fun k ↦ by
      have hk := k.val_lt; dsimp only [mkB]
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · by_cases hk1 : k.val ≤ m
        · simp only [hk0, hk1, ↓reduceIte]; refine quatGet_mem v ?_; omega
        · by_cases hk2 : k.val < p
          · simp only [hk0, hk1, hk2, ↓reduceIte]
            refine neg_mem_quat (quatGet_mem v ?_); omega
          · by_cases hkp : k.val = p
            · simp [hkp, show p ≠ 0 by omega, show ¬ p ≤ m by omega]
            · by_cases hk3 : k.val ≤ p + m
              · simp only [hk0, hk1, hk2, hkp, hk3, ↓reduceIte]
                refine neg_mem_quat (quatGet_mem v ?_); omega
              · simp only [hk0, hk1, hk2, hkp, hk3, ↓reduceIte]
                refine quatGet_mem v ?_; omega
    have hcomp : compressTwo (mkB v) = seedB p :=
      ((isQuaternarySeq_compressTwo_eq_seedB_iff (mkB v)).mpr ⟨hquat, by rw [h0, hp], fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; dsimp only [mkB]
        rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)]
        by_cases hjm : j ≤ m
        · simp only [show j ≠ 0 by omega, hjm, ↓reduceIte, show j + p ≠ 0 by omega,
            show ¬ j + p ≤ m by omega, show ¬ j + p < p by omega, show j + p ≠ p by omega,
            show j + p ≤ p + m by omega, show j + p - p - 1 = j - 1 by omega]
        · simp only [show j ≠ 0 by omega, hjm, ↓reduceIte, show j < p by omega,
            show j + p ≠ 0 by omega, show ¬ j + p ≤ m by omega, show ¬ j + p < p by omega,
            show j + p ≠ p by omega, show ¬ j + p ≤ p + m by omega,
            show 2 * p - (j + p) - 1 = p - j - 1 by omega, neg_neg]⟩).2
    have hasym : ∀ j ∈ Finset.Icc 1 m,
        mkB v ((p - j : ℕ) : ZMod (2 * p)) = -mkB v (j : ZMod (2 * p)) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; dsimp only [mkB]
      rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)]
      simp only [show p - j ≠ 0 by omega, ↓reduceIte, show ¬ p - j ≤ m by omega,
        show p - j < p by omega, show j ≠ 0 by omega, hj.2, show p - (p - j) - 1 = j - 1 by omega]
    exact ⟨⟨hquat, hcomp, hasym⟩, h0, hp⟩
  let e : (Fin m → Fin 4) ≃ {B : ZMod (2 * p) → ℂ //
      IsAntisymmetricDecompB p B ∧ B 0 = 1 ∧ B (p : ZMod (2 * p)) = Complex.I} :=
    { toFun := fun v ↦ ⟨mkB v, hmkB_mem v⟩
      invFun := fun B i ↦ quatIdx (B.1 ((i.1 + 1 : ℕ) : ZMod (2 * p)))
      left_inv := fun v ↦ funext fun i ↦ by
        dsimp only [mkB]; rw [val_natCast_of_lt (by omega)]
        simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceIte, show i.1 + 1 ≤ m by omega,
          Nat.add_sub_cancel]
        rw [quatGet_lt v i.2, quatIdx_quatFin]
      right_inv := fun B ↦ by
        obtain ⟨hB, hb0, hbp⟩ := B.2
        obtain ⟨_, _, hcomp⟩ := (isQuaternarySeq_compressTwo_eq_seedB_iff B.1).mp ⟨hB.1, hB.2.1⟩
        ext k; have hk_lt := k.val_lt; dsimp only [mkB]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte]; rw [show k = 0 from (val_eq_zero k).mp hk0, hb0]
        · by_cases hk1 : k.val ≤ m
          · simp only [hk0, hk1, ↓reduceIte]
            rw [quatFin_quatIdx_natCast hB.1 (by omega) (by omega), natCast_zmod_val]
          · by_cases hk2 : k.val < p
            · simp only [hk0, hk1, hk2, ↓reduceIte]
              rw [quatFin_quatIdx_natCast hB.1 (by omega) (by omega), ← neg_eq_iff_eq_neg.mpr
                (hB.2.2 (p - k.val) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)), neg_neg,
                show p - (p - k.val) = k.val by omega, natCast_zmod_val]
            · by_cases hkp : k.val = p
              · simp only [hkp, show p ≠ 0 by omega, show ¬ p ≤ m by omega, lt_irrefl, ↓reduceIte]
                rw [show k = (p : ZMod (2 * p)) from by rw [← natCast_zmod_val k, hkp], hbp]
              · by_cases hk3 : k.val ≤ p + m
                · simp only [hk0, hk1, hk2, hkp, hk3, ↓reduceIte]
                  rw [quatFin_quatIdx_natCast hB.1 (by omega) (by omega),
                    ← hcomp (k.val - p) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
                    show k.val - p + p = k.val by omega, natCast_zmod_val]
                · simp only [hk0, hk1, hk2, hkp, hk3, ↓reduceIte]
                  rw [quatFin_quatIdx_natCast hB.1 (by omega) (by omega),
                    ← decompressedB_sub_eq hp2 hB (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
                    show 2 * p - (2 * p - k.val) = k.val by omega, natCast_zmod_val] }
  rw [Set.ncard_ofPred, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Exact power-of-two count `2 ^ (p - 1)` of antisymmetric quaternary $2$-decompressions of
`seedB p` satisfying `B 0 = 1` and `B p = i`. -/
theorem ncard_antisymmetric_b0_decompression_seedB_eq_two_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    {B : ZMod (2 * p) → ℂ |
      IsAntisymmetricDecompB p B ∧ B 0 = 1 ∧ B (p : ZMod (2 * p)) = Complex.I}.ncard =
      2 ^ (p - 1) := by
  obtain ⟨m, rfl⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  rw [ncard_antisymmetric_b0_decompression_seedB (2 * m + 1) hp2, show (4 : ℕ) = 2 ^ 2 by norm_num,
    ← pow_mul, show 2 * ((2 * m + 1 - 1) / 2) = 2 * m + 1 - 1 by omega]

private lemma dftPos_decompressedB_odd_cos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) (hb0 : B 0 = 1)
    (hbp : B (p : ZMod (2 * p)) = Complex.I) {s : ℕ} (hs : 1 ≤ s) :
    dftPos B ((2 * s - 1 : ℕ) : ZMod (2 * p)) = 1 - Complex.I +
      4 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), B (j : ZMod (2 * p)) *
        (Real.cos ((2 * s - 1 : ℝ) * (j : ℝ) * Real.pi / (p : ℝ)) : ℂ) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hodd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
  have hcast_s : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [dftPos_decompressedB_antisym hp2 hB (2 * s - 1), hodd.neg_one_pow, hb0, hbp]
  have hstep1 : ∑ j ∈ Finset.Icc 1 (p - 1), B (j : ZMod (2 * p)) *
      (stdAddChar ((j : ZMod (2 * p)) * ((2 * s - 1 : ℕ) : ZMod (2 * p))) +
        stdAddChar (-((j : ZMod (2 * p)) * ((2 * s - 1 : ℕ) : ZMod (2 * p))))) =
      2 * ∑ j ∈ Finset.Icc 1 (p - 1), B (j : ZMod (2 * p)) *
        (Real.cos ((2 * s - 1 : ℝ) * (j : ℝ) * Real.pi / (p : ℝ)) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [stdAddChar_natCast_add_neg j (2 * s - 1), hcast_s]; ring
  have hpair : ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (B (j : ZMod (2 * p)) *
      (Real.cos ((2 * s - 1 : ℝ) * (j : ℝ) * Real.pi / (p : ℝ)) : ℂ) +
      B ((p - j : ℕ) : ZMod (2 * p)) *
        (Real.cos ((2 * s - 1 : ℝ) * ((p - j : ℕ) : ℝ) * Real.pi / (p : ℝ)) : ℂ)) =
      2 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), B (j : ZMod (2 * p)) *
        (Real.cos ((2 * s - 1 : ℝ) * (j : ℝ) * Real.pi / (p : ℝ)) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ p := by have := (Finset.mem_Icc.mp hj).2; omega
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have harg : (2 * (s : ℝ) - 1) * ((p - j : ℕ) : ℝ) * Real.pi / (p : ℝ) =
        ((2 * s - 1 : ℕ) : ℝ) * Real.pi - (2 * (s : ℝ) - 1) * (j : ℝ) * Real.pi / (p : ℝ) := by
      rw [Nat.cast_sub hj_le, hcast_s]; field_simp
    have hcos : Real.cos ((2 * (s : ℝ) - 1) * ((p - j : ℕ) : ℝ) * Real.pi / (p : ℝ)) =
        -Real.cos ((2 * (s : ℝ) - 1) * (j : ℝ) * Real.pi / (p : ℝ)) := by
      rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hodd.neg_one_pow]; ring
    rw [hB.2.2 j hj, hcos, Complex.ofReal_neg]; ring
  rw [hstep1, sum_Icc_pred_split_odd hp_odd (fun j ↦ B (j : ZMod (2 * p)) *
    (Real.cos ((2 * s - 1 : ℝ) * (j : ℝ) * Real.pi / (p : ℝ)) : ℂ)), hpair]; ring

/-- Cosine formula for `PSD(B, 2s - 1)` (`1 ≤ s`) under `IsAntisymmetricDecompB` and
`B 0 = 1, B p = i`. -/
theorem psd_decompressedB_odd_cos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod (2 * p) → ℂ} (hB : IsAntisymmetricDecompB p B) (hb0 : B 0 = 1)
    (hbp : B (p : ZMod (2 * p)) = Complex.I) {s : ℕ} (hs : 1 ≤ s) :
    psd B ((2 * s - 1 : ℕ) : ZMod (2 * p)) = ‖1 - Complex.I +
      4 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), B (j : ZMod (2 * p)) *
        (Real.cos ((2 * s - 1 : ℝ) * (j : ℝ) * Real.pi / (p : ℝ)) : ℂ)‖ ^ 2 := by
  rw [psd_def, dftPos_decompressedB_odd_cos hp2 hB hb0 hbp hs]

/-- **Sum-of-squares obstruction**: if `2 * p - 1` has an odd `q`-adic valuation for some prime
`q ≡ 3 [MOD 4]`, then no quaternary $2$-decompressions `(A, B)` of `(seedA p, seedB p)` can form
a Legendre pair. -/
theorem not_exists_decompression_legendrePair_of_odd_padicVal {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hq : ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Odd (padicValNat q (2 * p - 1))) :
    ¬ ∃ A B : ZMod (2 * p) → ℂ, IsQuaternarySeq A ∧ compressTwo A = seedA p ∧
      IsQuaternarySeq B ∧ compressTwo B = seedB p ∧ IsLegendrePair A B := by
  rintro ⟨A, B, hA, hcA, hB, hcB, hAB⟩; obtain ⟨q, hq_prime, hq4, hodd⟩ := hq
  obtain ⟨a, b, _, hsq, _, _⟩ := dftPos_decompressedB_half_eq_add_mul_I hp2 hA hcA hB hcB hAB
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hnat_sq : 4 * p - 2 = a.natAbs ^ 2 + b.natAbs ^ 2 := by
    zify [show 2 ≤ 4 * p by omega]; simpa only [Int.natCast_natAbs, sq_abs] using hsq.symm
  have hcrit := (Nat.eq_sq_add_sq_iff (n := 4 * p - 2)).mp ⟨a.natAbs, b.natAbs, hnat_sq⟩
  have h2p1_ne : 2 * p - 1 ≠ 0 := by omega
  have h4p2_eq : 4 * p - 2 = 2 * (2 * p - 1) := by omega
  have : Fact q.Prime := ⟨hq_prime⟩
  have heven := hcrit q (Nat.mem_primeFactors.mpr ⟨hq_prime, h4p2_eq ▸ dvd_mul_of_dvd_right
    (dvd_of_one_le_multiplicity (by rw [← Nat.padicValNat_def]; exact hodd.pos)) 2, by omega⟩) hq4
  have hq_not_dvd_two : ¬ q ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by norm_num) hd; omega
  rw [Nat.padicValNat_def, h4p2_eq, Nat.multiplicity_mul two_ne_zero h2p1_ne,
    multiplicity_eq_zero_of_not_dvd hq_not_dvd_two, zero_add, ← Nat.padicValNat_def] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

private lemma not_exists_decompression_legendrePair_of_three_dvd {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hdvd : 3 ∣ 2 * p - 1) (hndvd : ¬ 9 ∣ 2 * p - 1) :
    ¬ ∃ A B : ZMod (2 * p) → ℂ, IsQuaternarySeq A ∧ compressTwo A = seedA p ∧
      IsQuaternarySeq B ∧ compressTwo B = seedB p ∧ IsLegendrePair A B := by
  refine not_exists_decompression_legendrePair_of_odd_padicVal hp2 ⟨3, Nat.prime_three, rfl, ?_⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨m, hm⟩ := hdvd
  have hnot3 : ¬ 3 ∣ m := fun ⟨k, hk⟩ ↦ hndvd ⟨k, by omega⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.padicValNat_def, hm, Nat.multiplicity_mul (by norm_num) (by omega),
    Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd hnot3, add_zero]; exact odd_one

/-- Obstruction witness at `p = 11` (`2 * 11 - 1 = 21 = 3 * 7`). -/
theorem not_exists_decompression_legendrePair_11 : have : Fact (Nat.Prime 11) := ⟨by decide⟩
    ¬ ∃ A B : ZMod (2 * 11) → ℂ, IsQuaternarySeq A ∧ compressTwo A = seedA 11 ∧
      IsQuaternarySeq B ∧ compressTwo B = seedB 11 ∧ IsLegendrePair A B :=
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  not_exists_decompression_legendrePair_of_three_dvd (by decide) (by decide) (by decide)

/-- Obstruction witness at `p = 17` (`2 * 17 - 1 = 33 = 3 * 11`). -/
theorem not_exists_decompression_legendrePair_17 : have : Fact (Nat.Prime 17) := ⟨by decide⟩
    ¬ ∃ A B : ZMod (2 * 17) → ℂ, IsQuaternarySeq A ∧ compressTwo A = seedA 17 ∧
      IsQuaternarySeq B ∧ compressTwo B = seedB 17 ∧ IsLegendrePair A B :=
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  not_exists_decompression_legendrePair_of_three_dvd (by decide) (by decide) (by decide)

/-- Obstruction witness at `p = 29` (`2 * 29 - 1 = 57 = 3 * 19`). -/
theorem not_exists_decompression_legendrePair_29 : have : Fact (Nat.Prime 29) := ⟨by decide⟩
    ¬ ∃ A B : ZMod (2 * 29) → ℂ, IsQuaternarySeq A ∧ compressTwo A = seedA 29 ∧
      IsQuaternarySeq B ∧ compressTwo B = seedB 29 ∧ IsLegendrePair A B :=
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  not_exists_decompression_legendrePair_of_three_dvd (by decide) (by decide) (by decide)

/-- Obstruction witness at `p = 47` (`2 * 47 - 1 = 93 = 3 * 31`). -/
theorem not_exists_decompression_legendrePair_47 : have : Fact (Nat.Prime 47) := ⟨by decide⟩
    ¬ ∃ A B : ZMod (2 * 47) → ℂ, IsQuaternarySeq A ∧ compressTwo A = seedA 47 ∧
      IsQuaternarySeq B ∧ compressTwo B = seedB 47 ∧ IsLegendrePair A B :=
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  not_exists_decompression_legendrePair_of_three_dvd (by decide) (by decide) (by decide)

end AntisymmetricAndObstructions

end Papers.arxiv_2212_10953
