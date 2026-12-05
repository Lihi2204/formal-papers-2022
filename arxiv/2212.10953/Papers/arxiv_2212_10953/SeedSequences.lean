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

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Papers.arxiv_2212_10953.Defs

/-!
# Prime-Length Seed Sequences and Quaternary 2-Decompressions of `seedA`

Formalization of $2$-compression (`compressTwo`), the prime-length seed sequences `(seedA, seedB)`
for primes $p$ (Section 3, Definition 1), their periodic autocorrelations, discrete Fourier
transforms, and power spectral densities (Theorem 2, Parts 1–2), and the complete structural and
spectral characterization of all $4$ quaternary $2$-decompressions `decompressedA` of `seedA`
(Theorem 2, Part 3), including invariance of `paf` and `psd` across all four choices of `a0`
(`paf_decompressedA_eq`, `psd_decompressedA_eq`; `main.tex`, line 558). Decompressions of `seedB`,
antisymmetric reductions, and prime-modulo-$4$ obstructions live in
`Papers.arxiv_2212_10953.SeedDecompression`.
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod
open scoped BigOperators

/-! ### 1. Quaternary Alphabet Indexing and Summation Helpers -/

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

private lemma neg_mem_quat {z : ℂ} (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) :
    -z = -1 ∨ -z = 1 ∨ -z = -Complex.I ∨ -z = Complex.I := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma quat_mul_star_self {z : ℂ}
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) : z * star z = 1 := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma quat_add_quat_eq_two_mul_sign {x y : ℂ}
    (hx : x = -1 ∨ x = 1 ∨ x = -Complex.I ∨ x = Complex.I)
    (hy : y = -1 ∨ y = 1 ∨ y = -Complex.I ∨ y = Complex.I) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    x + y = 2 * (c : ℂ) ↔ x = (c : ℂ) ∧ y = (c : ℂ) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num [Complex.ext_iff]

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

private lemma natCast_zmod_ne_zero_of_Icc {p s : ℕ} (hs : s ∈ Finset.Icc 1 (p - 1)) :
    (s : ZMod p) ≠ 0 := fun h0 ↦ by
  rw [Finset.mem_Icc] at hs
  have hv := congrArg ZMod.val h0; rw [val_natCast_of_lt (by omega), val_zero] at hv; omega

private lemma natCast_zmod_two_mul_ne_zero_of_Icc {p s : ℕ} (hs : s ∈ Finset.Icc 1 (2 * p - 1)) :
    (s : ZMod (2 * p)) ≠ 0 := fun h0 ↦ by
  rw [Finset.mem_Icc] at hs
  have hv := congrArg ZMod.val h0; rw [val_natCast_of_lt (by omega), val_zero] at hv; omega

private lemma half_ne_zero_zmod_two_mul {p : ℕ} [NeZero p] : (p : ZMod (2 * p)) ≠ 0 :=
  natCast_zmod_two_mul_ne_zero_of_Icc (Finset.mem_Icc.mpr ⟨NeZero.pos p, by omega⟩)

private lemma natCast_zmod_two_mul_ne_half_of_Icc {p s : ℕ} (hs : s ∈ Finset.Icc 1 (p - 1)) :
    (s : ZMod (2 * p)) ≠ (p : ZMod (2 * p)) := fun h ↦ by
  rw [Finset.mem_Icc] at hs
  have hv := congrArg ZMod.val h
  rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at hv; omega

private lemma zmod_two_mul_half_add_half (p : ℕ) : (p : ZMod (2 * p)) + (p : ZMod (2 * p)) = 0 := by
  rw [← Nat.cast_add, show p + p = 2 * p by ring, natCast_self]

private lemma zmod_two_mul_add_half_add_half (p j : ℕ) :
    ((j + p : ℕ) : ZMod (2 * p)) + (p : ZMod (2 * p)) = (j : ZMod (2 * p)) := by
  rw [← Nat.cast_add, show j + p + p = 2 * p + j by ring, Nat.cast_add, natCast_self, zero_add]

end Helpers

/-! ### 2. 2-Compression and Alphabet -/

section Compression

/-- The $2$-compression of a length-$2p$ sequence `A : ZMod (2 * p) → ℂ`,
`compressTwo A j = A j + A (j + p)` for `j : ZMod p`. -/
@[expose] def compressTwo {p : ℕ} (A : ZMod (2 * p) → ℂ) (j : ZMod p) : ℂ :=
  A (j.val : ZMod (2 * p)) + A ((j.val + p : ℕ) : ZMod (2 * p))

/-- Definitional unfolding of `compressTwo`. -/
theorem compressTwo_def {p : ℕ} (A : ZMod (2 * p) → ℂ) :
    compressTwo A = fun j ↦ A (j.val : ZMod (2 * p)) + A ((j.val + p : ℕ) : ZMod (2 * p)) := rfl

/-- Pointwise evaluation formula for `compressTwo`. -/
@[grind =] theorem compressTwo_apply {p : ℕ} (A : ZMod (2 * p) → ℂ) (j : ZMod p) :
    compressTwo A j = A (j.val : ZMod (2 * p)) + A ((j.val + p : ℕ) : ZMod (2 * p)) := rfl

/-- Evaluation of `compressTwo` at `0 : ZMod p`. -/
@[simp, grind =] theorem compressTwo_zero {p : ℕ} (A : ZMod (2 * p) → ℂ) :
    compressTwo A 0 = A 0 + A (p : ZMod (2 * p)) := by simp [compressTwo_apply]

/-- Evaluation of `compressTwo` at a natural-number index `k : ℕ`. -/
@[simp] theorem compressTwo_natCast {p : ℕ} (A : ZMod (2 * p) → ℂ) (k : ℕ) :
    compressTwo A (k : ZMod p) = A (k : ZMod (2 * p)) + A ((k + p : ℕ) : ZMod (2 * p)) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [compressTwo_apply]
  · have h1 := Nat.div_add_mod k p; have h2 := Nat.div_add_mod (k / p) 2
    have hmul (q r : ℕ) : ((2 * p * q + r : ℕ) : ZMod (2 * p)) = (r : ZMod (2 * p)) := by simp
    have hk1 : (k : ZMod (2 * p)) =
        ((2 * p * (k / p / 2) + (p * (k / p % 2) + k % p) : ℕ) : ZMod (2 * p)) := by
      congr 1; nlinarith
    have hk2 : ((k + p : ℕ) : ZMod (2 * p)) =
        ((2 * p * (k / p / 2) + (p * (k / p % 2 + 1) + k % p) : ℕ) : ZMod (2 * p)) := by
      congr 1; nlinarith
    rw [compressTwo_apply, val_natCast, hk1, hk2, hmul, hmul]
    rcases Nat.mod_two_eq_zero_or_one (k / p) with hpar | hpar
    · simp [hpar, add_comm]
    · simp only [hpar, mul_one, Nat.reduceAdd]
      rw [show p * 2 + k % p = 2 * p * 1 + k % p by ring, hmul, add_comm (k % p) p, add_comm]

/-- Every entry of the $2$-compression of a quaternary sequence lies in the $9$-element alphabet
`{-2, 0, 2, -2i, 2i, -1 - i, -1 + i, 1 - i, 1 + i}`. -/
theorem IsQuaternarySeq.compressTwo_mem {p : ℕ} {A : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) (j : ZMod p) :
    compressTwo A j ∈ ({-2, 0, 2, -2 * Complex.I, 2 * Complex.I,
      -1 - Complex.I, -1 + Complex.I, 1 - Complex.I, 1 + Complex.I} : Set ℂ) := by
  rw [compressTwo_apply]
  have h1 := (isQuaternarySeq_iff A).mp hA (j.val : ZMod (2 * p))
  have h2 := (isQuaternarySeq_iff A).mp hA ((j.val + p : ℕ) : ZMod (2 * p))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> ring_nf <;> simp

/-- Even-frequency discrete Fourier transform identity `DFT(A, 2s) = DFT(compressTwo A, s)`. -/
theorem dftPos_two_mul_compressTwo {p : ℕ} [NeZero p] (A : ZMod (2 * p) → ℂ) (s : ℕ) :
    dftPos A ((2 * s : ℕ) : ZMod (2 * p)) = dftPos (compressTwo A) (s : ZMod p) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [dftPos_natCast_eq_sum_range, sum_range_two_mul_split, dftPos_natCast_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg (m : ℕ) : 2 * Real.pi * Complex.I * (m : ℂ) * ((2 * s : ℕ) : ℂ) /
      ((2 * p : ℕ) : ℂ) = 2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (p : ℂ) := by
    push_cast; field_simp
  rw [compressTwo_natCast, harg j, harg (j + p),
    show 2 * Real.pi * Complex.I * ((j + p : ℕ) : ℂ) * (s : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (j : ℂ) * (s : ℂ) / (p : ℂ) +
      (s : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; ring

/-- Odd-frequency discrete Fourier transform expansion in terms of half-period differences
`A j - A (j + p)`. -/
theorem dftPos_two_mul_sub_one_diff {p : ℕ} [NeZero p] (A : ZMod (2 * p) → ℂ) {s : ℕ}
    (hs : 1 ≤ s) :
    dftPos A ((2 * s - 1 : ℕ) : ZMod (2 * p)) = ∑ j ∈ Finset.range p,
      (A (j : ZMod (2 * p)) - A ((j + p : ℕ) : ZMod (2 * p))) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((2 * s - 1 : ℕ) : ℂ) /
          ((2 * p : ℕ) : ℂ)) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hodd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
  rw [dftPos_natCast_eq_sum_range, sum_range_two_mul_split]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * Real.pi * Complex.I * ((j + p : ℕ) : ℂ) * ((2 * s - 1 : ℕ) : ℂ) /
      ((2 * p : ℕ) : ℂ) = 2 * Real.pi * Complex.I * (j : ℂ) * ((2 * s - 1 : ℕ) : ℂ) /
      ((2 * p : ℕ) : ℂ) + ((2 * s - 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by
      push_cast; field_simp,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hodd.neg_one_pow]; ring

end Compression

/-! ### 3. Seed Sequences and Their PAF, DFT, and PSD (Theorem 2, Parts 1–2) -/

section SeedSequences

/-- First seed sequence `A_p : ZMod p → ℂ` for a prime `p`: `0` at `0`, `2 * (j / p)` else. -/
@[expose] def seedA (p : ℕ) [Fact p.Prime] (j : ZMod p) : ℂ :=
  if j = 0 then 0 else 2 * (legendreSym p j.val : ℂ)

/-- Definitional unfolding of `seedA`. -/
theorem seedA_def (p : ℕ) [Fact p.Prime] (j : ZMod p) :
    seedA p j = if j = 0 then 0 else 2 * (legendreSym p j.val : ℂ) := rfl

/-- Evaluation of `seedA` at `0 : ZMod p`. -/
@[simp, grind =] theorem seedA_zero (p : ℕ) [Fact p.Prime] : seedA p 0 = 0 := by simp [seedA_def]

/-- Evaluation of `seedA` at a nonzero index `j : ZMod p`. -/
theorem seedA_apply_ne_zero {p : ℕ} [Fact p.Prime] {j : ZMod p} (hj : j ≠ 0) :
    seedA p j = 2 * (legendreSym p j.val : ℂ) := by simp [seedA_def, hj]

private lemma seedA_eq_two_mul_legendreSym (p : ℕ) [Fact p.Prime] (j : ZMod p) :
    seedA p j = 2 * (legendreSym p j.val : ℂ) := by by_cases hj : j = 0 <;> simp [seedA_def, hj]

/-- Second seed sequence `B_p : ZMod p → ℂ`: `1 + i` at `0`, and `0` elsewhere. -/
@[expose] def seedB (p : ℕ) (j : ZMod p) : ℂ := if j = 0 then 1 + Complex.I else 0

/-- Definitional unfolding of `seedB`. -/
theorem seedB_def (p : ℕ) (j : ZMod p) : seedB p j = if j = 0 then 1 + Complex.I else 0 := rfl

/-- Evaluation of `seedB` at `0 : ZMod p`. -/
@[simp, grind =] theorem seedB_zero (p : ℕ) : seedB p 0 = 1 + Complex.I := by simp [seedB_def]

/-- Evaluation of `seedB` at a nonzero index `j : ZMod p`. -/
@[simp] theorem seedB_apply_ne_zero {p : ℕ} {j : ZMod p} (hj : j ≠ 0) : seedB p j = 0 := by
  simp [seedB_def, hj]

/-- Zero-lag periodic autocorrelation of `seedA p`: `PAF(A_p, 0) = 4 * (p - 1)`. -/
theorem paf_seedA_zero (p : ℕ) [Fact p.Prime] : paf (seedA p) 0 = 4 * ((p : ℂ) - 1) := by
  rw [paf_zero_eq_sum_mul_star, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    seedA_zero, zero_mul, zero_add]
  have hterm : ∀ j ∈ Finset.univ.erase (0 : ZMod p), seedA p j * star (seedA p j) = (4 : ℂ) := by
    intro j hj; have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    rw [seedA_apply_ne_zero hj0, star_mul', star_ofNat, star_intCast]
    rcases legendreSym.eq_one_or_neg_one p (by simpa using hj0 : ((j.val : ℤ) : ZMod p) ≠ 0)
      with h1 | h1 <;> rw [h1] <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]; ring

/-- Zero-lag periodic autocorrelation of `seedB p`: `PAF(B_p, 0) = 2`. -/
theorem paf_seedB_zero (p : ℕ) [NeZero p] : paf (seedB p) 0 = 2 := by
  rw [paf_zero_eq_sum_mul_star, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj], add_zero, seedB_zero]
  norm_num [Complex.ext_iff]

private lemma sum_legendreSym_mul_shift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s : ZMod p}
    (hs : s ≠ 0) :
    ∑ j : ZMod p, (legendreSym p j.val : ℂ) * (legendreSym p (j + s).val : ℂ) = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ (x : ZMod p) : legendreSym p x.val = quadraticChar (ZMod p) x := by
    change quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) = quadraticChar (ZMod p) x
    rw [Int.cast_natCast, natCast_zmod_val]
  have hint : ∑ j : ZMod p, quadraticChar (ZMod p) j * quadraticChar (ZMod p) (j + s) = -1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      quadraticChar_zero, zero_mul, zero_add]
    have hrew : ∑ j ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) j * quadraticChar (ZMod p) (j + s) =
        ∑ j ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (j⁻¹ * s + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hmul_eq : j * (j + s) = j ^ 2 * (j⁻¹ * s + 1) := by
          rw [mul_add, mul_add, mul_one, sq, mul_assoc j j (j⁻¹ * s), ← mul_assoc j j⁻¹ s,
            mul_inv_cancel₀ hj0, one_mul, add_comm]
        rw [← map_mul, hmul_eq, map_mul, quadraticChar_sq_one' hj0, one_mul]
    have hbij : ∑ j ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (j⁻¹ * s + 1) =
        ∑ u ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) u :=
      Finset.sum_bij (fun j _ ↦ j⁻¹ * s + 1)
        (fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ mul_ne_zero (inv_ne_zero
          (Finset.mem_erase.mp hj).1) hs (by linear_combination heq), Finset.mem_univ _⟩)
        (fun _ _ _ _ heq ↦ inv_injective (mul_right_cancel₀ hs (by linear_combination heq)))
        (fun u hu ↦ ⟨(u - 1)⁻¹ * s, Finset.mem_erase.mpr
          ⟨mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hu).1)) hs,
            Finset.mem_univ _⟩,
          by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hs, mul_one, inv_inv, sub_add_cancel]⟩)
        (fun _ _ ↦ rfl)
    have hsum0 := quadraticChar_sum_zero hchar
    rw [← Finset.add_sum_erase Finset.univ (quadraticChar (ZMod p)) (Finset.mem_univ (1 : ZMod p)),
      map_one] at hsum0
    rw [hrew, hbij]; linear_combination hsum0
  rw [show (∑ j : ZMod p, (legendreSym p j.val : ℂ) * (legendreSym p (j + s).val : ℂ)) =
      ((∑ j : ZMod p, quadraticChar (ZMod p) j * quadraticChar (ZMod p) (j + s) : ℤ) : ℂ) by
        push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [hχ j, hχ (j + s)], hint]
  norm_num

/-- Nonzero-lag periodic autocorrelation of `seedA p`: `PAF(A_p, s) = -4` for `s ≠ 0`. -/
theorem paf_seedA_of_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s : ZMod p} (hs : s ≠ 0) :
    paf (seedA p) s = -4 := by
  rw [paf_def]
  simp_rw [show ∀ j : ZMod p, seedA p j * star (seedA p (j + s)) =
      4 * ((legendreSym p j.val : ℂ) * (legendreSym p (j + s).val : ℂ)) by
    intro j; rw [seedA_eq_two_mul_legendreSym, seedA_eq_two_mul_legendreSym]
    simp only [star_mul', star_ofNat, star_intCast]; ring,
    ← Finset.mul_sum, sum_legendreSym_mul_shift hp2 hs]; ring

/-- Nonzero-lag periodic autocorrelation of `seedB p`: `PAF(B_p, s) = 0` for `s ≠ 0`. -/
theorem paf_seedB_of_ne_zero {p : ℕ} [NeZero p] {s : ZMod p} (hs : s ≠ 0) :
    paf (seedB p) s = 0 := by
  rw [paf_def]; exact Finset.sum_eq_zero fun j _ ↦ by by_cases hj : j = 0 <;> simp [hj, hs]

/-- Discrete Fourier transform of `seedA p` for an odd prime `p`. -/
theorem dftPos_seedA {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (s : ZMod p) :
    dftPos (seedA p) s = 2 * (legendreSym p s.val : ℂ) *
      (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * (Real.sqrt p : ℂ)) := by
  rw [dftPos_def, show ∑ j : ZMod p, seedA p j * stdAddChar (j * s) =
      2 * ∑ j : ZMod p, (legendreSym p j.val : ℂ) * stdAddChar (s * j) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [seedA_eq_two_mul_legendreSym, mul_comm s j, mul_assoc]]
  by_cases hs : s = 0
  · subst hs
    have hsum0 : ∑ j : ZMod p, (legendreSym p j.val : ℂ) = 0 := by
      have h0 := quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2)
      have hcast : ∑ j : ZMod p, (legendreSym p j.val : ℂ) =
          ((∑ j : ZMod p, quadraticChar (ZMod p) j : ℤ) : ℂ) := by
        push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (quadraticChar (ZMod p) ((j.val : ℤ) : ZMod p) : ℂ) = _
        rw [Int.cast_natCast, natCast_zmod_val]
      rw [hcast, h0, Int.cast_zero]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, hsum0, val_zero, Nat.cast_zero,
      legendreSym.at_zero, Int.cast_zero, mul_zero]
  · have ha : ((s.val : ℤ) : ZMod p) ≠ 0 := by simpa [natCast_zmod_val] using hs
    have hgauss := sum_legendreSym_mul_stdAddChar_prime_eq hp2 ha
    rw [Int.cast_natCast, natCast_zmod_val] at hgauss; rw [hgauss]
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · simp [show p % 4 = 1 by omega, show (p - 1) / 2 % 2 = 0 by omega, mul_assoc]
    · simp [show p % 4 ≠ 1 by omega, show (p - 1) / 2 % 2 = 1 by omega]; ring

/-- Discrete Fourier transform of `seedB p`: `DFT(B_p, s) = 1 + i` for all `s : ZMod p`. -/
theorem dftPos_seedB {p : ℕ} [NeZero p] (s : ZMod p) : dftPos (seedB p) s = 1 + Complex.I := by
  rw [dftPos_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj],
    add_zero, seedB_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]

/-- Power spectral density of `seedA p` at nonzero frequency `s ≠ 0`: `PSD(A_p, s) = 4 * p`. -/
theorem psd_seedA {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s : ZMod p} (hs : s ≠ 0) :
    psd (seedA p) s = 4 * (p : ℝ) := by
  rw [psd_def, dftPos_seedA hp2 s]
  have hleg : ‖(legendreSym p s.val : ℂ)‖ = 1 := by
    rcases legendreSym.eq_one_or_neg_one p (by simpa using hs : ((s.val : ℤ) : ZMod p) ≠ 0)
      with h | h <;> rw [h] <;> norm_num
  have hunit : ‖(if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * (Real.sqrt p : ℂ))‖ =
      Real.sqrt p := by
    split_ifs <;> simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul, norm_mul, hleg, hunit]; norm_num [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]

/-- Power spectral density of `seedB p`: `PSD(B_p, s) = 2` for all `s : ZMod p`. -/
theorem psd_seedB {p : ℕ} [NeZero p] (s : ZMod p) : psd (seedB p) s = 2 := by
  rw [psd_def, dftPos_seedB s, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]; norm_num

/-- Sum of power spectral densities of `seedA p` and `seedB p`:
`PSD(A_p, s) + PSD(B_p, s) = 2 * (2 * p + 1)` for `s ≠ 0`. -/
theorem psd_seedA_add_psd_seedB {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s : ZMod p} (hs : s ≠ 0) :
    psd (seedA p) s + psd (seedB p) s = 2 * (2 * (p : ℝ) + 1) := by
  rw [psd_seedA hp2 hs, psd_seedB]; ring

end SeedSequences

/-! ### 4. Quaternary 2-Decompressions of `seedA` (Theorem 2, Part 3) -/

section DecompressedA

/-- Explicit quaternary $2$-decompression of `seedA p` determined by `a0`:
`0 ↦ a0`, `p ↦ -a0`, and `j ↦ ((j.val % p : ℕ) / p)` otherwise. -/
@[expose] def decompressedA (p : ℕ) [Fact p.Prime] (a0 : ℂ) (j : ZMod (2 * p)) : ℂ :=
  if j = 0 then a0
  else if j = (p : ZMod (2 * p)) then -a0
  else (legendreSym p ((j.val % p : ℕ) : ℤ) : ℂ)

/-- Definitional unfolding of `decompressedA`. -/
theorem decompressedA_def (p : ℕ) [Fact p.Prime] (a0 : ℂ) (j : ZMod (2 * p)) :
    decompressedA p a0 j =
      if j = 0 then a0
      else if j = (p : ZMod (2 * p)) then -a0
      else (legendreSym p ((j.val % p : ℕ) : ℤ) : ℂ) := rfl

/-- Evaluation of `decompressedA` at `0`. -/
@[simp, grind =] theorem decompressedA_zero (p : ℕ) [Fact p.Prime] (a0 : ℂ) :
    decompressedA p a0 0 = a0 := by simp [decompressedA_def]

/-- Evaluation of `decompressedA` at `p`. -/
@[simp, grind =] theorem decompressedA_half (p : ℕ) [Fact p.Prime] (a0 : ℂ) :
    decompressedA p a0 (p : ZMod (2 * p)) = -a0 := by
  simp [decompressedA_def, half_ne_zero_zmod_two_mul]

/-- Evaluation of `decompressedA` away from `0` and `p`. -/
theorem decompressedA_apply_of_ne {p : ℕ} [Fact p.Prime] (a0 : ℂ) {j : ZMod (2 * p)}
    (hj0 : j ≠ 0) (hjp : j ≠ (p : ZMod (2 * p))) :
    decompressedA p a0 j = (legendreSym p ((j.val % p : ℕ) : ℤ) : ℂ) := by
  simp [decompressedA_def, hj0, hjp]

private lemma legendreSym_mod_mem_quat {p : ℕ} [Fact p.Prime] {j : ZMod (2 * p)}
    (hj0 : j ≠ 0) (hjp : j ≠ (p : ZMod (2 * p))) :
    (legendreSym p ((j.val % p : ℕ) : ℤ) : ℂ) = -1 ∨
      (legendreSym p ((j.val % p : ℕ) : ℤ) : ℂ) = 1 ∨
      (legendreSym p ((j.val % p : ℕ) : ℤ) : ℂ) = -Complex.I ∨
      (legendreSym p ((j.val % p : ℕ) : ℤ) : ℂ) = Complex.I := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hlt : j.val < 2 * p := j.val_lt
  have h0 : j.val ≠ 0 := fun h ↦ hj0 ((val_eq_zero j).mp h)
  have hpv : j.val ≠ p := fun h ↦ hjp (by rw [← natCast_zmod_val j, h])
  have hmod_pos : 0 < j.val % p := by
    rcases lt_trichotomy j.val p with h | h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · exact (hpv h).elim
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hz : (((j.val % p : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_Icc
      (Finset.mem_Icc.mpr ⟨hmod_pos, Nat.le_sub_one_of_lt (Nat.mod_lt _ hp_pos)⟩)
  rcases legendreSym.eq_one_or_neg_one p hz with h | h
  · exact Or.inr (Or.inl (by rw [h]; norm_num))
  · exact Or.inl (by rw [h]; norm_num)

/-- `decompressedA p a0` is a quaternary sequence whenever `a0 ∈ {-1, 1, -i, i}`. -/
theorem isQuaternarySeq_decompressedA {p : ℕ} [Fact p.Prime] {a0 : ℂ}
    (ha0 : a0 = -1 ∨ a0 = 1 ∨ a0 = -Complex.I ∨ a0 = Complex.I) :
    IsQuaternarySeq (decompressedA p a0) := by
  rw [isQuaternarySeq_iff]; intro j
  by_cases hj0 : j = 0
  · subst hj0; simpa using ha0
  · by_cases hjp : j = (p : ZMod (2 * p))
    · subst hjp; simpa using neg_mem_quat ha0
    · rw [decompressedA_apply_of_ne a0 hj0 hjp]; exact legendreSym_mod_mem_quat hj0 hjp

/-- The $2$-compression of `decompressedA p a0` is `seedA p`. -/
theorem compressTwo_decompressedA (p : ℕ) [Fact p.Prime] (a0 : ℂ) :
    compressTwo (decompressedA p a0) = seedA p := by
  funext j; by_cases hj : j = 0
  · subst hj; simp [add_neg_cancel]
  · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj ((val_eq_zero j).mp h)
    have hj_lt : j.val < p := j.val_lt
    have hj1 : (j.val : ZMod (2 * p)) ≠ 0 :=
      natCast_zmod_two_mul_ne_zero_of_Icc (Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩)
    have hj1p : (j.val : ZMod (2 * p)) ≠ (p : ZMod (2 * p)) :=
      natCast_zmod_two_mul_ne_half_of_Icc (Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩)
    have hj2 : ((j.val + p : ℕ) : ZMod (2 * p)) ≠ 0 :=
      natCast_zmod_two_mul_ne_zero_of_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hj2p : ((j.val + p : ℕ) : ZMod (2 * p)) ≠ (p : ZMod (2 * p)) := fun h ↦ by
      have hv := congrArg ZMod.val h
      rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at hv; omega
    rw [compressTwo_apply, decompressedA_apply_of_ne a0 hj1 hj1p,
      decompressedA_apply_of_ne a0 hj2 hj2p, seedA_apply_ne_zero hj,
      val_natCast_of_lt (by omega), val_natCast_of_lt (by omega),
      Nat.mod_eq_of_lt hj_lt, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]; ring

private lemma eq_decompressedA_of_conditions {p : ℕ} [Fact p.Prime] {A : ZMod (2 * p) → ℂ}
    (hp_neg : A (p : ZMod (2 * p)) = -A 0)
    (hjall : ∀ j ∈ Finset.Icc 1 (p - 1), A (j : ZMod (2 * p)) = (legendreSym p j : ℂ) ∧
      A ((j + p : ℕ) : ZMod (2 * p)) = (legendreSym p j : ℂ)) :
    A = decompressedA p (A 0) := by
  funext k; have hk : k.val < 2 * p := k.val_lt
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkp : k = (p : ZMod (2 * p))
    · subst hkp; simp [hp_neg]
    · have hkval0 : k.val ≠ 0 := fun h ↦ hk0 ((val_eq_zero k).mp h)
      have hkvalp : k.val ≠ p := fun h ↦ hkp (by rw [← natCast_zmod_val k, h])
      rw [decompressedA_apply_of_ne (A 0) hk0 hkp]
      rcases lt_or_gt_of_ne hkvalp with hlt | hgt
      · rw [Nat.mod_eq_of_lt hlt, ← (hjall k.val (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1,
          natCast_zmod_val]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          ← (hjall (k.val - p) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2,
          show k.val - p + p = k.val by omega, natCast_zmod_val]

/-- Explicit characterization of all quaternary $2$-decompressions of `seedA p`. -/
theorem isQuaternarySeq_compressTwo_eq_seedA_iff {p : ℕ} [Fact p.Prime] (A : ZMod (2 * p) → ℂ) :
    IsQuaternarySeq A ∧ compressTwo A = seedA p ↔
      (A (p : ZMod (2 * p)) = -A 0 ∧
        (A 0 = -1 ∨ A 0 = 1 ∨ A 0 = -Complex.I ∨ A 0 = Complex.I) ∧
        ∀ j ∈ Finset.Icc 1 (p - 1), A (j : ZMod (2 * p)) = (legendreSym p j : ℂ) ∧
          A ((j + p : ℕ) : ZMod (2 * p)) = (legendreSym p j : ℂ)) := by
  constructor
  · rintro ⟨hA, hc⟩
    have hc0 := congrFun hc 0; rw [compressTwo_zero, seedA_zero] at hc0
    refine ⟨eq_neg_of_add_eq_zero_right hc0, (isQuaternarySeq_iff A).mp hA 0, fun j hj ↦ ?_⟩
    have hjp : (j : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_Icc hj
    have hlt : j < p := by
      have := (Finset.mem_Icc.mp hj).2; have := (Fact.out : p.Prime).pos; omega
    have hcj := congrFun hc (j : ZMod p)
    rw [compressTwo_natCast, seedA_apply_ne_zero hjp, val_natCast_of_lt hlt] at hcj
    have hq1 := (isQuaternarySeq_iff A).mp hA (j : ZMod (2 * p))
    have hq2 := (isQuaternarySeq_iff A).mp hA ((j + p : ℕ) : ZMod (2 * p))
    rcases legendreSym.eq_one_or_neg_one p (by simpa using hjp : ((j : ℤ) : ZMod p) ≠ 0)
      with hleg | hleg
    · simpa [hleg] using (quat_add_quat_eq_two_mul_sign hq1 hq2 (Or.inl rfl)).mp
        (by simpa [hleg] using hcj)
    · simpa [hleg] using (quat_add_quat_eq_two_mul_sign hq1 hq2 (Or.inr rfl)).mp
        (by simpa [hleg] using hcj)
  · rintro ⟨hp_neg, ha0, hjall⟩
    rw [eq_decompressedA_of_conditions hp_neg hjall]
    exact ⟨isQuaternarySeq_decompressedA ha0, compressTwo_decompressedA p (A 0)⟩

private lemma eq_decompressedA_of_isQuaternarySeq_compressTwo {p : ℕ} [Fact p.Prime]
    {A : ZMod (2 * p) → ℂ} (hA : IsQuaternarySeq A) (hc : compressTwo A = seedA p) :
    A = decompressedA p (A 0) :=
  eq_decompressedA_of_conditions ((isQuaternarySeq_compressTwo_eq_seedA_iff A).mp ⟨hA, hc⟩).1
    ((isQuaternarySeq_compressTwo_eq_seedA_iff A).mp ⟨hA, hc⟩).2.2

/-- There are exactly `4` quaternary $2$-decompressions of `seedA p`. -/
theorem ncard_quaternary_decompression_seedA (p : ℕ) [Fact p.Prime] :
    {A : ZMod (2 * p) → ℂ | IsQuaternarySeq A ∧ compressTwo A = seedA p}.ncard = 4 := by
  let e : Fin 4 ≃ {A : ZMod (2 * p) → ℂ // IsQuaternarySeq A ∧ compressTwo A = seedA p} :=
    { toFun := fun k ↦ ⟨decompressedA p (quatFin k),
        isQuaternarySeq_decompressedA (quatFin_mem k), compressTwo_decompressedA p (quatFin k)⟩
      invFun := fun A ↦ quatIdx (A.1 0)
      left_inv := fun k ↦ by simpa using quatIdx_quatFin k
      right_inv := fun A ↦ by
        ext k; have ha0 := (isQuaternarySeq_iff A.1).mp A.2.1 0
        have heq := eq_decompressedA_of_isQuaternarySeq_compressTwo A.2.1 A.2.2
        change decompressedA p (quatFin (quatIdx (A.1 0))) k = A.1 k
        rw [quatFin_quatIdx ha0, ← heq] }
  rw [Set.ncard_ofPred, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Zero-lag periodic autocorrelation of any quaternary $2$-decompression of `seedA p`:
`PAF(A, 0) = 2 * p`. -/
theorem paf_decompressedA_zero {p : ℕ} [Fact p.Prime] {A : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) : paf A 0 = 2 * (p : ℂ) := by rw [hA.paf_zero]; push_cast; rfl

/-- Half-length lag periodic autocorrelation of any quaternary $2$-decompression of `seedA p`:
`PAF(A, p) = 2 * p - 4`. -/
theorem paf_decompressedA_half {p : ℕ} [Fact p.Prime] {A : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) (hc : compressTwo A = seedA p) :
    paf A (p : ZMod (2 * p)) = 2 * (p : ℂ) - 4 := by
  obtain ⟨hp_neg, ha0, hjall⟩ := (isQuaternarySeq_compressTwo_eq_seedA_iff A).mp ⟨hA, hc⟩
  rw [paf_def, sum_zmod_two_mul_split]
  have h0p : A 0 * star (A (0 + (p : ZMod (2 * p)))) +
      A (p : ZMod (2 * p)) * star (A ((p : ZMod (2 * p)) + (p : ZMod (2 * p)))) = -2 := by
    rw [zero_add, zmod_two_mul_half_add_half, hp_neg, star_neg, mul_neg, neg_mul,
      quat_mul_star_self ha0]; ring
  have hterm : ∀ j ∈ Finset.Icc 1 (p - 1),
      A (j : ZMod (2 * p)) * star (A ((j : ZMod (2 * p)) + (p : ZMod (2 * p)))) +
        A ((j + p : ℕ) : ZMod (2 * p)) *
          star (A (((j + p : ℕ) : ZMod (2 * p)) + (p : ZMod (2 * p)))) = 2 := fun j hj ↦ by
    rw [← Nat.cast_add, zmod_two_mul_add_half_add_half, (hjall j hj).1, (hjall j hj).2,
      star_intCast]
    rcases legendreSym.eq_one_or_neg_one p
      (by simpa using natCast_zmod_ne_zero_of_Icc hj : ((j : ℤ) : ZMod p) ≠ 0)
      with h | h <;> rw [h] <;> norm_num
  rw [h0p, Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).pos,
    Nat.cast_one]; ring

/-- Nonzero non-half lag periodic autocorrelation of any quaternary $2$-decompression of
`seedA p`: `PAF(A, s) = PAF(A, 2p - s) = -2` for `1 ≤ s ≤ p - 1`. -/
theorem paf_decompressedA_Icc {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) (hc : compressTwo A = seedA p) {s : ℕ}
    (hs : s ∈ Finset.Icc 1 (p - 1)) :
    paf A (s : ZMod (2 * p)) = -2 ∧ paf A ((2 * p - s : ℕ) : ZMod (2 * p)) = -2 := by
  have hs_mem := Finset.mem_Icc.mp hs
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hs_ne0 : (s : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_Icc hs
  obtain ⟨hp_neg, _, hjall⟩ := (isQuaternarySeq_compressTwo_eq_seedA_iff A).mp ⟨hA, hc⟩
  have hmain : paf A (s : ZMod (2 * p)) = -2 := by
    rw [paf_def, sum_zmod_two_mul_split]
    have h0p : A 0 * star (A (0 + (s : ZMod (2 * p)))) +
        A (p : ZMod (2 * p)) * star (A ((p : ZMod (2 * p)) + (s : ZMod (2 * p)))) = 0 := by
      rw [zero_add, add_comm (p : ZMod (2 * p)) (s : ZMod (2 * p)), ← Nat.cast_add,
        (hjall s hs).1, (hjall s hs).2, hp_neg]; ring
    have hterm : ∀ j ∈ Finset.Icc 1 (p - 1),
        A (j : ZMod (2 * p)) * star (A ((j : ZMod (2 * p)) + (s : ZMod (2 * p)))) +
          A ((j + p : ℕ) : ZMod (2 * p)) *
            star (A (((j + p : ℕ) : ZMod (2 * p)) + (s : ZMod (2 * p)))) =
          2 * ((legendreSym p j : ℂ) *
            (legendreSym p ((j : ZMod p) + (s : ZMod p)).val : ℂ)) := by
      intro j hj; have hj_mem := Finset.mem_Icc.mp hj
      rw [← Nat.cast_add, ← Nat.cast_add, (hjall j hj).1, (hjall j hj).2]
      by_cases hjsp : j + s = p
      · rw [show ((j + s : ℕ) : ZMod (2 * p)) = (p : ZMod (2 * p)) by rw [hjsp],
          show ((j + p + s : ℕ) : ZMod (2 * p)) = 0 by
            rw [show j + p + s = 2 * p by omega, natCast_self],
          show ((j : ZMod p) + (s : ZMod p)).val = 0 by
            rw [← Nat.cast_add, hjsp, natCast_self, val_zero],
          hp_neg, star_neg, Nat.cast_zero, legendreSym.at_zero, Int.cast_zero]; ring
      · by_cases hlt : j + s < p
        · have hmem : j + s ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [show j + p + s = (j + s) + p by ring, (hjall _ hmem).1, (hjall _ hmem).2,
            show ((j : ZMod p) + (s : ZMod p)).val = j + s by
              rw [← Nat.cast_add, val_natCast_of_lt hlt],
            star_intCast]; ring
        · have hmem : j + s - p ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [show ((j + s : ℕ) : ZMod (2 * p)) = ((j + s - p + p : ℕ) : ZMod (2 * p)) by
              congr 1; omega,
            show ((j + p + s : ℕ) : ZMod (2 * p)) = ((j + s - p : ℕ) : ZMod (2 * p)) by
              rw [show j + p + s = 2 * p + (j + s - p) by omega, Nat.cast_add, natCast_self,
                zero_add],
            (hjall _ hmem).2, (hjall _ hmem).1,
            show ((j : ZMod p) + (s : ZMod p)).val = j + s - p by
              rw [← Nat.cast_add, val_natCast, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)],
            star_intCast]; ring
    rw [h0p, zero_add, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.Icc 1 (p - 1), (legendreSym p j : ℂ) *
        (legendreSym p ((j : ZMod p) + (s : ZMod p)).val : ℂ) = -1 := by
      have h0 := sum_legendreSym_mul_shift hp2 hs_ne0
      rw [sum_zmod_eq_sum_range, sum_range_split_zero hp_pos] at h0
      simp only [val_zero, Nat.cast_zero, legendreSym.at_zero, Int.cast_zero, zero_mul,
        zero_add] at h0
      convert h0 using 2 with j hj
      rw [val_natCast_of_lt (by have := (Finset.mem_Icc.mp hj).2; omega)]
    rw [hsum]; ring
  exact ⟨hmain, by rw [paf_sub_cast A (by omega : s ≤ 2 * p), hmain]; norm_num⟩

/-- At even frequencies `2 * s`, `dftPos A (2 * s) = dftPos (seedA p) s`. -/
theorem dftPos_decompressedA_two_mul_eq_seedA {p : ℕ} [Fact p.Prime] {A : ZMod (2 * p) → ℂ}
    (hc : compressTwo A = seedA p) (s : ℕ) :
    dftPos A ((2 * s : ℕ) : ZMod (2 * p)) = dftPos (seedA p) (s : ZMod p) := by
  rw [dftPos_two_mul_compressTwo, hc]

/-- Even-frequency DFT of any $2$-decompression of `seedA p` for `1 ≤ s ≤ p - 1`. -/
theorem dftPos_decompressedA_two_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ZMod (2 * p) → ℂ}
    (hc : compressTwo A = seedA p) {s : ℕ} (hs : s ∈ Finset.Icc 1 (p - 1)) :
    dftPos A ((2 * s : ℕ) : ZMod (2 * p)) = 2 * (legendreSym p s : ℂ) *
      (if p % 4 = 1 then (Real.sqrt p : ℂ) else Complex.I * (Real.sqrt p : ℂ)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hs_lt : s < p := by have := (Finset.mem_Icc.mp hs).2; omega
  rw [dftPos_decompressedA_two_mul_eq_seedA hc s, dftPos_seedA hp2 (s : ZMod p),
    val_natCast_of_lt hs_lt]

/-- Even-frequency PSD of any $2$-decompression of `seedA p`: `PSD(A, 2s) = 4 * p` for
`1 ≤ s ≤ p - 1`. -/
theorem psd_decompressedA_two_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ZMod (2 * p) → ℂ}
    (hc : compressTwo A = seedA p) {s : ℕ} (hs : s ∈ Finset.Icc 1 (p - 1)) :
    psd A ((2 * s : ℕ) : ZMod (2 * p)) = 4 * (p : ℝ) := by
  rw [psd_def, dftPos_decompressedA_two_mul_eq_seedA hc s, ← psd_def]
  exact psd_seedA hp2 (natCast_zmod_ne_zero_of_Icc hs)

/-- Odd-frequency DFT of any quaternary $2$-decompression of `seedA p`: `DFT(A, 2s - 1) = 2 * A 0`.
-/
theorem dftPos_decompressedA_two_mul_sub_one {p : ℕ} [Fact p.Prime] {A : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) (hc : compressTwo A = seedA p) {s : ℕ} (hs : s ∈ Finset.Icc 1 p) :
    dftPos A ((2 * s - 1 : ℕ) : ZMod (2 * p)) = 2 * A 0 := by
  obtain ⟨hp_neg, _, hjall⟩ := (isQuaternarySeq_compressTwo_eq_seedA_iff A).mp ⟨hA, hc⟩
  rw [dftPos_two_mul_sub_one_diff A (Finset.mem_Icc.mp hs).1,
    sum_range_split_zero (Fact.out : p.Prime).pos,
    Finset.sum_eq_zero fun j hj ↦ by rw [(hjall j hj).1, (hjall j hj).2, sub_self, zero_mul],
    add_zero]
  simp [hp_neg]; ring

/-- Odd-frequency PSD of any quaternary $2$-decompression of `seedA p`: `PSD(A, 2s - 1) = 4`. -/
theorem psd_decompressedA_two_mul_sub_one {p : ℕ} [Fact p.Prime] {A : ZMod (2 * p) → ℂ}
    (hA : IsQuaternarySeq A) (hc : compressTwo A = seedA p) {s : ℕ} (hs : s ∈ Finset.Icc 1 p) :
    psd A ((2 * s - 1 : ℕ) : ZMod (2 * p)) = 4 := by
  obtain ⟨_, ha0, _⟩ := (isQuaternarySeq_compressTwo_eq_seedA_iff A).mp ⟨hA, hc⟩
  rw [psd_def, dftPos_decompressedA_two_mul_sub_one hA hc hs, norm_mul, Complex.norm_ofNat]
  have hnorm : ‖A 0‖ = 1 := by rcases ha0 with h | h | h | h <;> rw [h] <;> simp
  rw [hnorm]; norm_num

/-- All four quaternary $2$-decompressions of `seedA p` have identical periodic autocorrelations
(`main.tex`, line 558). -/
theorem paf_decompressedA_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a0 a0' : ℂ}
    (ha0 : a0 = -1 ∨ a0 = 1 ∨ a0 = -Complex.I ∨ a0 = Complex.I)
    (ha0' : a0' = -1 ∨ a0' = 1 ∨ a0' = -Complex.I ∨ a0' = Complex.I)
    (s : ZMod (2 * p)) :
    paf (decompressedA p a0) s = paf (decompressedA p a0') s := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [paf_decompressedA_zero (isQuaternarySeq_decompressedA ha0),
      paf_decompressedA_zero (isQuaternarySeq_decompressedA ha0')]
  · by_cases hsp : s = (p : ZMod (2 * p))
    · subst hsp
      rw [paf_decompressedA_half (isQuaternarySeq_decompressedA ha0)
        (compressTwo_decompressedA p a0),
        paf_decompressedA_half (isQuaternarySeq_decompressedA ha0')
          (compressTwo_decompressedA p a0')]
    · have hs_nep : s.val ≠ p := fun h ↦ hsp (by rw [← natCast_zmod_val s, h])
      rcases lt_or_gt_of_ne hs_nep with hlt | hgt
      · have hs_ne0 : s.val ≠ 0 := fun h ↦ hs0 ((val_eq_zero s).mp h)
        have hs_mem : s.val ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 := (paf_decompressedA_Icc hp2 (isQuaternarySeq_decompressedA ha0)
          (compressTwo_decompressedA p a0) hs_mem).1
        have h2 := (paf_decompressedA_Icc hp2 (isQuaternarySeq_decompressedA ha0')
          (compressTwo_decompressedA p a0') hs_mem).1
        rw [natCast_zmod_val] at h1 h2
        exact h1.trans h2.symm
      · have hs_lt : s.val < 2 * p := s.val_lt
        have hs_mem : 2 * p - s.val ∈ Finset.Icc 1 (p - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 := (paf_decompressedA_Icc hp2 (isQuaternarySeq_decompressedA ha0)
          (compressTwo_decompressedA p a0) hs_mem).2
        have h2 := (paf_decompressedA_Icc hp2 (isQuaternarySeq_decompressedA ha0')
          (compressTwo_decompressedA p a0') hs_mem).2
        rw [show 2 * p - (2 * p - s.val) = s.val by omega, natCast_zmod_val] at h1 h2
        exact h1.trans h2.symm

/-- All four quaternary $2$-decompressions of `seedA p` have identical power spectral densities
(`main.tex`, line 558). -/
theorem psd_decompressedA_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a0 a0' : ℂ}
    (ha0 : a0 = -1 ∨ a0 = 1 ∨ a0 = -Complex.I ∨ a0 = Complex.I)
    (ha0' : a0' = -1 ∨ a0' = 1 ∨ a0' = -Complex.I ∨ a0' = Complex.I)
    (s : ZMod (2 * p)) :
    psd (decompressedA p a0) s = psd (decompressedA p a0') s := by
  rcases Nat.even_or_odd s.val with hs_e | hs_o
  · obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp hs_e
    by_cases hk0 : k = 0
    · have hs0 : s = 0 := (val_eq_zero s).mp (by omega)
      have h0 : (0 : ZMod (2 * p)) = ((2 * 0 : ℕ) : ZMod (2 * p)) := by simp
      have hd1 := dftPos_decompressedA_two_mul_eq_seedA (compressTwo_decompressedA p a0) 0
      have hd2 := dftPos_decompressedA_two_mul_eq_seedA (compressTwo_decompressedA p a0') 0
      rw [hs0, psd_def, psd_def, h0, hd1, hd2]
    · have hs_lt : s.val < 2 * p := s.val_lt
      have hk_mem : k ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 := psd_decompressedA_two_mul hp2 (compressTwo_decompressedA p a0) hk_mem
      have h2 := psd_decompressedA_two_mul hp2 (compressTwo_decompressedA p a0') hk_mem
      rw [← hk, natCast_zmod_val] at h1 h2
      exact h1.trans h2.symm
  · obtain ⟨k, hk⟩ := hs_o
    have hs_lt : s.val < 2 * p := s.val_lt
    have hm_mem : k + 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := psd_decompressedA_two_mul_sub_one (isQuaternarySeq_decompressedA ha0)
      (compressTwo_decompressedA p a0) hm_mem
    have h2 := psd_decompressedA_two_mul_sub_one (isQuaternarySeq_decompressedA ha0')
      (compressTwo_decompressedA p a0') hm_mem
    rw [show 2 * (k + 1) - 1 = s.val by omega, natCast_zmod_val] at h1 h2
    exact h1.trans h2.symm

end DecompressedA

end Papers.arxiv_2212_10953
