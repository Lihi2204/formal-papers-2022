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

public import PaperLib.Analysis.Fourier.CyclicDecimation
public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Papers.arxiv_2212_10953.FourierBalance

import Mathlib.NumberTheory.SumTwoSquares

/-!
# Quaternary Legendre Pairs: Compression and Modular Criteria

General `ℓ / k`-compression on `ZMod ℓ`, Fourier and PSD decimation identities, the compression
alphabet of size `(ℓ / k + 1) ^ 2`, and the modular PSD criteria for `2 ∣ ℓ` and `4 ∣ ℓ`
(Theorem 3 of `arXiv:2212.10953`).

## Main declarations

1. **General `ℓ / k`-compression**: `compress`, `compress_def`, `compress_apply`,
   `compress_natCast`, `compress_eq_cyclicPeriodize`, `sum_compress`, `compress_dvd_apply`,
   `dftPos_compress`, `dftPos_compress_apply`, `psd_compress`, `psd_compress_apply`,
   `compressionAlphabetGaussian`, `compressionAlphabet`, `compressionAlphabet_def`,
   `mem_compressionAlphabet_iff`, `mem_compressionAlphabet_iff_gaussianInt`,
   `mem_compressionAlphabet_iff_param`, `compressionAlphabet_card`,
   `compress_mem_compressionAlphabet`, `compress_eq_param_of_isQuaternarySeq`,
   `compress_exists_gaussianInt_of_isQuaternarySeq`.
2. **Modular PSD criteria (`2 ∣ ℓ`, `4 ∣ ℓ`)**:
   `not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq`,
   `not_prime_mod_four_eq_three_dvd_squarefreePart_of_eq_sq_add_sq`,
   `psd_compress_two_eq_natCast`, `not_prime_mod_four_eq_three_dvd_sqfreeCore_compress_two`,
   `not_prime_mod_four_eq_three_dvd_squarefreePart_compress_two_right`,
   `not_prime_mod_four_eq_three_dvd_squarefreePart_compress_two_left`,
   `exists_psd_compress_two_sqfreeCore`, `psd_compress_four_eq_natCast`,
   `not_prime_mod_four_eq_three_dvd_sqfreeCore_compress_four`,
   `not_prime_mod_four_eq_three_dvd_squarefreePart_compress_four_right`,
   `not_prime_mod_four_eq_three_dvd_squarefreePart_compress_four_left`,
   `exists_psd_compress_four_sqfreeCore`.

## Source correspondence

- `main.tex` (`arXiv:2212.10953`, Section 4, lines 380–436):
  - Lines 387–395: `compress`, `compress_eq_cyclicPeriodize`, `dftPos_compress`,
    `psd_compress`, `compressionAlphabet`, `compressionAlphabet_card`,
    `compress_mem_compressionAlphabet`, `compress_eq_param_of_isQuaternarySeq`.
  - Lines 398–436: `psd_compress_two_eq_natCast`,
    `not_prime_mod_four_eq_three_dvd_sqfreeCore_compress_two`,
    `psd_compress_four_eq_natCast`,
    `not_prime_mod_four_eq_three_dvd_sqfreeCore_compress_four`.

## Formalization notes

- `main.tex` (`arXiv:2212.10953`), lines 428–434: the proof of the
  `4 ∣ ℓ` criterion infers `DFT(B, ℓ/4) ≡ 1 + i (mod 2)` from congruences modulo `1 + i` and
  `1 - i` on the grounds that `1 + i` and `1 - i` are primes with product `2`. Because
  `1 + i = i * (1 - i)` are associates in `ℤ[i]`, those two congruences only yield congruence
  modulo `1 + i` (`0` satisfies both while `0 ≢ 1 + i (mod 2)`). The theorem itself holds, and
  we prove `2 ∣ DFT(B, ℓ/4) - (1 + i)` from `(b_1 + b_3).re + (b_1 + b_3).im ≡ 0 (mod 2)`.
-/

public section

namespace Papers.arxiv_2212_10953

open PaperLib ZMod
open scoped BigOperators ComplexConjugate

/-! ### General `ℓ / k`-Compression and Fourier Decimation -/

section Compression

private lemma neZero_div_dvd {ℓ k : ℕ} [NeZero ℓ] (hk : k ∣ ℓ) : NeZero (ℓ / k) :=
  ⟨Nat.div_ne_zero_iff.mpr
    ⟨ne_zero_of_dvd_ne_zero (NeZero.ne ℓ) hk, Nat.le_of_dvd (NeZero.pos ℓ) hk⟩⟩

private def compressIndexEquiv {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ) :
    ZMod k × Fin (ℓ / k) ≃ ZMod ℓ :=
  have hk_pos : 0 < k := NeZero.pos k
  have hmul : k * (ℓ / k) = ℓ := Nat.mul_div_cancel' hk
  { toFun p := ((k * p.2.val + p.1.val : ℕ) : ZMod ℓ)
    invFun x := ((x.val : ZMod k),
      ⟨x.val / k, (Nat.div_lt_iff_lt_mul hk_pos).mpr (by rw [mul_comm, hmul]; exact x.val_lt)⟩)
    left_inv p := by
      rcases p with ⟨j, n⟩
      have hlt : k * n.val + j.val < ℓ := by
        have hstep : k * (n.val + 1) ≤ k * (ℓ / k) := Nat.mul_le_mul_left k n.isLt
        linarith [j.val_lt, hmul]
      have hval : ((k * n.val + j.val : ℕ) : ZMod ℓ).val = k * n.val + j.val :=
        val_cast_of_lt hlt
      apply Prod.ext
      · dsimp only
        rw [hval, Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul, zero_add, natCast_zmod_val]
      · apply Fin.ext; dsimp only
        rw [hval, add_comm, mul_comm k n.val, Nat.add_mul_div_right _ _ hk_pos,
          Nat.div_eq_of_lt j.val_lt, zero_add]
    right_inv x := by
      have hmod : ((x.val : ZMod k)).val = x.val % k := val_natCast (n := k) x.val
      simp only [hmod]; rw [Nat.div_add_mod, natCast_zmod_val] }

/-- The `ℓ / k`-compression of a periodic sequence `A : ZMod ℓ → ℂ` for `k ∣ ℓ`, defined via
`ZMod.cyclicPeriodize` along `ℓ / k ∣ ℓ` (equivalently `A_k(j) = ∑ n : Fin (ℓ / k), A (k * n + j)`).
-/
@[expose] def compress {ℓ k : ℕ} [NeZero ℓ] (hk : k ∣ ℓ) (A : ZMod ℓ → ℂ)
    (j : ZMod k) : ℂ :=
  cyclicPeriodize (Nat.div_dvd_of_dvd hk) A (j.val : ZMod (ℓ / (ℓ / k)))

/-- `compress` agrees with `ZMod.cyclicPeriodize` along `ℓ / k ∣ ℓ`. -/
theorem compress_eq_cyclicPeriodize {ℓ k : ℕ} [NeZero ℓ] (hk : k ∣ ℓ)
    (A : ZMod ℓ → ℂ) (j : ZMod k) :
    compress hk A j = cyclicPeriodize (Nat.div_dvd_of_dvd hk) A (j.val : ZMod (ℓ / (ℓ / k))) :=
  rfl

/-- Pointwise evaluation formula for `compress`. -/
@[simp, grind =]
theorem compress_apply {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ) (A : ZMod ℓ → ℂ)
    (j : ZMod k) :
    compress hk A j = ∑ n : Fin (ℓ / k), A ((k * n.val + j.val : ℕ) : ZMod ℓ) := by
  have hdiv : ℓ / (ℓ / k) = k := Nat.div_div_self hk (NeZero.ne ℓ)
  have : NeZero (ℓ / (ℓ / k)) := hdiv.symm ▸ ‹NeZero k›
  rw [compress_eq_cyclicPeriodize, cyclicPeriodize_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [val_cast_of_lt (hdiv.symm ▸ j.val_lt), hdiv]; congr 1; push_cast; ring

/-- Definitional function equality for `compress`. -/
theorem compress_def {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ) (A : ZMod ℓ → ℂ) :
    compress hk A = fun j : ZMod k ↦ ∑ n : Fin (ℓ / k), A ((k * n.val + j.val : ℕ) : ZMod ℓ) :=
  funext (compress_apply hk A)

/-- Evaluation of `compress` at a natural-number residue `(j : ZMod k)`. -/
theorem compress_natCast {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ) (A : ZMod ℓ → ℂ) (j : ℕ) :
    compress hk A (j : ZMod k) = ∑ n : Fin (ℓ / k), A ((k * n.val + j : ℕ) : ZMod ℓ) := by
  have hpos : 0 < ℓ / k := (neZero_div_dvd hk).pos
  rw [compress_apply, val_natCast]
  let q : ℕ := (j / k) % (ℓ / k)
  have hq : q < ℓ / k := Nat.mod_lt _ hpos
  let e : Fin (ℓ / k) ≃ Fin (ℓ / k) :=
    { toFun n := ⟨(n.val + q) % (ℓ / k), Nat.mod_lt _ hpos⟩
      invFun m := ⟨(m.val + (ℓ / k - q)) % (ℓ / k), Nat.mod_lt _ hpos⟩
      left_inv n := Fin.ext (by
        dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show n.val + q + (ℓ / k - q) = n.val + ℓ / k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt])
      right_inv m := Fin.ext (by
        dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show m.val + (ℓ / k - q) + q = m.val + ℓ / k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]) }
  refine (Fintype.sum_equiv e _ _ fun n ↦ ?_).symm
  dsimp only [e, Equiv.coe_fn_mk]; congr 1; rw [ZMod.natCast_eq_natCast_iff]
  have hmod1 : k * ((n.val + q) % (ℓ / k)) + j % k ≡ k * (n.val + j / k) + j % k [MOD ℓ] := by
    have hq_mod : (n.val + q) % (ℓ / k) ≡ n.val + j / k [MOD (ℓ / k)] := by
      dsimp only [q]
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact Nat.mod_modEq (n.val + j / k) (ℓ / k)
    have hmul := (hq_mod.mul_left' k).add_right (j % k)
    rwa [Nat.mul_div_cancel' hk] at hmul
  have hmod2 : k * (n.val + j / k) + j % k = k * n.val + j := by
    calc k * (n.val + j / k) + j % k = k * n.val + (k * (j / k) + j % k) := by ring
      _ = k * n.val + j := by rw [Nat.div_add_mod]
  exact hmod2 ▸ hmod1.symm

/-- Summing all entries of `compress hk A` recovers the total sum of `A`. -/
theorem sum_compress {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ) (A : ZMod ℓ → ℂ) :
    ∑ j : ZMod k, compress hk A j = ∑ x : ZMod ℓ, A x := by
  simp_rw [compress_apply]; rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (compressIndexEquiv hk) _ _ fun _ ↦ rfl

/-- Nested compression relation for divisors `k' ∣ k ∣ ℓ`. -/
theorem compress_dvd_apply {ℓ k' k : ℕ} [NeZero ℓ] [NeZero k'] [NeZero k]
    (hk' : k' ∣ ℓ) (hk : k ∣ ℓ) (hkk' : k' ∣ k) (A : ZMod ℓ → ℂ) (j : ZMod k') :
    compress hk' A j =
      ∑ t : Fin (k / k'), compress hk A ((j.val + k' * t.val : ℕ) : ZMod k) := by
  have h1 : ℓ / k' = (ℓ / k) * (k / k') := by
    obtain ⟨a, ha⟩ := hkk'; obtain ⟨b, hb⟩ := hk
    have ha' : k / k' = a := by rw [ha, Nat.mul_div_cancel_left _ (NeZero.pos k')]
    have hb' : ℓ / k = b := by rw [hb, Nat.mul_div_cancel_left _ (NeZero.pos k)]
    rw [ha', hb', hb, ha, show k' * a * b = k' * (b * a) by ring,
      Nat.mul_div_cancel_left _ (NeZero.pos k')]
  have h2 (t : Fin (k / k')) : compress hk A ((j.val + k' * t.val : ℕ) : ZMod k) =
      ∑ n : Fin (ℓ / k), A ((k * n.val + (j.val + k' * t.val) : ℕ) : ZMod ℓ) := by
    have hlt : j.val + k' * t.val < k := by
      have hstep : k' * (t.val + 1) ≤ k' * (k / k') := Nat.mul_le_mul_left k' t.isLt
      have hmul : k' * (k / k') = k := Nat.mul_div_cancel' hkk'
      linarith [j.val_lt]
    rw [compress_apply, val_cast_of_lt hlt]
  simp_rw [h2]; rw [← Fintype.sum_prod_type', compress_apply]
  let e : Fin (k / k') × Fin (ℓ / k) ≃ Fin (ℓ / k') :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr h1.symm))
  refine (Fintype.sum_equiv e _ _ fun ⟨t, n⟩ ↦ ?_).symm
  have he : (e (t, n)).val = n.val * (k / k') + t.val := by
    simp [e, finProdFinEquiv]; ring
  dsimp only; congr 2; rw [he]
  have hkk'2 : k' * (k / k') = k := Nat.mul_div_cancel' hkk'
  calc k * n.val + (j.val + k' * t.val)
      = (k' * (k / k')) * n.val + (j.val + k' * t.val) := by rw [hkk'2]
    _ = k' * (n.val * (k / k') + t.val) + j.val := by ring

/-- Fourier decimation for `dftPos`: `DFT(A_k, s) = DFT(A, s * (ℓ / k))`. -/
theorem dftPos_compress {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    (A : ZMod ℓ → ℂ) (s : ℕ) :
    dftPos (compress hk A) (s : ZMod k) = dftPos A ((s * (ℓ / k) : ℕ) : ZMod ℓ) := by
  have hdiv_ne : ℓ / k ≠ 0 := (neZero_div_dvd hk).ne
  rw [dftPos_def, dftPos_def]
  simp_rw [compress_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (compressIndexEquiv hk) _ _ fun ⟨j, n⟩ ↦ ?_
  dsimp only [compressIndexEquiv, Equiv.coe_fn_mk]
  congr 1
  have hchar1 : stdAddChar (j * (s : ZMod k)) = stdAddChar (((j.val * s : ℕ) : ℤ) : ZMod k) := by
    congr 1; push_cast; rw [natCast_zmod_val]
  have hchar2 :
      stdAddChar (((k * n.val + j.val : ℕ) : ZMod ℓ) * ((s * (ℓ / k) : ℕ) : ZMod ℓ)) =
        stdAddChar (((j.val * s * (ℓ / k) : ℕ) : ℤ) : ZMod ℓ) := by
    congr 1
    rw [← Nat.cast_mul, Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
    have hdiff : (k * n.val + j.val) * (s * (ℓ / k)) =
        (k * (ℓ / k)) * (n.val * s) + j.val * s * (ℓ / k) := by ring
    rw [hdiff, Nat.mul_div_cancel' hk, Nat.modEq_iff_dvd]
    exact ⟨-(n.val * s : ℤ), by push_cast; ring⟩
  rw [hchar1, hchar2, stdAddChar_coe, stdAddChar_coe]
  congr 1
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hq0 : ((ℓ / k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_ne
  have hℓ : (ℓ : ℂ) = (k : ℂ) * ((ℓ / k : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hk).symm
  have hnum : (((j.val * s * (ℓ / k) : ℕ) : ℤ) : ℂ) =
      (((j.val * s : ℕ) : ℤ) : ℂ) * ((ℓ / k : ℕ) : ℂ) := by push_cast; rfl
  rw [hnum, hℓ]; field_simp

/-- Evaluation of `dftPos (compress hk A)` at any `s : ZMod k`. -/
theorem dftPos_compress_apply {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    (A : ZMod ℓ → ℂ) (s : ZMod k) :
    dftPos (compress hk A) s = dftPos A ((s.val * (ℓ / k) : ℕ) : ZMod ℓ) := by
  simpa only [natCast_zmod_val] using dftPos_compress hk A s.val

/-- Power spectral density decimation: `PSD(A_k, s) = PSD(A, s * (ℓ / k))`. -/
theorem psd_compress {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    (A : ZMod ℓ → ℂ) (s : ℕ) :
    psd (compress hk A) (s : ZMod k) = psd A ((s * (ℓ / k) : ℕ) : ZMod ℓ) := by
  rw [psd_def, psd_def, dftPos_compress]

/-- Evaluation of `psd (compress hk A)` at any `s : ZMod k`. -/
theorem psd_compress_apply {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    (A : ZMod ℓ → ℂ) (s : ZMod k) :
    psd (compress hk A) s = psd A ((s.val * (ℓ / k) : ℕ) : ZMod ℓ) := by
  rw [psd_def, psd_def, dftPos_compress_apply]

end Compression

/-! ### Compression Alphabet and Parameterization -/

section Alphabet

private lemma abs_add_abs_le_iff (a b m : ℤ) :
    |a| + |b| ≤ m ↔ a + b ≤ m ∧ -(a + b) ≤ m ∧ a - b ≤ m ∧ -(a - b) ≤ m := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;> omega

/-- Finite set of Gaussian integers `z = a + b i` in the `m`-compression alphabet, satisfying
`|a| + |b| ≤ m` and `a + b ≡ m (mod 2)`. -/
@[expose] def compressionAlphabetGaussian (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    (fun p ↦ |p.1| + |p.2| ≤ (m : ℤ) ∧ (p.1 + p.2) % 2 = (m : ℤ) % 2)).map
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩

/-- Definitional formula for `compressionAlphabetGaussian`. -/
theorem compressionAlphabetGaussian_def (m : ℕ) :
    compressionAlphabetGaussian m =
      ((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
        (fun p ↦ |p.1| + |p.2| ≤ (m : ℤ) ∧ (p.1 + p.2) % 2 = (m : ℤ) % 2)).map
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩ := rfl

/-- Membership characterization for `compressionAlphabetGaussian`. -/
@[simp, grind =]
theorem mem_compressionAlphabetGaussian_iff {m : ℕ} {g : GaussianInt} :
    g ∈ compressionAlphabetGaussian m ↔
      |g.re| + |g.im| ≤ (m : ℤ) ∧ (g.re + g.im) % 2 = (m : ℤ) % 2 := by
  rw [compressionAlphabetGaussian_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    obtain rfl : a = g.re := congrArg Zsqrtd.re h
    obtain rfl : b = g.im := congrArg Zsqrtd.im h
    exact hab.2
  · rintro ⟨hle, hmod⟩
    refine ⟨(g.re, g.im), ?_, by ext <;> rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hle),
      abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hle)⟩, hle, hmod⟩

/-- The complex alphabet of `m`-compressions of quaternary sequences, obtained by embedding
`compressionAlphabetGaussian m` into `ℂ`. -/
@[expose] def compressionAlphabet (m : ℕ) : Finset ℂ :=
  (compressionAlphabetGaussian m).map ⟨GaussianInt.toComplex, GaussianInt.toComplex_injective⟩

/-- Definitional formula for `compressionAlphabet`. -/
theorem compressionAlphabet_def (m : ℕ) :
    compressionAlphabet m = (compressionAlphabetGaussian m).map
      ⟨GaussianInt.toComplex, GaussianInt.toComplex_injective⟩ := rfl

/-- Gaussian-integer membership characterization of `compressionAlphabet`. -/
theorem mem_compressionAlphabet_iff_gaussianInt {m : ℕ} {z : ℂ} :
    z ∈ compressionAlphabet m ↔
      ∃ g : GaussianInt, z = (g : ℂ) ∧ |g.re| + |g.im| ≤ (m : ℤ) ∧
        (g.re + g.im) % 2 = (m : ℤ) % 2 := by
  rw [compressionAlphabet_def, Finset.mem_map]
  exact ⟨fun ⟨g, hg, heq⟩ ↦ ⟨g, heq.symm, mem_compressionAlphabetGaussian_iff.mp hg⟩,
    fun ⟨g, heq, hle, hmod⟩ ↦ ⟨g, mem_compressionAlphabetGaussian_iff.mpr ⟨hle, hmod⟩, heq.symm⟩⟩

/-- Integer-coordinate characterization of `compressionAlphabet`: `z = a + b i` with
`|a| + |b| ≤ m` and `a + b ≡ m (mod 2)`. -/
@[simp, grind =]
theorem mem_compressionAlphabet_iff {m : ℕ} {z : ℂ} :
    z ∈ compressionAlphabet m ↔
      ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I ∧
        |a| + |b| ≤ (m : ℤ) ∧ (a + b) % 2 = (m : ℤ) % 2 := by
  rw [mem_compressionAlphabet_iff_gaussianInt]
  exact ⟨fun ⟨g, heq, h⟩ ↦ ⟨g.re, g.im, heq.trans (GaussianInt.toComplex_def g), h⟩,
    fun ⟨a, b, heq, h⟩ ↦ ⟨⟨a, b⟩, heq.trans (GaussianInt.toComplex_def' a b).symm, h⟩⟩

/-- Parametric characterization of `compressionAlphabet`: `z = a + i * (m - a - 2 * r)` with
`0 ≤ r ≤ m` and `-r ≤ a ≤ m - r`. -/
theorem mem_compressionAlphabet_iff_param {m : ℕ} {z : ℂ} :
    z ∈ compressionAlphabet m ↔
      ∃ r : ℤ, 0 ≤ r ∧ r ≤ (m : ℤ) ∧ ∃ a : ℤ, -r ≤ a ∧ a ≤ (m : ℤ) - r ∧
        z = (a : ℂ) + Complex.I * ((m : ℂ) - (a : ℂ) - 2 * (r : ℂ)) := by
  rw [mem_compressionAlphabet_iff]
  constructor
  · rintro ⟨a, b, rfl, hle, hmod⟩
    have h4 := (abs_add_abs_le_iff a b (m : ℤ)).mp hle
    obtain ⟨r, hr⟩ : 2 ∣ ((m : ℤ) - (a + b)) := by omega
    refine ⟨r, by omega, by omega, a, by omega, by omega, ?_⟩
    rw [show b = (m : ℤ) - a - 2 * r by linarith]; push_cast; ring
  · rintro ⟨r, hr0, hrm, a, ha0, ham, rfl⟩
    refine ⟨a, (m : ℤ) - a - 2 * r, by push_cast; ring,
      (abs_add_abs_le_iff a ((m : ℤ) - a - 2 * r) (m : ℤ)).mpr
        ⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- The `m`-compression alphabet has cardinality `(m + 1) ^ 2`. -/
theorem compressionAlphabet_card (m : ℕ) : (compressionAlphabet m).card = (m + 1) ^ 2 := by
  rw [compressionAlphabet_def, Finset.card_map]
  have hcard : (compressionAlphabetGaussian m).card =
      (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).card := by
    refine (Finset.card_bij
      (fun p _ ↦ (⟨(p.2 : ℤ) - (p.1 : ℤ), (m : ℤ) - (p.2 : ℤ) - (p.1 : ℤ)⟩ : GaussianInt))
      ?_ ?_ ?_).symm
    · intro p _
      rw [mem_compressionAlphabetGaussian_iff]; dsimp only
      have hp1 : (p.1 : ℤ) ≤ m := by omega
      have hp2 : (p.2 : ℤ) ≤ m := by omega
      exact ⟨(abs_add_abs_le_iff ((p.2 : ℤ) - (p.1 : ℤ))
          ((m : ℤ) - (p.2 : ℤ) - (p.1 : ℤ)) (m : ℤ)).mpr
        ⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    · intro p₁ _ p₂ _ h
      have hre : (p₁.2 : ℤ) - (p₁.1 : ℤ) = (p₂.2 : ℤ) - (p₂.1 : ℤ) := congrArg Zsqrtd.re h
      have him : (m : ℤ) - (p₁.2 : ℤ) - (p₁.1 : ℤ) = (m : ℤ) - (p₂.2 : ℤ) - (p₂.1 : ℤ) :=
        congrArg Zsqrtd.im h
      ext <;> omega
    · intro g hg
      rw [mem_compressionAlphabetGaussian_iff] at hg
      have h4 := (abs_add_abs_le_iff g.re g.im (m : ℤ)).mp hg.1
      have hmod := hg.2
      obtain ⟨r, hr⟩ : 2 ∣ ((m : ℤ) - (g.re + g.im)) := by omega
      refine ⟨(⟨r.toNat, by omega⟩, ⟨(r + g.re).toNat, by omega⟩), Finset.mem_univ _, ?_⟩
      ext <;> dsimp only <;> omega
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma sum_quaternary_eq_param {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, f i = -1 ∨ f i = 1 ∨ f i = -Complex.I ∨ f i = Complex.I) :
    ∃ r k : ℕ, r ≤ s.card ∧ k ≤ s.card ∧
      ∑ i ∈ s, f i = (((k : ℤ) - (r : ℤ) : ℤ) : ℂ) +
        Complex.I * (((s.card : ℤ) - (k : ℤ) - (r : ℤ) : ℤ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨r, k, hr, hk, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, hsum, Finset.card_insert_of_notMem ha]
    rcases hf a (Finset.mem_insert_self a s) with ha1 | ha1 | ha1 | ha1
    · refine ⟨r + 1, k, by omega, by omega, ?_⟩; rw [ha1]; push_cast; ring
    · refine ⟨r, k + 1, by omega, by omega, ?_⟩; rw [ha1]; push_cast; ring
    · refine ⟨r + 1, k + 1, by omega, by omega, ?_⟩; rw [ha1]; push_cast; ring
    · refine ⟨r, k, by omega, by omega, ?_⟩; rw [ha1]; push_cast; ring

/-- Parametric representation of compressed entries of a quaternary sequence:
`compress hk A j = a + i * (ℓ / k - a - 2 * r)` with `0 ≤ r ≤ ℓ / k` and `-r ≤ a ≤ ℓ / k - r`. -/
theorem compress_eq_param_of_isQuaternarySeq {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (j : ZMod k) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ ((ℓ / k : ℕ) : ℤ) ∧ ∃ a : ℤ, -r ≤ a ∧ a ≤ ((ℓ / k : ℕ) : ℤ) - r ∧
      compress hk A j =
        (a : ℂ) + Complex.I * (((ℓ / k : ℕ) : ℂ) - (a : ℂ) - 2 * (r : ℂ)) := by
  rw [compress_apply]
  obtain ⟨r, k', hr, hk', hsum⟩ :=
    sum_quaternary_eq_param Finset.univ
      (fun n : Fin (ℓ / k) ↦ A ((k * n.val + j.val : ℕ) : ZMod ℓ))
      fun n _ ↦ (isQuaternarySeq_iff A).mp hA _
  rw [Finset.card_univ, Fintype.card_fin] at hr hk' hsum
  refine ⟨(r : ℤ), by omega, by omega, (k' : ℤ) - (r : ℤ), by omega, by omega, ?_⟩
  rw [hsum]; simp only [Int.cast_sub, Int.cast_natCast]; ring

/-- Every entry of the `ℓ / k`-compression of a quaternary sequence lies in
`compressionAlphabet (ℓ / k)`. -/
theorem compress_mem_compressionAlphabet {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (j : ZMod k) :
    compress hk A j ∈ compressionAlphabet (ℓ / k) :=
  mem_compressionAlphabet_iff_param.mpr (compress_eq_param_of_isQuaternarySeq hk hA j)

/-- Gaussian-integer lift with `ℓ₁`-norm and parity constraints for compressed entries of a
quaternary sequence. -/
theorem compress_exists_gaussianInt_of_isQuaternarySeq {ℓ k : ℕ} [NeZero ℓ] [NeZero k]
    (hk : k ∣ ℓ) {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (j : ZMod k) :
    ∃ g : GaussianInt, compress hk A j = (g : ℂ) ∧ |g.re| + |g.im| ≤ ((ℓ / k : ℕ) : ℤ) ∧
      (g.re + g.im) % 2 = ((ℓ / k : ℕ) : ℤ) % 2 :=
  mem_compressionAlphabet_iff_gaussianInt.mp (compress_mem_compressionAlphabet hk hA j)

private lemma compress_eq_gaussianInt {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (j : ZMod k) :
    ∃ g : GaussianInt, compress hk A j = (g : ℂ) :=
  (compress_exists_gaussianInt_of_isQuaternarySeq hk hA j).imp fun _ h ↦ h.1

private lemma compress_gaussianInt_parity {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (j : ZMod k) :
    ∃ g : GaussianInt, compress hk A j = (g : ℂ) ∧
      (g.re + g.im) % 2 = ((ℓ / k : ℕ) : ℤ) % 2 :=
  (compress_exists_gaussianInt_of_isQuaternarySeq hk hA j).imp fun _ h ↦ ⟨h.1, h.2.2⟩

end Alphabet

/-! ### Root-of-Unity Evaluations and Sum Helpers (`2` and `4`) -/

section RootHelpers

private lemma sum_zmod_two (f : ZMod 2 → ℂ) : ∑ j : ZMod 2, f j = f 0 + f 1 := by
  rw [← (finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]; rfl

private lemma sum_zmod_four (f : ZMod 4 → ℂ) :
    ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
  rw [← (finEquiv 4).toEquiv.sum_comp f, Fin.sum_univ_four]; rfl

private lemma stdAddChar_two_one : stdAddChar (1 : ZMod 2) = -1 := by
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma stdAddChar_four_one : stdAddChar (1 : ZMod 4) = Complex.I := by
  rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) from rfl, stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

private lemma stdAddChar_four_two : stdAddChar (2 : ZMod 4) = -1 := by
  rw [show (2 : ZMod 4) = 1 + 1 by decide, AddChar.map_add_eq_mul, stdAddChar_four_one,
    Complex.I_mul_I]

private lemma stdAddChar_four_three : stdAddChar (3 : ZMod 4) = -Complex.I := by
  rw [show (3 : ZMod 4) = 2 + 1 by decide, AddChar.map_add_eq_mul, stdAddChar_four_two,
    stdAddChar_four_one, neg_one_mul]

private lemma psd_eq_natAbs_norm_of_dftPos_eq_gaussianInt {ℓ : ℕ} [NeZero ℓ] {A : ZMod ℓ → ℂ}
    {g : GaussianInt} (hg : dftPos A 1 = (g : ℂ)) :
    psd A 1 = (g.norm.natAbs : ℝ) ∧ g.norm.natAbs = g.re.natAbs ^ 2 + g.im.natAbs ^ 2 := by
  refine ⟨?_, by rw [GaussianInt.natAbs_norm_eq, sq, sq]⟩
  have hn : (g.norm.natAbs : ℝ) = (g.norm : ℝ) := by
    rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm]
  rw [psd_def, hg, ← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, hn]

private lemma half_cast_ne_zero {ℓ k : ℕ} [NeZero ℓ] (hk : k ∣ ℓ) (hk2 : 2 ≤ k) :
    ((ℓ / k : ℕ) : ZMod ℓ) ≠ 0 := by
  intro h0
  have hpos : 0 < ℓ := NeZero.pos ℓ
  have hdiv_pos : 0 < ℓ / k := Nat.div_pos (Nat.le_of_dvd hpos hk) (by omega)
  have hdiv_lt : ℓ / k < ℓ := Nat.div_lt_self hpos (by omega)
  have hv := congrArg ZMod.val h0
  rw [val_natCast_of_lt hdiv_lt, val_zero] at hv; omega

end RootHelpers

/-! ### Square-Free Core Two-Squares Lemma and Theorem 3 -/

section CompressionCriteria

/-- If a natural number `n` is a sum of two squares, then no prime `q ≡ 3 (mod 4)` divides
`Nat.sqfreeCore n`. -/
theorem not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq {n x y : ℕ}
    (h : n = x ^ 2 + y ^ 2) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ q ∣ Nat.sqfreeCore n := by
  intro hqdvd
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.sqfreeCore_zero] at hqdvd; exact hq.not_dvd_one hqdvd
  · have : Fact q.Prime := ⟨hq⟩
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd.trans
      ⟨(Nat.sqfreeRoot n) ^ 2, by rw [mul_comm, Nat.sqfreeRoot_sq_mul_sqfreeCore]⟩, hn0⟩
    have heven : Even (padicValNat q n) := Nat.eq_sq_add_sq_iff.mp ⟨x, y, h⟩ q hq_mem hq4
    rw [Nat.padicValNat_def, ← Nat.factorization_def n hq] at heven
    have hfac : n.factorization q =
        2 * (Nat.sqfreeRoot n).factorization q + (Nat.sqfreeCore n).factorization q := by
      have hr0 : Nat.sqfreeRoot n ≠ 0 := by simpa [Nat.sqfreeRoot_eq_zero_iff] using hn0
      conv_lhs => rw [← Nat.sqfreeRoot_sq_mul_sqfreeCore n]
      rw [Nat.factorization_mul (pow_ne_zero 2 hr0) (Nat.sqfreeCore_ne_zero n),
        Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    have hcore_le : (Nat.sqfreeCore n).factorization q ≤ 1 :=
      (Nat.squarefree_sqfreeCore n).natFactorization_le_one q
    have hcore_ge : 1 ≤ (Nat.sqfreeCore n).factorization q :=
      (hq.dvd_iff_one_le_factorization (Nat.sqfreeCore_ne_zero n)).mp hqdvd
    obtain ⟨k, hk⟩ := heven; omega

/-- Rational square-free part variant of
`not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq` for nonzero `n = x ^ 2 + y ^ 2`.
-/
theorem not_prime_mod_four_eq_three_dvd_squarefreePart_of_eq_sq_add_sq {n x y : ℕ}
    (hn : n ≠ 0) (h : n = x ^ 2 + y ^ 2) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ (n : ℚ).squarefreePart := by
  rw [Nat.rat_squarefreePart_natCast hn, Int.ofNat_dvd]
  exact not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq h hq hq4

private lemma odd_sq_mod_eight {z : ℤ} (hz : z % 2 = 1) : z ^ 2 % 8 = 1 := by
  have hdiv : z = 2 * (z / 2) + 1 := by omega
  have hconsec : (z / 2) * (z / 2 + 1) % 2 = 0 := by
    rcases Int.even_or_odd (z / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show (k + k) * (k + k + 1) = 2 * (k * (k + k + 1)) by ring]; omega
    · rw [hk, show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by ring]; omega
  have h2 : (z / 2) * (z / 2 + 1) = 2 * ((z / 2) * (z / 2 + 1) / 2) := by omega
  have h4 : z ^ 2 = 4 * ((z / 2) * (z / 2 + 1)) + 1 := by
    conv_lhs => rw [hdiv]
    ring
  have hsq : z ^ 2 = 8 * ((z / 2) * (z / 2 + 1) / 2) + 1 := by linarith
  omega

private lemma dftPos_compress_two_eq_sub {ℓ : ℕ} [NeZero ℓ] (h2 : 2 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    dftPos (compress h2 A) 1 = compress h2 A 0 - compress h2 A 1 := by
  rw [dftPos_def, sum_zmod_two, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_one,
    stdAddChar_two_one, mul_neg_one, sub_eq_add_neg]

private lemma dftPos_compress_four_eq {ℓ : ℕ} [NeZero ℓ] (h4 : 4 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    dftPos (compress h4 A) 1 =
      compress h4 A 0 + Complex.I * compress h4 A 1 - compress h4 A 2 -
        Complex.I * compress h4 A 3 := by
  rw [dftPos_def, sum_zmod_four, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_one, mul_one,
    mul_one, stdAddChar_four_one, stdAddChar_four_two, stdAddChar_four_three]
  ring

private lemma psd_compress_sum_eq {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ) (hk2 : 2 ≤ k)
    {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) :
    psd (compress hk A) 1 + psd (compress hk B) 1 = 2 * (ℓ : ℝ) + 2 := by
  have h1A := psd_compress hk A 1; have h1B := psd_compress hk B 1
  simp only [Nat.cast_one, one_mul] at h1A h1B
  rw [h1A, h1B]
  exact hAB.psd_add_psd_eq hA.norm_eq_one hB.norm_eq_one (half_cast_ne_zero hk hk2)

private lemma mod_eight_of_odd_re_im {g : GaussianInt} (hr : g.re % 2 = 1) (hi : g.im % 2 = 1) :
    g.norm.natAbs % 8 = 2 := by
  have h1 : g.re ^ 2 % 8 = 1 := odd_sq_mod_eight hr
  have h2 : g.im ^ 2 % 8 = 1 := odd_sq_mod_eight hi
  have hnorm : (g.norm.natAbs : ℤ) = g.re ^ 2 + g.im ^ 2 := by
    rw [GaussianInt.abs_natCast_norm, Zsqrtd.norm_def]; ring
  omega

private lemma exists_natCast_of_dftPos_gaussianInt {ℓ k : ℕ} [NeZero ℓ] [NeZero k]
    (hk : k ∣ ℓ) (hk2 : 2 ≤ k) {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A)
    (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B) {gA gB : GaussianInt}
    (hdgA : dftPos (compress hk A) 1 = (gA : ℂ))
    (hdgB : dftPos (compress hk B) 1 = (gB : ℂ))
    (hre : gB.re % 2 = 1) (him : gB.im % 2 = 1) :
    ∃ nB nA : ℕ, psd (compress hk B) 1 = (nB : ℝ) ∧ psd (compress hk A) 1 = (nA : ℝ) ∧
      nA = 2 * ℓ + 2 - nB ∧ nA + nB = 2 * ℓ + 2 ∧ nB % 8 = 2 ∧
      (∃ x y : ℕ, nB = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA = u ^ 2 + v ^ 2) := by
  obtain ⟨hpsdA, hnA_sq⟩ := psd_eq_natAbs_norm_of_dftPos_eq_gaussianInt hdgA
  obtain ⟨hpsdB, hnB_sq⟩ := psd_eq_natAbs_norm_of_dftPos_eq_gaussianInt hdgB
  have hpsd_sum := psd_compress_sum_eq hk hk2 hA hB hAB
  have hnat_sum : gA.norm.natAbs + gB.norm.natAbs = 2 * ℓ + 2 := by
    rw [hpsdA, hpsdB] at hpsd_sum; exact_mod_cast hpsd_sum
  refine ⟨gB.norm.natAbs, gA.norm.natAbs, hpsdB, hpsdA, by omega, hnat_sum,
    mod_eight_of_odd_re_im hre him,
    ⟨gB.re.natAbs, gB.im.natAbs, hnB_sq⟩, ⟨gA.re.natAbs, gA.im.natAbs, hnA_sq⟩⟩

/-- Compression PSD criterion for even length `2 ∣ ℓ`: if `(A, B)` is a quaternary Legendre pair
with `∑ B = 1 + i` (the `∑ A = 0` balance equation is not required here), then `PSD(B_2, 1)` and
`PSD(A_2, 1)` are natural numbers summing to `2 * ℓ + 2`, both are sums of two squares, and
`PSD(B_2, 1) ≡ 2 (mod 8)`. -/
theorem psd_compress_two_eq_natCast {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B)
    (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h2 : 2 ∣ ℓ) :
    ∃ nB nA : ℕ, psd (compress h2 B) 1 = (nB : ℝ) ∧ psd (compress h2 A) 1 = (nA : ℝ) ∧
      nA = 2 * ℓ + 2 - nB ∧ nA + nB = 2 * ℓ + 2 ∧ nB % 8 = 2 ∧
      (∃ x y : ℕ, nB = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA = u ^ 2 + v ^ 2) := by
  choose a ha using compress_eq_gaussianInt h2 hA
  choose b hb using compress_eq_gaussianInt h2 hB
  have hsum_gB : b 0 + b 1 = ⟨1, 1⟩ := GaussianInt.toComplex_injective (by
    rw [GaussianInt.toComplex_add, ← hb 0, ← hb 1, ← sum_zmod_two (compress h2 B), sum_compress,
      hsumB, GaussianInt.toComplex_def']; simp)
  have hre : (b 0 - b 1).re % 2 = 1 := by
    have h1 : (b 0).re + (b 1).re = 1 := congrArg Zsqrtd.re hsum_gB
    change ((b 0).re - (b 1).re) % 2 = 1; omega
  have him : (b 0 - b 1).im % 2 = 1 := by
    have h1 : (b 0).im + (b 1).im = 1 := congrArg Zsqrtd.im hsum_gB
    change ((b 0).im - (b 1).im) % 2 = 1; omega
  exact exists_natCast_of_dftPos_gaussianInt h2 le_rfl hA hB hAB
    (by rw [dftPos_compress_two_eq_sub, ha 0, ha 1, GaussianInt.toComplex_sub])
    (by rw [dftPos_compress_two_eq_sub, hb 0, hb 1, GaussianInt.toComplex_sub]) hre him

/-- Compression PSD criterion for `4 ∣ ℓ`: if `(A, B)` is a quaternary Legendre pair with
`∑ B = 1 + i` (the `∑ A = 0` balance equation is not required here), then `PSD(B_4, 1)` and
`PSD(A_4, 1)` are natural numbers summing to `2 * ℓ + 2`, both are sums of two squares, and
`PSD(B_4, 1) ≡ 2 (mod 8)`. -/
theorem psd_compress_four_eq_natCast {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B)
    (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h4 : 4 ∣ ℓ) :
    ∃ nB nA : ℕ, psd (compress h4 B) 1 = (nB : ℝ) ∧ psd (compress h4 A) 1 = (nA : ℝ) ∧
      nA = 2 * ℓ + 2 - nB ∧ nA + nB = 2 * ℓ + 2 ∧ nB % 8 = 2 ∧
      (∃ x y : ℕ, nB = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA = u ^ 2 + v ^ 2) := by
  choose a ha using compress_eq_gaussianInt h4 hA
  choose b hb hb_par using compress_gaussianInt_parity h4 hB
  let gA : GaussianInt := a 0 + ⟨0, 1⟩ * a 1 - a 2 - ⟨0, 1⟩ * a 3
  let gB : GaussianInt := b 0 + ⟨0, 1⟩ * b 1 - b 2 - ⟨0, 1⟩ * b 3
  have hI : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by simp [GaussianInt.toComplex_def']
  have hsum_gB : b 0 + b 1 + b 2 + b 3 = ⟨1, 1⟩ := GaussianInt.toComplex_injective (by
    simp only [GaussianInt.toComplex_add, ← hb 0, ← hb 1, ← hb 2, ← hb 3]
    rw [← sum_zmod_four (compress h4 B), sum_compress, hsumB, GaussianInt.toComplex_def']; simp)
  have hpar_sum : ((b 1).re + (b 1).im + ((b 3).re + (b 3).im)) % 2 = 0 := by
    rw [Int.add_emod, hb_par 1, hb_par 3, ← two_mul, Int.mul_emod_right]
  have hre : gB.re % 2 = 1 := by
    have hsum_re : (b 0).re + (b 1).re + (b 2).re + (b 3).re = 1 := congrArg Zsqrtd.re hsum_gB
    have hg_re : gB.re = (b 0).re - (b 1).im - (b 2).re + (b 3).im := by dsimp [gB]; simp; ring
    omega
  have him : gB.im % 2 = 1 := by
    have hsum_im : (b 0).im + (b 1).im + (b 2).im + (b 3).im = 1 := congrArg Zsqrtd.im hsum_gB
    have hg_im : gB.im = (b 0).im + (b 1).re - (b 2).im - (b 3).re := by dsimp [gB]; simp
    omega
  exact exists_natCast_of_dftPos_gaussianInt h4 (by decide) hA hB hAB (gA := gA) (gB := gB)
    (by dsimp only [gA]; rw [dftPos_compress_four_eq]; simp only [GaussianInt.toComplex_sub,
      GaussianInt.toComplex_add, GaussianInt.toComplex_mul, hI, ha 0, ha 1, ha 2, ha 3])
    (by dsimp only [gB]; rw [dftPos_compress_four_eq]; simp only [GaussianInt.toComplex_sub,
      GaussianInt.toComplex_add, GaussianInt.toComplex_mul, hI, hb 0, hb 1, hb 2, hb 3]) hre him

private lemma not_prime_dvd_sqfreeCore_of_exists {ℓ : ℕ} {pB pA : ℝ} {nB nA : ℕ}
    (hex : ∃ nB' nA' : ℕ, pB = (nB' : ℝ) ∧ pA = (nA' : ℝ) ∧ nA' = 2 * ℓ + 2 - nB' ∧
      nA' + nB' = 2 * ℓ + 2 ∧ nB' % 8 = 2 ∧
      (∃ x y : ℕ, nB' = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA' = u ^ 2 + v ^ 2))
    (hnB : pB = (nB : ℝ)) (hnA : pA = (nA : ℝ)) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ q ∣ Nat.sqfreeCore nB ∧ ¬ q ∣ Nat.sqfreeCore nA := by
  obtain ⟨nB', nA', hnB', hnA', _, _, _, ⟨x, y, hxy⟩, ⟨u, v, huv⟩⟩ := hex
  obtain rfl : nB = nB' := Nat.cast_injective (hnB.symm.trans hnB')
  obtain rfl : nA = nA' := Nat.cast_injective (hnA.symm.trans hnA')
  exact ⟨not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq hxy hq hq4,
    not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq huv hq hq4⟩

private lemma not_prime_dvd_squarefreePart_right_of_exists {ℓ : ℕ} {pB pA : ℝ} {nB : ℕ}
    (hex : ∃ nB' nA' : ℕ, pB = (nB' : ℝ) ∧ pA = (nA' : ℝ) ∧ nA' = 2 * ℓ + 2 - nB' ∧
      nA' + nB' = 2 * ℓ + 2 ∧ nB' % 8 = 2 ∧
      (∃ x y : ℕ, nB' = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA' = u ^ 2 + v ^ 2))
    (hnB : pB = (nB : ℝ)) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ (nB : ℚ).squarefreePart := by
  obtain ⟨nB', _, hnB', _, _, _, hmod8, ⟨x, y, hxy⟩, _⟩ := hex
  obtain rfl : nB = nB' := Nat.cast_injective (hnB.symm.trans hnB')
  exact not_prime_mod_four_eq_three_dvd_squarefreePart_of_eq_sq_add_sq (by omega) hxy hq hq4

private lemma not_prime_dvd_squarefreePart_left_of_exists {ℓ : ℕ} {pB pA : ℝ} {nA : ℕ}
    (hex : ∃ nB' nA' : ℕ, pB = (nB' : ℝ) ∧ pA = (nA' : ℝ) ∧ nA' = 2 * ℓ + 2 - nB' ∧
      nA' + nB' = 2 * ℓ + 2 ∧ nB' % 8 = 2 ∧
      (∃ x y : ℕ, nB' = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA' = u ^ 2 + v ^ 2))
    (hnA : pA = (nA : ℝ)) (hnA_ne : nA ≠ 0) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ (nA : ℚ).squarefreePart := by
  obtain ⟨_, nA', _, hnA', _, _, _, _, ⟨u, v, huv⟩⟩ := hex
  obtain rfl : nA = nA' := Nat.cast_injective (hnA.symm.trans hnA')
  exact not_prime_mod_four_eq_three_dvd_squarefreePart_of_eq_sq_add_sq hnA_ne huv hq hq4

private lemma exists_psd_compress_sqfreeCore_of {ℓ : ℕ} {pB pA : ℝ}
    (hex : ∃ nB nA : ℕ, pB = (nB : ℝ) ∧ pA = (nA : ℝ) ∧ nA = 2 * ℓ + 2 - nB ∧
      nA + nB = 2 * ℓ + 2 ∧ nB % 8 = 2 ∧
      (∃ x y : ℕ, nB = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA = u ^ 2 + v ^ 2)) :
    ∃ nB nA : ℕ, pB = (nB : ℝ) ∧ pA = (nA : ℝ) ∧ nA = 2 * ℓ + 2 - nB ∧ nB % 8 = 2 ∧
      (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ q ∣ Nat.sqfreeCore nB ∧ ¬ q ∣ Nat.sqfreeCore nA) := by
  obtain ⟨nB, nA, hnB, hnA, hsub, _, hmod8, ⟨x, y, hxy⟩, ⟨u, v, huv⟩⟩ := hex
  exact ⟨nB, nA, hnB, hnA, hsub, hmod8, fun q hq hq4 ↦
    ⟨not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq hxy hq hq4,
     not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq huv hq hq4⟩⟩

/-- For a quaternary Legendre pair of even length `2 ∣ ℓ` with `∑ B = 1 + i`, no prime
`q ≡ 3 (mod 4)` divides `Nat.sqfreeCore nB` or `Nat.sqfreeCore nA` where `PSD(B_2, 1) = nB` and
`PSD(A_2, 1) = nA`. -/
theorem not_prime_mod_four_eq_three_dvd_sqfreeCore_compress_two {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h2 : 2 ∣ ℓ)
    {nB nA : ℕ} (hnB : psd (compress h2 B) 1 = (nB : ℝ))
    (hnA : psd (compress h2 A) 1 = (nA : ℝ)) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ q ∣ Nat.sqfreeCore nB ∧ ¬ q ∣ Nat.sqfreeCore nA :=
  not_prime_dvd_sqfreeCore_of_exists (psd_compress_two_eq_natCast hA hB hAB hsumB h2)
    hnB hnA hq hq4

/-- `Rat.squarefreePart` obstruction for `nB = PSD(B_2, 1)` when `2 ∣ ℓ` (no `nB ≠ 0` hypothesis
is needed since `nB % 8 = 2`). -/
theorem not_prime_mod_four_eq_three_dvd_squarefreePart_compress_two_right {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h2 : 2 ∣ ℓ)
    {nB : ℕ} (hnB : psd (compress h2 B) 1 = (nB : ℝ)) {q : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ (nB : ℚ).squarefreePart :=
  not_prime_dvd_squarefreePart_right_of_exists
    (psd_compress_two_eq_natCast hA hB hAB hsumB h2) hnB hq hq4

/-- `Rat.squarefreePart` obstruction for nonzero `nA = PSD(A_2, 1)` when `2 ∣ ℓ`. -/
theorem not_prime_mod_four_eq_three_dvd_squarefreePart_compress_two_left {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h2 : 2 ∣ ℓ)
    {nA : ℕ} (hnA : psd (compress h2 A) 1 = (nA : ℝ)) (hnA_ne : nA ≠ 0) {q : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ (nA : ℚ).squarefreePart :=
  not_prime_dvd_squarefreePart_left_of_exists
    (psd_compress_two_eq_natCast hA hB hAB hsumB h2) hnA hnA_ne hq hq4

/-- Existential form of the `2 ∣ ℓ` compression criterion combining integrality, modulo `8`
congruence, and square-free core divisibility exclusions. -/
theorem exists_psd_compress_two_sqfreeCore {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B)
    (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h2 : 2 ∣ ℓ) :
    ∃ nB nA : ℕ, psd (compress h2 B) 1 = (nB : ℝ) ∧ psd (compress h2 A) 1 = (nA : ℝ) ∧
      nA = 2 * ℓ + 2 - nB ∧ nB % 8 = 2 ∧
      (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ q ∣ Nat.sqfreeCore nB ∧ ¬ q ∣ Nat.sqfreeCore nA) :=
  exists_psd_compress_sqfreeCore_of (psd_compress_two_eq_natCast hA hB hAB hsumB h2)

/-- For a quaternary Legendre pair of length `4 ∣ ℓ` with `∑ B = 1 + i`, no prime `q ≡ 3 (mod 4)`
divides `Nat.sqfreeCore nB` or `Nat.sqfreeCore nA` where `PSD(B_4, 1) = nB` and
`PSD(A_4, 1) = nA`. -/
theorem not_prime_mod_four_eq_three_dvd_sqfreeCore_compress_four {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h4 : 4 ∣ ℓ)
    {nB nA : ℕ} (hnB : psd (compress h4 B) 1 = (nB : ℝ))
    (hnA : psd (compress h4 A) 1 = (nA : ℝ)) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ q ∣ Nat.sqfreeCore nB ∧ ¬ q ∣ Nat.sqfreeCore nA :=
  not_prime_dvd_sqfreeCore_of_exists (psd_compress_four_eq_natCast hA hB hAB hsumB h4)
    hnB hnA hq hq4

/-- `Rat.squarefreePart` obstruction for `nB = PSD(B_4, 1)` when `4 ∣ ℓ` (no `nB ≠ 0` hypothesis
is needed since `nB % 8 = 2`). -/
theorem not_prime_mod_four_eq_three_dvd_squarefreePart_compress_four_right {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h4 : 4 ∣ ℓ)
    {nB : ℕ} (hnB : psd (compress h4 B) 1 = (nB : ℝ)) {q : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ (nB : ℚ).squarefreePart :=
  not_prime_dvd_squarefreePart_right_of_exists
    (psd_compress_four_eq_natCast hA hB hAB hsumB h4) hnB hq hq4

/-- `Rat.squarefreePart` obstruction for nonzero `nA = PSD(A_4, 1)` when `4 ∣ ℓ`. -/
theorem not_prime_mod_four_eq_three_dvd_squarefreePart_compress_four_left {ℓ : ℕ} [NeZero ℓ]
    {A B : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hAB : IsLegendrePair A B) (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h4 : 4 ∣ ℓ)
    {nA : ℕ} (hnA : psd (compress h4 A) 1 = (nA : ℝ)) (hnA_ne : nA ≠ 0) {q : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) :
    ¬ (q : ℤ) ∣ (nA : ℚ).squarefreePart :=
  not_prime_dvd_squarefreePart_left_of_exists
    (psd_compress_four_eq_natCast hA hB hAB hsumB h4) hnA hnA_ne hq hq4

/-- Existential form of the `4 ∣ ℓ` compression criterion combining integrality, modulo `8`
congruence, and square-free core divisibility exclusions. -/
theorem exists_psd_compress_four_sqfreeCore {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B)
    (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h4 : 4 ∣ ℓ) :
    ∃ nB nA : ℕ, psd (compress h4 B) 1 = (nB : ℝ) ∧ psd (compress h4 A) 1 = (nA : ℝ) ∧
      nA = 2 * ℓ + 2 - nB ∧ nB % 8 = 2 ∧
      (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ q ∣ Nat.sqfreeCore nB ∧ ¬ q ∣ Nat.sqfreeCore nA) :=
  exists_psd_compress_sqfreeCore_of (psd_compress_four_eq_natCast hA hB hAB hsumB h4)

end CompressionCriteria

end Papers.arxiv_2212_10953
