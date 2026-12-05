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

public import Papers.arxiv_2212_10953.Defs

/-!
# Wiener–Khinchin Identities, PSD Criterion, Balance Lemma 1, and Hadamard Order Parity

Formalization of the Fourier-analytic and balance properties from Sections 1–3 of
Ilias S. Kotsireas and Arne Winterhof, *Quaternary Legendre Pairs* (`arXiv:2212.10953`):
Wiener–Khinchin identities relating power spectral density `psd` and periodic autocorrelation
`paf`, Fourier inversion and the converse PSD characterization of Legendre pairs, the
constant-PSD law and PSD search criterion, the binary even-length obstruction, Lemma 1 on the
entry sums of quaternary Legendre pairs, odd and even balance normalizations (including the
complex-conjugation normalization step `IsLegendrePair.star_balanced_of_sub_I`), and the even-order
theorem for nontrivial quaternary Hadamard matrices.
-/

public section

namespace Papers.arxiv_2212_10953

open ZMod
open scoped BigOperators ComplexConjugate

/-! ### Wiener–Khinchin Identities and Fourier Inversion -/

section WienerKhinchin

variable {ℓ : ℕ} [NeZero ℓ]

private lemma sum_stdAddChar_mul_eq_zero {d : ZMod ℓ} (hd : d ≠ 0) :
    ∑ s : ZMod ℓ, stdAddChar (d * s) = 0 := by
  have h0 := AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar ℓ hd)
  simpa [AddChar.mulShift_apply, mul_comm] using h0

private lemma sum_stdAddChar_neg_mul_eq_zero {s : ZMod ℓ} (hs : s ≠ 0) :
    ∑ j : ZMod ℓ, stdAddChar (-(j * s)) = 0 := by
  have h0 := AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar ℓ (neg_ne_zero.mpr hs))
  simpa [AddChar.mulShift_apply, mul_comm, neg_mul] using h0

/-- Wiener–Khinchin identity expressing `psd A s` as the negative-character Fourier transform
of `paf A`. -/
theorem psd_eq_sum_paf (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    (psd A s : ℂ) = ∑ j : ZMod ℓ, paf A j * stdAddChar (-(j * s)) := by
  have hnorm : (psd A s : ℂ) = dftPos A s * star (dftPos A s) := by
    rw [psd_def]
    simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (dftPos A s)).symm
  rw [hnorm, dftPos_def, star_sum, Finset.sum_mul]
  have hterm (j : ZMod ℓ) :
      A j * stdAddChar (j * s) * ∑ k : ZMod ℓ, star (A k * stdAddChar (k * s)) =
        ∑ d : ZMod ℓ, A j * star (A (j + d)) * stdAddChar (-(d * s)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft j).symm _ _ fun k ↦ ?_
    simp only [star_mul', star_stdAddChar]
    have hsub : k = j + (k - j) := (add_sub_cancel j k).symm
    have hchar : stdAddChar (j * s) * stdAddChar (-(k * s)) = stdAddChar (-((k - j) * s)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    have hsub' : (Equiv.addLeft j).symm k = k - j := neg_add_eq_sub j k
    calc
      A j * stdAddChar (j * s) * (star (A k) * stdAddChar (-(k * s)))
          = A j * star (A k) * (stdAddChar (j * s) * stdAddChar (-(k * s))) := by ring
      _ = A j * star (A (j + (k - j))) * stdAddChar (-((k - j) * s)) := by
        rw [hchar]; nth_rw 1 [hsub]
      _ = A j * star (A (j + (Equiv.addLeft j).symm k)) *
            stdAddChar (-((Equiv.addLeft j).symm k * s)) := by rw [hsub']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [paf_def, Finset.sum_mul]

/-- Conjugate Wiener–Khinchin identity expressing `psd A s` as the positive-character Fourier
transform of `star (paf A ·)`. -/
theorem psd_eq_sum_star_paf (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    (psd A s : ℂ) = ∑ j : ZMod ℓ, star (paf A j) * stdAddChar (j * s) := by
  have h := congrArg star (psd_eq_sum_paf A s)
  simpa [star_sum, star_mul', star_stdAddChar] using h

/-- Fourier inversion recovering `paf A j` from the power spectral density `psd A`. -/
theorem paf_eq_inv_card_mul_sum_psd (A : ZMod ℓ → ℂ) (j : ZMod ℓ) :
    paf A j = ((ℓ : ℂ)⁻¹) * ∑ s : ZMod ℓ, (psd A s : ℂ) * stdAddChar (j * s) := by
  have hsum :
      ∑ s : ZMod ℓ, (psd A s : ℂ) * stdAddChar (j * s) = (ℓ : ℂ) * paf A j := by
    simp_rw [psd_eq_sum_paf, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (k : ZMod ℓ) :
        ∑ s : ZMod ℓ, paf A k * stdAddChar (-(k * s)) * stdAddChar (j * s) =
          paf A k * ∑ s : ZMod ℓ, stdAddChar ((j - k) * s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hself : paf A j * ∑ s : ZMod ℓ, stdAddChar ((j - j) * s) = (ℓ : ℂ) * paf A j := by
      simp [ZMod.card, mul_comm]
    have hrest :
        ∑ k ∈ Finset.univ.erase j, paf A k * ∑ s : ZMod ℓ, stdAddChar ((j - k) * s) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j - k ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hk).symm
      rw [sum_stdAddChar_mul_eq_zero hne, mul_zero]
    rw [hself, hrest, add_zero]
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [hsum, inv_mul_cancel_left₀ hℓ]

end WienerKhinchin

/-! ### Constant-PSD Law, Converse Equivalence, and PSD Criterion -/

section PsdCriterion

variable {ℓ : ℕ} [NeZero ℓ]

omit [NeZero ℓ] in
private lemma natCast_ne_zero_of_pos_lt {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < ℓ) :
    (s : ZMod ℓ) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [val_natCast_of_lt hs2, val_zero] at hv
  omega

/-- Constant-PSD identity for unit-modulus Legendre pairs at every nonzero frequency `s ≠ 0`:
`psd A s + psd B s = 2 * ℓ + 2`. -/
theorem IsLegendrePair.psd_add_psd_eq {A B : ZMod ℓ → ℂ} (hAB : IsLegendrePair A B)
    (hA : ∀ j : ZMod ℓ, ‖A j‖ = 1) (hB : ∀ j : ZMod ℓ, ‖B j‖ = 1)
    {s : ZMod ℓ} (hs : s ≠ 0) : psd A s + psd B s = 2 * (ℓ : ℝ) + 2 := by
  have hall := (isLegendrePair_iff_forall_ne_zero A B).mp hAB
  have hcplx : ((psd A s + psd B s : ℝ) : ℂ) = ((2 * (ℓ : ℝ) + 2 : ℝ) : ℂ) := by
    push_cast
    rw [psd_eq_sum_paf, psd_eq_sum_paf, ← Finset.sum_add_distrib]
    simp_rw [← add_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod ℓ))]
    have hzero : (paf A 0 + paf B 0) * stdAddChar (-(0 * s)) = 2 * (ℓ : ℂ) := by
      rw [paf_zero_of_norm_eq_one hA, paf_zero_of_norm_eq_one hB, zero_mul, neg_zero,
        AddChar.map_zero_eq_one, mul_one]
      ring
    have hrest :
        ∑ j ∈ Finset.univ.erase (0 : ZMod ℓ), (paf A j + paf B j) * stdAddChar (-(j * s)) = 2 := by
      have hcongr :
          ∑ j ∈ Finset.univ.erase (0 : ZMod ℓ), (paf A j + paf B j) * stdAddChar (-(j * s)) =
            ∑ j ∈ Finset.univ.erase (0 : ZMod ℓ), (-2 : ℂ) * stdAddChar (-(j * s)) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hall j (Finset.ne_of_mem_erase hj)]
      have herase :
          ∑ j ∈ Finset.univ.erase (0 : ZMod ℓ), stdAddChar (-(j * s)) = -1 := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : ZMod ℓ ↦ stdAddChar (-(j * s))) (Finset.mem_univ (0 : ZMod ℓ))
        rw [zero_mul, neg_zero, AddChar.map_zero_eq_one,
          sum_stdAddChar_neg_mul_eq_zero hs] at hsplit
        exact eq_neg_of_add_eq_zero_right hsplit
      rw [hcongr, ← Finset.mul_sum, herase]
      ring
    rw [hzero, hrest]
  exact Complex.ofReal_injective hcplx

/-- Constant-PSD identity at natural-number frequencies `s ∈ [1, ⌊ℓ / 2⌋]`. -/
theorem IsLegendrePair.psd_add_psd_eq_natCast {A B : ZMod ℓ → ℂ} (hAB : IsLegendrePair A B)
    (hA : ∀ j : ZMod ℓ, ‖A j‖ = 1) (hB : ∀ j : ZMod ℓ, ‖B j‖ = 1)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (ℓ / 2)) :
    psd A (s : ZMod ℓ) + psd B (s : ZMod ℓ) = 2 * (ℓ : ℝ) + 2 := by
  rw [Finset.mem_Icc] at hs
  have hpos : 0 < ℓ := NeZero.pos ℓ
  exact hAB.psd_add_psd_eq hA hB (natCast_ne_zero_of_pos_lt hs.1 (by omega))

/-- Converse Fourier-inversion equivalence: a pair of unit-modulus sequences `(A, B)` is a
Legendre pair if and only if `psd A s + psd B s = 2 * ℓ + 2` for all nonzero frequencies
`s ≠ 0`. -/
theorem isLegendrePair_iff_psd_add_psd_eq {A B : ZMod ℓ → ℂ}
    (hA : ∀ j : ZMod ℓ, ‖A j‖ = 1) (hB : ∀ j : ZMod ℓ, ‖B j‖ = 1) :
    IsLegendrePair A B ↔ ∀ s : ZMod ℓ, s ≠ 0 → psd A s + psd B s = 2 * (ℓ : ℝ) + 2 := by
  constructor
  · intro hAB s hs
    exact hAB.psd_add_psd_eq hA hB hs
  · intro hpsd
    rw [isLegendrePair_iff_forall_ne_zero]
    have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
    have hinv (j : ZMod ℓ) :
        paf A j + paf B j =
          ((ℓ : ℂ)⁻¹) * ∑ s : ZMod ℓ,
            (((psd A s + psd B s : ℝ) : ℂ) * stdAddChar (j * s)) := by
      rw [paf_eq_inv_card_mul_sum_psd A j, paf_eq_inv_card_mul_sum_psd B j, ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      push_cast
      ring
    have hsum_erase (j : ZMod ℓ) :
        ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ),
            (((psd A s + psd B s : ℝ) : ℂ) * stdAddChar (j * s)) =
          (2 * (ℓ : ℂ) + 2) * ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ), stdAddChar (j * s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcast : ((psd A s + psd B s : ℝ) : ℂ) = 2 * (ℓ : ℂ) + 2 := by
        exact_mod_cast hpsd s (Finset.ne_of_mem_erase hs)
      rw [hcast]
    have hzero_psd : ((psd A 0 + psd B 0 : ℝ) : ℂ) = 2 := by
      have h0 := hinv 0
      rw [paf_zero_of_norm_eq_one hA, paf_zero_of_norm_eq_one hB,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod ℓ)),
        hsum_erase 0] at h0
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod ℓ)), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, Nat.cast_sub (NeZero.pos ℓ), Nat.cast_one] at h0
      have hmul := congrArg (fun z : ℂ ↦ (ℓ : ℂ) * z) h0
      rw [← mul_assoc, mul_inv_cancel₀ hℓ, one_mul] at hmul
      linear_combination -hmul
    intro j hj
    have hj_eq := hinv j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod ℓ)), hsum_erase j] at hj_eq
    have herase : ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ), stdAddChar (j * s) = -1 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun s : ZMod ℓ ↦ stdAddChar (j * s)) (Finset.mem_univ (0 : ZMod ℓ))
      rw [mul_zero, AddChar.map_zero_eq_one, sum_stdAddChar_mul_eq_zero hj] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit
    rw [mul_zero, AddChar.map_zero_eq_one, mul_one, hzero_psd, herase] at hj_eq
    have hsimp : (2 : ℂ) + (2 * (ℓ : ℂ) + 2) * (-1) = (-2 : ℂ) * (ℓ : ℂ) := by ring
    rw [hj_eq, hsimp, mul_comm (-2 : ℂ) (ℓ : ℂ), inv_mul_cancel_left₀ hℓ]

/-- PSD search criterion (`psd B s ≤ 2 * ℓ + 2`) for unit-modulus Legendre pairs at lags
`s ∈ [1, ⌊ℓ / 2⌋]`. -/
theorem IsLegendrePair.psd_le {A B : ZMod ℓ → ℂ} (hAB : IsLegendrePair A B)
    (hA : ∀ j : ZMod ℓ, ‖A j‖ = 1) (hB : ∀ j : ZMod ℓ, ‖B j‖ = 1)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 (ℓ / 2)) :
    psd B (s : ZMod ℓ) ≤ 2 * (ℓ : ℝ) + 2 := by
  have heq := hAB.psd_add_psd_eq_natCast hA hB hs
  linarith [psd_nonneg A (s : ZMod ℓ)]

end PsdCriterion

/-! ### Balance Properties, Binary Obstruction, and Normalizations -/

section Balance

variable {ℓ : ℕ} [NeZero ℓ]

private lemma norm_eq_one_of_quat {z : ℂ}
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) : ‖z‖ = 1 := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma mul_star_self_of_quat {z : ℂ}
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) : z * star z = 1 := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma star_mem_quat {z : ℂ}
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) :
    star z = -1 ∨ star z = 1 ∨ star z = -Complex.I ∨ star z = Complex.I := by
  rcases hz with rfl | rfl | rfl | rfl <;> simp

private lemma exists_gaussianInt_of_quat {z : ℂ}
    (hz : z = -1 ∨ z = 1 ∨ z = -Complex.I ∨ z = Complex.I) :
    ∃ g : GaussianInt, z = (g : ℂ) ∧ IsUnit g ∧ (g.re + g.im : ZMod 2) = 1 := by
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨-1, by simp, isUnit_iff_exists_inv.mpr ⟨-1, by simp⟩, by decide⟩
  · exact ⟨1, by simp, isUnit_one, by decide⟩
  · exact ⟨⟨0, -1⟩, by simp [GaussianInt.toComplex_def'],
      isUnit_iff_exists_inv.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩, by decide⟩
  · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def'],
      isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, by ext <;> simp⟩, by decide⟩

omit [NeZero ℓ] in
private lemma sum_quat_gaussianInt_mod_two {ι : Type*} [Fintype ι] (f : ι → ℂ)
    (hf : ∀ j, f j = -1 ∨ f j = 1 ∨ f j = -Complex.I ∨ f j = Complex.I) :
    ∃ α : GaussianInt, ∑ j : ι, f j = (α : ℂ) ∧
      ((α.re + α.im : ℤ) : ZMod 2) = (Fintype.card ι : ZMod 2) := by
  have hstep := fun j ↦ exists_gaussianInt_of_quat (hf j)
  let g : ι → GaussianInt := fun j ↦ (hstep j).choose
  let reHom : GaussianInt →+ ℤ :=
    { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let imHom : GaussianInt →+ ℤ :=
    { toFun := Zsqrtd.im, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine ⟨∑ j : ι, g j, ?_, ?_⟩
  · calc
      ∑ j : ι, f j = ∑ j : ι, (g j : ℂ) := Finset.sum_congr rfl fun j _ ↦ (hstep j).choose_spec.1
      _ = ((∑ j : ι, g j : GaussianInt) : ℂ) := by rw [map_sum]
  · change ((reHom (∑ j : ι, g j) + imHom (∑ j : ι, g j) : ℤ) : ZMod 2) =
      (Fintype.card ι : ZMod 2)
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_congr rfl fun j _ ↦
        (show ((reHom (g j) : ZMod 2) + (imHom (g j) : ZMod 2)) = 1 by
          change ((g j).re : ZMod 2) + ((g j).im : ZMod 2) = 1
          simpa using (hstep j).choose_spec.2.2),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Sum-of-squared-sums identity `‖∑ j, A j‖ ^ 2 + ‖∑ j, B j‖ ^ 2 = 2` for unit-modulus
Legendre pairs. -/
theorem IsLegendrePair.norm_sq_sum_add_eq {A B : ZMod ℓ → ℂ} (hAB : IsLegendrePair A B)
    (hA : ∀ j : ZMod ℓ, ‖A j‖ = 1) (hB : ∀ j : ZMod ℓ, ‖B j‖ = 1) :
    ‖∑ j : ZMod ℓ, A j‖ ^ 2 + ‖∑ j : ZMod ℓ, B j‖ ^ 2 = 2 := by
  have hall := (isLegendrePair_iff_forall_ne_zero A B).mp hAB
  have hcplx :
      ((‖∑ j : ZMod ℓ, A j‖ ^ 2 + ‖∑ j : ZMod ℓ, B j‖ ^ 2 : ℝ) : ℂ) = (2 : ℂ) := by
    push_cast
    rw [← sum_paf_eq_norm_sq_sum, ← sum_paf_eq_norm_sq_sum, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod ℓ))]
    have hrest :
        ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ), (paf A s + paf B s) = ((ℓ : ℂ) - 1) * (-2) := by
      have hcongr :
          ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ), (paf A s + paf B s) =
            ∑ _s ∈ Finset.univ.erase (0 : ZMod ℓ), (-2 : ℂ) :=
        Finset.sum_congr rfl fun s hs ↦ hall s (Finset.ne_of_mem_erase hs)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod ℓ)),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos ℓ), Nat.cast_one]
    rw [paf_zero_of_norm_eq_one hA, paf_zero_of_norm_eq_one hB, hrest]
    ring
  exact Complex.ofReal_injective hcplx

private lemma binary_sum_even_mul {A : ZMod ℓ → ℂ} (hA : IsBinarySeq A) (hℓ : Even ℓ) :
    ∃ m : ℤ, ∑ j : ZMod ℓ, A j = ((2 * m : ℤ) : ℂ) := by
  have hstep : ∀ j : ZMod ℓ, ∃ z : ℤ, A j = (z : ℂ) ∧ (z : ZMod 2) = 1 := fun j ↦
    (hA j).elim (fun h ↦ ⟨1, by simp [h], rfl⟩) (fun h ↦ ⟨-1, by simp [h], rfl⟩)
  let g : ZMod ℓ → ℤ := fun j ↦ (hstep j).choose
  have hmod2 : ((∑ j : ZMod ℓ, g j : ℤ) : ZMod 2) = 0 := by
    push_cast
    rw [Finset.sum_congr rfl fun j _ ↦ (hstep j).choose_spec.2, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact hℓ.natCast_zmod_two
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ j : ZMod ℓ, g j) 2).mp hmod2
  refine ⟨m, ?_⟩
  calc
    ∑ j : ZMod ℓ, A j = ∑ j : ZMod ℓ, (g j : ℂ) :=
      Finset.sum_congr rfl fun j _ ↦ (hstep j).choose_spec.1
    _ = ((∑ j : ZMod ℓ, g j : ℤ) : ℂ) := by push_cast; rfl
    _ = ((2 * m : ℤ) : ℂ) := by rw [hm]; push_cast; rfl

/-- There is no binary Legendre pair of even positive length. -/
theorem not_isLegendrePair_of_isBinarySeq_of_even {A B : ZMod ℓ → ℂ}
    (hℓ : Even ℓ) (hA : IsBinarySeq A) (hB : IsBinarySeq B) : ¬ IsLegendrePair A B := by
  intro hAB
  obtain ⟨m, hm⟩ := binary_sum_even_mul hA hℓ
  obtain ⟨n, hn⟩ := binary_sum_even_mul hB hℓ
  have hsq := hAB.norm_sq_sum_add_eq
    (isQuaternarySeq_of_isBinarySeq hA).norm_eq_one
    (isQuaternarySeq_of_isBinarySeq hB).norm_eq_one
  rw [hm, hn] at hsq
  have hint : (4 : ℤ) * (m ^ 2 + n ^ 2) = 2 := by
    have hnorm : ∀ k : ℤ, ‖((2 * k : ℤ) : ℂ)‖ ^ 2 = 4 * (k : ℝ) ^ 2 := fun k ↦ by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast; ring
    have hreal : ((4 * (m ^ 2 + n ^ 2) : ℤ) : ℝ) = (2 : ℝ) := by
      push_cast; linarith [hnorm m, hnorm n]
    exact Int.cast_injective hreal
  omega

/-- No binary Legendre pair of even positive length exists. -/
theorem not_isBinaryLegendrePair_of_even {A B : ZMod ℓ → ℂ} (hℓ : Even ℓ) :
    ¬ IsBinaryLegendrePair A B := fun h ↦
  not_isLegendrePair_of_isBinarySeq_of_even hℓ h.1 h.2.1 h.2.2

private lemma norm_sq_gaussianInt_eq (α : GaussianInt) :
    ‖(α : ℂ)‖ ^ 2 = ((α.re ^ 2 + α.im ^ 2 : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, GaussianInt.toComplex_def₂]
  push_cast; ring

private lemma int_sq_eq_one_iff {x : ℤ} : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp (show (x - 1) * (x + 1) = 0 by linarith) with h1 | h1 <;>
      [left; right] <;> omega
  · rintro (rfl | rfl) <;> norm_num

private lemma gaussianInt_sq_add_sq_eq_one {α : GaussianInt} (h : α.re ^ 2 + α.im ^ 2 = 1) :
    (α : ℂ) ∈ ({-1, 1, -Complex.I, Complex.I} : Set ℂ) := by
  have habs : |α.re| ≤ 1 := by
    by_contra hgt; have : 2 ≤ |α.re| := by omega
    nlinarith [sq_abs α.re, sq_nonneg α.im]
  have hre_bnd := abs_le.mp habs
  rcases (by omega : α.re = 0 ∨ α.re = 1 ∨ α.re = -1) with hr | hr | hr
  · rcases (int_sq_eq_one_iff (x := α.im)).mp (by rw [hr] at h; linarith) with hi | hi <;>
      simp [GaussianInt.toComplex_def, hr, hi]
  · have hi : α.im = 0 := by nlinarith
    simp [GaussianInt.toComplex_def, hr, hi]
  · have hi : α.im = 0 := by nlinarith
    simp [GaussianInt.toComplex_def, hr, hi]

private lemma gaussianInt_sq_add_sq_eq_two {α : GaussianInt} (h : α.re ^ 2 + α.im ^ 2 = 2) :
    (α : ℂ) = 1 + Complex.I ∨ (α : ℂ) = 1 - Complex.I ∨
      (α : ℂ) = -1 + Complex.I ∨ (α : ℂ) = -1 - Complex.I := by
  have h0 : α.re ≠ 0 := fun hz ↦ by
    have him2 : α.im ^ 2 = 2 := by rw [hz] at h; linarith
    rcases le_or_gt |α.im| 1 with h1 | h2
    · have := abs_le.mp h1; nlinarith
    · have : 2 ≤ |α.im| := by omega
      nlinarith [sq_abs α.im]
  have habs : |α.re| ≤ 1 := by
    by_contra hgt; have : 2 ≤ |α.re| := by omega
    nlinarith [sq_abs α.re, sq_nonneg α.im]
  have hre_bnd := abs_le.mp habs
  rcases (by omega : α.re = 1 ∨ α.re = -1) with hr | hr <;>
    rcases (int_sq_eq_one_iff (x := α.im)).mp (by rw [hr] at h; linarith) with hi | hi <;>
    simp [GaussianInt.toComplex_def, hr, hi, sub_eq_add_neg]

private lemma int_sq_add_sq_pos {a b : ℤ} (hne : a + b ≠ 0) : 1 ≤ a ^ 2 + b ^ 2 := by
  by_contra hlt
  have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact hne (by omega)

/-- For odd length `ℓ`, the entry sums of a quaternary Legendre pair both lie in
`{-1, 1, -i, i}`. -/
theorem IsLegendrePair.sum_mem_quaternary_of_odd {A B : ZMod ℓ → ℂ}
    (hAB : IsLegendrePair A B) (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hℓ : Odd ℓ) :
    (∑ j : ZMod ℓ, A j) ∈ ({-1, 1, -Complex.I, Complex.I} : Set ℂ) ∧
      (∑ j : ZMod ℓ, B j) ∈ ({-1, 1, -Complex.I, Complex.I} : Set ℂ) := by
  obtain ⟨α, hα_eq, hα_mod⟩ := sum_quat_gaussianInt_mod_two A ((isQuaternarySeq_iff A).mp hA)
  obtain ⟨β, hβ_eq, hβ_mod⟩ := sum_quat_gaussianInt_mod_two B ((isQuaternarySeq_iff B).mp hB)
  have hodd : (ℓ : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hℓ; have h2 : (2 : ZMod 2) = 0 := rfl
    push_cast; rw [h2, zero_mul, zero_add]
  rw [ZMod.card] at hα_mod hβ_mod
  have hα_pos : 1 ≤ α.re ^ 2 + α.im ^ 2 := int_sq_add_sq_pos fun h0 ↦ by
    rw [h0, Int.cast_zero] at hα_mod; exact zero_ne_one (hα_mod.trans hodd)
  have hβ_pos : 1 ≤ β.re ^ 2 + β.im ^ 2 := int_sq_add_sq_pos fun h0 ↦ by
    rw [h0, Int.cast_zero] at hβ_mod; exact zero_ne_one (hβ_mod.trans hodd)
  have hsq := hAB.norm_sq_sum_add_eq hA.norm_eq_one hB.norm_eq_one
  rw [hα_eq, hβ_eq, norm_sq_gaussianInt_eq, norm_sq_gaussianInt_eq, ← Int.cast_add] at hsq
  have hint : α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2) = 2 := by exact_mod_cast hsq
  rw [hα_eq, hβ_eq]
  exact ⟨gaussianInt_sq_add_sq_eq_one (by omega), gaussianInt_sq_add_sq_eq_one (by omega)⟩

private lemma two_dvd_sq_add_sq_of_even_sum {a b : ℤ} (h : ((a + b : ℤ) : ZMod 2) = 0) :
    2 ∣ a ^ 2 + b ^ 2 := by
  have hdvd : (2 : ℤ) ∣ a + b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  have hconsec (x : ℤ) : (2 : ℤ) ∣ x * (x - 1) := by
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (x - 1), by rw [hk]; ring⟩
    · exact ⟨x * k, by rw [hk]; ring⟩
  have hdiff : (a ^ 2 + b ^ 2) - (a + b) = a * (a - 1) + b * (b - 1) := by ring
  have hdvd_diff := dvd_add (hconsec a) (hconsec b)
  rw [← hdiff] at hdvd_diff
  exact (dvd_sub_left hdvd).mp hdvd_diff

/-- For even length `ℓ`, the unordered pair `{∑ j, A j, ∑ j, B j}` of entry sums of a
quaternary Legendre pair is `{0, 1 + i}`, `{0, 1 - i}`, `{0, -1 + i}`, or `{0, -1 - i}`. -/
theorem IsLegendrePair.sum_cases_of_even {A B : ZMod ℓ → ℂ}
    (hAB : IsLegendrePair A B) (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hℓ : Even ℓ) :
    ({∑ j : ZMod ℓ, A j, ∑ j : ZMod ℓ, B j} : Set ℂ) ∈
      ({({0, 1 + Complex.I} : Set ℂ), {0, 1 - Complex.I},
        {0, -1 + Complex.I}, {0, -1 - Complex.I}} : Set (Set ℂ)) := by
  obtain ⟨α, hα_eq, hα_mod⟩ := sum_quat_gaussianInt_mod_two A ((isQuaternarySeq_iff A).mp hA)
  obtain ⟨β, hβ_eq, hβ_mod⟩ := sum_quat_gaussianInt_mod_two B ((isQuaternarySeq_iff B).mp hB)
  rw [ZMod.card, hℓ.natCast_zmod_two] at hα_mod hβ_mod
  obtain ⟨k, hk⟩ := two_dvd_sq_add_sq_of_even_sum hα_mod
  obtain ⟨m, hm⟩ := two_dvd_sq_add_sq_of_even_sum hβ_mod
  have hsq := hAB.norm_sq_sum_add_eq hA.norm_eq_one hB.norm_eq_one
  rw [hα_eq, hβ_eq, norm_sq_gaussianInt_eq, norm_sq_gaussianInt_eq, ← Int.cast_add] at hsq
  have hint : α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2) = 2 := by exact_mod_cast hsq
  have hα_nonneg : 0 ≤ α.re ^ 2 + α.im ^ 2 := by positivity
  have hβ_nonneg : 0 ≤ β.re ^ 2 + β.im ^ 2 := by positivity
  have hkm : (k = 0 ∧ m = 1) ∨ (k = 1 ∧ m = 0) := by omega
  rw [hα_eq, hβ_eq]
  rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hα0 : (α : ℂ) = 0 := by
      have hr : α.re = 0 := by nlinarith
      have hi : α.im = 0 := by nlinarith
      simp [GaussianInt.toComplex_def, hr, hi]
    rw [hα0]
    rcases gaussianInt_sq_add_sq_eq_two (show β.re ^ 2 + β.im ^ 2 = 2 by omega) with
      h | h | h | h <;> simp [h]
  · have hβ0 : (β : ℂ) = 0 := by
      have hr : β.re = 0 := by nlinarith
      have hi : β.im = 0 := by nlinarith
      simp [GaussianInt.toComplex_def, hr, hi]
    rw [hβ0, Set.pair_comm]
    rcases gaussianInt_sq_add_sq_eq_two (show α.re ^ 2 + α.im ^ 2 = 2 by omega) with
      h | h | h | h <;> simp [h, Set.pair_comm]

/-- Combined balance characterization for the entry sums of a quaternary Legendre pair `(A, B)`:
`‖∑ j, A j‖ ^ 2 + ‖∑ j, B j‖ ^ 2 = 2`, both sums lie in `{-1, 1, -i, i}` when `ℓ` is odd, and
the unordered pair of sums lies in `{{0, 1 ± i}, {0, -1 ± i}}` when `ℓ` is even. -/
theorem lemma_one {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B) :
    ‖∑ j : ZMod ℓ, A j‖ ^ 2 + ‖∑ j : ZMod ℓ, B j‖ ^ 2 = 2 ∧
      (Odd ℓ →
        (∑ j : ZMod ℓ, A j) ∈ ({-1, 1, -Complex.I, Complex.I} : Set ℂ) ∧
          (∑ j : ZMod ℓ, B j) ∈ ({-1, 1, -Complex.I, Complex.I} : Set ℂ)) ∧
      (Even ℓ →
        ({∑ j : ZMod ℓ, A j, ∑ j : ZMod ℓ, B j} : Set ℂ) ∈
          ({({0, 1 + Complex.I} : Set ℂ), {0, 1 - Complex.I},
            {0, -1 + Complex.I}, {0, -1 - Complex.I}} : Set (Set ℂ))) :=
  ⟨hAB.norm_sq_sum_add_eq hA.norm_eq_one hB.norm_eq_one,
   fun hℓ ↦ hAB.sum_mem_quaternary_of_odd hA hB hℓ,
   fun hℓ ↦ hAB.sum_cases_of_even hA hB hℓ⟩

/-- Every odd-length quaternary Legendre pair can be normalized (by entrywise unit scalar
multiplication) to have both entry sums equal to `1`. -/
theorem IsLegendrePair.exists_normalized_of_odd {A B : ZMod ℓ → ℂ}
    (hAB : IsLegendrePair A B) (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hℓ : Odd ℓ) :
    ∃ A' B' : ZMod ℓ → ℂ, IsQuaternarySeq A' ∧ IsQuaternarySeq B' ∧ IsLegendrePair A' B' ∧
      ∑ j : ZMod ℓ, A' j = 1 ∧ ∑ j : ZMod ℓ, B' j = 1 := by
  obtain ⟨hα, hβ⟩ := hAB.sum_mem_quaternary_of_odd hA hB hℓ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα hβ
  let α : ℂ := ∑ j : ZMod ℓ, A j
  let β : ℂ := ∑ j : ZMod ℓ, B j
  have hα_star := star_mem_quat hα
  have hβ_star := star_mem_quat hβ
  refine ⟨fun j ↦ Star.star α * A j, fun j ↦ Star.star β * B j, hA.const_mul hα_star,
    hB.const_mul hβ_star,
    (hAB.const_mul_left (norm_eq_one_of_quat hα_star)).const_mul_right
      (norm_eq_one_of_quat hβ_star), ?_, ?_⟩
  · rw [← Finset.mul_sum, mul_comm]; exact mul_star_self_of_quat hα
  · rw [← Finset.mul_sum, mul_comm]; exact mul_star_self_of_quat hβ

private lemma pair_eq_zero_pair_cases {a b z : ℂ} (hz : z ≠ 0)
    (hset : ({a, b} : Set ℂ) = {0, z}) : (a = 0 ∧ b = z) ∨ (b = 0 ∧ a = z) := by
  have h0 : (0 : ℂ) ∈ ({a, b} : Set ℂ) := by rw [hset]; simp
  have hzm : z ∈ ({a, b} : Set ℂ) := by rw [hset]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 hzm
  rcases h0 with ha0 | hb0
  · refine Or.inl ⟨ha0.symm, hzm.elim (fun h ↦ absurd (h.trans ha0.symm) hz) Eq.symm⟩
  · refine Or.inr ⟨hb0.symm, hzm.elim Eq.symm (fun h ↦ absurd (h.trans hb0.symm) hz)⟩

/-- Taking entrywise complex conjugates of a quaternary Legendre pair with entry sums `0` and
`1 - i` yields a quaternary Legendre pair with entry sums `0` and `1 + i`. -/
theorem IsLegendrePair.star_balanced_of_sub_I {A B : ZMod ℓ → ℂ} (hAB : IsLegendrePair A B)
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hsumA : ∑ j : ZMod ℓ, A j = 0) (hsumB : ∑ j : ZMod ℓ, B j = 1 - Complex.I) :
    IsQuaternarySeq (fun j ↦ Star.star (A j)) ∧ IsQuaternarySeq (fun j ↦ Star.star (B j)) ∧
      IsLegendrePair (fun j ↦ Star.star (A j)) (fun j ↦ Star.star (B j)) ∧
      ∑ j : ZMod ℓ, Star.star (A j) = 0 ∧ ∑ j : ZMod ℓ, Star.star (B j) = 1 + Complex.I := by
  refine ⟨hA.star, hB.star, hAB.star, ?_, ?_⟩
  · rw [← star_sum, hsumA, star_zero]
  · rw [← star_sum, hsumB]
    simp

/-- Every even-length quaternary Legendre pair can be normalized (by swapping and unit scalar
multiplication) to satisfy `∑ j, A' j = 0` and `∑ j, B' j = 1 + i`. -/
theorem IsLegendrePair.exists_balanced_of_even {A B : ZMod ℓ → ℂ}
    (hAB : IsLegendrePair A B) (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B)
    (hℓ : Even ℓ) :
    ∃ A' B' : ZMod ℓ → ℂ, IsQuaternarySeq A' ∧ IsQuaternarySeq B' ∧ IsLegendrePair A' B' ∧
      ∑ j : ZMod ℓ, A' j = 0 ∧ ∑ j : ZMod ℓ, B' j = 1 + Complex.I := by
  have hcases := hAB.sum_cases_of_even hA hB hℓ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcases
  have hnorm :
      ∃ z : ℂ, (z = 1 + Complex.I ∨ z = 1 - Complex.I ∨ z = -1 + Complex.I ∨
          z = -1 - Complex.I) ∧
        ∃ A₀ B₀ : ZMod ℓ → ℂ, IsQuaternarySeq A₀ ∧ IsQuaternarySeq B₀ ∧ IsLegendrePair A₀ B₀ ∧
          ∑ j : ZMod ℓ, A₀ j = 0 ∧ ∑ j : ZMod ℓ, B₀ j = z := by
    have step : ∀ {z : ℂ}, (z = 1 + Complex.I ∨ z = 1 - Complex.I ∨ z = -1 + Complex.I ∨
        z = -1 - Complex.I) → ({∑ j : ZMod ℓ, A j, ∑ j : ZMod ℓ, B j} : Set ℂ) = {0, z} →
        ∃ w : ℂ, (w = 1 + Complex.I ∨ w = 1 - Complex.I ∨ w = -1 + Complex.I ∨
            w = -1 - Complex.I) ∧
          ∃ A₀ B₀ : ZMod ℓ → ℂ, IsQuaternarySeq A₀ ∧ IsQuaternarySeq B₀ ∧
            IsLegendrePair A₀ B₀ ∧ ∑ j : ZMod ℓ, A₀ j = 0 ∧ ∑ j : ZMod ℓ, B₀ j = w := by
      intro z hzc hset
      have hnz : z ≠ 0 := by rcases hzc with rfl | rfl | rfl | rfl <;> simp [Complex.ext_iff]
      rcases pair_eq_zero_pair_cases hnz hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨z, hzc, A, B, hA, hB, hAB, h1, h2⟩
      · exact ⟨z, hzc, B, A, hB, hA, hAB.symm, h1, h2⟩
    rcases hcases with h | h | h | h
    · exact step (Or.inl rfl) h
    · exact step (Or.inr (Or.inl rfl)) h
    · exact step (Or.inr (Or.inr (Or.inl rfl))) h
    · exact step (Or.inr (Or.inr (Or.inr rfl))) h
  obtain ⟨z, hz_cases, A₀, B₀, hA₀, hB₀, hAB₀, hsumA, hsumB⟩ := hnorm
  have scale_B (c : ℂ) (hc : c = -1 ∨ c = 1 ∨ c = -Complex.I ∨ c = Complex.I)
      (hmul : c * z = 1 + Complex.I) :
      ∃ A' B' : ZMod ℓ → ℂ, IsQuaternarySeq A' ∧ IsQuaternarySeq B' ∧ IsLegendrePair A' B' ∧
        ∑ j : ZMod ℓ, A' j = 0 ∧ ∑ j : ZMod ℓ, B' j = 1 + Complex.I :=
    ⟨A₀, fun j ↦ c * B₀ j, hA₀, hB₀.const_mul hc,
      hAB₀.const_mul_right (norm_eq_one_of_quat hc), hsumA, by rw [← Finset.mul_sum, hsumB, hmul]⟩
  rcases hz_cases with rfl | rfl | rfl | rfl
  · exact ⟨A₀, B₀, hA₀, hB₀, hAB₀, hsumA, hsumB⟩
  · exact scale_B Complex.I (Or.inr (Or.inr (Or.inr rfl))) (by ring_nf; simp [add_comm])
  · exact scale_B (-Complex.I) (Or.inr (Or.inr (Or.inl rfl))) (by ring_nf; simp [add_comm])
  · exact scale_B (-1) (Or.inl rfl) (by ring)

/-- Any quaternary sequence of length `ℓ` whose entry sum equals `1` has odd length `ℓ`. -/
theorem odd_of_isQuaternarySeq_sum_eq_one {A : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hsum : ∑ j : ZMod ℓ, A j = 1) : Odd ℓ := by
  obtain ⟨α, hα_eq, hα_mod⟩ := sum_quat_gaussianInt_mod_two A ((isQuaternarySeq_iff A).mp hA)
  rw [hsum] at hα_eq
  have hα1 : α = 1 := GaussianInt.toComplex_injective (hα_eq.symm.trans (by simp))
  rw [hα1, ZMod.card] at hα_mod
  simp only [Zsqrtd.re_one, Zsqrtd.im_one, add_zero, Int.cast_one] at hα_mod
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
  have hmod_int : (((ℓ : ℤ) + 1 : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast]
    linear_combination hα_mod.symm + h2
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((ℓ : ℤ) + 1) 2).mp hmod_int
  exact ⟨(k - 1).toNat, by omega⟩

/-- Any quaternary sequence of length `ℓ` whose entry sum equals `0` has even length `ℓ`. -/
theorem even_of_isQuaternarySeq_sum_eq_zero {A : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hsum : ∑ j : ZMod ℓ, A j = 0) : Even ℓ := by
  obtain ⟨α, hα_eq, hα_mod⟩ := sum_quat_gaussianInt_mod_two A ((isQuaternarySeq_iff A).mp hA)
  rw [hsum] at hα_eq
  have hα0 : α = 0 := GaussianInt.toComplex_injective (hα_eq.symm.trans (by simp))
  rw [hα0, ZMod.card] at hα_mod
  simp only [Zsqrtd.re_zero, Zsqrtd.im_zero, add_zero, Int.cast_zero] at hα_mod
  have hmod_int : ((ℓ : ℤ) : ZMod 2) = 0 := by simpa using hα_mod.symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (ℓ : ℤ) 2).mp hmod_int
  exact ⟨k.toNat, by omega⟩

end Balance

/-! ### Quaternary Hadamard Even-Order Theorem -/

section QuaternaryHadamard

/-- Every quaternary Hadamard matrix of order `n` with `1 < Fintype.card n` has even order. -/
theorem isQuaternaryHadamard_even_card {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsQuaternaryHadamard) (hn : 1 < Fintype.card n) :
    Even (Fintype.card n) := by
  rcases hH.card_eq_one_or_two_dvd with h1 | hdvd
  · omega
  · exact even_iff_two_dvd.mpr hdvd

end QuaternaryHadamard

end Papers.arxiv_2212_10953
