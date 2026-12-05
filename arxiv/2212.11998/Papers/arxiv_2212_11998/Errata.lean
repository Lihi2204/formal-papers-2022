/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11998.Examples
public import Papers.arxiv_2212_11998.ParityChiral
public import Papers.arxiv_2212_11998.RealSubalgebra

import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Formalizes explicit counterexamples on genuine carriers (satisfying all standing assumptions of
Hamilton, *The Supergeometric Algebra*, arXiv:2212.11998) together with sharp repaired theorems
for the five mathematical discrepancies found in the compiled text (`spinor_22.tex`):

1. **Sec. 2.4 (Eq. (23), L1156--1167)**: sign of `\varepsilon \bepsilon_a`
   in odd dimensions `N = 2n + 1` acquires an extra factor `(-1)^(|down(a)|)` relative to
   `\prod_{a_k = \uparrow} (-1)^{k-1}`, failing at `N = 3`, `a = \downarrow`.
2. **Sec. 2.3 (L956--958)**: "only in dimensions `N ≤ 5` are all even, unimodular multivectors
   also rotors" fails at `N = 0` (`-1 ∈ Cl(0, 0)` is even and unimodular, `-1 ∉ Spin(0)`), and
   holds sharply for `1 ≤ N ≤ 5`.
3. **Sec. 5 (L2570--2573)**: `(P_R)^2 = (P_L)^2 = 1` fails for the chiral projection operators
   `P_{R,L} = \tfrac{1}{2}(1 \pm \varkappa_N)`; they are idempotent (`P^2 = P`), not
   involutions.
4. **Sec. 6.1 (L2860--2863)**: "with one or more time dimensions the
   scalar product `\bar{\psi} \cdot \psi` can be either positive or negative (or zero)" fails at
   `(K, M) = (0, 1)`, where `M = 1 ≥ 1` yet `\bGamma = ±1` forces a definite sign; indefiniteness
   holds sharply under `1 ≤ M ∧ ((K + M) % 2 = 0 ∨ 1 ≤ K)`.
5. **Sec. 2.4 & App. A (Eq. (20), L1064--1072; App. A, L3357--3372)**:
   `\varkappa_N \varepsilon_N = (-1)^n \prod_{k=1}^n i\bgamma_k^-` in odd dimension `N = 2n + 1`,
   failing by `-1` for `N ≡ 3 (mod 4)` (in particular `N = 3`, where `\varepsilon_3 = -i\bgamma_1^-`
   is opposite in sign to the Appendix A formula).

## Main declarations

- `Papers.arxiv_2212_11998.oddSpinorMetric_mulVec_basisSpinor_eq_factor`,
  `Papers.arxiv_2212_11998.erratum_sign_spinorMetric_odd_three_counterexample`: Item 1.
- `Papers.arxiv_2212_11998.erratum_even_unimodular_not_spin_at_zero_and_sharp`: Item 2.
- `Papers.arxiv_2212_11998.erratum_chiralProj_sq_eq_self_ne_one`: Item 3.
- `Papers.arxiv_2212_11998.erratum_conjSpinor_scalar_nonneg_zero_one`,
  `Papers.arxiv_2212_11998.erratum_any_hermitian_involution_zero_one_not_indef`: Item 4.
- `Papers.arxiv_2212_11998.oddChiralOpMat_mul_oddSpinorMetric`,
  `Papers.arxiv_2212_11998.oddChiralOpMat_mul_oddSpinorMetric_eq_stated_iff`,
  `Papers.arxiv_2212_11998.erratum_altSpinorMetric_odd_three_counterexample`: Item 5.

## Source correspondence

- Items 1--5 correspond directly to `spinor_22.tex` lines 1156--1167, 956--958, 2570--2573,
  2860--2863, and 1064--1072 / 3357--3372 (`README.md#formalization-notes`), and are formalized
  with counterexamples and sharp repairs below.
-/

public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate

/-! ### 1. Section 2.4: Odd-Dimensional Sign of `\varepsilon \bepsilon_a` -/

/-- Exact factor relating the true odd-dimensional action `oddSpinorMetric n *ᵥ basisSpinor n a`
to the paper's stated even-dimensional formula `\prod_{a_k = \uparrow} (-1)^{k-1}`
(Section 2.4, Eq. (23)): the discrepancy is `(-1) ^ bitDownCount a`. -/
theorem oddSpinorMetric_mulVec_basisSpinor_eq_factor (n : ℕ) (a : Fin n → Bool) :
    oddSpinorMetric n *ᵥ basisSpinor n a =
      ((-1 : ℂ) ^ bitDownCount a * ∏ k : Fin n, if a k then (-1 : ℂ) ^ (k : ℕ) else 1) •
        basisSpinor n (bitFlip a) := by
  rw [oddSpinorMetric_mulVec_basisSpinor]
  congr 1
  have hpow : (-1 : ℂ) ^ bitDownCount a =
      ∏ k : Fin n, if a k then (1 : ℂ) else -1 := by
    rw [bitDownCount_def,
      show (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n ↦ a k = false).card =
        ∏ _k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = false), (-1 : ℂ) by simp,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases a k <;> simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  cases a k <;> simp

/-- Sharp condition under which the unadjusted Eq. (23) formula holds in odd
dimension `N = 2n + 1`: iff the number of down bits `bitDownCount a` is even. -/
theorem oddSpinorMetric_mulVec_basisSpinor_eq_stated_iff (n : ℕ) (a : Fin n → Bool) :
    oddSpinorMetric n *ᵥ basisSpinor n a =
        (∏ k : Fin n, if a k then (-1 : ℂ) ^ (k : ℕ) else 1) • basisSpinor n (bitFlip a) ↔
      Even (bitDownCount a) := by
  rw [oddSpinorMetric_mulVec_basisSpinor_eq_factor]
  have hne_vec : basisSpinor n (bitFlip a) ≠ 0 := fun h ↦ by
    have h0 := congrFun h (bitcodeEquiv n (bitFlip a))
    simp at h0
  have hprod_ne : (∏ k : Fin n, if a k then (-1 : ℂ) ^ (k : ℕ) else (1 : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    cases a k <;> simp
  constructor
  · intro h
    have hsc := smul_left_injective ℂ hne_vec h
    have hpow1 : (-1 : ℂ) ^ bitDownCount a = 1 :=
      mul_right_cancel₀ hprod_ne (hsc.trans (one_mul _).symm)
    rcases Nat.even_or_odd (bitDownCount a) with hev | hodd
    · exact hev
    · rw [hodd.neg_one_pow] at hpow1; norm_num at hpow1
  · intro hev
    rw [hev.neg_one_pow, one_mul]

/-- Explicit `N = 3` (`n = 1`) counterexample to Section 2.4, Eq. (23): for `a = \downarrow`
(`fun _ ↦ false`), the paper's formula predicts `+\bepsilon_\uparrow`, whereas
`\varepsilon_3 \bepsilon_\downarrow = -\bepsilon_\uparrow`. -/
theorem erratum_sign_spinorMetric_odd_three_counterexample :
    oddSpinorMetric 1 *ᵥ basisSpinor 1 (fun _ ↦ false) =
        -(basisSpinor 1 (bitFlip fun _ ↦ false)) ∧
      oddSpinorMetric 1 *ᵥ basisSpinor 1 (fun _ ↦ false) ≠
        (∏ k : Fin 1, if (fun _ : Fin 1 ↦ false) k then (-1 : ℂ) ^ (k : ℕ) else 1) •
          basisSpinor 1 (bitFlip fun _ ↦ false) := by
  refine ⟨?_, ?_⟩
  · rw [oddSpinorMetric_mulVec_basisSpinor]
    simp
  · intro h
    have hodd : Odd (bitDownCount (fun _ : Fin 1 ↦ false)) := by
      rw [bitDownCount_def]
      simp
    exact Nat.not_even_iff_odd.mpr hodd
      ((oddSpinorMetric_mulVec_basisSpinor_eq_stated_iff 1 (fun _ ↦ false)).mp h)

/-! ### 2. Section 2.3: Even Unimodular Multivectors vs. `Spin(N)` at `N = 0` -/

/-- Explicit `N = 0` counterexample to the Section 2.3 claim "only in dimensions `N ≤ 5` are all
even, unimodular multivectors also rotors" (L956--958): `-1` is an even unimodular unit in
`Cl(0, 0)` that does not belong to `Spin(0)`, alongside the sharp `1 ≤ N ≤ 5` characterization
and the `6 ≤ N` counterexample. -/
theorem erratum_even_unimodular_not_spin_at_zero_and_sharp (N : ℕ) :
    (((-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) :
        CliffordAlgebra (TauCeti.realCliffordForm 0 0)) ∈
        CliffordAlgebra.even (TauCeti.realCliffordForm 0 0) ∧
      ((-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) :
        CliffordAlgebra (TauCeti.realCliffordForm 0 0)) *
        CliffordAlgebra.reverse ((-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) :
          CliffordAlgebra (TauCeti.realCliffordForm 0 0)) = 1 ∧
      (-1 : (CliffordAlgebra (TauCeti.realCliffordForm 0 0))ˣ) ∉
        (spinGroup.toUnits (Q := TauCeti.realCliffordForm 0 0)).range) ∧
    ((1 ≤ N ∧ N ≤ 5) → ∀ u : (CliffordAlgebra (TauCeti.realCliffordForm N 0))ˣ,
      (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) ∈
        CliffordAlgebra.even (TauCeti.realCliffordForm N 0) →
      (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) *
        CliffordAlgebra.reverse (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) = 1 →
      u ∈ (spinGroup.toUnits (Q := TauCeti.realCliffordForm N 0)).range) ∧
    (6 ≤ N → ∃ u : (CliffordAlgebra (TauCeti.realCliffordForm N 0))ˣ,
      (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) ∈
        CliffordAlgebra.even (TauCeti.realCliffordForm N 0) ∧
      (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) *
        CliffordAlgebra.reverse (u : CliffordAlgebra (TauCeti.realCliffordForm N 0)) = 1 ∧
      u ∉ (spinGroup.toUnits (Q := TauCeti.realCliffordForm N 0)).range) :=
  ⟨neg_one_even_mul_reverse_notMem_spinGroup_toUnits_range_zero,
    fun ⟨h1, h5⟩ u hev hrev ↦ mem_spinGroup_toUnits_range_of_even_mul_reverse h1 h5 u hev hrev,
    exists_even_mul_reverse_notMem_spinGroup_toUnits_range⟩

/-! ### 3. Section 5: Chiral Projection Operators Satisfy `P^2 = P`, Not `P^2 = 1` -/

/-- Counterexample and sharp repair for Section 5 (L2570--2573): `(P_R)^2 = P_R ≠ 1` for every
`n ≥ 1`, `(P_L)^2 = P_L ≠ 1` for every `n : ℕ`, and likewise inside `Cl(2n, ℂ)`. -/
theorem erratum_chiralProj_sq_eq_self_ne_one {n : ℕ} (hn : 1 ≤ n) :
    chiralProjR n * chiralProjR n = chiralProjR n ∧
      chiralProjR n * chiralProjR n ≠ 1 ∧
      chiralProjL n * chiralProjL n = chiralProjL n ∧
      chiralProjL n * chiralProjL n ≠ 1 ∧
      chiralProjRElem n * chiralProjRElem n = chiralProjRElem n ∧
      chiralProjRElem n * chiralProjRElem n ≠ 1 ∧
      chiralProjLElem n * chiralProjLElem n = chiralProjLElem n ∧
      chiralProjLElem n * chiralProjLElem n ≠ 1 := by
  have hPR : chiralProjR n * chiralProjR n = chiralProjR n := chiralProjR_mul_self n
  have hPL : chiralProjL n * chiralProjL n = chiralProjL n := chiralProjL_mul_self n
  have hPRn : chiralProjR n * chiralProjR n ≠ 1 := by
    rw [hPR]; exact chiralProjR_ne_one hn
  have hPLn : chiralProjL n * chiralProjL n ≠ 1 := by
    rw [hPL]; exact chiralProjL_ne_one n
  have hPRE : chiralProjRElem n * chiralProjRElem n = chiralProjRElem n :=
    chiralProjRElem_mul_self n
  have hPLE : chiralProjLElem n * chiralProjLElem n = chiralProjLElem n :=
    chiralProjLElem_mul_self n
  have hPREn : chiralProjRElem n * chiralProjRElem n ≠ 1 := fun h ↦ hPRn (by
    have hmap := congrArg (evenRepHom n) h
    simpa [map_mul, map_one] using hmap)
  have hPLEn : chiralProjLElem n * chiralProjLElem n ≠ 1 := fun h ↦ hPLn (by
    have hmap := congrArg (evenRepHom n) h
    simpa [map_mul, map_one] using hmap)
  exact ⟨hPR, hPRn, hPL, hPLn, hPRE, hPREn, hPLE, hPLEn⟩

/-! ### 4. Section 6.1: Signature `(0, 1)` Counterexample to Spinor Scalar Indefiniteness -/

/-- At `(K, M) = (0, 1)` (one timelike dimension, zero spacelike dimensions), `timelikeGamma 0 1`
and `conjOpStd 0 1` both equal `1`, so `\bar{\psi} \cdot \psi` is everywhere real and
nonnegative and never negative, contradicting the unqualified Section 6.1 claim (`L2860--2863`).
-/
theorem erratum_conjSpinor_scalar_nonneg_zero_one :
    timelikeGamma 0 1 = 1 ∧
      conjOpStd 0 1 = 1 ∧
      (∀ ψ : Fin (2 ^ ((0 + 1) / 2)) → ℂ,
        0 ≤ (spinorScalar (chiralSpinorMetric (0 + 1))
          (conjSpinor 0 1 (chiralSpinorMetric (0 + 1)) ψ) ψ).re) ∧
      ¬ (∃ φ : Fin (2 ^ ((0 + 1) / 2)) → ℂ,
        (spinorScalar (chiralSpinorMetric (0 + 1))
          (conjSpinor 0 1 (chiralSpinorMetric (0 + 1)) φ) φ).re < 0) := by
  have hG : timelikeGamma 0 1 = 1 := by
    rw [timelikeGamma_one, sigBasisVecMat_of_le (by decide), chiralBasisVecMat_of_odd (by decide)]
    change (-Complex.I) • (Complex.I • oddBasisVecMat 0 (Fin.last 0)) = 1
    rw [oddBasisVecMat_last, evenChiralOpMat_zero, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul]
  have hC : conjOpStd 0 1 = 1 := by
    rw [conjOpStd_def, conjOp_def, hG, Matrix.transpose_one, Matrix.mul_one]
    simp [chiralSpinorMetric_def]
  have hnonneg : ∀ ψ : Fin (2 ^ ((0 + 1) / 2)) → ℂ,
      0 ≤ (spinorScalar (chiralSpinorMetric (0 + 1))
        (conjSpinor 0 1 (chiralSpinorMetric (0 + 1)) ψ) ψ).re := fun ψ ↦ by
    rw [spinorScalar_conjSpinor _ (chiralSpinorMetric_transpose_mul _), hG, Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact ⟨hG, hC, hnonneg, fun ⟨φ, hφ⟩ ↦ not_lt_of_ge (hnonneg φ) hφ⟩

/-- Sign-choice-independent `(K, M) = (0, 1)` obstruction: for ANY `1 × 1` Hermitian involution `Γ`
(`Γ^2 = 1`, `Γᴴ = Γ`), `\psi^\dagger \Gamma \psi` has constant sign across all spinors and
cannot take both positive and negative values (`L2860--2863` vs. `L2772--2774`). -/
theorem erratum_any_hermitian_involution_zero_one_not_indef
    (Γ : Matrix (Fin (2 ^ ((0 + 1) / 2))) (Fin (2 ^ ((0 + 1) / 2))) ℂ)
    (hsq : Γ * Γ = 1) (hH : Γᴴ = Γ) :
    ¬ ((∃ ψ : Fin (2 ^ ((0 + 1) / 2)) → ℂ, 0 < (star ψ ⬝ᵥ (Γ *ᵥ ψ)).re) ∧
       (∃ φ : Fin (2 ^ ((0 + 1) / 2)) → ℂ, (star φ ⬝ᵥ (Γ *ᵥ φ)).re < 0)) := by
  have him : (Γ 0 0).im = 0 := by
    have h00 := congrFun (congrFun hH 0) 0
    simpa [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im] using h00
  have hmul : Γ 0 0 * Γ 0 0 = 1 := by
    have h00 := congrFun (congrFun hsq 0) 0
    simpa [Matrix.mul_apply] using h00
  have hreal_sq : (Γ 0 0).re * (Γ 0 0).re = 1 := by
    have hre := congrArg Complex.re hmul
    simp only [Complex.mul_re, him, mul_zero, sub_zero, Complex.one_re] at hre
    exact hre
  have hcases : Γ 0 0 = 1 ∨ Γ 0 0 = -1 := by
    rcases sq_eq_one_iff.mp (by simpa [sq] using hreal_sq) with hr | hr
    · left; exact Complex.ext hr (by simpa using him)
    · right; exact Complex.ext hr (by simpa using him)
  have heval : ∀ v : Fin (2 ^ ((0 + 1) / 2)) → ℂ,
      (star v ⬝ᵥ (Γ *ᵥ v)).re = (Γ 0 0).re * ((v 0).re * (v 0).re + (v 0).im * (v 0).im) := by
    intro v
    have hdot : star v ⬝ᵥ (Γ *ᵥ v) =
        Γ 0 0 * (starRingEnd ℂ (v 0) * v 0) := by
      simp [dotProduct, Matrix.mulVec]
      ring
    have hnorm : starRingEnd ℂ (v 0) * v 0 =
        (((v 0).re * (v 0).re + (v 0).im * (v 0).im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hdot, hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rintro ⟨⟨ψ, hψ⟩, ⟨φ, hφ⟩⟩
  have hnorm_pos : 0 ≤ (φ 0).re * (φ 0).re + (φ 0).im * (φ 0).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hnorm_pos' : 0 ≤ (ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rcases hcases with h1 | h1
  · have hge : 0 ≤ (star φ ⬝ᵥ (Γ *ᵥ φ)).re := by
      rw [heval, h1, Complex.one_re, one_mul]; exact hnorm_pos
    exact not_lt_of_ge hge hφ
  · have hle : (star ψ ⬝ᵥ (Γ *ᵥ ψ)).re ≤ 0 := by
      rw [heval, h1, Complex.neg_re, Complex.one_re, neg_mul, one_mul, neg_nonpos]
      exact hnorm_pos'
    exact not_lt_of_ge hle hψ

/-! ### 5. Section 2.4 & Appendix A: Sign of `\varkappa_N \varepsilon_N` for `N ≡ 3 (mod 4)` -/

/-- Exact relation in odd dimension `N = 2n + 1` between `\varkappa_N \varepsilon_N` and
`evenAltSpinorMetric n = \prod_{k=1}^n i \bgamma_k^-` (`chiralAltSpinorMetric (2 * n + 1)`):
they differ by `(-1)^n` (Section 2.4, Eq. (20)). -/
theorem oddChiralOpMat_mul_oddSpinorMetric (n : ℕ) :
    oddChiralOpMat n * oddSpinorMetric n =
      (-1 : ℂ) ^ n • evenAltSpinorMetric n := by
  rw [oddChiralOpMat_eq_one, one_mul, oddSpinorMetric_eq_sign_evenAltSpinorMetric]

/-- Sharp condition under which the unadjusted Eq. (20) identity
`\varkappa_N \varepsilon_N = \prod_{k=1}^{[N/2]} i \bgamma_k^-` holds in odd dimension
`N = 2n + 1`: if and only if `Even n` (`N ≡ 1 mod 4`). -/
theorem oddChiralOpMat_mul_oddSpinorMetric_eq_stated_iff (n : ℕ) :
    oddChiralOpMat n * oddSpinorMetric n = evenAltSpinorMetric n ↔ Even n := by
  rw [oddChiralOpMat_mul_oddSpinorMetric]
  have hne : evenAltSpinorMetric n ≠ 0 := fun h ↦ by
    have hmul : evenAltSpinorMetric n * (evenAltSpinorMetric n)ᵀ = 1 :=
      evenAltSpinorMetric_mul_transpose n
    rw [h, Matrix.zero_mul] at hmul
    exact one_ne_zero hmul.symm
  constructor
  · intro h
    have hsc : (-1 : ℂ) ^ n = 1 := (smul_left_injective ℂ hne) (h.trans (one_smul ℂ _).symm)
    rcases Nat.even_or_odd n with hev | hodd
    · exact hev
    · rw [hodd.neg_one_pow] at hsc; norm_num at hsc
  · intro hev
    rw [hev.neg_one_pow, one_smul]

/-- Explicit `N = 3` (`n = 1`) counterexample to Section 2.4, Eq. (20) and Appendix A
(lines 3357--3372): under the projected convention `\varkappa_3 = 1` and
`\varepsilon_3 = \varepsilon_2 \varkappa_2`, we have `\varkappa_3 \varepsilon_3 = \varepsilon_3 =
-\varepsilon_{\mathrm{alt}, 2} = -\mathtt{TauCeti.diracEpsilon}`, opposite in sign to
`i \bgamma_1^-`. -/
theorem erratum_altSpinorMetric_odd_three_counterexample :
    oddChiralOpMat 1 * oddSpinorMetric 1 = -evenAltSpinorMetric 1 ∧
      oddChiralOpMat 1 * oddSpinorMetric 1 ≠ evenAltSpinorMetric 1 ∧
      oddSpinorMetric 1 = -TauCeti.diracEpsilon ∧
      oddSpinorMetric 1 ≠ TauCeti.diracEpsilon := by
  have hmul : oddChiralOpMat 1 * oddSpinorMetric 1 = -evenAltSpinorMetric 1 := by
    rw [oddChiralOpMat_eq_one, one_mul, oddSpinorMetric_eq_sign_evenAltSpinorMetric]
    simp
  have hmetric : oddSpinorMetric 1 = -TauCeti.diracEpsilon := by
    rw [oddSpinorMetric_eq_sign_evenAltSpinorMetric, evenAltSpinorMetric_one_eq_diracEpsilon]
    simp
  have hne_alt : oddChiralOpMat 1 * oddSpinorMetric 1 ≠ evenAltSpinorMetric 1 := by
    intro h
    have hnot : ¬ Even 1 := by decide
    exact hnot ((oddChiralOpMat_mul_oddSpinorMetric_eq_stated_iff 1).mp h)
  have hne_eps : oddSpinorMetric 1 ≠ TauCeti.diracEpsilon := by
    intro h
    rw [← one_mul (oddSpinorMetric 1), ← oddChiralOpMat_eq_one 1,
      ← evenAltSpinorMetric_one_eq_diracEpsilon] at h
    exact hne_alt h
  exact ⟨hmul, hne_alt, hmetric, hne_eps⟩

end Papers.arxiv_2212_11998
