module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.DecodingAndComplexity
public import Papers.arxiv_2209_09051.WorkedExamples
public import Papers.arxiv_2209_09051.TableExamples

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Formalization Notes: Counterexamples and Adjusted Formulations

Counterexamples and adjusted mathematical formulations for claims in `manuscript_v0.tex`
(`arXiv:2209.09051v1`) that do not hold as stated, formalized over genuine carriers inside
`namespace Papers.«arxiv-2209.09051»`:

1. **Example 3 (`manuscript_v0.tex`, lines 744–745)**: the claimed derivative vector
   `[0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0]` (`vecOfExtMask 15 0x47ac`) is NOT
   `Δ_{α^0}(a) = Δ_1(a)` (which equals `vecOfExtMask 15 0xa6f`), nor is `Δ_1(a)` any extended
   cyclic shift of `Δ_α(a)`. Rather, `vecOfExtMask 15 0x47ac = Δ_1(a^(1))` is the `1`-shift of
   `Δ_α(a)` in accordance with Corollary 1.
2. **Section 5.3 (`manuscript_v0.tex`, line 916)**: under Remark 4, the half-space projection of
   the minimal derivative descendant `D_β(C)` is an `(n_C / 2, k_{D_1}, d_{D_β} / 2)` code,
   never `(n_C / 2, k_{D_1} / 2)`: the dimension `k_{D_1}` is preserved rather than halved, as
   witnessed both in general (whenever `D_β ≠ ⊥`) and concretely on Example 3 (`k_{D_1} = 3`) and
   Table 1's `(256, 79)` eBCH code (`k_{D_1} = 31` odd).
3. **Section 5.3 (`manuscript_v0.tex`, line 927)**: when evaluating line 925's DD-OSD(1) flop
   formula `|B|*5*n + |B|*(n_D * log_2(n_D) + k_{D_1} * (n_D - k_{D_1}))` on the `(256, 79)` eBCH
   code (`k_{D_1} = 31`), line 927 instead substitutes `255*8` and `176*79`, yielding `3,951,439.2`
   and `500,728.32` rather than `2,679,810.3` / `339,586.88` (`n_D = 256`) or
   `1,348,098.3` / `170,831.68` (`n_D = 128`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

open InformationTheory.Coding

/-! ### 1. Section 5.1, Example 3 (`manuscript_v0.tex` L744–745): `Δ_1(a)` vs `Δ_1(a^(1))` -/

section Erratum1

private lemma extCyclicShiftPerm_pow_none (n b : ℕ) :
    (extCyclicShiftPerm n ^ b) none = none := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, extCyclicShiftPerm_none]

private lemma extCyclicShiftPerm_symm_pow_none (n b : ℕ) :
    ((extCyclicShiftPerm n).symm ^ b) none = none := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, extCyclicShiftPerm_symm_none]

private lemma extCyclicShift_pow_apply_none {F : Type*} [Semiring F] (n b : ℕ)
    (v : Option (Fin n) → F) :
    ((extCyclicShift F n ^ b) v) none = v none := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, extCyclicShift_apply, extCyclicShiftPerm_symm_none]

private lemma extCyclicShift_symm_pow_apply_none {F : Type*} [Semiring F] (n b : ℕ)
    (v : Option (Fin n) → F) :
    (((extCyclicShift F n).symm ^ b) v) none = v none := by
  rw [extCyclicShift_symm_pow_apply, extCyclicShiftPerm_pow_none]

/-- **Note 1 (`manuscript_v0.tex`, lines 744–745, Section 5.1, Example 3)**:
For the codeword `a = vecOfExtMask 15 0x745 ∈ ex1Code` over `GF(16)`:
1. `a` genuinely lies in `ex1Code` and `a^(1) = vecOfExtMask 15 0x3a3`;
2. `Δ_1(a) = vecOfExtMask 15 0xa6f ≠ vecOfExtMask 15 0x47ac` (differing at the `∞`-coordinate
   `none`: `1 ≠ 0`), refuting the text's identification of `Δ_1(a)` with `[0 0 1 1 ... 1 0]`;
3. `Δ_1(a)` is not ANY extended cyclic shift (left or right) of `Δ_α(a) = vecOfExtMask 15 0x8f58`,
   since extended cyclic shifts fix `∞`;
4. **Adjusted formulation**: `[0 0 1 1 0 1 0 1 1 1 1 0 0 0 1 0]` (`vecOfExtMask 15 0x47ac`) is
   `Δ_1(a^(1))`, which equals the `1`-cyclic left shift `(extCyclicShift (ZMod 2) 15).symm` of
   `Δ_α(a)`. -/
theorem erratum1_ex3_deriv_shift :
    let a := vecOfExtMask 15 0x745
    let aShift := (extCyclicShift (ZMod 2) 15).symm a
    let dAlpha := directionalDeriv card_gf16 isPrimitiveRoot_α16 α16 a
    let dOne := directionalDeriv card_gf16 isPrimitiveRoot_α16 1 a
    let claimed := vecOfExtMask 15 0x47ac
    a ∈ ex1Code ∧
    aShift = vecOfExtMask 15 0x3a3 ∧
    dOne = vecOfExtMask 15 0xa6f ∧
    dOne ≠ claimed ∧
    (¬ ∃ b : ℕ, ((extCyclicShift (ZMod 2) 15).symm ^ b) dAlpha = dOne) ∧
    (¬ ∃ b : ℕ, ((extCyclicShift (ZMod 2) 15) ^ b) dAlpha = dOne) ∧
    (directionalDeriv card_gf16 isPrimitiveRoot_α16 1 aShift = claimed ∧
     (extCyclicShift (ZMod 2) 15).symm dAlpha = claimed) := by
  have hex3 := ex3_minimalDerivativeDescendant
  have ha_mem : vecOfExtMask 15 0x745 ∈ ex1Code := by
    have hdvd : polyOfExps [8, 7, 6, 4, 0] ∣ Polynomial.X ^ 15 - 1 := by
      rw [show (Polynomial.X ^ 15 - 1 : (ZMod 2)[X]) = polyOfExps [15, 0] by
        rw [polyOfExps_cons, polyOfExps_one, CharTwo.sub_eq_add]]
      exact (modPStep_eq_nil_iff (pHead := 8) (pTail := [7, 6, 4, 0]) (by decide)
        (fuel := 16) (xs := [15, 0]) (by decide) (by decide)).mp (by decide)
    have hshift : shiftCodewordMask (maskOfExps [8, 7, 6, 4, 0]) 1 = 0x745 := by decide
    have hm := vecOfExtMask_shiftCodewordMask_mem isPrimitiveRoot_α16 (by decide) (by decide) hdvd
      (k := 7) (by omega) ⟨1, by omega⟩
    rw [hshift] at hm
    rwa [ex1Code_def, gEx1_def]
  have hsh := hex3.2.2.2.2.1
  have hdA := hex3.2.2.2.2.2.1
  have hcor1 := hex3.2.2.2.2.2.2.1
  have hd1 := hex3.2.2.2.2.2.2.2.1
  have hd1s := hex3.2.2.2.2.2.2.2.2
  have hne : directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x745) ≠
      vecOfExtMask 15 0x47ac := by
    intro hEq
    have h0 := congrFun hEq none
    rw [hd1] at h0
    simp only [vecOfExtMask_none] at h0
    revert h0; decide
  have hno_left : ¬ ∃ b : ℕ, ((extCyclicShift (ZMod 2) 15).symm ^ b)
      (directionalDeriv card_gf16 isPrimitiveRoot_α16 α16 (vecOfExtMask 15 0x745)) =
      directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x745) := by
    rintro ⟨b, hb⟩
    have h0 := congrFun hb none
    rw [extCyclicShift_symm_pow_apply_none, hdA, hd1] at h0
    simp only [vecOfExtMask_none] at h0
    revert h0; decide
  have hno_right : ¬ ∃ b : ℕ, ((extCyclicShift (ZMod 2) 15) ^ b)
      (directionalDeriv card_gf16 isPrimitiveRoot_α16 α16 (vecOfExtMask 15 0x745)) =
      directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x745) := by
    rintro ⟨b, hb⟩
    have h0 := congrFun hb none
    rw [extCyclicShift_pow_apply_none, hdA, hd1] at h0
    simp only [vecOfExtMask_none] at h0
    revert h0; decide
  refine ⟨ha_mem, hsh, hd1, hne, hno_left, hno_right, ?_, ?_⟩
  · rw [hsh]; exact hd1s
  · rw [hcor1]; exact hd1s

end Erratum1

/-! ### 2. Section 5.3 (`manuscript_v0.tex` L916): half-space projected dimension `k_{D_1}` -/

section Erratum2

/-- **Note 2 (`manuscript_v0.tex`, line 916, Section 5.3 — General theorem)**:
For any extended code `C`, nonzero direction `β : K`, and disjoint half-space cover
`T ⊔ (β + T) = K`:
- The half-space projection `D_proj := (D_β(C)).map (halfSpaceRestrict hcard hα T)` has exact
  length `(n + 1) / 2` (`2 * Fintype.card T = n + 1`), exact dimension `k_{D_1}` equal to
  `Module.finrank (ZMod 2) (D_β(C))`, and exact minimum distance `d(D_β(C)) / 2`;
- Whenever `D_β(C) ≠ ⊥`, the claimed parameter formula `(n_C / 2, k_{D_1} / 2)` is false:
  `finrank D_proj ≠ finrank D_β(C) / 2` and `2 * finrank D_proj ≠ finrank D_β(C)`. -/
theorem erratum2_halfSpaceRestrict_general {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) {β : K} {T : Set K} [Fintype T]
    (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) (hdisj : ∀ z ∈ T, z + β ∉ T)
    (hne : minimalDerivativeDescendant hcard hα C β ≠ ⊥) :
    let Dβ := minimalDerivativeDescendant hcard hα C β
    let Dproj := Dβ.map (halfSpaceRestrict hcard hα T)
    2 * Fintype.card T = n + 1 ∧
    Module.finrank (ZMod 2) Dproj = Module.finrank (ZMod 2) Dβ ∧
    2 * Set.hammingMinDist (Dproj : Set (T → ZMod 2)) =
      Set.hammingMinDist (Dβ : Set (Option (Fin n) → ZMod 2)) ∧
    Module.finrank (ZMod 2) Dproj ≠ Module.finrank (ZMod 2) Dβ / 2 ∧
    2 * Module.finrank (ZMod 2) Dproj ≠ Module.finrank (ZMod 2) Dβ := by
  dsimp only
  have hlen := two_mul_card_eq_of_halfSpaceCover hcard hcov hdisj
  have hdim := finrank_map_halfSpaceRestrict_minimalDerivativeDescendant hcard hα C hcov
  have hdist := hammingMinDist_minimalDerivativeDescendant_eq_two_mul_halfSpaceRestrict hcard hα C
    hcov hdisj
  have hpos : 0 < Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C β) := by
    by_contra h0
    exact hne (Submodule.finrank_eq_zero.mp (by omega))
  refine ⟨hlen, hdim, hdist.symm, ?_, ?_⟩ <;> omega

/-- **Note 2 (Concrete Witness 1 — Example 3 over `GF(16)`)**:
For Example 3's `(16, 7)` code `ex1Code`, `D_1(ex1Code)` is a `(16, 3, 8)` code; any disjoint
half-space projection (existence proved via `exists_halfSpaceCover`) yields an `(8, 3, 4)` code,
with dimension `3 ≠ 3 / 2`. -/
theorem erratum2_witness_ex3 :
    ∃ (T : Set GF16) (_ : Fintype T),
      (∀ z : GF16, z ∈ T ∨ z + 1 ∈ T) ∧ (∀ z ∈ T, z + 1 ∉ T) ∧
      let Dproj := (minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1).map
        (halfSpaceRestrict card_gf16 isPrimitiveRoot_α16 T)
      Fintype.card T = 8 ∧
      Module.finrank (ZMod 2) Dproj = 3 ∧
      Module.finrank (ZMod 2) Dproj ≠ 3 / 2 ∧
      Set.hammingMinDist (Dproj : Set (T → ZMod 2)) = 4 := by
  classical
  obtain ⟨T, hcov, hdisj⟩ := exists_halfSpaceCover (K := GF16) (β := (1 : GF16)) one_ne_zero
  have : Fintype T := Fintype.ofFinite T
  have hex3 := ex3_minimalDerivativeDescendant
  have hdim3 : Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1) = 3 := hex3.2.2.1
  have hd8 : Set.hammingMinDist
      (minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1 :
        Set (Option (Fin 15) → ZMod 2)) = 8 := hex3.2.2.2.1
  have hne : minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1 ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim3; omega
  have hgen := erratum2_halfSpaceRestrict_general card_gf16 isPrimitiveRoot_α16 ex1Code hcov
    hdisj hne
  refine ⟨T, inferInstance, hcov, hdisj, by omega, by rw [hgen.2.1, hdim3], ?_, ?_⟩
  · rw [hgen.2.1, hdim3]; omega
  · have h2 := hgen.2.2.1
    rw [hd8] at h2
    omega

/-- **Note 2 (Concrete Witness 2 — Table 1 `(256, 79)` eBCH code in Section 5.3)**:
For the `(256, 79)` eBCH code of Table 1 and Section 5.3 over `GF(256)` (`n_C = 256`,
`k_{D_1} = 31`, `d_{D, BCH} = 64`), any nonzero direction `β` admits a disjoint half-space cover
`T` such that the projected minimal derivative descendant has length `128 = 256 / 2`, dimension
`31 ≠ 31 / 2` (`¬ 2 ∣ 31`), and minimum Hamming distance at least `32 = 64 / 2`. -/
theorem erratum2_witness_ebch256_79 {β : GF256} (hβ : β ≠ 0) :
    let C := extendedCode α256 (exponentSet 255 α256 g256_79)
    ∃ (T : Set GF256) (_ : Fintype T),
      (∀ z : GF256, z ∈ T ∨ z + β ∈ T) ∧ (∀ z ∈ T, z + β ∉ T) ∧
      let Dproj := (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256 C β).map
        (halfSpaceRestrict card_gf256 isPrimitiveRoot_α256 T)
      Fintype.card T = 128 ∧
      Module.finrank (ZMod 2) Dproj = 31 ∧
      Module.finrank (ZMod 2) Dproj ≠ 31 / 2 ∧
      ¬ 2 ∣ Module.finrank (ZMod 2) Dproj ∧
      32 ≤ Set.hammingMinDist (Dproj : Set (T → ZMod 2)) := by
  classical
  dsimp only
  obtain ⟨T, hcov, hdisj⟩ := exists_halfSpaceCover (K := GF256) hβ
  have : Fintype T := Fintype.ofFinite T
  have htab := table1_ebch256_79 hβ
  have hdim31 : Module.finrank (ZMod 2) (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
      (extendedCode α256 (exponentSet 255 α256 g256_79)) β) = 31 := htab.2.2.2.2.2.1
  have hd64 : 64 ≤ Set.hammingMinDist (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
      (extendedCode α256 (exponentSet 255 α256 g256_79)) β :
      Set (Option (Fin 255) → ZMod 2)) := htab.2.2.2.2.2.2
  have hne : minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
      (extendedCode α256 (exponentSet 255 α256 g256_79)) β ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim31; omega
  have hgen := erratum2_halfSpaceRestrict_general card_gf256 isPrimitiveRoot_α256
    (extendedCode α256 (exponentSet 255 α256 g256_79)) hcov hdisj hne
  refine ⟨T, inferInstance, hcov, hdisj, by omega, by rw [hgen.2.1, hdim31], ?_, ?_, ?_⟩
  · rw [hgen.2.1, hdim31]; omega
  · rw [hgen.2.1, hdim31]; decide
  · have h2 := hgen.2.2.1; omega

end Erratum2

/-! ### 3. Section 5.3 (`manuscript_v0.tex` L927): DD-OSD(1) flop evaluation on `(256, 79)` eBCH -/

section Erratum3

/-- **Note 3 (`manuscript_v0.tex`, lines 924–927, Section 5.3)**:
For the `(256, 79)` eBCH code over `GF(256)` (`k_C = 79`, minimal DD dimension `k_{D_1} = 31`
from `table1_ebch256_79`), line 925 gives `ddOsd1IterationFlops cardB 256 lenD 31` per
iteration, whereas line 927 evaluates `|B|*5*256 + |B|*8 + |B|*176*79` (`3,951,439.2` at
`1.02` iterations for `|B| = 255`; `500,728.32` at `1.03` iterations for `|B| = 32`), omitting the
`n_D` factor in `n_D * log_2(n_D)` and substituting `(k_C, 255 - k_C) = (79, 176)` in place of
`(k_{D_1}, n_D - k_{D_1})`. The true values of line 925's formula for `k_{D_1} = 31` are strictly
smaller (`2,679,810.3` / `339,586.88` at `n_D = 256`, or `1,348,098.3` / `170,831.68` at
`n_D = 128`). -/
theorem erratum3_sec53_osd1_flops {β : GF256} (hβ : β ≠ 0) :
    let C := extendedCode α256 (exponentSet 255 α256 g256_79)
    let kD1 := Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256 C β)
    kD1 = 31 ∧
    (1.02 : ℝ) * 255 * 1280 + 1.02 * (255 * 8 + 255 * 176 * 79) = 3951439.2 ∧
    (1.02 : ℝ) * ddOsd1IterationFlops 255 256 256 kD1 = 2679810.3 ∧
    (1.02 : ℝ) * ddOsd1IterationFlops 255 256 128 kD1 = 1348098.3 ∧
    (1.02 : ℝ) * ddOsd1IterationFlops 255 256 256 kD1 ≠ 3951439.2 ∧
    (1.02 : ℝ) * ddOsd1IterationFlops 255 256 128 kD1 ≠ 3951439.2 ∧
    (1.03 : ℝ) * 32 * 1280 + 1.03 * (32 * 8 + 32 * 176 * 79) = 500728.32 ∧
    (1.03 : ℝ) * ddOsd1IterationFlops 32 256 256 kD1 = 339586.88 ∧
    (1.03 : ℝ) * ddOsd1IterationFlops 32 256 128 kD1 = 170831.68 ∧
    (1.03 : ℝ) * ddOsd1IterationFlops 32 256 256 kD1 ≠ 500728.32 ∧
    (1.03 : ℝ) * ddOsd1IterationFlops 32 256 128 kD1 ≠ 500728.32 := by
  dsimp only
  have htab := table1_ebch256_79 hβ
  have hk31 : Module.finrank (ZMod 2) (minimalDerivativeDescendant card_gf256 isPrimitiveRoot_α256
      (extendedCode α256 (exponentSet 255 α256 g256_79)) β) = 31 := htab.2.2.2.2.2.1
  have hchk := ebch256_79_complexity_checks
  rw [hk31]
  rcases hchk with ⟨_, hc1, hc2, hd255_256, hd32_256, hd255_128, hd32_128, _⟩
  refine ⟨rfl, hc1, ?_, ?_, ?_, ?_, hc2, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hd255_256, hd32_256, hd255_128, hd32_128] <;> norm_num

end Erratum3

end Papers.arxiv_2209_09051
