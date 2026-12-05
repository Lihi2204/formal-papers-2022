module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Restriction estimates for the
   flat disks over finite fields", arXiv:2208.07784, https://arxiv.org/abs/2208.07784, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126714. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07784.SharpL2Restriction
public import Papers.arxiv_2208_07784.KakeyaTransference
public import PaperLib.Analysis.FiniteFieldRestriction.ParaboloidThreeDim
public import PaperLib.Analysis.FiniteFieldRestriction.PrimeThreeDim
public import PaperLib.Analysis.FiniteFieldRestriction.FourDimPillar

import PaperLib.Analysis.FiniteFieldRestriction.VarietyRestriction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Positivity

/-!
# Beyond-$L^2$ Restriction Estimates for the Flat Disk (`arXiv:2208.07784v1`)

Beyond-$L^2$ paraboloid extension and flat-disk restriction estimates, critical conjecture
resolution in dimension $d = 2$, $d = 3$ interpolated improvement, sharpness bounds, and
transference optimality from Doowon Koh, *Restriction estimates for the flat disks over finite
fields* (`arXiv:2208.07784v1`, *J. Math. Anal. Appl.* 2023).

## Main declarations

- **Best-constant lifting**: `paraboloid_extensionBestConst_le_of_ext`.
- **Paraboloid extension in even dimensions**: `paraboloid_extension_dim_two`,
  `paraboloid_extension_dim_four`, `paraboloid_extension_dim_four_prime` (via
  `FiniteFieldRestriction.rudnev_shkredov_paraboloid_four_dim_prime`),
  `paraboloid_extension_dim_six`, `paraboloid_extension_even_dim_ge_eight`, and bundled
  `paraboloid_extension_even_dims`.
- **Flat-disk restriction in even dimensions**: `flatDisk_restriction_dim_two` (under standard Lean
  axioms), `flatDisk_restriction_dim_four`, `flatDisk_restriction_dim_four_prime`,
  `flatDisk_restriction_dim_six`, `flatDisk_restriction_even_dim_ge_eight`, and bundled
  `flatDisk_restriction_even_dims` (via `flatDisk_paraboloid_formula_uniform`).
- **Paraboloid extension in odd dimensions**: `paraboloid_extension_odd_dim_three`,
  `paraboloid_extension_odd_dim_three_prime`, `paraboloid_extension_odd_dim_mod_four_eq_one`,
  `paraboloid_extension_odd_dim_4l_add_1`, `paraboloid_extension_odd_dim_4l_add_3`, and bundled
  `paraboloid_extension_odd_dims` (all under standard Lean axioms).
- **Flat-disk restriction in odd dimensions**: `flatDisk_restriction_odd_dim_three`,
  `flatDisk_restriction_odd_dim_three_prime`, `flatDisk_odd_dim_from_mainI` (explicit constant $3$
  under standard Lean axioms), `flatDisk_restriction_odd_dim_mod_four_eq_one`,
  `flatDisk_4l_add_1_from_mainI` (explicit constant $3$ under standard Lean axioms),
  `flatDisk_restriction_odd_dim_4l_add_1`, `flatDisk_restriction_odd_dim_4l_add_3`, and bundled
  `flatDisk_restriction_odd_dims`.
- **Implications, sharpness, and non-vacuity witnesses**: `flatDiskConjecture_dim_two` (standard
  Lean axioms), `flatDisk_dim_three_interpolated_improvement`, sharpness bounds
  (`not_bddAbove_paraboloidExt_dim_two_of_lt_four`,
  `not_bddAbove_paraboloidExt_dim_four_prime_sharpness`,
  `not_bddAbove_paraboloidExt_even_dim_ge_four_of_lt`,
  `not_bddAbove_paraboloidExt_odd_dim_mod_one_of_lt`,
  `not_bddAbove_paraboloidExt_dim_4l_add_1_mod_three_of_lt`), transference monotonicity
  (`transferenceLeftExp`, `transferenceLeftExp_strictAnti`,
  `flatDisk_transference_mono_of_interp`), and witnesses `beyond_l2_zmod3_joint_witness`,
  `beyond_l2_zmod5_joint_witness`.

## Source correspondence

`arXiv:2208.07784v1`, `main.tex`:

- **Section 1 (`main.tex:190-224`)**: `Theorem \ref{main2}`, `Theorem \ref{main3}`, the $d = 2$
  resolution of `Conjecture \ref{Conj}` (`flatDiskConjecture_dim_two`), direct `Theorem \ref{mainI}`
  derivations (`flatDisk_odd_dim_from_mainI`, `flatDisk_4l_add_1_from_mainI`), and the $d = 3$
  interpolated improvement past Mockenhaupt--Tao (`flatDisk_dim_three_interpolated_improvement`).
- **Section 5 (`main.tex:670-720`)**: `Theorem \ref{restEven}`, `Theorem \ref{restOdd}`,
  `Remark \ref{rem53}` (sharpness of parts (1), (3), (5) of `Theorem \ref{restEven}`), and the
  odd-dimensional sharpness and `Proposition \ref{LemFormula}` interpolation optimality remarks.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07784

open FiniteFieldRestriction
open scoped BigOperators ENNReal NNReal

/-! ### 1. Field-Arithmetic and Lifting Helpers -/

section Helpers

private lemma ringChar_ne_two_of_card_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : ringChar F ≠ 2 :=
  mt FiniteField.even_card_iff_char_two.mp (by omega)

private lemma ringChar_ne_two_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) : ringChar F ≠ 2 :=
  mt FiniteField.even_card_iff_char_two.mp (by omega)

private lemma not_isSquare_neg_one_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  rw [FiniteField.isSquare_neg_one_iff]
  omega

private lemma isSquare_neg_one_of_card_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : IsSquare (-1 : F) := by
  rw [FiniteField.isSquare_neg_one_iff]
  omega

/-- Lift a paraboloid $L^2 \to L^r$ extension norm bound to the best constant
$R^*_P(2 \to r) \le C$. -/
theorem paraboloid_extensionBestConst_le_of_ext {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {d : ℕ} (e : AddChar F ℂ) {r C : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hbound : ∀ f : (Fin (d - 1) → F) × F → ℂ,
      ffLpNorm r (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f) :
    extensionBestConst e (paraboloidFinset F (d - 1)) 2 (ENNReal.ofReal r) ≤ C := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    extensionBestConst_paraboloidFinset_le_iff e (by norm_num) hr hC]
  exact hbound

private lemma lemFormula_exponents_ge_eight {d : ℕ} (hd : 2 ≤ d) :
    2 * (d : ℝ) / ((d : ℝ) - 1) ≤ (2 * (d : ℝ) + 4) / (d : ℝ) ∧
      2 * ((2 * (d : ℝ) + 4) / (d : ℝ)) * ((d : ℝ) - 1) /
        (((2 * (d : ℝ) + 4) / (d : ℝ)) * (d : ℝ) - ((2 * (d : ℝ) + 4) / (d : ℝ)) - 2) =
        (2 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - 2) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2m2_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hdm1_pos hd_pos]
    nlinarith
  · have hden_eq : ((2 * (d : ℝ) + 4) / (d : ℝ)) * (d : ℝ) -
        ((2 * (d : ℝ) + 4) / (d : ℝ)) - 2 = (2 * (d : ℝ) ^ 2 - 4) / (d : ℝ) := by
      field_simp [hd_pos.ne']
      ring
    have hnum_ne : 2 * (d : ℝ) ^ 2 - 4 ≠ 0 := by linarith
    rw [hden_eq]
    field_simp [hd_pos.ne', hnum_ne, hd2m2_pos.ne']
    ring

private lemma lemFormula_exponents_stein_tomas {d : ℕ} (hd : 2 ≤ d) :
    2 * (d : ℝ) / ((d : ℝ) - 1) ≤ (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) ∧
      2 * ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) * ((d : ℝ) - 1) /
        (((2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) * (d : ℝ) -
          ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) - 2) =
        (2 * (d : ℝ) + 2) / (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  refine ⟨div_le_div_of_nonneg_right (by linarith) hdm1_pos.le, ?_⟩
  have hden : ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) * (d : ℝ) -
      ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) - 2 = 2 * (d : ℝ) := by
    field_simp [hdm1_pos.ne']
    ring
  rw [hden]
  field_simp [hdm1_pos.ne', hd_pos.ne']

end Helpers

/-! ### 2. Paraboloid Extension in Even Dimensions -/

section ParaboloidEven

/-- Planar paraboloid extension estimate ($d = 2$): over any finite field of odd
characteristic, $R^*_{P_2}(2 \to 4) \le 2^{1/4}$ (under standard Lean axioms). -/
theorem paraboloid_extension_dim_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    extensionBestConst e (paraboloidFinset F 1) 2 4 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have h := paraboloid_extensionBestConst_le_of_ext (d := 2) e (r := 4)
    (C := (2 : ℝ) ^ (1 / 4 : ℝ)) (by norm_num) (by positivity)
    (paraboloidExt_dim_two_four_le hF he)
  simpa only [ENNReal.ofReal_ofNat] using h

/-- Four-dimensional paraboloid extension estimate: $R^*_{P_4}(2 \to 28/9) \lesssim 1$
uniformly over all finite fields of odd characteristic (under standard Lean axioms). -/
theorem paraboloid_extension_dim_four :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 3) 2 (ENNReal.ofReal (28 / 9)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_four_28_9_le
  exact ⟨C, hC, fun {F} _ _ _ hF {e} he ↦
    paraboloid_extensionBestConst_le_of_ext (d := 4) e (by norm_num) hC.le (hbound hF he)⟩

/-- Four-dimensional paraboloid extension estimate over odd prime fields $\mathbb{F}_p$:
$R^*_{P_4}(2 \to 3) \lesssim 1$ (via `rudnev_shkredov_paraboloid_four_dim_prime`). -/
theorem paraboloid_extension_dim_four_prime :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 3) 2 3 ≤ C :=
  extensionBestConst_paraboloidFinset_dim_four_prime_three_le

/-- Six-dimensional paraboloid extension estimate: for every $\varepsilon > 0$,
$R^*_{P_6}(2 \to 8/3 + \varepsilon) \lesssim_\varepsilon 1$ uniformly over all finite fields of
odd characteristic (under standard Lean axioms). -/
theorem paraboloid_extension_dim_six {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 5) 2 (ENNReal.ofReal (8 / 3 + ε)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_six_8_3_add_le hε
  exact ⟨C, hC, fun {F} _ _ _ hF {e} he ↦
    paraboloid_extensionBestConst_le_of_ext (d := 6) e (by linarith) hC.le (hbound hF he)⟩

/-- Higher even-dimensional paraboloid extension estimate: for every even $d \ge 8$,
$R^*_{P_d}(2 \to (2d + 4)/d) \lesssim_d 1$ uniformly over all finite fields of odd
characteristic (under standard Lean axioms). -/
theorem paraboloid_extension_even_dim_ge_eight {d : ℕ} (hd8 : 8 ≤ d) (hd : Even d) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F (d - 1)) 2
        (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_even_dim_ge_eight_le hd8 hd
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hr1 : 1 ≤ (2 * (d : ℝ) + 4) / (d : ℝ) := by
    rw [one_le_div (by linarith)]; linarith
  exact ⟨C, hC, fun {F} _ _ _ hF {e} he ↦
    paraboloid_extensionBestConst_le_of_ext (d := d) e hr1 hC.le (hbound hF he)⟩

universe u in
/-- **Even-dimensional paraboloid extension estimates**: bundled $L^2 \to L^r$ bounds in
dimensions $d = 2, 4, 6$ and even $d \ge 8$ over finite fields of odd characteristic. -/
theorem paraboloid_extension_even_dims :
    (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 1) 2 4 ≤ (2 : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 3) 2 (ENNReal.ofReal (28 / 9)) ≤ C) ∧
    (∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 3) 2 3 ≤ C) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 5) 2 (ENNReal.ofReal (8 / 3 + ε)) ≤ C) ∧
    (∀ {d : ℕ}, 8 ≤ d → Even d →
      ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        extensionBestConst e (paraboloidFinset F (d - 1)) 2
          (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C) :=
  ⟨fun {_} _ _ _ hF {_} he ↦ paraboloid_extension_dim_two hF he,
   paraboloid_extension_dim_four,
   paraboloid_extension_dim_four_prime,
   fun hε ↦ paraboloid_extension_dim_six hε,
   fun hd8 hd ↦ paraboloid_extension_even_dim_ge_eight hd8 hd⟩

end ParaboloidEven

/-! ### 3. Flat-Disk Restriction in Even Dimensions -/

section FlatDiskEven

/-- Critical flat-disk restriction estimate in dimension $d = 2$ ($\mathcal{F} \subset F^4$):
over any finite field of odd characteristic, $R^*_{\mathcal{F}}(4 \to 4) \le \sqrt{2}$ (under
standard Lean axioms). -/
theorem flatDisk_restriction_dim_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    flatDiskRStar e 2 4 4 ≤ Real.sqrt 2 := by
  have htrans := flatDisk_paraboloid_dim_two_formula he (r := 4) le_rfl
  have h2r : 2 * (4 : ℝ) / (4 - 2) = 4 := by norm_num
  rw [h2r, ENNReal.ofReal_ofNat] at htrans
  have hP := paraboloid_extension_dim_two hF he
  have hprod : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  calc
    flatDiskRStar e 2 4 4
      ≤ extensionBestConst e (paraboloidFinset F 1) 2 4 * (2 : ℝ) ^ (1 / 4 : ℝ) := htrans
    _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
    _ = Real.sqrt 2 := hprod

/-- Beyond-$L^2$ flat-disk restriction estimate in dimension $d = 4$:
$R^*_{\mathcal{F}}(28/11 \to 28/9) \lesssim 1$ uniformly over all finite fields of odd
characteristic. -/
theorem flatDisk_restriction_dim_four :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 4 (ENNReal.ofReal (28 / 11)) (ENNReal.ofReal (28 / 9)) ≤ C := by
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (d := 4) (by norm_num)
    (r := 28 / 9) (by norm_num)
  obtain ⟨C₀, hC₀, hP⟩ := paraboloid_extension_dim_four
  have hp_eq : 2 * (28 / 9 : ℝ) * ((4 : ℕ) - 1) /
      ((28 / 9 : ℝ) * (4 : ℕ) - (28 / 9 : ℝ) - 2) = 28 / 11 := by norm_num
  refine ⟨K * C₀, mul_pos hK hC₀, fun {F} _ _ _ hF {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he hC₀.le (hP hF he)).1

/-- Beyond-$L^2$ flat-disk restriction estimate in dimension $d = 4$ over odd prime fields
$\mathbb{F}_p$: $R^*_{\mathcal{F}}(18/7 \to 3) \lesssim 1$. -/
theorem flatDisk_restriction_dim_four_prime :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 4 (ENNReal.ofReal (18 / 7)) 3 ≤ C := by
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (d := 4) (by norm_num)
    (r := 3) (by norm_num)
  obtain ⟨C₀, hC₀, hP⟩ := paraboloid_extension_dim_four_prime
  have hp_eq : 2 * (3 : ℝ) * ((4 : ℕ) - 1) / ((3 : ℝ) * (4 : ℕ) - 3 - 2) = 18 / 7 := by norm_num
  refine ⟨K * C₀, mul_pos hK hC₀, fun {F} _ _ _ hprime hF {e} he ↦ ?_⟩
  rw [← hp_eq, ← ENNReal.ofReal_ofNat (n := 3)]
  have hP' := hP hprime hF he
  rw [← ENNReal.ofReal_ofNat (n := 3)] at hP'
  exact (htrans he hC₀.le hP').1

/-- Beyond-$L^2$ flat-disk restriction estimate in dimension $d = 6$: for every
$\varepsilon > 0$, $R^*_{\mathcal{F}}\bigl(\frac{80 + 30\varepsilon}{34 + 15\varepsilon} \to
\frac{8}{3} + \varepsilon\bigr) \lesssim_\varepsilon 1$ uniformly over all finite fields of
odd characteristic. -/
theorem flatDisk_restriction_dim_six {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 6 (ENNReal.ofReal ((80 + 30 * ε) / (34 + 15 * ε)))
        (ENNReal.ofReal (8 / 3 + ε)) ≤ C := by
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (d := 6) (by norm_num)
    (r := 8 / 3 + ε) (by norm_num; linarith)
  obtain ⟨C₀, hC₀, hP⟩ := paraboloid_extension_dim_six hε
  have hp_eq : 2 * (8 / 3 + ε) * ((6 : ℕ) - 1) /
      ((8 / 3 + ε) * (6 : ℕ) - (8 / 3 + ε) - 2) = (80 + 30 * ε) / (34 + 15 * ε) := by
    have hden_eq : (8 / 3 + ε) * (6 : ℕ) - (8 / 3 + ε) - 2 = (34 + 15 * ε) / 3 := by
      push_cast; ring
    rw [hden_eq]
    field_simp [show (34 + 15 * ε) ≠ 0 by linarith]
    ring
  refine ⟨K * C₀, mul_pos hK hC₀, fun {F} _ _ _ hF {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he hC₀.le (hP hF he)).1

/-- Beyond-$L^2$ flat-disk restriction estimate in even dimensions $d \ge 8$:
$R^*_{\mathcal{F}}\bigl(\frac{2 d^2 + 2 d - 4}{d^2 - 2} \to \frac{2d + 4}{d}\bigr)
\lesssim_d 1$ uniformly over all finite fields of odd characteristic. -/
theorem flatDisk_restriction_even_dim_ge_eight {d : ℕ} (hd8 : 8 ≤ d) (hd : Even d) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e d
        (ENNReal.ofReal ((2 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - 2)))
        (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C := by
  obtain ⟨hr_ge, hp_eq⟩ := lemFormula_exponents_ge_eight (by omega : 2 ≤ d)
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (by omega : 2 ≤ d) hr_ge
  obtain ⟨C₀, hC₀, hP⟩ := paraboloid_extension_even_dim_ge_eight hd8 hd
  refine ⟨K * C₀, mul_pos hK hC₀, fun {F} _ _ _ hF {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he hC₀.le (hP hF he)).1

universe u in
/-- **Even-dimensional flat-disk restriction estimates**: bundled $L^p \to L^r$ extension
bounds for $\mathcal{F} \subset F^{2d}$ across even dimensions $d \ge 2$. -/
theorem flatDisk_restriction_even_dims :
    (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 2 4 4 ≤ Real.sqrt 2) ∧
    (∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 4 (ENNReal.ofReal (28 / 11)) (ENNReal.ofReal (28 / 9)) ≤ C) ∧
    (∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 4 (ENNReal.ofReal (18 / 7)) 3 ≤ C) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 6 (ENNReal.ofReal ((80 + 30 * ε) / (34 + 15 * ε)))
        (ENNReal.ofReal (8 / 3 + ε)) ≤ C) ∧
    (∀ {d : ℕ}, 8 ≤ d → Even d →
      ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e d
          (ENNReal.ofReal ((2 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - 2)))
          (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C) :=
  ⟨fun {_} _ _ _ hF {_} he ↦ flatDisk_restriction_dim_two hF he,
   flatDisk_restriction_dim_four,
   flatDisk_restriction_dim_four_prime,
   fun hε ↦ flatDisk_restriction_dim_six hε,
   fun hd8 hd ↦ flatDisk_restriction_even_dim_ge_eight hd8 hd⟩

end FlatDiskEven

/-! ### 4. Paraboloid Extension in Odd Dimensions -/

section ParaboloidOdd

/-- Three-dimensional paraboloid extension estimate for $|F| \equiv 3 \pmod{4}$: there
exists $\varepsilon_0 > 0$ (with $18/5 - \varepsilon_0 > 32/9$) such that
$R^*_{P_3}(2 \to 18/5 - \varepsilon_0) \lesssim 1$ uniformly (under standard Lean axioms). -/
theorem paraboloid_extension_odd_dim_three :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), 18 / 5 - ε₀ > 32 / 9 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        extensionBestConst e (paraboloidFinset F 2) 2 (ENNReal.ofReal (18 / 5 - ε₀)) ≤ C := by
  obtain ⟨ε₀, hε₀, C, hC, hgt, hbound⟩ := exists_eps_paraboloidExt_three_dim_le_18_5_sub
  refine ⟨ε₀, hε₀, C, hC, hgt, fun {F} _ _ _ hq {e} he ↦ ?_⟩
  exact paraboloid_extensionBestConst_le_of_ext (d := 3) e (by linarith) hC.le
    (hbound (ringChar_ne_two_of_card_mod_four_eq_three hq)
      (not_isSquare_neg_one_of_card_mod_four_eq_three hq) he)

/-- Three-dimensional paraboloid extension estimate over prime fields $\mathbb{F}_p$ with
$p \equiv 3 \pmod{4}$: for every $\varepsilon > 0$,
$R^*_{P_3}(2 \to 188/53 + \varepsilon) \lesssim_\varepsilon 1$ (under standard Lean
axioms). -/
theorem paraboloid_extension_odd_dim_three_prime {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 2) 2 (ENNReal.ofReal (188 / 53 + ε)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_three_dim_prime_le_188_53_add hε
  refine ⟨C, hC, fun {F} _ _ _ hprime hq {e} he ↦ ?_⟩
  exact paraboloid_extensionBestConst_le_of_ext (d := 3) e (by linarith) hC.le
    (hbound hprime (not_isSquare_neg_one_of_card_mod_four_eq_three hq) he)

/-- Stein--Tomas paraboloid extension estimate for $d \ge 3$ and $|F| \equiv 1 \pmod{4}$:
$R^*_{P_d}(2 \to (2d + 2)/(d - 1)) \le \sqrt{2}$ (under standard Lean axioms). -/
theorem paraboloid_extension_odd_dim_mod_four_eq_one {d : ℕ} (hd3 : 3 ≤ d)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    extensionBestConst e (paraboloidFinset F (d - 1)) 2
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ Real.sqrt 2 :=
  paraboloid_stein_tomas_rStar (by omega) (ringChar_ne_two_of_card_mod_four_eq_one hq) he

/-- Stein--Tomas paraboloid extension estimate for $d = 4\ell + 1$ ($\ell \ge 1$) and
$|F| \equiv 3 \pmod{4}$: $R^*_{P_d}(2 \to (2d + 2)/(d - 1)) \le \sqrt{2}$ (under standard
Lean axioms). -/
theorem paraboloid_extension_odd_dim_4l_add_1 {d l : ℕ} (hl : 1 ≤ l) (hd : d = 4 * l + 1)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    extensionBestConst e (paraboloidFinset F (d - 1)) 2
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ Real.sqrt 2 :=
  paraboloid_stein_tomas_rStar (by omega) (ringChar_ne_two_of_card_mod_four_eq_three hq) he

/-- Paraboloid extension estimate for $d = 4\ell + 3$ ($\ell \ge 1$) and
$|F| \equiv 3 \pmod{4}$: $R^*_{P_d}(2 \to (2d + 4)/d) \lesssim_d 1$ (under standard Lean
axioms). -/
theorem paraboloid_extension_odd_dim_4l_add_3 {d l : ℕ} (hl : 1 ≤ l) (hd : d = 4 * l + 3) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F (d - 1)) 2
        (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C := by
  subst hd
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_4l_add_3_not_isSquare_le hl
  have hge1 : 1 ≤ (2 * ((4 * l + 3 : ℕ) : ℝ) + 4) / ((4 * l + 3 : ℕ) : ℝ) := by
    rw [one_le_div (by positivity)]; linarith
  refine ⟨C, hC, fun {F} _ _ _ hq {e} he ↦ ?_⟩
  exact paraboloid_extensionBestConst_le_of_ext (d := 4 * l + 3) e hge1 hC.le
    (hbound (not_isSquare_neg_one_of_card_mod_four_eq_three hq) he)

universe u in
/-- **Odd-dimensional paraboloid extension estimates**: bundled $L^2 \to L^r$ bounds for
$P_d \subset F^d$ across odd dimensions $d \ge 3$ (under standard Lean axioms). -/
theorem paraboloid_extension_odd_dims :
    (∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), 18 / 5 - ε₀ > 32 / 9 ∧
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        extensionBestConst e (paraboloidFinset F 2) 2 (ENNReal.ofReal (18 / 5 - ε₀)) ≤ C) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      extensionBestConst e (paraboloidFinset F 2) 2 (ENNReal.ofReal (188 / 53 + ε)) ≤ C) ∧
    (∀ {d : ℕ}, 3 ≤ d → Odd d →
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 1 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        extensionBestConst e (paraboloidFinset F (d - 1)) 2
          (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ Real.sqrt 2) ∧
    (∀ {d l : ℕ}, 1 ≤ l → d = 4 * l + 1 →
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        extensionBestConst e (paraboloidFinset F (d - 1)) 2
          (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ Real.sqrt 2) ∧
    (∀ {d l : ℕ}, 1 ≤ l → d = 4 * l + 3 →
      ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        extensionBestConst e (paraboloidFinset F (d - 1)) 2
          (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C) :=
  ⟨paraboloid_extension_odd_dim_three,
   fun hε ↦ paraboloid_extension_odd_dim_three_prime hε,
   fun {_} hd3 _ {_} _ _ _ hq {_} he ↦
     paraboloid_extension_odd_dim_mod_four_eq_one hd3 hq he,
   fun {_ _} hl hd {_} _ _ _ hq {_} he ↦
     paraboloid_extension_odd_dim_4l_add_1 hl hd hq he,
   fun hl hd ↦ paraboloid_extension_odd_dim_4l_add_3 hl hd⟩

end ParaboloidOdd

/-! ### 5. Flat-Disk Restriction in Odd Dimensions -/

section FlatDiskOdd

/-- Three-dimensional flat-disk restriction estimate for $|F| \equiv 3 \pmod{4}$: there
exists $\varepsilon_0 > 0$ ($\varepsilon_0 < 13/5$, $18/5 - \varepsilon_0 > 32/9$) such that
$R^*_{\mathcal{F}}\bigl(\frac{36 - 10\varepsilon_0}{13 - 5\varepsilon_0} \to
\frac{18}{5} - \varepsilon_0\bigr) \lesssim 1$ uniformly. -/
theorem flatDisk_restriction_odd_dim_three :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ε₀ < 13 / 5 ∧ 18 / 5 - ε₀ > 32 / 9 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e 3
          (ENNReal.ofReal ((36 - 10 * ε₀) / (13 - 5 * ε₀)))
          (ENNReal.ofReal (18 / 5 - ε₀)) ≤ C := by
  obtain ⟨ε₀, hε₀, C₀, hC₀, hgt, hP⟩ := paraboloid_extension_odd_dim_three
  have h13 : ε₀ < 13 / 5 := by linarith
  have hr_ge : 2 * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) ≤ 18 / 5 - ε₀ := by
    norm_num; linarith
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (d := 3) (by norm_num) hr_ge
  have hp_eq : 2 * (18 / 5 - ε₀) * (((3 : ℕ) : ℝ) - 1) /
      ((18 / 5 - ε₀) * ((3 : ℕ) : ℝ) - (18 / 5 - ε₀) - 2) =
      (36 - 10 * ε₀) / (13 - 5 * ε₀) := by
    have hden_eq : (18 / 5 - ε₀) * ((3 : ℕ) : ℝ) - (18 / 5 - ε₀) - 2 =
        2 * (13 - 5 * ε₀) / 5 := by
      push_cast; ring
    rw [hden_eq, div_eq_div_iff (by linarith) (by linarith)]
    push_cast; ring
  refine ⟨ε₀, hε₀, K * C₀, mul_pos hK hC₀, h13, hgt, fun {F} _ _ _ hq {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he hC₀.le (hP hq he)).1

/-- Three-dimensional flat-disk restriction estimate over prime fields $\mathbb{F}_p$ with
$p \equiv 3 \pmod{4}$: for every $\varepsilon > 0$,
$R^*_{\mathcal{F}}\bigl(\frac{376 + 106\varepsilon}{135 + 53\varepsilon} \to
\frac{188}{53} + \varepsilon\bigr) \lesssim_\varepsilon 1$. -/
theorem flatDisk_restriction_odd_dim_three_prime {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 3
        (ENNReal.ofReal ((376 + 106 * ε) / (135 + 53 * ε)))
        (ENNReal.ofReal (188 / 53 + ε)) ≤ C := by
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (d := 3) (by norm_num)
    (r := 188 / 53 + ε) (by norm_num; linarith)
  obtain ⟨C₀, hC₀, hP⟩ := paraboloid_extension_odd_dim_three_prime hε
  have hp_eq : 2 * (188 / 53 + ε) * (((3 : ℕ) : ℝ) - 1) /
      ((188 / 53 + ε) * ((3 : ℕ) : ℝ) - (188 / 53 + ε) - 2) =
      (376 + 106 * ε) / (135 + 53 * ε) := by
    have hden_eq : (188 / 53 + ε) * ((3 : ℕ) : ℝ) - (188 / 53 + ε) - 2 =
        (270 + 106 * ε) / 53 := by
      push_cast; ring
    rw [hden_eq]
    field_simp [show 270 + 106 * ε ≠ 0 by linarith, show 135 + 53 * ε ≠ 0 by linarith]
    ring
  refine ⟨K * C₀, mul_pos hK hC₀, fun {F} _ _ _ hprime hq {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he hC₀.le (hP hprime hq he)).1

private lemma flatDisk_stein_tomas_exponent_from_mainI {d : ℕ} (hd : 2 ≤ d)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    flatDiskRStar e d
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)))
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ 3 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hr1 : 1 ≤ ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) :=
    ENNReal.one_le_ofReal.mpr (by rw [one_le_div (by linarith)]; linarith)
  exact (flatDiskRStar_anti_left e d (by norm_num) hp2 hr1).trans
    (flatDisk_sharp_L2_extension_dim hF he hd)

/-- Direct derivation of $R^*_{\mathcal{F}}\bigl(\frac{2d + 2}{d} \to \frac{2d + 2}{d - 1}
\bigr) \le 3$ for $d \ge 3$ and $|F| \equiv 1 \pmod{4}$ from the sharp $L^2$ flat-disk
extension theorem and left-exponent monotonicity (under standard Lean axioms). -/
theorem flatDisk_odd_dim_from_mainI {d : ℕ} (hd3 : 3 ≤ d)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    flatDiskRStar e d
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)))
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ 3 :=
  flatDisk_stein_tomas_exponent_from_mainI (by omega)
    (ringChar_ne_two_of_card_mod_four_eq_one hq) he

/-- Flat-disk restriction bound $R^*_{\mathcal{F}}\bigl(\frac{2d + 2}{d} \to
\frac{2d + 2}{d - 1}\bigr) \lesssim_d 1$ for $d \ge 3$ and $|F| \equiv 1 \pmod{4}$,
obtained via paraboloid-to-flat-disk Kakeya transference. -/
theorem flatDisk_restriction_odd_dim_mod_four_eq_one {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 1 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e d
        (ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)))
        (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ C := by
  obtain ⟨hr_ge, hp_eq⟩ := lemFormula_exponents_stein_tomas (by omega : 2 ≤ d)
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (by omega : 2 ≤ d) hr_ge
  refine ⟨K * Real.sqrt 2, mul_pos hK (Real.sqrt_pos.mpr (by norm_num)),
    fun {F} _ _ _ hq {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he (Real.sqrt_nonneg 2)
    (paraboloid_extension_odd_dim_mod_four_eq_one hd3 hq he)).1

/-- Direct derivation of $R^*_{\mathcal{F}}\bigl(\frac{2d + 2}{d} \to \frac{2d + 2}{d - 1}
\bigr) \le 3$ for $d = 4\ell + 1$ ($\ell \ge 1$) and $|F| \equiv 3 \pmod{4}$ from the
sharp $L^2$ flat-disk extension theorem and left-exponent monotonicity (under standard Lean
axioms). -/
theorem flatDisk_4l_add_1_from_mainI {d l : ℕ} (hl : 1 ≤ l) (hd : d = 4 * l + 1)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    flatDiskRStar e d
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)))
      (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ 3 :=
  flatDisk_stein_tomas_exponent_from_mainI (by omega)
    (ringChar_ne_two_of_card_mod_four_eq_three hq) he

/-- Flat-disk restriction bound $R^*_{\mathcal{F}}\bigl(\frac{2d + 2}{d} \to
\frac{2d + 2}{d - 1}\bigr) \lesssim_d 1$ for $d = 4\ell + 1$ ($\ell \ge 1$) and
$|F| \equiv 3 \pmod{4}$, obtained via paraboloid-to-flat-disk Kakeya transference. -/
theorem flatDisk_restriction_odd_dim_4l_add_1 {d l : ℕ} (hl : 1 ≤ l) (hd : d = 4 * l + 1) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e d
        (ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)))
        (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ C := by
  obtain ⟨hr_ge, hp_eq⟩ := lemFormula_exponents_stein_tomas (by omega : 2 ≤ d)
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (by omega : 2 ≤ d) hr_ge
  refine ⟨K * Real.sqrt 2, mul_pos hK (Real.sqrt_pos.mpr (by norm_num)),
    fun {F} _ _ _ hq {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he (Real.sqrt_nonneg 2)
    (paraboloid_extension_odd_dim_4l_add_1 hl hd hq he)).1

/-- Beyond-$L^2$ flat-disk restriction estimate for $d = 4\ell + 3$ ($\ell \ge 1$) and
$|F| \equiv 3 \pmod{4}$: $R^*_{\mathcal{F}}\bigl(\frac{2 d^2 + 2 d - 4}{d^2 - 2} \to
\frac{2d + 4}{d}\bigr) \lesssim_d 1$. -/
theorem flatDisk_restriction_odd_dim_4l_add_3 {d l : ℕ} (hl : 1 ≤ l) (hd : d = 4 * l + 3) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e d
        (ENNReal.ofReal ((2 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - 2)))
        (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C := by
  obtain ⟨hr_ge, hp_eq⟩ := lemFormula_exponents_ge_eight (by omega : 2 ≤ d)
  obtain ⟨K, hK, htrans⟩ := flatDisk_paraboloid_formula_uniform (by omega : 2 ≤ d) hr_ge
  obtain ⟨C₀, hC₀, hP⟩ := paraboloid_extension_odd_dim_4l_add_3 hl hd
  refine ⟨K * C₀, mul_pos hK hC₀, fun {F} _ _ _ hq {e} he ↦ ?_⟩
  rw [← hp_eq]
  exact (htrans he hC₀.le (hP hq he)).1

universe u in
/-- **Odd-dimensional flat-disk restriction estimates**: bundled $L^p \to L^r$ extension bounds
for $\mathcal{F} \subset F^{2d}$ across odd dimensions $d \ge 3$. -/
theorem flatDisk_restriction_odd_dims :
    (∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ε₀ < 13 / 5 ∧ 18 / 5 - ε₀ > 32 / 9 ∧
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e 3
          (ENNReal.ofReal ((36 - 10 * ε₀) / (13 - 5 * ε₀)))
          (ENNReal.ofReal (18 / 5 - ε₀)) ≤ C) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      flatDiskRStar e 3
        (ENNReal.ofReal ((376 + 106 * ε) / (135 + 53 * ε)))
        (ENNReal.ofReal (188 / 53 + ε)) ≤ C) ∧
    (∀ {d : ℕ}, 3 ≤ d → Odd d →
      ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 1 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e d
          (ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)))
          (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ C) ∧
    (∀ {d l : ℕ}, 1 ≤ l → d = 4 * l + 1 →
      ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e d
          (ENNReal.ofReal ((2 * (d : ℝ) + 2) / (d : ℝ)))
          (ENNReal.ofReal ((2 * (d : ℝ) + 2) / ((d : ℝ) - 1))) ≤ C) ∧
    (∀ {d l : ℕ}, 1 ≤ l → d = 4 * l + 3 →
      ∃ C > (0 : ℝ), ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e d
          (ENNReal.ofReal ((2 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 4) / ((d : ℝ) ^ 2 - 2)))
          (ENNReal.ofReal ((2 * (d : ℝ) + 4) / (d : ℝ))) ≤ C) :=
  ⟨flatDisk_restriction_odd_dim_three,
   fun hε ↦ flatDisk_restriction_odd_dim_three_prime hε,
   fun hd3 _ ↦ flatDisk_restriction_odd_dim_mod_four_eq_one hd3,
   fun hl hd ↦ flatDisk_restriction_odd_dim_4l_add_1 hl hd,
   fun hl hd ↦ flatDisk_restriction_odd_dim_4l_add_3 hl hd⟩

end FlatDiskOdd

/-! ### 6. Conjecture Resolution, Interpolation, Optimality, Sharpness, and Witnesses -/

section ImplicationsAndSharpness

private lemma flatDiskRStar_nonneg {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (p r : ℝ≥0∞) : 0 ≤ flatDiskRStar e d p r := by
  rw [flatDiskRStar_def]
  exact extensionBestConst_nonneg _ _ _ _

universe u in
/-- **Full solution of the flat-disk restriction conjecture in dimension $d = 2$**
($\mathcal{F} \subset F^4$), proved under standard Lean axioms via
`flatDiskConjecture_of_critical_endpoint` and `flatDisk_restriction_dim_two`. -/
theorem flatDiskConjecture_dim_two : FlatDiskConjecture.{u} 2 := by
  refine flatDiskConjecture_of_critical_endpoint (d := 2) le_rfl ?_
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun F _ _ _ hF e he ↦ ?_⟩
  have hcast : ENNReal.ofReal (2 * (2 * ((2 : ℕ) : ℝ)) / (2 * ((2 : ℕ) : ℝ) - 2)) = 4 := by
    norm_num
  rw [hcast]
  exact flatDisk_restriction_dim_two hF he

private lemma flatDisk_dim_three_interpolated_improvement_aux :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), 72 / (20 + 5 * ε₀) < 18 / 5 ∧
      1 < 72 / (20 + 5 * ε₀) ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e 3
          (ENNReal.ofReal (36 / 13))
          (ENNReal.ofReal (72 / (20 + 5 * ε₀))) ≤ C := by
  obtain ⟨ε₀, hε₀, C₁, hC₁, h13, hgt, hM3⟩ := flatDisk_restriction_odd_dim_three
  let θ : ℝ := (36 - 10 * ε₀) / 36
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; rw [div_le_one (by norm_num)]; linarith
  have hp₁_ge1 : 1 ≤ ENNReal.ofReal ((36 - 10 * ε₀) / (13 - 5 * ε₀)) :=
    ENNReal.one_le_ofReal.mpr (by rw [one_le_div (by linarith)]; linarith)
  have hr₁_ge1 : 1 ≤ ENNReal.ofReal (18 / 5 - ε₀) :=
    ENNReal.one_le_ofReal.mpr (by linarith)
  have hp_eq : (ENNReal.ofReal (36 / 13))⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (ENNReal.ofReal ((36 - 10 * ε₀) / (13 - 5 * ε₀)))⁻¹ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 36 / 13),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1), ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) (by norm_num))
        (mul_nonneg hθ0 (inv_nonneg.mpr (div_pos (by linarith) (by linarith)).le))]
    congr 1
    dsimp [θ]
    field_simp [show (36 - 10 * ε₀) ≠ 0 by linarith, show (13 - 5 * ε₀) ≠ 0 by linarith]
    ring
  have hr_eq : (ENNReal.ofReal (72 / (20 + 5 * ε₀)))⁻¹ =
      ENNReal.ofReal (1 - θ) * (4 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (ENNReal.ofReal (18 / 5 - ε₀))⁻¹ := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (div_pos (by norm_num) (by linarith)),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 18 / 5 - ε₀),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1), ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) (by norm_num))
        (mul_nonneg hθ0 (inv_nonneg.mpr (by linarith : 0 ≤ 18 / 5 - ε₀)))]
    congr 1
    dsimp [θ]
    rw [show 18 / 5 - ε₀ = (18 - 5 * ε₀) / 5 by ring]
    field_simp [show (20 + 5 * ε₀) ≠ 0 by linarith, show (18 - 5 * ε₀) ≠ 0 by linarith]
    ring
  have hlt : 72 / (20 + 5 * ε₀) < 18 / 5 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hgt1 : 1 < 72 / (20 + 5 * ε₀) := by
    rw [one_lt_div (by linarith)]
    linarith
  refine ⟨ε₀, hε₀, 3 ^ (1 - θ) * C₁ ^ θ, by positivity, hlt, hgt1,
    fun {F} _ _ _ hq {e} he ↦ ?_⟩
  have hI : flatDiskRStar e 3 2 4 ≤ 3 := by
    have h := flatDisk_sharp_L2_extension (F := F)
      (ringChar_ne_two_of_card_mod_four_eq_three hq) he (d := 3) (by norm_num)
    rwa [show ENNReal.ofReal ((2 * (2 * ((3 : ℕ) : ℝ)) + 4) / (2 * ((3 : ℕ) : ℝ) - 2)) = 4 by
      norm_num] at h
  have hinterp := extensionBestConst_interpolate_le e (flatDisk_nonempty F 3)
    (by norm_num) hp₁_ge1 (by norm_num) hr₁_ge1 ⟨hθ0, hθ1⟩ hp_eq hr_eq
  rw [← flatDiskRStar_def, ← flatDiskRStar_def, ← flatDiskRStar_def] at hinterp
  exact hinterp.trans (mul_le_mul
    (Real.rpow_le_rpow (flatDiskRStar_nonneg _ _ _ _) hI (sub_nonneg.mpr hθ1))
    (Real.rpow_le_rpow (flatDiskRStar_nonneg _ _ _ _) (hM3 hq he) hθ0)
    (Real.rpow_nonneg (flatDiskRStar_nonneg _ _ _ _) _) (by positivity))

/-- **Three-dimensional interpolated improvement past Mockenhaupt--Tao**: interpolating
`flatDisk_restriction_odd_dim_three` with the sharp $L^2$ bound
$R^*_{\mathcal{F}}(2 \to 4) \le 3$ at $d = 3$ yields $\varepsilon_0 > 0$ and $C > 0$ with
$72/(20 + 5\varepsilon_0) < 18/5$ and
$R^*_{\mathcal{F}}\bigl(36/13 \to 72/(20 + 5\varepsilon_0)\bigr) \le C$ uniformly over all
finite fields with $|F| \equiv 3 \pmod{4}$. -/
theorem flatDisk_dim_three_interpolated_improvement :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), 72 / (20 + 5 * ε₀) < 18 / 5 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F % 4 = 3 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        flatDiskRStar e 3
          (ENNReal.ofReal (36 / 13))
          (ENNReal.ofReal (72 / (20 + 5 * ε₀))) ≤ C := by
  obtain ⟨ε₀, hε₀, C, hC, hlt, _, hbound⟩ := flatDisk_dim_three_interpolated_improvement_aux
  exact ⟨ε₀, hε₀, C, hC, hlt, hbound⟩

/-! #### Sharpness of Paraboloid Extension and Transference Optimality -/

private lemma ffLpNorm_anti_of_pos {α : Type*} [Fintype α] {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (g : α → ℂ) : ffLpNorm r₂ g ≤ ffLpNorm r₁ g := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hle
  rcases eq_or_lt_of_le (ffLpNorm_nonneg r₁ g) with h0 | hpos
  · have hg : g = 0 := (ffLpNorm_eq_zero_iff hr₁ g).mp h0.symm
    subst hg
    simp [ffLpNorm_zero hr₁.ne', ffLpNorm_zero hr₂.ne']
  · have hsum : ∑ x : α, ‖g x‖ ^ r₂ ≤ ffLpNorm r₁ g ^ r₂ := by
      calc
        ∑ x : α, ‖g x‖ ^ r₂
          = ∑ x : α, ‖g x‖ ^ (r₂ - r₁) * ‖g x‖ ^ r₁ :=
            Finset.sum_congr rfl fun x _ ↦ by
              by_cases hx : g x = 0
              · simp [hx, hr₂.ne', hr₁.ne']
              · rw [← Real.rpow_add (norm_pos_iff.mpr hx), sub_add_cancel]
        _ ≤ ∑ x : α, ffLpNorm r₁ g ^ (r₂ - r₁) * ‖g x‖ ^ r₁ :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (norm_le_ffLpNorm hr₁ g x) (sub_nonneg.mpr hle))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ffLpNorm r₁ g ^ (r₂ - r₁) * ffLpNorm r₁ g ^ r₁ := by
            rw [← Finset.mul_sum, ← ffLpNorm_rpow hr₁.ne']
        _ = ffLpNorm r₁ g ^ r₂ := by rw [← Real.rpow_add hpos, sub_add_cancel]
    calc
      ffLpNorm r₂ g = (∑ x : α, ‖g x‖ ^ r₂) ^ (1 / r₂) := ffLpNorm_def r₂ g
      _ ≤ (ffLpNorm r₁ g ^ r₂) ^ (1 / r₂) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum (by positivity)
      _ = ffLpNorm r₁ g := by
          rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hr₂.ne', Real.rpow_one]

private lemma ringChar_zmod_ne_two_of_gt_two {p : ℕ} (hp2 : 2 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

private lemma pow_alpha_gt_of_prime_gt {C α B : ℝ} (hα : 0 < α) (hC : 0 ≤ C + 1)
    (hB : (C + 1) ^ α⁻¹ ≤ B) {p : ℕ} (hpB : B < (p : ℝ)) : C < (p : ℝ) ^ α := by
  have hC1 : (C + 1) ^ α⁻¹ < (p : ℝ) := hB.trans_lt hpB
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hC _) hC1 hα
  rw [← Real.rpow_mul hC, inv_mul_cancel₀ hα.ne', Real.rpow_one] at h2
  linarith

private lemma exists_prime_mod_four_gt_pow (C : ℝ) {α : ℝ} {rem : ℕ} (hrem : Nat.Coprime rem 4)
    (hα : 0 < α) (hC : 0 ≤ C + 1) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p % 4 = rem % 4 ∧ C < (p : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 ((C + 1) ^ α⁻¹))
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (by decide : (4 : ℕ) ≠ 0) hrem
  have hp2 : 2 < p := by
    have : 4 ≤ max 4 ((C + 1) ^ α⁻¹) := le_max_left _ _
    have : (4 : ℝ) < (N : ℝ) := this.trans_lt hN
    have : 4 < N := by exact_mod_cast this
    omega
  have hpB : (C + 1) ^ α⁻¹ < (p : ℝ) :=
    (le_max_right (4 : ℝ) _).trans_lt (hN.trans (by exact_mod_cast hp_gt))
  exact ⟨p, hp_prime, hp2, hp_mod, pow_alpha_gt_of_prime_gt hα hC le_rfl hpB⟩

private lemma not_bddAbove_paraboloidExt_of_bestConst_gt {m p : ℕ} [Fact p.Prime]
    {r r₀ C : ℝ} (hr0 : 0 < r) (hr_le : r ≤ r₀) (hr₀_ge1 : 1 ≤ r₀) (hC : 0 < C)
    (hgt : C < extensionBestConst (ZMod.stdAddChar (N := p)) (paraboloidFinset (ZMod p) m)
      2 (ENNReal.ofReal r₀)) :
    ∃ f : (Fin m → ZMod p) × ZMod p → ℂ,
      C * paraboloidLpNorm 2 f < ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
  have hnot : ¬ ∀ f : (Fin m → ZMod p) × ZMod p → ℂ,
      ffLpNorm r₀ (paraboloidExt (ZMod.stdAddChar (N := p)) f) ≤ C * paraboloidLpNorm 2 f := by
    rw [← extensionBestConst_paraboloidFinset_le_iff (ZMod.stdAddChar (N := p))
      (by norm_num) hr₀_ge1 hC.le, ENNReal.ofReal_ofNat]
    exact not_le_of_gt hgt
  push Not at hnot
  rcases hnot with ⟨f, hf⟩
  exact ⟨f, hf.trans_le (ffLpNorm_anti_of_pos hr0 hr_le _)⟩

private lemma extensionBestConst_paraboloidFinset_ge_of_isotropic_linear {m k p : ℕ}
    [Fact p.Prime] (L : (Fin k → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
    (hL_inj : Function.Injective L) (hL_iso : ∀ t, dotProd (L t) (L t) = 0)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) :
    (p : ℝ) ^ (((m + 1 : ℝ) - (k : ℝ)) / r₀ - ((m : ℝ) - (k : ℝ)) / 2) ≤
      extensionBestConst (ZMod.stdAddChar (N := p)) (paraboloidFinset (ZMod p) m)
        2 (ENNReal.ofReal r₀) := by
  let L' : (Fin k → ZMod p) →ₗ[ZMod p] (Fin (m + 1) → ZMod p) :=
    { toFun := fun t ↦ coordSplitEquiv (ZMod p) m (L t, 0)
      map_add' := fun t₁ t₂ ↦ by
        simp only [coordSplitEquiv_apply, map_add]
        ext i
        induction i using Fin.lastCases <;> simp
      map_smul' := fun c t ↦ by
        simp only [coordSplitEquiv_apply, map_smul, RingHom.id_apply]
        ext i
        induction i using Fin.lastCases <;> simp }
  have hL'_apply : ∀ t, L' t = coordSplitEquiv (ZMod p) m (L t, 0) := fun _ ↦ rfl
  have hL'_inj : Function.Injective L' := fun t₁ t₂ h ↦ by
    have h1 := congrArg (fun x ↦ ((coordSplitEquiv (ZMod p) m).symm x).1) h
    rw [hL'_apply, hL'_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
    exact hL_inj h1
  let W : Submodule (ZMod p) (Fin (m + 1) → ZMod p) := LinearMap.range L'
  let H : Finset (Fin (m + 1) → ZMod p) := Finset.univ.image L'
  have hH_eq : ∀ x, x ∈ H ↔ x - 0 ∈ W := fun x ↦ by
    simp [H, W]
  have hHV : H ⊆ paraboloidFinset (ZMod p) m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    rw [mem_paraboloidFinset_iff, hL'_apply, Equiv.symm_apply_apply, mem_paraboloid_iff]
    exact (hL_iso t).symm
  have hH_card : H.card = p ^ k := by
    rw [Finset.card_image_of_injective _ hL'_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hsub := extensionBestConst_ge_affineSubspace (ZMod.stdAddChar (N := p))
    (paraboloidFinset_nonempty (ZMod p) m) W 0 H hH_eq hHV (p := 2) (r := ENNReal.ofReal r₀)
    (by norm_num) (ENNReal.one_le_ofReal.mpr hr₀) ENNReal.ofReal_ne_top
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpow : ((Fintype.card (ZMod p) : ℝ) ^ (m + 1) / (H.card : ℝ)) ^
        (1 / (ENNReal.ofReal r₀).toReal) *
      ((H.card : ℝ) / ((paraboloidFinset (ZMod p) m).card : ℝ)) ^
        (1 - ((2 : ℝ≥0∞)⁻¹).toReal) =
      (p : ℝ) ^ (((m + 1 : ℝ) - (k : ℝ)) / r₀ - ((m : ℝ) - (k : ℝ)) / 2) := by
    rw [ZMod.card, hH_card, card_paraboloidFinset, ZMod.card, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_pow,
      ← Real.rpow_natCast (p : ℝ) (m + 1), ← Real.rpow_natCast (p : ℝ) k,
      ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_sub hp_pos, ← Real.rpow_sub hp_pos,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    congr 1
    push_cast
    ring
  exact hpow ▸ hsub

private def finProdTwoEquiv (k : ℕ) : (Fin k × Fin 2) ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private def finProdFourEquiv (l : ℕ) : (Fin l × Fin 4) ≃ Fin (4 * l) where
  toFun p := ⟨4 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 4, by omega⟩, ⟨i.1 % 4, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private lemma exists_isotropic_linear_of_sq_neg_one {m k p : ℕ} (hk : 2 * k ≤ m)
    {ι : ZMod p} (hι : ι ^ 2 = -1) :
    ∃ L : (Fin k → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p),
      Function.Injective L ∧ ∀ t, dotProd (L t) (L t) = 0 := by
  let L : (Fin k → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun t idx ↦
        if _ : idx.1 < 2 * k then
          if idx.1 % 2 = 0 then t ⟨idx.1 / 2, by omega⟩ else ι * t ⟨idx.1 / 2, by omega⟩
        else 0
      map_add' := fun t₁ t₂ ↦ by
        ext idx
        by_cases h1 : idx.1 < 2 * k <;> by_cases h2 : idx.1 % 2 = 0 <;> simp [h1, h2, mul_add]
      map_smul' := fun c t ↦ by
        ext idx
        by_cases h1 : idx.1 < 2 * k <;> by_cases h2 : idx.1 % 2 = 0 <;>
          simp [h1, h2, mul_left_comm] }
  refine ⟨L, fun t₁ t₂ h ↦ funext fun j ↦ ?_, fun t ↦ ?_⟩
  · have hidx := congrFun h ⟨2 * j.1, by omega⟩
    have hlt : 2 * j.1 < 2 * k := by omega
    have hmod : (2 * j.1) % 2 = 0 := by omega
    have hdiv : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    simpa [L, hlt, hmod, hdiv] using hidx
  · rw [dotProd_def]
    let eSplit : (Fin (2 * k) ⊕ Fin (m - 2 * k)) ≃ Fin m :=
      Equiv.trans (finSumFinEquiv) (finCongr (by omega))
    rw [← Fintype.sum_equiv eSplit _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    have htail : ∑ x : Fin (m - 2 * k),
        L t (eSplit (Sum.inr x)) * L t (eSplit (Sum.inr x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hge : ¬ (eSplit (Sum.inr x)).1 < 2 * k := by
        simp only [eSplit, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        omega
      simp [L, hge]
    rw [htail, add_zero, ← Fintype.sum_equiv (finProdTwoEquiv k) _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : L t (eSplit (Sum.inl (finProdTwoEquiv k (j, 0)))) = t j := by
      have hidx : (eSplit (Sum.inl (finProdTwoEquiv k (j, 0)))).1 = 2 * j.1 := by
        simp [eSplit, finProdTwoEquiv]
      have hlt : (eSplit (Sum.inl (finProdTwoEquiv k (j, 0)))).1 < 2 * k := by omega
      have hmod : (eSplit (Sum.inl (finProdTwoEquiv k (j, 0)))).1 % 2 = 0 := by omega
      have hdiv : (⟨(eSplit (Sum.inl (finProdTwoEquiv k (j, 0)))).1 / 2, by omega⟩ : Fin k) =
          j := Fin.ext (by dsimp; omega)
      simp [L, hlt, hmod, hdiv]
    have h1 : L t (eSplit (Sum.inl (finProdTwoEquiv k (j, 1)))) = ι * t j := by
      have hidx : (eSplit (Sum.inl (finProdTwoEquiv k (j, 1)))).1 = 2 * j.1 + 1 := by
        simp [eSplit, finProdTwoEquiv]
      have hlt : (eSplit (Sum.inl (finProdTwoEquiv k (j, 1)))).1 < 2 * k := by omega
      have hmod : (eSplit (Sum.inl (finProdTwoEquiv k (j, 1)))).1 % 2 ≠ 0 := by omega
      have hdiv : (⟨(eSplit (Sum.inl (finProdTwoEquiv k (j, 1)))).1 / 2, by omega⟩ : Fin k) =
          j := Fin.ext (by dsimp; omega)
      simp [L, hlt, hmod, hdiv]
    rw [h0, h1]
    calc t j * t j + ι * t j * (ι * t j) = (t j) ^ 2 * (1 + ι ^ 2) := by ring
      _ = 0 := by rw [hι]; ring

/-- **Sharpness of the planar ($d = 2$) paraboloid extension exponent**: no uniform
$L^2 \to L^r$ paraboloid extension bound holds for any $0 < r < 4$ (via
`extensionBestConst_ge_volume`, under standard Lean axioms). -/
theorem not_bddAbove_paraboloidExt_dim_two_of_lt_four {r C : ℝ} (hr0 : 0 < r) (hr4 : r < 4)
    (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ringChar (ZMod p) ≠ 2 ∧
      ∃ f : (Fin 1 → ZMod p) × ZMod p → ℂ,
        C * paraboloidLpNorm 2 f < ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
  let r₀ : ℝ := max r 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right r 1
  have hr₀_lt4 : r₀ < 4 := max_lt hr4 (by norm_num)
  let α : ℝ := 2 / r₀ - 1 / 2
  have hα_pos : 0 < α := by
    have : (1 / 2 : ℝ) < 2 / r₀ := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    dsimp [α]; linarith
  let C' : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * C
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 ((C' + 1) ^ α⁻¹))
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hp2 : 2 < p := by
    have : 2 ≤ max 2 ((C' + 1) ^ α⁻¹) := le_max_left _ _
    have : (2 : ℝ) < (N : ℝ) := this.trans_lt hN
    have : 2 < N := by exact_mod_cast this
    omega
  have hpB : (C' + 1) ^ α⁻¹ < (p : ℝ) := by
    have hle : (C' + 1) ^ α⁻¹ ≤ max 2 ((C' + 1) ^ α⁻¹) := le_max_right _ _
    have hlt : (N : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : N < p)
    exact (hle.trans_lt hN).trans hlt
  have hC'_lt : C' < (p : ℝ) ^ α := pow_alpha_gt_of_prime_gt hα_pos (by positivity) le_rfl hpB
  have hvol := extensionBestConst_ge_volume (n := 2) (ZMod.isPrimitive_stdAddChar p)
    (paraboloidFinset_nonempty (ZMod p) 1) (p := 2) (r := ENNReal.ofReal r₀) (by norm_num)
    (ENNReal.one_le_ofReal.mpr hr₀_ge1) ENNReal.ofReal_ne_top
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card (ZMod p) : ℝ) ^
        (((2 : ℕ) : ℝ) / (ENNReal.ofReal r₀).toReal) *
      ((paraboloidFinset (ZMod p) 1).card : ℝ) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ α := by
    rw [ZMod.card, card_paraboloidFinset, ZMod.card, pow_one,
      ENNReal.toReal_ofReal (by linarith), mul_assoc, ← Real.rpow_add hp_pos, Nat.cast_ofNat]
    rfl
  rw [hpow] at hvol
  have hgt : C < extensionBestConst (ZMod.stdAddChar (N := p)) (paraboloidFinset (ZMod p) 1)
      2 (ENNReal.ofReal r₀) := by
    have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * C' = C := by
      dsimp [C']
      rw [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * C' < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ α :=
      mul_lt_mul_of_pos_left hC'_lt (by positivity)
    linarith
  exact ⟨p, hfact, ringChar_zmod_ne_two_of_gt_two hp2,
    not_bddAbove_paraboloidExt_of_bestConst_gt hr0 (le_max_left r 1) hr₀_ge1 hC hgt⟩

/-- **Sharpness of the four-dimensional prime-field paraboloid extension exponent**: no uniform
$L^2 \to L^r$ paraboloid extension bound holds over odd prime fields for any $0 < r < 3$ (under
standard Lean axioms, via `not_bddAbove_paraboloidExt_dim_four_prime_of_lt_three`). -/
theorem not_bddAbove_paraboloidExt_dim_four_prime_sharpness {r C : ℝ} (hr0 : 0 < r) (hr3 : r < 3)
    (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ringChar (ZMod p) ≠ 2 ∧
      ∃ f : (Fin 3 → ZMod p) × ZMod p → ℂ,
        C * paraboloidLpNorm 2 f < ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) :=
  not_bddAbove_paraboloidExt_dim_four_prime_of_lt_three hr0 hr3 hC

/-- **Sharpness of the even-dimensional ($d \ge 4$) paraboloid extension exponent**: using an
isotropic linear subspace of dimension $d/2 - 1$ over primes $p \equiv 1 \pmod{4}$, no uniform
$L^2 \to L^r$ paraboloid extension bound holds for any $0 < r < (2d + 4)/d$ (under standard Lean
axioms). -/
theorem not_bddAbove_paraboloidExt_even_dim_ge_four_of_lt {d : ℕ} (hd4 : 4 ≤ d) (hd : Even d)
    {r C : ℝ} (hr0 : 0 < r) (hr : r < (2 * (d : ℝ) + 4) / (d : ℝ)) (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p % 4 = 1 ∧ ringChar (ZMod p) ≠ 2 ∧
      ∃ f : (Fin (d - 1) → ZMod p) × ZMod p → ℂ,
        C * paraboloidLpNorm 2 f < ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
  let r₀ : ℝ := max r 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right r 1
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hupp_gt1 : (1 : ℝ) < (2 * (d : ℝ) + 4) / (d : ℝ) := by
    rw [one_lt_div (by linarith)]; linarith
  have hr₀_lt : r₀ < (2 * (d : ℝ) + 4) / (d : ℝ) := max_lt hr hupp_gt1
  obtain ⟨j, rfl⟩ := hd
  let k : ℕ := j - 1
  have hm_eq : (j + j - 1 : ℕ) + 1 = j + j := by omega
  let α : ℝ := (((j + j - 1 : ℕ) + 1 : ℝ) - (k : ℝ)) / r₀ -
    (((j + j - 1 : ℕ) : ℝ) - (k : ℝ)) / 2
  have hα_pos : 0 < α := by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by
      have : 2 ≤ j := by omega
      exact_mod_cast this
    have hk_eq : (k : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hm1_eq : ((j + j - 1 : ℕ) + 1 : ℝ) = 2 * (j : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j + j)]; push_cast; ring
    have hm_cast : ((j + j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j + j)]; push_cast; ring
    have hlt_num : (j : ℝ) * r₀ < 2 * (j : ℝ) + 2 := by
      have h1 : r₀ * ((j + j : ℕ) : ℝ) < 2 * ((j + j : ℕ) : ℝ) + 4 :=
        (lt_div_iff₀ (by positivity)).mp hr₀_lt
      push_cast at h1; linarith
    have hpos : 0 < ((j : ℝ) + 1) / r₀ - (j : ℝ) / 2 := by
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hα_eq : α = ((j : ℝ) + 1) / r₀ - (j : ℝ) / 2 := by
      dsimp [α]; rw [hk_eq, hm1_eq, hm_cast]; ring
    linarith
  obtain ⟨p, hp_prime, hp2, hp_mod1, hC_lt⟩ :=
    exists_prime_mod_four_gt_pow C (rem := 1) (by decide : Nat.Coprime 1 4) hα_pos (by positivity)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
  obtain ⟨ι, hι⟩ := hsq
  have hι_sq : ι ^ 2 = -1 := by rw [sq]; exact hι.symm
  obtain ⟨L, hL_inj, hL_iso⟩ :=
    exists_isotropic_linear_of_sq_neg_one (m := j + j - 1) (k := k) (by omega) hι_sq
  have hge := extensionBestConst_paraboloidFinset_ge_of_isotropic_linear L hL_inj hL_iso hr₀_ge1
  have hge' : (p : ℝ) ^ α ≤ extensionBestConst (ZMod.stdAddChar (N := p))
      (paraboloidFinset (ZMod p) (j + j - 1)) 2 (ENNReal.ofReal r₀) := hge
  exact ⟨p, hfact, hp_mod1, ringChar_zmod_ne_two_of_gt_two hp2,
    not_bddAbove_paraboloidExt_of_bestConst_gt hr0 (le_max_left r 1) hr₀_ge1 hC
      (hC_lt.trans_le hge')⟩

/-- **Sharpness of the odd-dimensional ($d \ge 3$) Stein--Tomas paraboloid exponent for
$q \equiv 1 \pmod{4}$**: using an isotropic subspace of dimension $(d - 1)/2$ over primes
$p \equiv 1 \pmod{4}$, no uniform $L^2 \to L^r$ paraboloid extension bound holds for any
$0 < r < (2d + 2)/(d - 1)$ (under standard Lean axioms). -/
theorem not_bddAbove_paraboloidExt_odd_dim_mod_one_of_lt {d : ℕ} (hd3 : 3 ≤ d) (hd : Odd d)
    {r C : ℝ} (hr0 : 0 < r) (hr : r < (2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p % 4 = 1 ∧ ringChar (ZMod p) ≠ 2 ∧
      ∃ f : (Fin (d - 1) → ZMod p) × ZMod p → ℂ,
        C * paraboloidLpNorm 2 f < ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
  let r₀ : ℝ := max r 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right r 1
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hupp_gt1 : (1 : ℝ) < (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hr₀_lt : r₀ < (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) := max_lt hr hupp_gt1
  obtain ⟨k, rfl⟩ := hd
  have hk1 : 1 ≤ k := by omega
  let m : ℕ := 2 * k
  have hm_eq : 2 * k + 1 - 1 = m := by omega
  rw [hm_eq]
  let α : ℝ := (((m + 1 : ℝ) - (k : ℝ)) / r₀ - ((m : ℝ) - (k : ℝ)) / 2)
  have hα_pos : 0 < α := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hm_cast : (m : ℝ) = 2 * (k : ℝ) := by push_cast [m]; ring
    have hlt_num : (k : ℝ) * r₀ < 2 * (k : ℝ) + 2 := by
      have h1 : r₀ * (((2 * k + 1 : ℕ) : ℝ) - 1) < 2 * ((2 * k + 1 : ℕ) : ℝ) + 2 :=
        (lt_div_iff₀ (by push_cast; linarith)).mp hr₀_lt
      push_cast at h1; linarith
    have hpos : 0 < ((k : ℝ) + 1) / r₀ - (k : ℝ) / 2 := by
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hα_eq : α = ((k : ℝ) + 1) / r₀ - (k : ℝ) / 2 := by
      dsimp [α]; rw [hm_cast]; ring
    linarith
  obtain ⟨p, hp_prime, hp2, hp_mod1, hC_lt⟩ :=
    exists_prime_mod_four_gt_pow C (rem := 1) (by decide : Nat.Coprime 1 4) hα_pos (by positivity)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
  obtain ⟨ι, hι⟩ := hsq
  have hι_sq : ι ^ 2 = -1 := by rw [sq]; exact hι.symm
  obtain ⟨L, hL_inj, hL_iso⟩ :=
    exists_isotropic_linear_of_sq_neg_one (m := m) (k := k) (by dsimp [m]; omega) hι_sq
  have hge := extensionBestConst_paraboloidFinset_ge_of_isotropic_linear L hL_inj hL_iso hr₀_ge1
  exact ⟨p, hfact, hp_mod1, ringChar_zmod_ne_two_of_gt_two hp2,
    not_bddAbove_paraboloidExt_of_bestConst_gt hr0 (le_max_left r 1) hr₀_ge1 hC
      (hC_lt.trans_le hge)⟩

/-- **Sharpness of the Stein--Tomas paraboloid exponent for $d = 4\ell + 1$ and
$q \equiv 3 \pmod{4}$**: repeating the $2$-dimensional isotropic block
$(x, y, a x - b y, b x + a y) \in F^4$ (with $a^2 + b^2 = -1$) $\ell$ times produces an
isotropic subspace of dimension $2\ell$ over primes $p \equiv 3 \pmod{4}$, showing no uniform
$L^2 \to L^r$ paraboloid extension bound holds for $0 < r < (2d + 2)/(d - 1)$ (under standard
Lean axioms). -/
theorem not_bddAbove_paraboloidExt_dim_4l_add_1_mod_three_of_lt {d l : ℕ} (hl : 1 ≤ l)
    (hd : d = 4 * l + 1) {r C : ℝ} (hr0 : 0 < r)
    (hr : r < (2 * (d : ℝ) + 2) / ((d : ℝ) - 1)) (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p % 4 = 3 ∧ ringChar (ZMod p) ≠ 2 ∧
      ∃ f : (Fin (d - 1) → ZMod p) × ZMod p → ℂ,
        C * paraboloidLpNorm 2 f < ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
  subst hd
  let r₀ : ℝ := max r 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right r 1
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hupp_gt1 : (1 : ℝ) < (2 * ((4 * l + 1 : ℕ) : ℝ) + 2) / (((4 * l + 1 : ℕ) : ℝ) - 1) := by
    rw [one_lt_div (by push_cast; linarith)]; push_cast; linarith
  have hr₀_lt : r₀ < (2 * ((4 * l + 1 : ℕ) : ℝ) + 2) / (((4 * l + 1 : ℕ) : ℝ) - 1) :=
    max_lt hr hupp_gt1
  have hm_eq : 4 * l + 1 - 1 = 4 * l := rfl
  rw [hm_eq]
  let α : ℝ := (((4 * l : ℕ) + 1 : ℝ) - ((2 * l : ℕ) : ℝ)) / r₀ -
    (((4 * l : ℕ) : ℝ) - ((2 * l : ℕ) : ℝ)) / 2
  have hα_pos : 0 < α := by
    have hlt_num : (l : ℝ) * r₀ < 2 * (l : ℝ) + 1 := by
      have h1 : r₀ * (((4 * l + 1 : ℕ) : ℝ) - 1) < 2 * ((4 * l + 1 : ℕ) : ℝ) + 2 :=
        (lt_div_iff₀ (by push_cast; linarith)).mp hr₀_lt
      push_cast at h1; linarith
    have hpos : 0 < (2 * (l : ℝ) + 1) / r₀ - (l : ℝ) := by
      rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith
    have hα_eq : α = (2 * (l : ℝ) + 1) / r₀ - (l : ℝ) := by
      dsimp [α]; push_cast; ring
    linarith
  obtain ⟨p, hp_prime, hp2, hp_mod3, hC_lt⟩ :=
    exists_prime_mod_four_gt_pow C (rem := 3) (by decide : Nat.Coprime 3 4) hα_pos (by positivity)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1 : ZMod p)
  let L : (Fin (2 * l) → ZMod p) →ₗ[ZMod p] (Fin (4 * l) → ZMod p) :=
    { toFun := fun t idx ↦
        let j : ℕ := idx.1 / 4
        let x : ZMod p := t ⟨2 * j, by omega⟩
        let y : ZMod p := t ⟨2 * j + 1, by omega⟩
        if idx.1 % 4 = 0 then x
        else if idx.1 % 4 = 1 then y
        else if idx.1 % 4 = 2 then a * x - b * y
        else b * x + a * y
      map_add' := fun t₁ t₂ ↦ by
        ext idx
        by_cases h0 : idx.1 % 4 = 0 <;> by_cases h1 : idx.1 % 4 = 1 <;>
          by_cases h2 : idx.1 % 4 = 2 <;> simp [h0, h1, h2] <;> ring
      map_smul' := fun c t ↦ by
        ext idx
        by_cases h0 : idx.1 % 4 = 0 <;> by_cases h1 : idx.1 % 4 = 1 <;>
          by_cases h2 : idx.1 % 4 = 2 <;> simp [h0, h1, h2] <;> ring }
  have hL_inj : Function.Injective L := fun t₁ t₂ h ↦ funext fun s ↦ by
    have hs_lt : s.1 < 2 * l := s.2
    by_cases heven : s.1 % 2 = 0
    · have hidx := congrFun h ⟨4 * (s.1 / 2), by omega⟩
      have hmod0 : 4 * (s.1 / 2) % 4 = 0 := by omega
      have hfin : (⟨2 * (4 * (s.1 / 2) / 4), by omega⟩ : Fin (2 * l)) = s :=
        Fin.ext (by dsimp; omega)
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hidx
      simp only [hmod0, ↓reduceIte] at hidx
      rw [hfin] at hidx
      exact hidx
    · have hidx := congrFun h ⟨4 * (s.1 / 2) + 1, by omega⟩
      have hmod1 : (4 * (s.1 / 2) + 1) % 4 = 1 := by omega
      have hfin : (⟨2 * ((4 * (s.1 / 2) + 1) / 4) + 1, by omega⟩ : Fin (2 * l)) = s :=
        Fin.ext (by dsimp; omega)
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hidx
      simp only [hmod1, ↓reduceIte] at hidx
      rw [hfin] at hidx
      exact hidx
  have hL_iso : ∀ t, dotProd (L t) (L t) = 0 := fun t ↦ by
    rw [dotProd_def, ← Fintype.sum_equiv (finProdFourEquiv l) _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Fin.sum_univ_four]
    have h0 : L t (finProdFourEquiv l (j, 0)) = t ⟨2 * j.1, by omega⟩ := by
      have hdiv : (finProdFourEquiv l (j, 0)).1 / 4 = j.1 := by simp [finProdFourEquiv]
      have hmod : (finProdFourEquiv l (j, 0)).1 % 4 = 0 := by simp [finProdFourEquiv]
      simp [L, hdiv, hmod]
    have h1 : L t (finProdFourEquiv l (j, 1)) = t ⟨2 * j.1 + 1, by omega⟩ := by
      have hdiv : (finProdFourEquiv l (j, 1)).1 / 4 = j.1 := by simp [finProdFourEquiv]; omega
      have hmod : (finProdFourEquiv l (j, 1)).1 % 4 = 1 := by simp [finProdFourEquiv]
      simp [L, hdiv, hmod]
    have h2 : L t (finProdFourEquiv l (j, 2)) =
        a * t ⟨2 * j.1, by omega⟩ - b * t ⟨2 * j.1 + 1, by omega⟩ := by
      have hdiv : (finProdFourEquiv l (j, 2)).1 / 4 = j.1 := by simp [finProdFourEquiv]; omega
      have hmod : (finProdFourEquiv l (j, 2)).1 % 4 = 2 := by simp [finProdFourEquiv]
      simp [L, hdiv, hmod]
    have h3 : L t (finProdFourEquiv l (j, 3)) =
        b * t ⟨2 * j.1, by omega⟩ + a * t ⟨2 * j.1 + 1, by omega⟩ := by
      have hdiv : (finProdFourEquiv l (j, 3)).1 / 4 = j.1 := by simp [finProdFourEquiv]; omega
      have hmod : (finProdFourEquiv l (j, 3)).1 % 4 = 3 := by simp [finProdFourEquiv]
      simp [L, hdiv, hmod]
    rw [h0, h1, h2, h3]
    set x := t ⟨2 * j.1, by omega⟩
    set y := t ⟨2 * j.1 + 1, by omega⟩
    calc x * x + y * y + (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y)
        = (1 + (a ^ 2 + b ^ 2)) * (x ^ 2 + y ^ 2) := by ring
      _ = 0 := by rw [hab]; ring
  have hge := extensionBestConst_paraboloidFinset_ge_of_isotropic_linear L hL_inj hL_iso hr₀_ge1
  exact ⟨p, hfact, hp_mod3, ringChar_zmod_ne_two_of_gt_two hp2,
    not_bddAbove_paraboloidExt_of_bestConst_gt hr0 (le_max_left r 1) hr₀_ge1 hC
      (hC_lt.trans_le hge)⟩

/-- **Transference left exponent**:
$p_d(r) = \frac{2 r (d - 1)}{r d - r - 2} = 2 + \frac{4}{r(d - 1) - 2}$. -/
noncomputable def transferenceLeftExp (d : ℕ) (r : ℝ) : ℝ :=
  2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2)

/-- Definitional identity for `transferenceLeftExp`. -/
theorem transferenceLeftExp_def (d : ℕ) (r : ℝ) :
    transferenceLeftExp d r = 2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2) := by rfl

/-- Evaluation of `transferenceLeftExp`. -/
@[simp] theorem transferenceLeftExp_apply (d : ℕ) (r : ℝ) :
    transferenceLeftExp d r = 2 * r * ((d : ℝ) - 1) / (r * (d : ℝ) - r - 2) := by rfl

/-- **Strict antitone monotonicity of `transferenceLeftExp`**: for $d \ge 2$ and
$\frac{2d}{d - 1} \le r_1 < r_2$, $p_d(r_2) < p_d(r_1)$ (equivalently
$1/p_d(r_1) < 1/p_d(r_2)$). -/
theorem transferenceLeftExp_strictAnti {d : ℕ} (hd : 2 ≤ d) {r₁ r₂ : ℝ}
    (hr₁ : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ r₁) (h12 : r₁ < r₂) :
    transferenceLeftExp d r₂ < transferenceLeftExp d r₁ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hmul₁ : 2 * (d : ℝ) ≤ r₁ * ((d : ℝ) - 1) := (div_le_iff₀ hdm1_pos).mp hr₁
  have hd1 : 0 < r₁ * (d : ℝ) - r₁ - 2 := by linarith
  have hd2' : r₁ * (d : ℝ) - r₁ - 2 < r₂ * (d : ℝ) - r₂ - 2 := by nlinarith
  have hd2_pos : 0 < r₂ * (d : ℝ) - r₂ - 2 := hd1.trans hd2'
  have hform : ∀ r : ℝ, r * (d : ℝ) - r - 2 ≠ 0 →
      transferenceLeftExp d r = 2 + 4 / (r * (d : ℝ) - r - 2) := fun r hne ↦ by
    rw [transferenceLeftExp_apply, show (2 : ℝ) + 4 / (r * (d : ℝ) - r - 2) =
      (2 * (r * (d : ℝ) - r - 2) + 4) / (r * (d : ℝ) - r - 2) by
        rw [add_div, mul_div_cancel_right₀ _ hne]]
    congr 1; ring
  rw [hform r₁ hd1.ne', hform r₂ hd2_pos.ne']
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) hd1 hd2']

/-- **Optimality of smaller $r$ in the paraboloid-to-flat-disk transference formula**:
for $d \ge 2$ and $\frac{2d}{d - 1} \le r_1 \le r_2$, interpolating any transference bound at
$r_1$ with the trivial bound $R^*_{\mathcal{F}}(1 \to \infty) \le 1$ and applying
`flatDiskRStar_anti_left` yields
$R^*_{\mathcal{F}}(p_d(r_2) \to r_2) \le R^*_{\mathcal{F}}(p_d(r_1) \to r_1)^{r_1 / r_2}$. -/
theorem flatDisk_transference_mono_of_interp {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 2 ≤ d) {r₁ r₂ : ℝ}
    (hr₁ : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ r₁) (h12 : r₁ ≤ r₂) :
    flatDiskRStar e d (ENNReal.ofReal (transferenceLeftExp d r₂)) (ENNReal.ofReal r₂) ≤
      flatDiskRStar e d (ENNReal.ofReal (transferenceLeftExp d r₁)) (ENNReal.ofReal r₁) ^
        (r₁ / r₂) := by
  have h1_top : flatDiskRStar e d 1 ⊤ ≤ 1 := by
    rw [flatDiskRStar_def, extensionBestConst_le_iff e (flatDisk_nonempty F d) le_rfl le_top
      zero_le_one]
    intro f
    rw [one_mul, ambientLpNorm_top_le_iff _ (varietyLpNorm_nonneg _ _ _)]
    intro m
    calc
      ‖varietyExt e (flatDisk F d) f m‖
        ≤ ((flatDisk F d).card : ℝ)⁻¹ * ∑ x ∈ flatDisk F d, ‖f x‖ := by
          rw [varietyExt_def, norm_mul, norm_inv, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          exact Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_addChar_eq_one, mul_one]
      _ = varietyLpNorm (flatDisk F d) 1 f := (varietyLpNorm_one (flatDisk F d) f).symm
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hmul₁ : 2 * (d : ℝ) ≤ r₁ * ((d : ℝ) - 1) := (div_le_iff₀ hdm1_pos).mp hr₁
  have hmul₂ : 2 * (d : ℝ) ≤ r₂ * ((d : ℝ) - 1) := hmul₁.trans (mul_le_mul_of_nonneg_right h12
    hdm1_pos.le)
  have hr₁_gt2 : 2 < r₁ := lt_of_lt_of_le (by rw [lt_div_iff₀ hdm1_pos]; linarith) hr₁
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le h12
  have hr₂_gt2 : 2 < r₂ := hr₁_gt2.trans_le h12
  have hden₁_pos : 0 < r₁ * (d : ℝ) - r₁ - 2 := by linarith
  have hden₂_pos : 0 < r₂ * (d : ℝ) - r₂ - 2 := by linarith
  have hp₁_pos : 0 < transferenceLeftExp d r₁ := by
    rw [transferenceLeftExp_apply]; positivity
  have hp₂_pos : 0 < transferenceLeftExp d r₂ := by
    rw [transferenceLeftExp_apply]; positivity
  have hp₁_ge1 : 1 ≤ transferenceLeftExp d r₁ := by
    rw [transferenceLeftExp_apply, one_le_div hden₁_pos]; linarith
  have hp₂_ge1 : 1 ≤ transferenceLeftExp d r₂ := by
    rw [transferenceLeftExp_apply, one_le_div hden₂_pos]; linarith
  let θ : ℝ := r₁ / r₂
  have hθ0 : 0 ≤ θ := div_nonneg hr₁_pos.le hr₂_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hr₂_pos).mpr h12
  let q_inv : ℝ := (1 - θ) + θ * (transferenceLeftExp d r₁)⁻¹
  have hq_inv_pos : 0 < q_inv := by
    have hinv_le : (transferenceLeftExp d r₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp₁_ge1
    have hθ_pos : 0 < θ := div_pos hr₁_pos hr₂_pos
    have : 0 < (transferenceLeftExp d r₁)⁻¹ := inv_pos.mpr hp₁_pos
    dsimp [q_inv]; nlinarith
  have hq_inv_le1 : q_inv ≤ 1 := by
    have hinv_le : (transferenceLeftExp d r₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp₁_ge1
    dsimp [q_inv]; nlinarith
  let p_mid : ℝ := q_inv⁻¹
  have hp_mid_ge1 : 1 ≤ p_mid := (one_le_inv₀ hq_inv_pos).mpr hq_inv_le1
  have hp_mid_le : p_mid ≤ transferenceLeftExp d r₂ := by
    have hinv_le : (transferenceLeftExp d r₂)⁻¹ ≤ q_inv := by
      have hdiff : q_inv - (transferenceLeftExp d r₂)⁻¹ = (1 - r₁ / r₂) / 2 := by
        dsimp [q_inv, θ, transferenceLeftExp]
        field_simp [hr₁_pos.ne', hr₂_pos.ne', hdm1_pos.ne']
        ring
      have h0 : 0 ≤ (1 - r₁ / r₂) / 2 := div_nonneg (sub_nonneg.mpr hθ1) (by norm_num)
      linarith
    have := inv_anti₀ (inv_pos.mpr hp₂_pos) hinv_le
    simpa [p_mid] using this
  have hp_eq : (ENNReal.ofReal p_mid)⁻¹ =
      ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (ENNReal.ofReal (transferenceLeftExp d r₁))⁻¹ := by
    rw [inv_one, mul_one, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hq_inv_pos), inv_inv,
      ← ENNReal.ofReal_inv_of_pos hp₁_pos, ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) (mul_nonneg hθ0 (inv_nonneg.mpr hp₁_pos.le))]
  have hr_eq : (ENNReal.ofReal r₂)⁻¹ =
      ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * (ENNReal.ofReal r₁)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, ← ENNReal.ofReal_inv_of_pos hr₂_pos,
      ← ENNReal.ofReal_inv_of_pos hr₁_pos, ← ENNReal.ofReal_mul hθ0]
    congr 1; dsimp [θ]; field_simp [hr₁_pos.ne', hr₂_pos.ne']
  have hinterp := extensionBestConst_interpolate_le e (flatDisk_nonempty F d) le_rfl
    (ENNReal.one_le_ofReal.mpr hp₁_ge1) le_top (ENNReal.one_le_ofReal.mpr (by linarith))
    ⟨hθ0, hθ1⟩ hp_eq hr_eq
  rw [← flatDiskRStar_def, ← flatDiskRStar_def, ← flatDiskRStar_def] at hinterp
  have h1pow : flatDiskRStar e d 1 ⊤ ^ (1 - θ) ≤ 1 := by
    have hnn := flatDiskRStar_nonneg e d 1 ⊤
    exact (Real.rpow_le_rpow hnn h1_top (sub_nonneg.mpr hθ1)).trans_eq (Real.one_rpow _)
  have hstep : flatDiskRStar e d (ENNReal.ofReal p_mid) (ENNReal.ofReal r₂) ≤
      flatDiskRStar e d (ENNReal.ofReal (transferenceLeftExp d r₁)) (ENNReal.ofReal r₁) ^ θ := by
    refine hinterp.trans ?_
    calc
      flatDiskRStar e d 1 ⊤ ^ (1 - θ) *
          flatDiskRStar e d (ENNReal.ofReal (transferenceLeftExp d r₁)) (ENNReal.ofReal r₁) ^ θ
        ≤ 1 * flatDiskRStar e d (ENNReal.ofReal (transferenceLeftExp d r₁)) (ENNReal.ofReal r₁) ^
            θ :=
          mul_le_mul_of_nonneg_right h1pow
            (Real.rpow_nonneg (flatDiskRStar_nonneg _ _ _ _) _)
      _ = _ := one_mul _
  exact (flatDiskRStar_anti_left e d (ENNReal.one_le_ofReal.mpr hp_mid_ge1)
    (ENNReal.ofReal_le_ofReal hp_mid_le) (ENNReal.one_le_ofReal.mpr (by linarith))).trans hstep

/-! #### Joint Non-Vacuity Witnesses over `ZMod 3` and `ZMod 5` -/

/-- Joint non-vacuity check over $\mathbb{F}_3$ (`ZMod 3`, $q \equiv 3 \pmod{4}$):
$R^*_{P_5}(2 \to 3) \le \sqrt{2}$, $1 \le R^*_{\mathcal{F}_5}(12/5 \to 3) \le 3$
(`flatDisk_4l_add_1_from_mainI` at $\ell = 1, d = 5$), and
$1 \le R^*_{\mathcal{F}_3}(36/13 \to 72/(20 + 5\varepsilon_0)) \le C$
(`flatDisk_dim_three_interpolated_improvement`). -/
theorem beyond_l2_zmod3_joint_witness :
    (Fintype.card (ZMod 3)).Prime ∧ Fintype.card (ZMod 3) % 4 = 3 ∧ ringChar (ZMod 3) ≠ 2 ∧
      ¬ IsSquare (-1 : ZMod 3) ∧
      extensionBestConst (canonicalAddChar (ZMod 3)) (paraboloidFinset (ZMod 3) 4) 2 3 ≤
        Real.sqrt 2 ∧
      (1 ≤ flatDiskRStar (canonicalAddChar (ZMod 3)) 5 (ENNReal.ofReal (12 / 5)) 3 ∧
        flatDiskRStar (canonicalAddChar (ZMod 3)) 5 (ENNReal.ofReal (12 / 5)) 3 ≤ 3) ∧
      (∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), 72 / (20 + 5 * ε₀) < 18 / 5 ∧
        1 ≤ flatDiskRStar (canonicalAddChar (ZMod 3)) 3 (ENNReal.ofReal (36 / 13))
          (ENNReal.ofReal (72 / (20 + 5 * ε₀))) ∧
        flatDiskRStar (canonicalAddChar (ZMod 3)) 3 (ENNReal.ofReal (36 / 13))
          (ENNReal.ofReal (72 / (20 + 5 * ε₀))) ≤ C) := by
  have hprime : (Fintype.card (ZMod 3)).Prime := by rw [ZMod.card]; decide
  have hmod : Fintype.card (ZMod 3) % 4 = 3 := by rw [ZMod.card]
  have hchar : ringChar (ZMod 3) ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_three hmod
  have hns : ¬ IsSquare (-1 : ZMod 3) := not_isSquare_neg_one_of_card_mod_four_eq_three hmod
  have he := isPrimitive_canonicalAddChar (ZMod 3)
  have hP := paraboloid_extension_odd_dim_4l_add_1 (F := ZMod 3) (d := 5) (l := 1) le_rfl rfl
    hmod he
  rw [show (2 * ((5 : ℕ) : ℝ) + 2) / (((5 : ℕ) : ℝ) - 1) = 3 by norm_num,
    ENNReal.ofReal_ofNat] at hP
  have hF_lo : 1 ≤ flatDiskRStar (canonicalAddChar (ZMod 3)) 5 (ENNReal.ofReal (12 / 5)) 3 :=
    one_le_flatDiskRStar _ 5 (ENNReal.one_le_ofReal.mpr (by norm_num)) (by norm_num)
  have hF_hi := flatDisk_4l_add_1_from_mainI (F := ZMod 3) (d := 5) (l := 1) le_rfl rfl hmod he
  rw [show (2 * ((5 : ℕ) : ℝ) + 2) / ((5 : ℕ) : ℝ) = 12 / 5 by norm_num,
    show (2 * ((5 : ℕ) : ℝ) + 2) / (((5 : ℕ) : ℝ) - 1) = 3 by norm_num,
    ENNReal.ofReal_ofNat] at hF_hi
  obtain ⟨ε₀, hε₀, C, hC, hlt, hgt1, hinterp⟩ := flatDisk_dim_three_interpolated_improvement_aux
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (72 / (20 + 5 * ε₀)) :=
    ENNReal.one_le_ofReal.mpr hgt1.le
  refine ⟨hprime, hmod, hchar, hns, hP, ⟨hF_lo, hF_hi⟩, ε₀, hε₀, C, hC, hlt, ?_, hinterp hmod he⟩
  exact one_le_flatDiskRStar _ 3 (ENNReal.one_le_ofReal.mpr (by norm_num)) hr1

/-- Joint non-vacuity check over $\mathbb{F}_5$ (`ZMod 5`, $q \equiv 1 \pmod{4}$):
`flatDiskConjecture_dim_two` at `(p, r) = (4, 4)` and `(3, 6)`,
$1 \le R^*_{\mathcal{F}_2}(4 \to 4) \le \sqrt{2}$, $R^*_{P_2}(2 \to 4) \le 2^{1/4}$,
and $1 \le R^*_{\mathcal{F}_3}(8/3 \to 4) \le 3$ (`flatDisk_odd_dim_from_mainI` at $d = 3$). -/
theorem beyond_l2_zmod5_joint_witness :
    (Fintype.card (ZMod 5)).Prime ∧ Fintype.card (ZMod 5) % 4 = 1 ∧ ringChar (ZMod 5) ≠ 2 ∧
      IsSquare (-1 : ZMod 5) ∧
      extensionBestConst (canonicalAddChar (ZMod 5)) (paraboloidFinset (ZMod 5) 1) 2 4 ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) ∧
      (1 ≤ flatDiskRStar (canonicalAddChar (ZMod 5)) 2 4 4 ∧
        flatDiskRStar (canonicalAddChar (ZMod 5)) 2 4 4 ≤ Real.sqrt 2) ∧
      (∃ C > (0 : ℝ), flatDiskRStar (canonicalAddChar (ZMod 5)) 2 3 6 ≤ C) ∧
      (1 ≤ flatDiskRStar (canonicalAddChar (ZMod 5)) 3 (ENNReal.ofReal (8 / 3)) 4 ∧
        flatDiskRStar (canonicalAddChar (ZMod 5)) 3 (ENNReal.ofReal (8 / 3)) 4 ≤ 3) := by
  have hprime : (Fintype.card (ZMod 5)).Prime := by rw [ZMod.card]; decide
  have hmod : Fintype.card (ZMod 5) % 4 = 1 := by rw [ZMod.card]
  have hchar : ringChar (ZMod 5) ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hmod
  have hsq : IsSquare (-1 : ZMod 5) := isSquare_neg_one_of_card_mod_four_eq_one hmod
  have he := isPrimitive_canonicalAddChar (ZMod 5)
  have hP := paraboloid_extension_dim_two (F := ZMod 5) hchar he
  have hF2_lo : 1 ≤ flatDiskRStar (canonicalAddChar (ZMod 5)) 2 4 4 :=
    one_le_flatDiskRStar _ 2 (by norm_num) (by norm_num)
  have hF2_hi := flatDisk_restriction_dim_two (F := ZMod 5) hchar he
  obtain ⟨C, hC, hconj⟩ := (FlatDiskRestrictionConjecture_def 2).mp
    (by rw [← FlatDiskConjecture_def]; exact flatDiskConjecture_dim_two.{0})
    (by norm_num) (p := 3) (r := 6) (by norm_num) (by norm_num)
    (by rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num)
    (by rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
        norm_num)
  have hF3_lo : 1 ≤ flatDiskRStar (canonicalAddChar (ZMod 5)) 3 (ENNReal.ofReal (8 / 3)) 4 :=
    one_le_flatDiskRStar _ 3 (ENNReal.one_le_ofReal.mpr (by norm_num)) (by norm_num)
  have hF3_hi := flatDisk_odd_dim_from_mainI (F := ZMod 5) (d := 3) (by norm_num) hmod he
  rw [show (2 * ((3 : ℕ) : ℝ) + 2) / ((3 : ℕ) : ℝ) = 8 / 3 by norm_num,
    show (2 * ((3 : ℕ) : ℝ) + 2) / (((3 : ℕ) : ℝ) - 1) = 4 by norm_num,
    ENNReal.ofReal_ofNat] at hF3_hi
  refine ⟨hprime, hmod, hchar, hsq, hP, ⟨hF2_lo, hF2_hi⟩, ⟨C, hC, ?_⟩, hF3_lo, hF3_hi⟩
  rw [flatDiskRStar_def, flatDisk_def]
  exact hconj (ZMod 5) hchar (canonicalAddChar (ZMod 5)) he

end ImplicationsAndSharpness

end Papers.arxiv_2208_07784
