module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Circular
   Figures in Elamite Mathematics", arXiv:2212.12423 (v2), https://arxiv.org/abs/2212.12423.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12423.Apusamikkum
public import Papers.arxiv_2212_12423.BarleyFieldOverlaps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sexagesimal Representations and Susa Mathematical Tablet No. 3 Approximations

Formalization of the Babylonian sexagesimal evaluations, Heron square-root iterations, and
numerical constant verifications across Sections 3.1–3.6 of Nasser Heydari and Kazuo Muroi,
*Circular Figures in Elamite Mathematics* (`arXiv:2212.12423v2`):

* **Sexagesimal place-value evaluation**:
  - `sexagesimalFrac` and `sexagesimal`: base-60 positional evaluation $n; d_1, d_2, \dots, d_k =
    n + \sum_{i=1}^k d_i \cdot 60^{-i}$.
  - Standard Old Babylonian constants `babylonianPi` ($3$), `babylonianSqrt2` ($17/12 = 1;25$),
    `babylonianSqrt3` ($7/4 = 1;45$), and the Achaemenid tablet W 23291 / SMT No. 3 Line 5
    approximation `babylonianSqrt3W23291` ($26/15 = 1;44$) derived via `babylonianHeronStep`
    ($\sqrt{a^2 + b} \approx a + \frac{b}{2a}$ at $a = 5/3, b = 2/9$, `\S 3.3`, lines 636–643).
* **Exact rational verification of SMT No. 3 constants**:
  - **Lines 16–18 (Barley-field, $a = 1$, `\S 3.1`)**: area $2/9 = 0;13,20$, length
    $17/18 = 0;56,40$, width $7/18 = 0;23,20$ (`smt3_lines16_to_18_barleyField`).
  - **Lines 19–21 (Ox-eye, $a = 1$, `\S 3.2`)**: area $9/32 = 0;16,52,30$, length
    $7/8 = 0;52,30$, width $1/2 = 0;30$ (`smt3_lines19_to_21_oxEye`).
  - **Line 5 (Overlap of two barley-fields, $r = 1$, `\S 3.3`)**: both the inscribed square
    $2 - \frac{26}{15} = \frac{4}{15} = 0;16$ and the full polyarc
    $\frac{3}{3} + 1 - \frac{26}{15} = \frac{4}{15} = 0;16$ (`smt3_line5_twoBarleyOverlap`).
  - **Line 6 (Overlap of three barley-fields, $r = 1$, `\S 3.4`, Tables 1–3)**:
    tight sexagesimal enclosure of $\sqrt{21}$ (`sqrt21_sexagesimal_bounds`), Babylonian iterations
    $x_{k+1} = \frac{1}{2}(x_k + 21/x_k)$ for $x_0 \in \{4, 5, 9/2\}$
    (`smt3_table1_sqrt21_iterates`, `smt3_table1_sqrt21_sexagesimal`), corresponding hexagon
    approximations (`smt3_table2_hexagon_approx`, `smt3_table2_hexagon_all_cells`), the closest
    cell $0.2740178571\dots$ and full $13 \times 11$ verification of Table 3
    (`smt3_table3_closest_cell`, `smt3_table3_all_cells`), exact sexagesimal
    $0;16,26,46,40 = 8881 / 32400$ (`smt3_line6_sexagesimal`), tight decimal and sexagesimal
    enclosures $0.288 < S_{\Lambda_6}(1) < 0.289$ and
    $0;17,17,12,44 < S_{\Lambda_6}(1) < 0;17,17,12,45$, and comparison of absolute ($\approx 1.4\%$)
    vs. relative ($4.8\% < \text{rel. err.} < 5.0\%$) percentage error
    (`threeBarleyOverlapArea_one_bounds_and_error`,
    `threeBarleyOverlapArea_one_sexagesimal_and_rel_error`).
  - **Lines 22–24 (*Apusamikkum*, $a = 1$, `\S 3.5`)**: area $4/9 = 0;26,40$, diagonal
    $4/3 = 1;20$, transversal $5/9 = 0;33,20$ (`smt3_lines22_to_24_apusamikkum`).
  - **Line 25 (*Apusamikkum* with three vertices, $r = 1$, `\S 3.6`)**: area
    $7/4 - 3/2 = 1/4 = 0;15$ (`smt3_line25_apusamikkumThree`).

## Main declarations

* `Papers.arxiv_2212_12423.sexagesimalFrac`,
  `Papers.arxiv_2212_12423.sexagesimal`,
  `Papers.arxiv_2212_12423.babylonianPi`,
  `Papers.arxiv_2212_12423.babylonianSqrt2`,
  `Papers.arxiv_2212_12423.babylonianSqrt3`,
  `Papers.arxiv_2212_12423.babylonianSqrt3W23291`,
  `Papers.arxiv_2212_12423.babylonianHeronStep`,
  `Papers.arxiv_2212_12423.babylonianHeronStep_three_five_thirds`.
* `Papers.arxiv_2212_12423.smt3_lines16_to_18_barleyField`,
  `Papers.arxiv_2212_12423.smt3_lines19_to_21_oxEye`,
  `Papers.arxiv_2212_12423.smt3_line5_twoBarleyOverlap`,
  `Papers.arxiv_2212_12423.sqrt21_sexagesimal_bounds`,
  `Papers.arxiv_2212_12423.smt3_table1_sqrt21_iterates`,
  `Papers.arxiv_2212_12423.smt3_table1_sqrt21_sexagesimal`,
  `Papers.arxiv_2212_12423.smt3_table2_hexagon_approx`,
  `Papers.arxiv_2212_12423.smt3_table2_hexagon_all_cells`,
  `Papers.arxiv_2212_12423.smt3_table3_closest_cell`,
  `Papers.arxiv_2212_12423.smt3_table3_all_cells`,
  `Papers.arxiv_2212_12423.smt3_line6_sexagesimal`,
  `Papers.arxiv_2212_12423.smt3_table2_x0_four_k1_exact`,
  `Papers.arxiv_2212_12423.smt3_line6_decimal_bounds`,
  `Papers.arxiv_2212_12423.threeBarleyOverlapArea_one_bounds_and_error`,
  `Papers.arxiv_2212_12423.threeBarleyOverlapArea_one_sexagesimal_and_rel_error`,
  `Papers.arxiv_2212_12423.smt3_lines22_to_24_apusamikkum`,
  `Papers.arxiv_2212_12423.smt3_line25_apusamikkumThree`.

## Source correspondence

* `CircularFigures.tex` (`arXiv:2212.12423v2`, `\S 3.1`–`\S 3.6`):
  - Lines 405–415 (SMT No. 3, Lines 16–18): `smt3_lines16_to_18_barleyField`.
  - Lines 506–512 (SMT No. 3, Lines 19–21): `smt3_lines19_to_21_oxEye`.
  - Lines 625–654,  (SMT No. 3, Line 5):
    `babylonianHeronStep_three_five_thirds`, `smt3_line5_twoBarleyOverlap`.
  - Lines 808–874, , ,  (SMT No. 3,
    Line 6): `sqrt21_sexagesimal_bounds`, `smt3_table1_sqrt21_iterates`,
    `smt3_table1_sqrt21_sexagesimal`, `smt3_table2_hexagon_approx`,
    `smt3_table2_hexagon_all_cells`, `smt3_table3_closest_cell`, `smt3_table3_all_cells`,
    `smt3_line6_sexagesimal`, `smt3_table2_x0_four_k1_exact`, `smt3_line6_decimal_bounds`,
    `threeBarleyOverlapArea_one_bounds_and_error`,
    `threeBarleyOverlapArea_one_sexagesimal_and_rel_error`.
  - Lines 945–951 (SMT No. 3, Lines 22–24): `smt3_lines22_to_24_apusamikkum`.
  - Lines 990–994 (SMT No. 3, Line 25): `smt3_line25_apusamikkumThree`.

## Source notes

* Line 840 (`\S 3.4`, Table 2, ): in the $x_0 = 4$ row, the first cell ($k = 1$)
  prints `0;14,45,56,13`, whereas $\frac{21}{32}(5 - \frac{37}{8}) = \frac{63}{256} =
  0;14,45,56,15$ (off by $2$ in the fourth sexagesimal place); the second cell ($k = 2$) prints
  `0;16,25,18,51,4`, omitting the third fractional sexagesimal digit $42$ from
  $0;16,25,42,18,51,4\dots$. Both the true values and inequalities excluding the printed figures
  are formalized in `smt3_table2_hexagon_all_cells`.
* Line 872 (`\S 3.4`): the displayed percentage formula divides $|S_{\Lambda_6}(1) - 0;16,26,46,40|$
  by $S_{\Lambda_6}(1) \approx 0;17,17,12,\dots$ (relative error), which lies in $(4.8\%, 5.0\%)$,
  whereas the stated value $1.4\%$ is the absolute error $|S_{\Lambda_6}(1) - 0;16,26,46,40| \times
  100\% \approx 1.40\%$. Formalized in `threeBarleyOverlapArea_one_bounds_and_error` and
  `threeBarleyOverlapArea_one_sexagesimal_and_rel_error`.
-/

@[expose] public section

namespace Papers.arxiv_2212_12423

open Set
open scoped Real

/-! ### Sexagesimal Evaluation and Standard Babylonian Constants -/

section Sexagesimal

/-- Fractional sexagesimal expansion $0; d_1, d_2, \dots, d_k = \sum_{i=1}^k d_i \cdot 60^{-i}$. -/
def sexagesimalFrac : List ℚ → ℚ
  | [] => 0
  | d :: ds => d / 60 + sexagesimalFrac ds / 60

/-- Positional sexagesimal evaluation $n; d_1, d_2, \dots, d_k =
n + \sum_{i=1}^k d_i \cdot 60^{-i}$. -/
def sexagesimal (intPart : ℚ) (digits : List ℚ) : ℚ :=
  intPart + sexagesimalFrac digits

/-- Definitional unfolding of `sexagesimal`. -/
theorem sexagesimal_def (intPart : ℚ) (digits : List ℚ) :
    sexagesimal intPart digits = intPart + sexagesimalFrac digits := rfl

/-- Standard Babylonian approximation $\pi \approx 3$. -/
def babylonianPi : ℚ := 3

/-- Standard Babylonian approximation $\sqrt{2} \approx \frac{17}{12} = 1;25$. -/
def babylonianSqrt2 : ℚ := 17 / 12

/-- Standard Babylonian approximation $\sqrt{3} \approx \frac{7}{4} = 1;45$. -/
def babylonianSqrt3 : ℚ := 7 / 4

/-- Refined Babylonian approximation $\sqrt{3} \approx \frac{26}{15} = 1;44$ used in tablet
W 23291 and SMT No. 3 Line 5 (`\S 3.3`, line 633). -/
def babylonianSqrt3W23291 : ℚ := 26 / 15

/-- One step of the Babylonian square-root iteration $x \mapsto \frac{1}{2}(x + s / x)$ (`\S 3.4`,
line 808). -/
def babylonianHeronStep (s x : ℚ) : ℚ :=
  (x + s / x) / 2

/-- Sexagesimal identities $1;25 = 17/12$, $1;45 = 7/4$, and $1;44 = 26/15$. -/
theorem babylonian_root_sexagesimal :
    sexagesimal 1 [25] = babylonianSqrt2 ∧
      sexagesimal 1 [45] = babylonianSqrt3 ∧
      sexagesimal 1 [44] = babylonianSqrt3W23291 := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianSqrt2, babylonianSqrt3, babylonianSqrt3W23291]

/-- Derivation of $\sqrt{3} \approx \frac{26}{15}$ from $\sqrt{a^2 + b} \approx a + \frac{b}{2a}$
at $a = \frac{5}{3}$ and $b = \frac{2}{9}$ (`\S 3.3`, lines 637–643). -/
theorem babylonianHeronStep_three_five_thirds :
    let a : ℚ := 5 / 3
    let b : ℚ := 2 / 9
    a ^ 2 + b = 3 ∧ a + b / (2 * a) = babylonianSqrt3W23291 ∧
      babylonianHeronStep 3 a = babylonianSqrt3W23291 := by
  norm_num [babylonianSqrt3W23291, babylonianHeronStep]

end Sexagesimal

/-! ### Rational Verifications of SMT No. 3 Constants -/

section SMT3Constants

/-- Verification of SMT No. 3, Lines 16–18 (Barley-field with $a = 1$, `\S 3.1`, lines 405–415):
- Line 16 (area): $\frac{2(\pi_{\mathrm{Bab}} - 2)}{\pi_{\mathrm{Bab}}^2} = \frac{2}{9} = 0;13,20$.
- Line 17 (length): $\frac{2\sqrt{2}_{\mathrm{Bab}}}{\pi_{\mathrm{Bab}}} = \frac{17}{18} = 0;56,40$.
- Line 18 (width):
  $\frac{2(2 - \sqrt{2}_{\mathrm{Bab}})}{\pi_{\mathrm{Bab}}} = \frac{7}{18} = 0;23,20$. -/
theorem smt3_lines16_to_18_barleyField :
    2 * (babylonianPi - 2) / babylonianPi ^ 2 = sexagesimal 0 [13, 20] ∧
      2 * babylonianSqrt2 / babylonianPi = sexagesimal 0 [56, 40] ∧
      2 * (2 - babylonianSqrt2) / babylonianPi = sexagesimal 0 [23, 20] := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianPi, babylonianSqrt2]

/-- Verification of SMT No. 3, Lines 19–21 (Ox-eye with $a = 1$, `\S 3.2`, lines 506–512):
- Line 19 (area):
  $\frac{3}{2\pi_{\mathrm{Bab}}} - \frac{9\sqrt{3}_{\mathrm{Bab}}}{8\pi_{\mathrm{Bab}}^2} =
  \frac{9}{32} = 0;16,52,30$.
- Line 20 (length): $\frac{3\sqrt{3}_{\mathrm{Bab}}}{2\pi_{\mathrm{Bab}}} = \frac{7}{8} = 0;52,30$.
- Line 21 (width): $\frac{3}{2\pi_{\mathrm{Bab}}} = \frac{1}{2} = 0;30$. -/
theorem smt3_lines19_to_21_oxEye :
    3 / (2 * babylonianPi) - 9 * babylonianSqrt3 / (8 * babylonianPi ^ 2) =
        sexagesimal 0 [16, 52, 30] ∧
      3 * babylonianSqrt3 / (2 * babylonianPi) = sexagesimal 0 [52, 30] ∧
      3 / (2 * babylonianPi) = sexagesimal 0 [30] := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianPi, babylonianSqrt3]

/-- Verification of SMT No. 3, Line 5 (Overlap of two barley-fields with $r = 1$, `\S 3.3`,
lines 625–654, ):
- With $\sqrt{3} \approx 7/4$, the inscribed square area $2 - 7/4 = 1/4 = 0;15$.
- With $\sqrt{3} \approx 26/15$ and $\pi \approx 3$, both the inscribed square area
  $2 - 26/15 = 4/15 = 0;16$ and the full polyarc area $3/3 + 1 - 26/15 = 4/15 = 0;16$. -/
theorem smt3_line5_twoBarleyOverlap :
    2 - babylonianSqrt3 = sexagesimal 0 [15] ∧
      2 - babylonianSqrt3W23291 = sexagesimal 0 [16] ∧
      babylonianPi / 3 + 1 - babylonianSqrt3W23291 = sexagesimal 0 [16] := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianPi, babylonianSqrt3, babylonianSqrt3W23291]

/-- Tight sexagesimal enclosure of $\sqrt{21}$ matching `CircularFigures.tex` (`\S 3.4`, line 808):
$4;34,57,16,21,0,23,51 < \sqrt{21} < 4;34,57,16,21,0,23,52$. -/
theorem sqrt21_sexagesimal_bounds :
    sexagesimal 4 [34, 57, 16, 21, 0, 23, 51] < Real.sqrt 21 ∧
      Real.sqrt 21 < sexagesimal 4 [34, 57, 16, 21, 0, 23, 52] := by
  have hlo : sexagesimal 4 [34, 57, 16, 21, 0, 23, 51] ^ 2 < 21 := by
    norm_num [sexagesimal, sexagesimalFrac]
  have hhi : 21 < sexagesimal 4 [34, 57, 16, 21, 0, 23, 52] ^ 2 := by
    norm_num [sexagesimal, sexagesimalFrac]
  have hpos_lo : (0 : ℝ) ≤ sexagesimal 4 [34, 57, 16, 21, 0, 23, 51] := by
    norm_num [sexagesimal, sexagesimalFrac]
  have hpos_hi : (0 : ℝ) < sexagesimal 4 [34, 57, 16, 21, 0, 23, 52] := by
    norm_num [sexagesimal, sexagesimalFrac]
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt hpos_lo]
    exact_mod_cast hlo
  · rw [Real.sqrt_lt' hpos_hi]
    exact_mod_cast hhi

/-- Verification of Table 1 (, `\S 3.4`, lines 817–821): the first three
Babylonian iterates $x_1, x_2, x_3$ of $x_{k+1} = \frac{1}{2}(x_k + 21 / x_k)$ starting from
$x_0 = 4$, $x_0 = 5$, and $x_0 = 4;30 = 9/2$. -/
theorem smt3_table1_sqrt21_iterates :
    let f := babylonianHeronStep 21
    f 4 = 37 / 8 ∧ f (f 4) = 2713 / 592 ∧ f (f (f 4)) = 14720113 / 3212192 ∧
      f 5 = 23 / 5 ∧ f (f 5) = 527 / 115 ∧ f (f (f 5)) = 277727 / 60605 ∧
      f (9 / 2) = 55 / 12 ∧ f (f (9 / 2)) = 6049 / 1320 ∧
        f (f (f (9 / 2))) = 73180801 / 15969360 := by
  norm_num [babylonianHeronStep]

/-- Sexagesimal representations of all 9 iterates in Table 1 (, `\S 3.4`,
lines 817–821), truncating each non-terminating iterate to five sexagesimal places. -/
theorem smt3_table1_sqrt21_sexagesimal :
    let f := babylonianHeronStep 21
    f 4 = sexagesimal 4 [37, 30] ∧
      (sexagesimal 4 [34, 57, 58, 22, 42] < f (f 4) ∧
        f (f 4) < sexagesimal 4 [34, 57, 58, 22, 43]) ∧
      (sexagesimal 4 [34, 57, 16, 21, 3] < f (f (f 4)) ∧
        f (f (f 4)) < sexagesimal 4 [34, 57, 16, 21, 4]) ∧
      f 5 = sexagesimal 4 [36] ∧
      (sexagesimal 4 [34, 57, 23, 28, 41] < f (f 5) ∧
        f (f 5) < sexagesimal 4 [34, 57, 23, 28, 42]) ∧
      (sexagesimal 4 [34, 57, 16, 21, 0] < f (f (f 5)) ∧
        f (f (f 5)) < sexagesimal 4 [34, 57, 16, 21, 1]) ∧
      f (9 / 2) = sexagesimal 4 [35] ∧
      (sexagesimal 4 [34, 57, 16, 21, 49] < f (f (9 / 2)) ∧
        f (f (9 / 2)) < sexagesimal 4 [34, 57, 16, 21, 50]) ∧
      (sexagesimal 4 [34, 57, 16, 21, 0] < f (f (f (9 / 2))) ∧
        f (f (f (9 / 2))) < sexagesimal 4 [34, 57, 16, 21, 1]) := by
  rcases smt3_table1_sqrt21_iterates with ⟨h41, h42, h43, h51, h52, h53, h91, h92, h93⟩
  dsimp only
  rw [h43, h42, h41, h53, h52, h51, h93, h92, h91]
  norm_num [sexagesimal, sexagesimalFrac]

/-- Verification of Table 2 (, `\S 3.4`, lines 840–844): evaluations of
$\frac{3 \cdot (7/4)}{8} (5 - x_k)$ at the iterates of Table 1 (e.g. $x_0 = 5, k = 1$ gives
$0;15,45$ and $x_0 = 4;30, k = 1$ gives $0;16,24,22,30$). -/
theorem smt3_table2_hexagon_approx :
    let f := babylonianHeronStep 21
    let g (x : ℚ) := 3 * babylonianSqrt3 / 8 * (5 - x)
    g (f 5) = sexagesimal 0 [15, 45] ∧
      g (f (9 / 2)) = sexagesimal 0 [16, 24, 22, 30] ∧
      sexagesimal 0 [16, 26, 9, 53] < g (f (f (f 5))) ∧
      g (f (f (f 5))) < sexagesimal 0 [16, 26, 9, 54] := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianSqrt3, babylonianHeronStep]

/-- Full verification of all 9 cells of Table 2 (, `\S 3.4`, lines 840–844)
for $g(x) = \frac{3 \cdot (7/4)}{8} (5 - x)$, including the two transcription discrepancies in
line 840 ($x_0 = 4, k = 1$ prints $0;14,45,56,13$ instead of $0;14,45,56,15$, and $x_0 = 4, k = 2$
omits the third fractional digit $42$ from $0;16,25,42,18,51,4$). -/
theorem smt3_table2_hexagon_all_cells :
    let f := babylonianHeronStep 21
    let g (x : ℚ) := 3 * babylonianSqrt3 / 8 * (5 - x)
    g (f 4) = sexagesimal 0 [14, 45, 56, 15] ∧
      g (f 4) ≠ sexagesimal 0 [14, 45, 56, 13] ∧
      (sexagesimal 0 [16, 25, 42, 18, 51, 4] < g (f (f 4)) ∧
        g (f (f 4)) < sexagesimal 0 [16, 25, 42, 18, 51, 5]) ∧
      g (f (f 4)) ≠ sexagesimal 0 [16, 25, 18, 51, 4] ∧
      (sexagesimal 0 [16, 26, 9, 53, 40] < g (f (f (f 4))) ∧
        g (f (f (f 4))) < sexagesimal 0 [16, 26, 9, 53, 41]) ∧
      g (f 5) = sexagesimal 0 [15, 45] ∧
      (sexagesimal 0 [16, 26, 5, 13, 2] < g (f (f 5)) ∧
        g (f (f 5)) < sexagesimal 0 [16, 26, 5, 13, 3]) ∧
      (sexagesimal 0 [16, 26, 9, 53, 42] < g (f (f (f 5))) ∧
        g (f (f (f 5))) < sexagesimal 0 [16, 26, 9, 53, 43]) ∧
      g (f (9 / 2)) = sexagesimal 0 [16, 24, 22, 30] ∧
      (sexagesimal 0 [16, 26, 9, 53, 10] < g (f (f (9 / 2))) ∧
        g (f (f (9 / 2))) < sexagesimal 0 [16, 26, 9, 53, 11]) ∧
      (sexagesimal 0 [16, 26, 9, 53, 42] < g (f (f (f (9 / 2)))) ∧
        g (f (f (f (9 / 2)))) < sexagesimal 0 [16, 26, 9, 53, 43]) := by
  rcases smt3_table1_sqrt21_iterates with ⟨h41, h42, h43, h51, h52, h53, h91, h92, h93⟩
  dsimp only
  rw [h43, h42, h41, h53, h52, h51, h93, h92, h91]
  norm_num [sexagesimal, sexagesimalFrac, babylonianSqrt3]

/-- Verification of the closest cell $0.2740178571\dots$ in Table 3 (,
`\S 3.4`, line 855), arising from $\sqrt{3} \approx \frac{62}{35}$ and $\sqrt{21} \approx
\frac{367}{80}$. -/
theorem smt3_table3_closest_cell :
    let val : ℚ := 3 * (62 / 35) / 8 * (5 - 367 / 80)
    val = 3069 / 11200 ∧
      (2740178571 : ℚ) / 10 ^ 10 < val ∧ val < (2740178572 : ℚ) / 10 ^ 10 := by
  norm_num

/-- Full verification of all $13 \times 11 = 143$ cells of Table 3 (,
`squareroots.eps`, `\S 3.4`, line 855): none of the 143 values of
$g(a, b) = \frac{3a}{8}(5 - b)$ equals the scribe's target $0;16,26,46,40$, and the shaded cell
$(62/35, 367/80) \mapsto 3069/11200$ strictly minimizes $|g(a, b) - 0;16,26,46,40|$ among all
distinct cell values. -/
theorem smt3_table3_all_cells :
    let r3 : List ℚ :=
      [2, 7 / 4, 43 / 24, 26 / 15, 73 / 40, 97 / 56, 37 / 20, 62 / 35,
        139 / 80, 26 / 15, 7 / 4, 157 / 84, 229 / 132]
    let c21 : List ℚ :=
      [37 / 8, 55 / 12, 179 / 39, 55 / 12, 625 / 136, 697 / 152, 23 / 5,
        1009 / 220, 527 / 115, 367 / 80, 23 / 5]
    let g (a b : ℚ) : ℚ := 3 * a / 8 * (5 - b)
    let target : ℚ := sexagesimal 0 [16, 26, 46, 40]
    r3.length = 13 ∧ c21.length = 11 ∧
      (62 / 35 : ℚ) ∈ r3 ∧ (367 / 80 : ℚ) ∈ c21 ∧
      g (62 / 35) (367 / 80) = 3069 / 11200 ∧
      (∀ a ∈ r3, ∀ b ∈ c21, g a b ≠ target ∧
        (g a b ≠ 3069 / 11200 → |3069 / 11200 - target| < |g a b - target|)) := by
  have htarget : sexagesimal 0 [16, 26, 46, 40] = 8881 / 32400 := by
    norm_num [sexagesimal, sexagesimalFrac]
  dsimp only
  rw [htarget]
  simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, true_and]
  norm_num

/-- Exact rational value of the SMT No. 3 Line 6 constant $0;16,26,46,40 = \frac{8881}{32400}$
(`\S 3.4`, line 670). -/
theorem smt3_line6_sexagesimal :
    sexagesimal 0 [16, 26, 46, 40] = 8881 / 32400 := by
  norm_num [sexagesimal, sexagesimalFrac]

/-- Exact rational value $\frac{63}{256} = 0;14,45,56,15$ for Table 2 (,
`\S 3.4`, line 840) at $x_0 = 4, k = 1$. -/
theorem smt3_table2_x0_four_k1_exact :
    3 * babylonianSqrt3 / 8 * (5 - babylonianHeronStep 21 4) = 63 / 256 ∧
      (63 / 256 : ℚ) = sexagesimal 0 [14, 45, 56, 15] := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianSqrt3, babylonianHeronStep]

/-- Nine-digit decimal bounds connecting $0;16,26,46,40 = \frac{8881}{32400}$ to the decimal
`0.274104938` in `CircularFigures.tex` (`\S 3.4`, line 855). -/
theorem smt3_line6_decimal_bounds :
    (274104938 : ℚ) / 10 ^ 9 < sexagesimal 0 [16, 26, 46, 40] ∧
      sexagesimal 0 [16, 26, 46, 40] < (274104939 : ℚ) / 10 ^ 9 := by
  rw [smt3_line6_sexagesimal]
  norm_num

/-- Verification of SMT No. 3, Lines 22–24 (*Apusamikkum* with $a = 1$, `\S 3.5`, lines 945–951):
- Line 22 (area): $\frac{16 - 4\pi_{\mathrm{Bab}}}{\pi_{\mathrm{Bab}}^2} = \frac{4}{9} = 0;26,40$.
- Line 23 (diagonal): $\frac{4}{\pi_{\mathrm{Bab}}} = \frac{4}{3} = 1;20$.
- Line 24 (transversal):
  $\frac{4(\sqrt{2}_{\mathrm{Bab}} - 1)}{\pi_{\mathrm{Bab}}} = \frac{5}{9} = 0;33,20$. -/
theorem smt3_lines22_to_24_apusamikkum :
    (16 - 4 * babylonianPi) / babylonianPi ^ 2 = sexagesimal 0 [26, 40] ∧
      4 / babylonianPi = sexagesimal 1 [20] ∧
      4 * (babylonianSqrt2 - 1) / babylonianPi = sexagesimal 0 [33, 20] := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianPi, babylonianSqrt2]

/-- Verification of SMT No. 3, Line 25 (*Apusamikkum* with three vertices and $r = 1$, `\S 3.6`,
lines 990–994): $\sqrt{3}_{\mathrm{Bab}} - \frac{\pi_{\mathrm{Bab}}}{2} = \frac{1}{4} = 0;15$. -/
theorem smt3_line25_apusamikkumThree :
    babylonianSqrt3 - babylonianPi / 2 = sexagesimal 0 [15] := by
  norm_num [sexagesimal, sexagesimalFrac, babylonianPi, babylonianSqrt3]

end SMT3Constants

/-! ### Tight Enclosure and Error Analysis for $S_{\Lambda_6}(1)$ (`\S 3.4`, line 872) -/

section ThreeBarleyErrorBounds

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact (Real.sin_lt hpos).le

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_cos.sub (by continuity)).continuousOn
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
        ring
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg ht.le]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sin.sub (by continuity)).continuousOn
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        convert (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)) using 1
        · ext s; dsimp
        · norm_num; ring
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        convert (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)) using 1
        · ext s; dsimp
        · norm_num; ring
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos ht.le]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp at h0
  linarith

private lemma cos_le_one_sub_sq_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((by continuity : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24).sub
        Real.continuous_cos).continuousOn
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have hd : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1
        ring
      rw [hd.deriv]
      linarith [sub_cube_div_six_le_sin ht.le]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp at h0
  linarith

private lemma sin_le_sub_cube_add_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((by continuity : Continuous fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120).sub
        Real.continuous_sin).continuousOn
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have hd : HasDerivAt (fun s : ℝ ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
          ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
        convert (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t) using 1
        · ext s; dsimp
        · norm_num; ring
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
          ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
        convert (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t) using 1
        · ext s; dsimp
        · norm_num; ring
      rw [hd.deriv]
      linarith [cos_le_one_sub_sq_add_fourth ht.le]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp at h0
  linarith

/-- Rigorous enclosure of `threeBarleyOverlapArea 1` (`0.288 < S_{\Lambda_6}(1) < 0.289`,
corresponding to $0;17,17,12,\dots$) and comparison of the absolute percentage error
($\approx 1.4\%$) and relative percentage error ($> 4.8\%$) of the SMT No. 3 Line 6 constant
$8881 / 32400 = 0;16,26,46,40$ (`\S 3.4`, lines 871–873). -/
theorem threeBarleyOverlapArea_one_bounds_and_error :
    let exact := threeBarleyOverlapArea 1
    let approx : ℝ := (sexagesimal 0 [16, 26, 46, 40] : ℝ)
    0.288 < exact ∧ exact < 0.289 ∧
      1.38 < |exact - approx| * 100 ∧ |exact - approx| * 100 < 1.49 ∧
      4.8 < |exact - approx| / |exact| * 100 := by
  have hpi3 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have h3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h6_lo : (2.44948 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h6_hi : Real.sqrt 6 < (2.44950 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h7_lo : (2.64575 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h7_hi : Real.sqrt 7 < (2.64576 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h14_lo : (3.74165 : ℝ) < Real.sqrt 14 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h14_hi : Real.sqrt 14 < (3.74166 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set u : ℝ := (Real.sqrt 14 - Real.sqrt 6) / 8
  have hu_lo : (0.161518 : ℝ) < u := by dsimp [u]; linarith
  have hu_hi : u < (0.161523 : ℝ) := by dsimp [u]; linarith
  have hu_ge : (-1 : ℝ) ≤ u := by linarith
  have hu_le : u ≤ (1 : ℝ) := by linarith
  have hasin_lo : (0.16222 : ℝ) < Real.arcsin u := by
    have hsin_lt : Real.sin 0.16222 < u := by
      have hsin := sin_le_sub_cube_add_fifth (by norm_num : (0 : ℝ) ≤ 0.16222)
      linarith [show (0.16222 : ℝ) - 0.16222 ^ 3 / 6 + 0.16222 ^ 5 / 120 < 0.161518 by norm_num]
    have hmono := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin_lt hu_le
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at hmono
  have hasin_hi : Real.arcsin u < (0.16225 : ℝ) := by
    have hlt_sin : u < Real.sin 0.16225 := by
      have hsin := sub_cube_div_six_le_sin (by norm_num : (0 : ℝ) ≤ 0.16225)
      linarith [show (0.161523 : ℝ) < 0.16225 - 0.16225 ^ 3 / 6 by norm_num]
    have hmono := Real.arcsin_lt_arcsin hu_ge hlt_sin (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at hmono
  have hexact_def : threeBarleyOverlapArea 1 =
      6 * Real.arcsin u + 3 / 4 * (Real.sqrt 3 - Real.sqrt 7) := by
    rw [threeBarleyOverlapArea_def]
    simp [u]
  have hexact_lo : (0.28803 : ℝ) < threeBarleyOverlapArea 1 := by linarith
  have hexact_hi : threeBarleyOverlapArea 1 < (0.28824 : ℝ) := by linarith
  have happrox : ((sexagesimal 0 [16, 26, 46, 40] : ℚ) : ℝ) = 8881 / 32400 := by
    rw [smt3_line6_sexagesimal]; norm_num
  dsimp only
  rw [happrox]
  have habs_diff : |threeBarleyOverlapArea 1 - 8881 / 32400| =
      threeBarleyOverlapArea 1 - 8881 / 32400 :=
    abs_of_pos (by linarith)
  have habs_exact : |threeBarleyOverlapArea 1| = threeBarleyOverlapArea 1 :=
    abs_of_pos (by linarith)
  rw [habs_diff, habs_exact]
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  linarith

private lemma one_sub_sq_add_fourth_sub_sixth_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hmono : MonotoneOn
      (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_cos.sub (by continuity)).continuousOn
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have hd : HasDerivAt
          (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
          ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub
              ((hasDerivAt_pow 6 t).div_const 720)) using 1
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt
          (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
          ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub
              ((hasDerivAt_pow 6 t).div_const 720)) using 1
        ring
      rw [hd.deriv]
      linarith [sin_le_sub_cube_add_fifth ht.le]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp at h0
  linarith

private lemma sub_cube_add_fifth_sub_seventh_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have hmono : MonotoneOn
      (fun t : ℝ ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sin.sub (by continuity)).continuousOn
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have hd : HasDerivAt
          (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
          (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
        convert (Real.hasDerivAt_sin t).sub
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub
              ((hasDerivAt_pow 7 t).div_const 5040)) using 1
        · ext s; dsimp
        · norm_num; ring
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt
          (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
          (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
        convert (Real.hasDerivAt_sin t).sub
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub
              ((hasDerivAt_pow 7 t).div_const 5040)) using 1
        · ext s; dsimp
        · norm_num; ring
      rw [hd.deriv]
      linarith [one_sub_sq_add_fourth_sub_sixth_le_cos ht.le]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  simp at h0
  linarith

/-- Companion tight sexagesimal enclosure and two-sided relative error bound for
`threeBarleyOverlapArea 1` (`\S 3.4`, lines 871–873):
$0;17,17,12,44 < S_{\Lambda_6}(1) < 0;17,17,12,45$ and
$4.8 < \frac{|S_{\Lambda_6}(1) - 0;16,26,46,40|}{|S_{\Lambda_6}(1)|} \times 100 < 5.0$,
explicitly refuting the claimed $1.4\%$ relative error at line 872. -/
theorem threeBarleyOverlapArea_one_sexagesimal_and_rel_error :
    let exact := threeBarleyOverlapArea 1
    let approx : ℝ := (sexagesimal 0 [16, 26, 46, 40] : ℝ)
    sexagesimal 0 [17, 17, 12, 44] < exact ∧
      exact < sexagesimal 0 [17, 17, 12, 45] ∧
      4.8 < |exact - approx| / |exact| * 100 ∧
      |exact - approx| / |exact| * 100 < 5.0 ∧
      |exact - approx| / |exact| * 100 ≠ 1.4 := by
  have hpi3 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have h3_lo : (1.7320508075 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < (1.7320508076 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h6_lo : (2.4494897427 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h6_hi : Real.sqrt 6 < (2.4494897428 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h7_lo : (2.6457513110 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h7_hi : Real.sqrt 7 < (2.6457513111 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h14_lo : (3.7416573867 : ℝ) < Real.sqrt 14 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h14_hi : Real.sqrt 14 < (3.7416573868 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set u : ℝ := (Real.sqrt 14 - Real.sqrt 6) / 8
  have hu_lo : (0.1615209554875 : ℝ) < u := by dsimp [u]; linarith
  have hu_hi : u < (0.1615209555125 : ℝ) := by dsimp [u]; linarith
  have hu_ge : (-1 : ℝ) ≤ u := by linarith
  have hu_le : u ≤ (1 : ℝ) := by linarith
  have hasin_lo : (0.162231650 : ℝ) < Real.arcsin u := by
    have hsin_lt : Real.sin 0.162231650 < u := by
      have hsin := sin_le_sub_cube_add_fifth (by norm_num : (0 : ℝ) ≤ 0.162231650)
      linarith [show (0.162231650 : ℝ) - 0.162231650 ^ 3 / 6 + 0.162231650 ^ 5 / 120 <
        0.1615209554875 by norm_num]
    have hmono := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin_lt hu_le
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at hmono
  have hasin_hi : Real.arcsin u < (0.162231653 : ℝ) := by
    have hlt_sin : u < Real.sin 0.162231653 := by
      have hsin := sub_cube_add_fifth_sub_seventh_le_sin (by norm_num : (0 : ℝ) ≤ 0.162231653)
      linarith [show (0.1615209555125 : ℝ) <
        0.162231653 - 0.162231653 ^ 3 / 6 + 0.162231653 ^ 5 / 120 -
          0.162231653 ^ 7 / 5040 by norm_num]
    have hmono := Real.arcsin_lt_arcsin hu_ge hlt_sin (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at hmono
  have hexact_def : threeBarleyOverlapArea 1 =
      6 * Real.arcsin u + 3 / 4 * (Real.sqrt 3 - Real.sqrt 7) := by
    rw [threeBarleyOverlapArea_def]
    simp [u]
  have hexact_lo : (0.2881145223 : ℝ) < threeBarleyOverlapArea 1 := by linarith
  have hexact_hi : threeBarleyOverlapArea 1 < (0.2881145405 : ℝ) := by linarith
  have hs44 : ((sexagesimal 0 [17, 17, 12, 44] : ℚ) : ℝ) < 0.2881145223 := by
    have hq : sexagesimal 0 [17, 17, 12, 44] < 2881145223 / 10000000000 := by
      norm_num [sexagesimal, sexagesimalFrac]
    have hr : ((sexagesimal 0 [17, 17, 12, 44] : ℚ) : ℝ) <
        ((2881145223 / 10000000000 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hq
    push_cast at hr
    linarith
  have hs45 : (0.2881145405 : ℝ) < (sexagesimal 0 [17, 17, 12, 45] : ℚ) := by
    have hq : 2881145405 / 10000000000 < sexagesimal 0 [17, 17, 12, 45] := by
      norm_num [sexagesimal, sexagesimalFrac]
    have hr : ((2881145405 / 10000000000 : ℚ) : ℝ) <
        ((sexagesimal 0 [17, 17, 12, 45] : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hq
    push_cast at hr
    linarith
  have happrox : ((sexagesimal 0 [16, 26, 46, 40] : ℚ) : ℝ) = 8881 / 32400 := by
    rw [smt3_line6_sexagesimal]; norm_num
  dsimp only
  rw [happrox]
  have habs_diff : |threeBarleyOverlapArea 1 - 8881 / 32400| =
      threeBarleyOverlapArea 1 - 8881 / 32400 :=
    abs_of_pos (by linarith)
  have habs_exact : |threeBarleyOverlapArea 1| = threeBarleyOverlapArea 1 :=
    abs_of_pos (by linarith)
  rw [habs_diff, habs_exact]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    linarith
  · have hgt : (4.8 : ℝ) < (threeBarleyOverlapArea 1 - 8881 / 32400) /
        threeBarleyOverlapArea 1 * 100 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      linarith
    linarith

end ThreeBarleyErrorBounds

end Papers.arxiv_2212_12423
