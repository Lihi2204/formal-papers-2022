module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Penson, K. Górska, A. Horzela, G. H.
   E. Duchamp, "Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact
   solution", arXiv:2209.06574, https://arxiv.org/abs/2209.06574, DOI:
   https://doi.org/10.54550/ECA2023V3S2R15. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Definitions and Combinatorial Identities for Brown--Tutte Numbers and Meijer G-Weights

Core definitions and elementary properties for Penson, Górska, Horzela, and Duchamp,
*Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact solution*
(`arXiv:2209.06574`, *Enumerative Combinatorics and Applications* 3:2 (2023) #S2R15):

1. **Support radius and Brown--Tutte combinatorial numbers**:
   - `tutteRadius`: $R = 4^4 / 3^3 = 256 / 27$.
   - `tuttePrefactor`: $P(M) = 2 (2M + 3)! / ((M + 2)! M!)$.
   - `brownTutte`: $A(M, n) = P(M) (4n + 2M + 1)! / (n! (3n + 2M + 3)!)$, together with
     $A(M, 0) = \mathrm{Cat}(M + 1)$ and the initial value tables for $0 \le M \le 4$.
2. **Gauss--Legendre parameter lists, normalizing constants, and Meijer G-weights**:
   - `deltaTuple` and `deltaTupleReal` for $\Delta(k, a) = (a/k, (a+1)/k, \dots, (a+k-1)/k)$.
   - `weightConst` ($r_W(M)$) and `ogfConst` ($r_G(M)$) with exact ratio $r_G(M) / r_W(M) = R$.
   - `tutteUpperParamReal`, `tutteLowerParamReal`, `tutteUpperParam`, `tutteLowerParam`.
   - `tutteWeight M x` defined directly via canonical `Real.meijerG` on `(0, R)`, and
     `tutteNormWeight M x = tutteWeight M x / brownTutte M 0`.

## Main declarations

* `Papers.arxiv_2209_06574.tutteRadius`, `Papers.arxiv_2209_06574.tuttePrefactor`,
  `Papers.arxiv_2209_06574.brownTutte`, `Papers.arxiv_2209_06574.brownTutte_zero_eq_catalan`.
* `Papers.arxiv_2209_06574.deltaTuple`, `Papers.arxiv_2209_06574.deltaTupleReal`,
  `Papers.arxiv_2209_06574.weightConst`, `Papers.arxiv_2209_06574.ogfConst`,
  `Papers.arxiv_2209_06574.ogfConst_div_weightConst`.
* `Papers.arxiv_2209_06574.tutteUpperParamReal`, `Papers.arxiv_2209_06574.tutteLowerParamReal`,
  `Papers.arxiv_2209_06574.tutteUpperParam`, `Papers.arxiv_2209_06574.tutteLowerParam`,
  `Papers.arxiv_2209_06574.meijerGSeparated_tutte`,
  `Papers.arxiv_2209_06574.tutteWeight`, `Papers.arxiv_2209_06574.tutteNormWeight`.

## Source correspondence

* `Tutte-arXiv-cor.tex`:
  - Eq. `\label{22/06-5}`: `brownTutte`.
  - Eqs. `\label{30/06-10}`--`\label{30/06-14}`: `brownTutte_zero_table`, `brownTutte_one_table`,
    `brownTutte_two_table`, `brownTutte_three_table`, `brownTutte_four_table`.
  - Eq. `\label{28/06-5}`: `brownTutte_zero_eq_catalan`.
  - Eqs. `\label{16/06-2}`, `\label{15/06-10}`: canonical `Complex.meijerGKernel`, `Real.meijerG`,
    and `MeasureTheory.holomorphicMellinInv`.
  - Eq. `\label{27.10.13-10}`: `deltaTuple`, `deltaTupleReal`.
  - Eq. `\label{28/06-6}`: `tuttePrefactor`.
  - Eqs. `\label{23/06-5}`, `\label{23/06-6}`: `weightConst`, `tutteUpperParamReal`,
    `tutteLowerParamReal`, `tutteUpperParam`, `tutteLowerParam`, `tutteWeight`, `tutteNormWeight`.
  - Eq. `\label{1/07-2}` and line 372: `ogfConst`, `ogfConst_div_weightConst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_06574

open Finset MeasureTheory Real
open scoped Nat

/-! ### 1. Support Radius and Brown--Tutte Combinatorial Sequences -/

/-- Upper endpoint $R = 4^4 / 3^3 = 256 / 27$ of the support interval $(0, R)$ of the Hausdorff
moment weight functions for the Brown--Tutte sequences. -/
@[expose] noncomputable def tutteRadius : ℝ := (4 : ℝ) ^ 4 / (3 : ℝ) ^ 3

/-- Definitional unfolding of `tutteRadius`. -/
theorem tutteRadius_def : tutteRadius = (4 : ℝ) ^ 4 / (3 : ℝ) ^ 3 := rfl

/-- Exact rational value `tutteRadius = 256 / 27`. -/
theorem tutteRadius_eq : tutteRadius = 256 / 27 := by
  rw [tutteRadius_def]; norm_num

/-- Positivity of `tutteRadius`. -/
theorem tutteRadius_pos : 0 < tutteRadius := by
  rw [tutteRadius_eq]; norm_num

/-- Nonvanishing of `tutteRadius`. -/
theorem tutteRadius_ne_zero : tutteRadius ≠ 0 := tutteRadius_pos.ne'

/-- Parameter prefactor $P(M) = 2 (2M + 3)! / ((M + 2)! M!)$ in the Brown--Tutte formula. -/
@[expose] def tuttePrefactor (M : ℕ) : ℚ :=
  (2 * ((2 * M + 3)! : ℚ)) / (((M + 2)! : ℚ) * (M ! : ℚ))

/-- Definitional unfolding of `tuttePrefactor`. -/
theorem tuttePrefactor_def (M : ℕ) :
    tuttePrefactor M = (2 * ((2 * M + 3)! : ℚ)) / (((M + 2)! : ℚ) * (M ! : ℚ)) := rfl

/-- Positivity of `tuttePrefactor M` as a rational number. -/
theorem tuttePrefactor_pos (M : ℕ) : 0 < tuttePrefactor M := by
  rw [tuttePrefactor_def]
  have h1 : (0 : ℚ) < ((2 * M + 3)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℚ) < ((M + 2)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℚ) < (M ! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- The Brown--Tutte combinatorial sequence
$$A(M, n) = \frac{2 (2M + 3)!}{(M + 2)! M!} \, \frac{(4n + 2M + 1)!}{n! (3n + 2M + 3)!},$$
defined over `ℚ`. -/
@[expose] def brownTutte (M n : ℕ) : ℚ :=
  tuttePrefactor M * (((4 * n + 2 * M + 1)! : ℚ) / ((n ! : ℚ) * ((3 * n + 2 * M + 3)! : ℚ)))

/-- Definitional unfolding of `brownTutte`. -/
theorem brownTutte_def (M n : ℕ) :
    brownTutte M n =
      tuttePrefactor M *
        (((4 * n + 2 * M + 1)! : ℚ) / ((n ! : ℚ) * ((3 * n + 2 * M + 3)! : ℚ))) := rfl

/-- Positivity of `brownTutte M n` in `ℚ`. -/
theorem brownTutte_pos (M n : ℕ) : 0 < brownTutte M n := by
  rw [brownTutte_def]
  have hP := tuttePrefactor_pos M
  have h1 : (0 : ℚ) < ((4 * n + 2 * M + 1)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℚ) < (n ! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℚ) < ((3 * n + 2 * M + 3)! : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Zeroth moment evaluation $A(M, 0) = \mathrm{Cat}(M + 1)$ in `ℚ`. -/
theorem brownTutte_zero_eq_catalan (M : ℕ) : brownTutte M 0 = (_root_.catalan (M + 1) : ℚ) := by
  rw [brownTutte_def, tuttePrefactor_def, catalan_eq_centralBinom_div,
    Nat.cast_div (Nat.succ_dvd_centralBinom (M + 1)) (by positivity), Nat.centralBinom,
    Nat.choose_eq_factorial_div_factorial (by omega)]
  have hdvd : ((M + 1)! * (2 * (M + 1) - (M + 1))!) ∣ (2 * (M + 1))! :=
    Nat.factorial_mul_factorial_dvd_factorial (by omega)
  rw [Nat.cast_div hdvd (by positivity)]
  have hsub : 2 * (M + 1) - (M + 1) = M + 1 := by omega
  rw [hsub]
  have h2M3 : ((2 * M + 3)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2M1 : ((2 * M + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hM : (M ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hM1 : ((M + 1)! : ℚ) = ((M : ℚ) + 1) * (M ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hM2 : ((M + 2)! : ℚ) = ((M : ℚ) + 2) * (((M : ℚ) + 1) * (M ! : ℚ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hM1]; push_cast; ring
  have h2M2 : ((2 * (M + 1))! : ℚ) = (2 * (M : ℚ) + 2) * ((2 * M + 1)! : ℚ) := by
    have hidx : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  simp only [Nat.mul_zero, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  push_cast
  rw [hM1, hM2, h2M2]
  field_simp [h2M3, h2M1, hM]
  ring

/-- Initial values of $A(0, n)$ for $0 \le n \le 6$: `1, 1, 3, 13, 68, 399, 2530`. -/
theorem brownTutte_zero_table :
    [brownTutte 0 0, brownTutte 0 1, brownTutte 0 2, brownTutte 0 3,
      brownTutte 0 4, brownTutte 0 5, brownTutte 0 6] =
    [1, 1, 3, 13, 68, 399, 2530] := by
  simp only [brownTutte_def, tuttePrefactor_def]
  norm_num [Nat.factorial]

/-- Initial values of $A(1, n)$ for $0 \le n \le 5$: `2, 5, 20, 100, 570, 3542`. -/
theorem brownTutte_one_table :
    [brownTutte 1 0, brownTutte 1 1, brownTutte 1 2,
      brownTutte 1 3, brownTutte 1 4, brownTutte 1 5] =
    [2, 5, 20, 100, 570, 3542] := by
  simp only [brownTutte_def, tuttePrefactor_def]
  norm_num [Nat.factorial]

/-- Initial values of $A(2, n)$ for $0 \le n \le 5$: `5, 21, 105, 595, 3675, 24150`. -/
theorem brownTutte_two_table :
    [brownTutte 2 0, brownTutte 2 1, brownTutte 2 2,
      brownTutte 2 3, brownTutte 2 4, brownTutte 2 5] =
    [5, 21, 105, 595, 3675, 24150] := by
  simp only [brownTutte_def, tuttePrefactor_def]
  norm_num [Nat.factorial]

/-- Initial values of $A(3, n)$ for $0 \le n \le 5$: `14, 84, 504, 3192, 21252, 147420`. -/
theorem brownTutte_three_table :
    [brownTutte 3 0, brownTutte 3 1, brownTutte 3 2,
      brownTutte 3 3, brownTutte 3 4, brownTutte 3 5] =
    [14, 84, 504, 3192, 21252, 147420] := by
  simp only [brownTutte_def, tuttePrefactor_def]
  norm_num [Nat.factorial]

/-- Initial values of $A(4, n)$ for $0 \le n \le 5$: `42, 330, 2310, 16170, 115500, 844074`. -/
theorem brownTutte_four_table :
    [brownTutte 4 0, brownTutte 4 1, brownTutte 4 2,
      brownTutte 4 3, brownTutte 4 4, brownTutte 4 5] =
    [42, 330, 2310, 16170, 115500, 844074] := by
  simp only [brownTutte_def, tuttePrefactor_def]
  norm_num [Nat.factorial]

/-! ### 2. Gauss--Legendre Parameter Tuples and Normalizing Constants -/

/-- The Gauss--Legendre parameter tuple $\Delta(k, a) = (a/k, (a+1)/k, \dots, (a+k-1)/k)$ in
`ℂ`. -/
@[expose] noncomputable def deltaTuple (k : ℕ) (a : ℂ) : Fin k → ℂ :=
  fun j ↦ (a + (j.val : ℂ)) / (k : ℂ)

/-- Definitional evaluation of `deltaTuple`. -/
@[simp]
theorem deltaTuple_apply (k : ℕ) (a : ℂ) (j : Fin k) :
    deltaTuple k a j = (a + (j.val : ℂ)) / (k : ℂ) := rfl

/-- Real-valued version of $\Delta(k, a)$. -/
@[expose] noncomputable def deltaTupleReal (k : ℕ) (a : ℝ) : Fin k → ℝ :=
  fun j ↦ (a + (j.val : ℝ)) / (k : ℝ)

/-- Definitional evaluation of `deltaTupleReal`. -/
@[simp]
theorem deltaTupleReal_apply (k : ℕ) (a : ℝ) (j : Fin k) :
    deltaTupleReal k a j = (a + (j.val : ℝ)) / (k : ℝ) := rfl

/-- Normalizing prefactor $r_W(M) = \frac{3^{1/2 - 2M} 2^{4M + 1/2}}{192 \sqrt{\pi}} P(M)$ for the
weight function $W_M(x)$. -/
@[expose] noncomputable def weightConst (M : ℕ) : ℝ :=
  ((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2)) /
    (192 * Real.sqrt Real.pi) * (tuttePrefactor M : ℝ)

/-- Definitional unfolding of `weightConst`. -/
theorem weightConst_def (M : ℕ) :
    weightConst M =
      ((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2)) /
        (192 * Real.sqrt Real.pi) * (tuttePrefactor M : ℝ) := rfl

/-- Positivity of `weightConst M`. -/
theorem weightConst_pos (M : ℕ) : 0 < weightConst M := by
  rw [weightConst_def]
  have hP : (0 : ℝ) < (tuttePrefactor M : ℝ) := by exact_mod_cast tuttePrefactor_pos M
  positivity

/-- Normalizing prefactor $r_G(M) = \frac{4}{81 \sqrt{\pi}} 3^{1/2 - 2M} 2^{4M + 1/2} P(M)$ for
the Meijer G representation of the ordinary generating function $G(M, z)$. -/
@[expose] noncomputable def ogfConst (M : ℕ) : ℝ :=
  (4 / (81 * Real.sqrt Real.pi)) *
    ((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2)) *
    (tuttePrefactor M : ℝ)

/-- Definitional unfolding of `ogfConst`. -/
theorem ogfConst_def (M : ℕ) :
    ogfConst M =
      (4 / (81 * Real.sqrt Real.pi)) *
        ((3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) * (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2)) *
        (tuttePrefactor M : ℝ) := rfl

/-- Positivity of `ogfConst M`. -/
theorem ogfConst_pos (M : ℕ) : 0 < ogfConst M := by
  rw [ogfConst_def]
  have hP : (0 : ℝ) < (tuttePrefactor M : ℝ) := by exact_mod_cast tuttePrefactor_pos M
  positivity

/-- Exact ratio identity $r_G(M) / r_W(M) = R = 4^4 / 3^3$. -/
theorem ogfConst_div_weightConst (M : ℕ) : ogfConst M / weightConst M = tutteRadius := by
  rw [ogfConst_def, weightConst_def, tutteRadius_eq]
  have h3 : (3 : ℝ) ^ ((1 : ℝ) / 2 - 2 * (M : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2 : (2 : ℝ) ^ (4 * (M : ℝ) + (1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hP : (tuttePrefactor M : ℝ) ≠ 0 := by exact_mod_cast (tuttePrefactor_pos M).ne'
  field_simp [h3, h2, hpi, hP]
  norm_num

/-! ### 3. Parameter Tuples and Canonical Meijer G Weight Functions -/

/-- Real upper parameter list
$(0, \Delta(3, 2M+1)) = (0, \frac{2M+1}{3}, \frac{2M+2}{3}, \frac{2M+3}{3})$ for $W_M(x)$. -/
@[expose] noncomputable def tutteUpperParamReal (M : ℕ) : Fin 4 → ℝ :=
  ![0, (2 * (M : ℝ) + 1) / 3, (2 * (M : ℝ) + 2) / 3, (2 * (M : ℝ) + 3) / 3]

/-- Definitional unfolding of `tutteUpperParamReal`. -/
theorem tutteUpperParamReal_def (M : ℕ) :
    tutteUpperParamReal M =
      ![0, (2 * (M : ℝ) + 1) / 3, (2 * (M : ℝ) + 2) / 3, (2 * (M : ℝ) + 3) / 3] := rfl

/-- Real lower parameter list
$\Delta(4, 2M-2) = (\frac{M}{2}-\frac{1}{2}, \frac{M}{2}-\frac{1}{4}, \frac{M}{2},
\frac{M}{2}+\frac{1}{4})$ for $W_M(x)$. -/
@[expose] noncomputable def tutteLowerParamReal (M : ℕ) : Fin 4 → ℝ :=
  ![((M : ℝ) - 1) / 2, (2 * (M : ℝ) - 1) / 4, (M : ℝ) / 2, (2 * (M : ℝ) + 1) / 4]

/-- Definitional unfolding of `tutteLowerParamReal`. -/
theorem tutteLowerParamReal_def (M : ℕ) :
    tutteLowerParamReal M =
      ![((M : ℝ) - 1) / 2, (2 * (M : ℝ) - 1) / 4, (M : ℝ) / 2, (2 * (M : ℝ) + 1) / 4] := rfl

/-- Complex upper parameter list $(0, \Delta(3, 2M+1))$ for $W_M(x)$. -/
@[expose] noncomputable def tutteUpperParam (M : ℕ) : Fin 4 → ℂ :=
  fun j ↦ (tutteUpperParamReal M j : ℂ)

/-- Definitional unfolding of `tutteUpperParam`. -/
theorem tutteUpperParam_def (M : ℕ) :
    tutteUpperParam M =
      ![0, (2 * (M : ℂ) + 1) / 3, (2 * (M : ℂ) + 2) / 3, (2 * (M : ℂ) + 3) / 3] := by
  ext j
  fin_cases j <;> simp [tutteUpperParam, tutteUpperParamReal]

/-- Complex lower parameter list $\Delta(4, 2M-2)$ for $W_M(x)$. -/
@[expose] noncomputable def tutteLowerParam (M : ℕ) : Fin 4 → ℂ :=
  fun j ↦ (tutteLowerParamReal M j : ℂ)

/-- Definitional unfolding of `tutteLowerParam`. -/
theorem tutteLowerParam_def (M : ℕ) :
    tutteLowerParam M =
      ![((M : ℂ) - 1) / 2, (2 * (M : ℂ) - 1) / 4, (M : ℂ) / 2, (2 * (M : ℂ) + 1) / 4] := by
  ext j
  fin_cases j
  · simp [tutteLowerParam, tutteLowerParamReal]
  · simp [tutteLowerParam, tutteLowerParamReal]
  · simp [tutteLowerParam, tutteLowerParamReal]
  · simp [tutteLowerParam, tutteLowerParamReal]

/-- Pole separation of `(4, 0, tutteUpperParamReal M, tutteLowerParamReal M)` for `Real.meijerG`. -/
theorem meijerGSeparated_tutte (M : ℕ) :
    Real.MeijerGSeparated 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) := by
  rw [Real.meijerGSeparated_iff]
  exact ⟨le_rfl, Nat.zero_le 4, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- Canonical abscissa of `Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)`
equals $\frac{3}{2} - \frac{M}{2}$. -/
theorem meijerGAbscissa_tutte (M : ℕ) :
    Real.meijerGAbscissa 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) =
      (3 : ℝ) / 2 - (M : ℝ) / 2 := by
  rw [Real.meijerGAbscissa_def]
  have hsm : (Finset.univ.filter (fun k : Fin 4 ↦ k.val < 4)) = Finset.univ := by decide
  have hsn : (Finset.univ.filter (fun j : Fin 4 ↦ j.val < 0)) = ∅ := by decide
  simp only [hsm, hsn, Finset.univ_nonempty, ↓reduceDIte, Finset.not_nonempty_empty]
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 4 ↦ -tutteLowerParamReal M k) =
      (1 : ℝ) / 2 - (M : ℝ) / 2 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;> simp [tutteLowerParamReal] <;> linarith
    · refine (show -tutteLowerParamReal M 0 = (1 : ℝ) / 2 - (M : ℝ) / 2 by
        simp [tutteLowerParamReal]; ring) ▸
        Finset.le_sup' (fun k : Fin 4 ↦ -tutteLowerParamReal M k) (Finset.mem_univ 0)
  rw [hsup]
  ring

/-- The exact weight function $W_M(x)$ solving the Hausdorff moment problem for $A(M, n)$ on
$(0, R)$, defined via canonical `Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M)
(x / tutteRadius)` (and zero outside $(0, R)$). -/
noncomputable def tutteWeight (M : ℕ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x < tutteRadius then
    weightConst M *
      Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius)
  else
    0

/-- Definitional unfolding of `tutteWeight` on `(0, R)`. -/
theorem tutteWeight_eq_of_mem_Ioo {M : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo 0 tutteRadius) :
    tutteWeight M x =
      weightConst M *
        Real.meijerG 4 0 (tutteUpperParamReal M) (tutteLowerParamReal M) (x / tutteRadius) := by
  simp [tutteWeight, hx.1, hx.2]

/-- Vanishing of `tutteWeight` outside `(0, R)`. -/
theorem tutteWeight_eq_zero_of_not_mem_Ioo {M : ℕ} {x : ℝ} (hx : x ∉ Set.Ioo 0 tutteRadius) :
    tutteWeight M x = 0 := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx0 | hxR
  · simp [tutteWeight, not_lt.mpr hx0]
  · simp [tutteWeight, not_lt.mpr hxR]

/-- Normalized weight function $\tilde{W}_M(x) = W_M(x) / A(M, 0)$ with unit zeroth moment. -/
@[expose] noncomputable def tutteNormWeight (M : ℕ) (x : ℝ) : ℝ :=
  tutteWeight M x / (brownTutte M 0 : ℝ)

/-- Definitional unfolding of `tutteNormWeight`. -/
theorem tutteNormWeight_def (M : ℕ) (x : ℝ) :
    tutteNormWeight M x = tutteWeight M x / (brownTutte M 0 : ℝ) := rfl

end Papers.arxiv_2209_06574
