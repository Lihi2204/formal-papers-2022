module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12982.MarkoffCantor
public import Papers.arxiv_2210_12982.TSingularityBranches

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The T-Weight Cantor Set, Quadratic T-Spectrum, and Affine Equivalence

Section 7, Part III (lines 2139–2239) of Markus Perling, *Unfocused notes on the Markoff equation
and T-Singularities* (`arXiv:2210.12982v1`), in `namespace Papers.arxiv_2210_12982` under
standard Lean axioms.

## Main declarations & source correspondence

- **Slopes, limits & CF convergence (lines 2139–2147)**: `tQuotient`, `tSlope`, `tSlope_eq`,
  `markoff_tSlope_bounds`, `markoff_tQuotient_bounds`, `tPathLimit`, `inv_tPathLimit_eq`,
  `tPathLimit_bounds`, `tPathLimit_pos`, `irrational_tPathLimit`, `tendsto_markoff_tSlope`,
  `tendsto_markoff_div_wG`, `tendsto_cfNat_tSingCF`, `tPathLimit_strictAnti_lex`,
  `inv_tPathLimit_strictMono_lex`, `tPathLimit_injective`.
- **Quadratic T-spectrum & opposite-period symmetry (lines 2141–2212,
  Figure `\label{quadraticfig2}`)**:
  `tPeriodLeft`, `tPeriodRight`, `tPathLimit_left_const_R`, `tPathLimit_right_const_L`,
  `tPeriod_rootTriple`, `tPathLimit_const_L`, `tPathLimit_const_R`, `tPeriod_zipWith_add`.
- **T-singularity Cantor set `\mathfrak{T}` (lines 2213–2239, Theorem `\label{tcantor}`)**:
  `tMarkoffA`, `tMarkoffB`, `tLeftEnd`, `tRightEnd`, `tInterval`, `tGap`, `tMarkoffA_eq_affine`,
  `tMarkoffB_eq_affine`, `tLeftEnd_eq_affine`, `tRightEnd_eq_affine`, `tMarkoffA_eq`,
  `tMarkoffB_eq`, `tInterval_len`, `tGap_len`, `tCantorScheme`, `tCantorSet`,
  `tCantorSet_eq_image`, `tCantorSet_eq_cantorSet`, `tCantorSet_eq_sdiff_iUnion_gap`,
  `volume_tCantorSet`, `dimH_tCantorSet`, `tcantor`.

## Formalization Notes

None (Figure `\label{quadraticfig2}` reuses the symbol `\mathfrak{l}_p` for the limits of `g / w_g`
instead of `g / r_g` from Section 4).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open GenContFract (continuant continuantMatrix simpStepMatrix)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_12982

/-! ### 1. T-Slopes, Path Limits `tPathLimit`, and Continued-Fraction Convergence -/

/-- Quotient `g / w_g` attached to a regular Markoff triple `T`. -/
noncomputable def tQuotient (T : RegularMarkoffTriple) : ℝ := (T.g : ℝ) / T.wG
/-- Definitional formula for `tQuotient`. -/
theorem tQuotient_def (T : RegularMarkoffTriple) : tQuotient T = (T.g : ℝ) / T.wG := by rfl

/-- T-slope `w_g / g` attached to a regular Markoff triple `T`. -/
noncomputable def tSlope (T : RegularMarkoffTriple) : ℝ := (T.wG : ℝ) / T.g
/-- Definitional formula for `tSlope`. -/
theorem tSlope_def (T : RegularMarkoffTriple) : tSlope T = (T.wG : ℝ) / T.g := by rfl

/-- Affine slope relation `w_g / g = 3 (r_g / g) - 1`. -/
theorem tSlope_eq (T : RegularMarkoffTriple) :
    tSlope T = 3 * ((T.rG : ℝ) / T.g) - 1 := by
  have hg : (T.g : ℝ) ≠ 0 := by exact_mod_cast T.g_pos.ne'
  have hw : (T.wG : ℝ) = 3 * T.rG - T.g := by exact_mod_cast (affine_transform T).2.1
  rw [tSlope_def, hw]; field_simp [hg]

private lemma inv_left_end_val : ((7 + 3 * √(5 : ℝ)) / 2)⁻¹ = (7 - 3 * √5) / 2 :=
  inv_eq_of_mul_eq_one_right <| by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma inv_right_end_val : ((16 + 3 * √(32 : ℝ)) / 8)⁻¹ = 3 * √2 - 4 := by
  have h32 : √(32 : ℝ) = 4 * √2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  exact inv_eq_of_mul_eq_one_right <| by
    rw [h32]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma seven_sub_three_sqrt5_pos : 0 < (7 - 3 * √(5 : ℝ)) / 2 := by
  have hlt : 3 * √(5 : ℝ) < 7 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

private lemma three_sqrt2_sub_four_pos : 0 < 3 * √(2 : ℝ) - 4 := by
  have hlt : (4 : ℝ) < 3 * √(2 : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

/-- Strict T-slope enclosure `(7 - 3√5) / 2 < w_g / g < 3√2 - 4` for every regular triple. -/
theorem markoff_tSlope_bounds (T : RegularMarkoffTriple) :
    (7 - 3 * √5) / 2 < tSlope T ∧ tSlope T < 3 * √2 - 4 := by
  obtain ⟨hlo, hhi⟩ := markoff_slope_bounds T
  rw [tSlope_eq]; constructor <;> linarith

/-- Strict T-quotient enclosure `(16 + 3√32) / 8 < g / w_g < (7 + 3√5) / 2`. -/
theorem markoff_tQuotient_bounds (T : RegularMarkoffTriple) :
    (16 + 3 * √32) / 8 < tQuotient T ∧ tQuotient T < (7 + 3 * √5) / 2 := by
  obtain ⟨hlo, hhi⟩ := markoff_tSlope_bounds T
  have hinv : (tSlope T)⁻¹ = tQuotient T := by
    rw [tSlope_def, tQuotient_def, inv_div]
  have hp1 : 0 < (7 - 3 * √(5 : ℝ)) / 2 := seven_sub_three_sqrt5_pos
  have h2 : ((3 * √(2 : ℝ) - 4))⁻¹ = (16 + 3 * √32) / 8 := by
    rw [← inv_right_end_val, inv_inv]
  have h5 : (((7 - 3 * √(5 : ℝ)) / 2))⁻¹ = (7 + 3 * √5) / 2 := by
    rw [← inv_left_end_val, inv_inv]
  exact ⟨h2 ▸ hinv ▸ inv_strictAnti₀ (hp1.trans hlo) hhi,
    h5 ▸ hinv ▸ inv_strictAnti₀ hp1 hlo⟩

/-- Limit `\mathfrak{l}^T_p = (3 / pathLimit p - 1)⁻¹` of `g_n / w_n` along `p : InfPath`. -/
noncomputable def tPathLimit (p : InfPath) : ℝ := 1 / (3 / pathLimit p - 1)
/-- Definitional formula for `tPathLimit`. -/
theorem tPathLimit_def (p : InfPath) : tPathLimit p = 1 / (3 / pathLimit p - 1) := by rfl

/-- Affine slope relation `1 / tPathLimit p = 3 (1 / pathLimit p) - 1`. -/
theorem inv_tPathLimit_eq (p : InfPath) :
    1 / tPathLimit p = 3 * (1 / pathLimit p) - 1 := by
  rw [tPathLimit_def, one_div_one_div]; ring

private lemma inv_tPathLimit_bounds (p : InfPath) :
    (7 - 3 * √5) / 2 ≤ 1 / tPathLimit p ∧ 1 / tPathLimit p ≤ 3 * √2 - 4 := by
  obtain ⟨hlo, hhi⟩ := pathLimit_bounds p
  have hp12 : 0 < 1 + √(2 : ℝ) := by positivity
  have hc2 : (1 + √(2 : ℝ))⁻¹ = √2 - 1 := inv_eq_of_mul_eq_one_right <| by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hc5 : (((3 + √(5 : ℝ)) / 2))⁻¹ = (3 - √5) / 2 := inv_eq_of_mul_eq_one_right <| by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hlo1 : (3 - √5) / 2 ≤ 1 / pathLimit p := by
    simpa [one_div, hc5] using inv_anti₀ (pathLimit_pos p) hhi
  have hhi1 : 1 / pathLimit p ≤ √2 - 1 := by
    simpa [one_div, hc2] using inv_anti₀ hp12 hlo
  rw [inv_tPathLimit_eq]; constructor <;> linarith

/-- Closed T-quotient enclosure `(16 + 3√32) / 8 ≤ tPathLimit p ≤ (7 + 3√5) / 2`. -/
theorem tPathLimit_bounds (p : InfPath) :
    (16 + 3 * √32) / 8 ≤ tPathLimit p ∧ tPathLimit p ≤ (7 + 3 * √5) / 2 := by
  obtain ⟨hlo, hhi⟩ := inv_tPathLimit_bounds p
  have hp1 : 0 < (7 - 3 * √(5 : ℝ)) / 2 := seven_sub_three_sqrt5_pos
  have h2 : ((3 * √(2 : ℝ) - 4))⁻¹ = (16 + 3 * √32) / 8 := by
    rw [← inv_right_end_val, inv_inv]
  have h5 : (((7 - 3 * √(5 : ℝ)) / 2))⁻¹ = (7 + 3 * √5) / 2 := by
    rw [← inv_left_end_val, inv_inv]
  have hinv : (1 / tPathLimit p)⁻¹ = tPathLimit p := by rw [one_div, inv_inv]
  exact ⟨h2 ▸ hinv ▸ inv_anti₀ (hp1.trans_le hlo) hhi,
    h5 ▸ hinv ▸ inv_anti₀ hp1 hlo⟩

/-- Every T-quotient path limit `tPathLimit p` is strictly positive. -/
theorem tPathLimit_pos (p : InfPath) : 0 < tPathLimit p :=
  lt_of_lt_of_le (by positivity) (tPathLimit_bounds p).1

/-- Every `tPathLimit p` is irrational. -/
theorem irrational_tPathLimit (p : InfPath) : Irrational (tPathLimit p) := by
  rintro ⟨q, hq⟩
  have hinv : (q : ℝ)⁻¹ = 3 / pathLimit p - 1 := by
    rw [hq, tPathLimit_def, one_div, inv_inv]
  have hp_pos : 0 < pathLimit p := pathLimit_pos p
  have h3 : (q : ℝ)⁻¹ + 1 = 3 / pathLimit p := by linarith
  have h1 : pathLimit p = 3 / ((q : ℝ)⁻¹ + 1) := by rw [h3]; field_simp [hp_pos.ne']
  have hrat : pathLimit p = ((3 / (q⁻¹ + 1) : ℚ) : ℝ) := by push_cast; exact h1
  exact (irrational_pathLimit p).ne_rat _ hrat

/-- Convergence of `w_g / g` along any infinite path `p` to `1 / tPathLimit p`. -/
theorem tendsto_markoff_tSlope (p : InfPath) :
    Tendsto (fun n ↦ tSlope (markoffAt (p.prefixPath n))) atTop (𝓝 (1 / tPathLimit p)) := by
  have h1 := ((tendsto_const_nhds (x := (3 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_markoff_div_rG p)
      (pathLimit_pos p).ne')).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show 3 * (1 / pathLimit p) - 1 = 1 / tPathLimit p from (inv_tPathLimit_eq p).symm] at h1
  refine h1.congr fun n ↦ ?_
  rw [tSlope_eq]; simp only [Pi.div_apply, one_div_div]

/-- Convergence of `g / w_g` along any infinite path `p` to `tPathLimit p`. -/
theorem tendsto_markoff_div_wG (p : InfPath) :
    Tendsto (fun n ↦ tQuotient (markoffAt (p.prefixPath n))) atTop (𝓝 (tPathLimit p)) := by
  have hinv := (tendsto_markoff_tSlope p).inv₀ (one_div_ne_zero (tPathLimit_pos p).ne')
  rw [one_div, inv_inv] at hinv
  refine hinv.congr fun n ↦ ?_
  rw [tSlope_def, tQuotient_def, inv_div]

private lemma g_ge_length_add_five (u : TreePath) : (u.length : ℤ) + 5 ≤ (markoffAt u).g := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih =>
    have he := (markoffAt u).e_pos; have hf2 := (markoffAt u).two_le_f
    have heg := (markoffAt u).e_lt_g; have hfg := (markoffAt u).f_lt_g
    cases d <;> simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      markoffAt_snoc_L, markoffAt_snoc_R, RegularMarkoffTriple.leftMut_g,
      RegularMarkoffTriple.rightMut_g] <;> nlinarith

/-- Convergence of `(cfNat (tSingCF (markoffAt (p.prefixPath n))) : ℝ)` to `tPathLimit p`. -/
theorem tendsto_cfNat_tSingCF (p : InfPath) :
    Tendsto (fun n ↦ (cfNat (tSingCF (markoffAt (p.prefixPath n))) : ℝ))
      atTop (𝓝 (tPathLimit p)) := by
  have hinv : Tendsto (fun n ↦
      ((markoffAt (p.prefixPath n)).g : ℝ) * (markoffAt (p.prefixPath n)).wG) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt B
      refine ⟨N, fun n hn ↦ ?_⟩
      have hg : (N : ℝ) + 5 ≤ (markoffAt (p.prefixPath n)).g := by
        have h5 := g_ge_length_add_five (p.prefixPath n)
        rw [InfPath.prefixPath_length] at h5
        have : (N : ℤ) + 5 ≤ (markoffAt (p.prefixPath n)).g := by omega
        exact_mod_cast this
      have hw : (1 : ℝ) ≤ (markoffAt (p.prefixPath n)).wG := by
        exact_mod_cast (markoffAt (p.prefixPath n)).wG_bounds.1
      nlinarith
  have hcorr : Tendsto (fun n ↦
      (1 - 1 / (((markoffAt (p.prefixPath n)).g : ℝ) *
        (markoffAt (p.prefixPath n)).wG))⁻¹) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hinv)
    simpa using h0.inv₀ (by norm_num)
  have hprod := (tendsto_markoff_div_wG p).mul hcorr
  rw [mul_one] at hprod
  refine hprod.congr fun n ↦ ?_
  set T := markoffAt (p.prefixPath n)
  have hg : (0 : ℝ) < T.g := by exact_mod_cast T.g_pos
  have hw1 : (1 : ℝ) ≤ T.wG := by exact_mod_cast T.wG_bounds.1
  have hw : (0 : ℝ) < T.wG := by linarith
  have hgw : (1 : ℝ) < (T.g : ℝ) * T.wG := by
    have h5 : (5 : ℝ) ≤ T.g := by exact_mod_cast T.five_le_g
    nlinarith
  have hcf := congrArg (Rat.cast : ℚ → ℝ) (cfNat_tSingCF T)
  push_cast at hcf
  rw [hcf, tQuotient_def]
  field_simp [hg.ne', hw.ne', (show (T.g : ℝ) * T.wG - 1 ≠ 0 by linarith)]

/-- Strict anti-monotonicity of `tPathLimit` with respect to `InfPath.LexLt`. -/
theorem tPathLimit_strictAnti_lex {p q : InfPath} (h : InfPath.LexLt p q) :
    tPathLimit q < tPathLimit p := by
  have hp : 0 < 1 / tPathLimit p := by
    linarith [(inv_tPathLimit_bounds p).1, seven_sub_three_sqrt5_pos]
  have hlt : 1 / tPathLimit p < 1 / tPathLimit q := by
    rw [inv_tPathLimit_eq, inv_tPathLimit_eq]
    linarith [inv_pathLimit_strictMono_lex h]
  have hinv := inv_strictAnti₀ hp hlt
  simpa [one_div] using hinv

/-- Strict monotonicity of `1 / tPathLimit` with respect to `InfPath.LexLt`. -/
theorem inv_tPathLimit_strictMono_lex {p q : InfPath} (h : InfPath.LexLt p q) :
    1 / tPathLimit p < 1 / tPathLimit q := by
  rw [inv_tPathLimit_eq, inv_tPathLimit_eq]
  linarith [inv_pathLimit_strictMono_lex h]

/-- `tPathLimit : InfPath → ℝ` is injective. -/
theorem tPathLimit_injective : Function.Injective tPathLimit := fun p q heq ↦
  (InfPath.lexLt_trichotomy p q).elim (fun h ↦ absurd heq (tPathLimit_strictAnti_lex h).ne')
    fun h ↦ h.elim id fun h ↦ absurd heq (tPathLimit_strictAnti_lex h).ne

/-! ### 2. Quadratic T-Spectrum and Opposite-Position Period Sum `9` -/

/-- Purely periodic period `[a_1, ..., a_{2s-1}, a_{2s} - 1, 1, 8]` on the `p L \bar{R}` branch. -/
def tPeriodLeft (T : RegularMarkoffTriple) : List ℕ :=
  (tSingCF T).dropLast ++ [(tSingCF T).getLast! - 1, 1, 8]
/-- Definitional formula for `tPeriodLeft`. -/
theorem tPeriodLeft_def (T : RegularMarkoffTriple) :
    tPeriodLeft T = (tSingCF T).dropLast ++ [(tSingCF T).getLast! - 1, 1, 8] := by rfl

/-- Purely periodic period `[a_{2s} - 1, a_{2s-1}, ..., a_1, 8, 1]` on the `p R \bar{L}` branch. -/
def tPeriodRight (T : RegularMarkoffTriple) : List ℕ :=
  [(tSingCF T).getLast! - 1] ++ (tSingCF T).reverse.tail ++ [8, 1]
/-- Definitional formula for `tPeriodRight`. -/
theorem tPeriodRight_def (T : RegularMarkoffTriple) :
    tPeriodRight T = [(tSingCF T).getLast! - 1] ++ (tSingCF T).reverse.tail ++ [8, 1] := by rfl

private lemma tPeriodLeft_ne_nil (T : RegularMarkoffTriple) : tPeriodLeft T ≠ [] := by
  simp [tPeriodLeft]

private lemma tPeriodRight_ne_nil (T : RegularMarkoffTriple) : tPeriodRight T ≠ [] := by
  simp [tPeriodRight]

private lemma tPeriodLeft_pos (T : RegularMarkoffTriple) : ∀ x ∈ tPeriodLeft T, 0 < x := by
  intro x hx
  have hl : 2 ≤ (tSingCF T).getLast! := two_le_getLast!_tSingCF T
  simp only [tPeriodLeft, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl | rfl
  · exact pos_of_mem_tSingCF T x (List.dropLast_subset _ hx)
  · omega
  · omega
  · omega

private lemma tPeriodRight_pos (T : RegularMarkoffTriple) : ∀ x ∈ tPeriodRight T, 0 < x := by
  intro x hx
  have hl : 2 ≤ (tSingCF T).getLast! := two_le_getLast!_tSingCF T
  simp only [tPeriodRight, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | hx) | rfl | rfl
  · omega
  · exact pos_of_mem_tSingCF T x (List.mem_reverse.mp (List.mem_of_mem_tail hx))
  · omega
  · omega

private lemma two_le_length_tPeriodLeft (T : RegularMarkoffTriple) :
    2 ≤ (tPeriodLeft T).length := by
  simp [tPeriodLeft]

private lemma two_le_length_tPeriodRight (T : RegularMarkoffTriple) :
    2 ≤ (tPeriodRight T).length := by
  simp [tPeriodRight]

private lemma cast_continuant_Z (l : List ℕ) :
    ((continuant l : ℕ) : ℤ) = continuant (l.map (Nat.cast : ℕ → ℤ)) :=
  (continuant_map_natCast (R := ℤ) l).symm

private lemma continuant_tSingCF_matrix (T : RegularMarkoffTriple) :
    continuantMatrix ((tSingCF T).map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![T.g ^ 2, T.g * T.wG + 1], ![T.g * T.wG - 1, T.g * T.vG - 9]] := by
  have hg : (T.g.natAbs : ℤ) = T.g := Int.natAbs_of_nonneg T.g_pos.le
  have hw : (T.wG.natAbs : ℤ) = T.wG := Int.natAbs_of_nonneg T.wG_bounds.1.le
  have h1 : 1 ≤ T.g.natAbs * T.wG.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr T.g_pos.ne') (Int.natAbs_pos.mpr T.wG_bounds.1.ne')
  have hne : (tSingCF T).map (Nat.cast : ℕ → ℤ) ≠ [] := by simp [tSingCF_ne_nil T]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [GenContFract.continuantMatrix_zero_zero, continuant_map_natCast, continuant_tSingCF,
      Nat.cast_pow, hg]
  · rw [GenContFract.continuantMatrix_zero_one_eq_dropLast hne, ← List.map_dropLast,
      continuant_map_natCast, continuant_tSingCF_dropLast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, hg, hw]
  · rw [GenContFract.continuantMatrix_one_zero_eq_tail hne, ← List.map_tail,
      continuant_map_natCast, continuant_tSingCF_tail, Nat.cast_sub h1, Nat.cast_mul,
      Nat.cast_one, hg, hw]
  · obtain ⟨x, r, hx⟩ := List.exists_cons_of_ne_nil (tSingCF_ne_nil T)
    have h2 : 2 ≤ (tSingCF T).length := two_le_length_tSingCF T
    have hr_ne : r ≠ [] := fun h0 ↦ by rw [hx, h0] at h2; simp at h2
    have h11 : continuantMatrix ((tSingCF T).map (Nat.cast : ℕ → ℤ)) 1 1 =
        continuantMatrix (r.map (Nat.cast : ℕ → ℤ)) 0 1 := by
      rw [hx, List.map_cons, GenContFract.continuantMatrix_cons, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp
    rw [h11, GenContFract.continuantMatrix_zero_one_eq_dropLast (by simp [hr_ne]),
      ← List.map_dropLast, continuant_map_natCast, show r.dropLast = (tSingCF T).tail.dropLast by
        rw [hx, List.tail_cons], continuant_tSingCF_tail_dropLast]

private lemma tPeriodRight_continuants (T : RegularMarkoffTriple) :
    let p := tPeriodRight T
    ((continuant p : ℕ) : ℤ) = 9 * T.g ^ 2 - 8 * T.g * T.wG - T.g * T.vG - 1 ∧
      ((continuant p.tail : ℕ) : ℤ) = 9 * T.g * T.wG + T.g * T.vG ∧
      ((continuant p.dropLast : ℕ) : ℤ) = 8 * T.g ^ 2 - 7 * T.g * T.wG - T.g * T.vG ∧
      ((continuant p.tail.dropLast : ℕ) : ℤ) = 8 * T.g * T.wG + T.g * T.vG - 1 := by
  set a := tSingCF T; set p := tPeriodRight T
  have ha_ne : a ≠ [] := tSingCF_ne_nil T
  have hlast : 2 ≤ a.getLast! := two_le_getLast!_tSingCF T
  have hrev_eq : a.reverse = a.getLast! :: a.reverse.tail := by
    have hdl := List.dropLast_append_getLast ha_ne
    have hge : a.getLast ha_ne = a.getLast! := by
      have haux : ∀ (l : List ℕ) (hl : l ≠ []), l.getLast hl = l.getLast! := by
        intro l hl
        induction l with | nil => exact absurd rfl hl | cons _ xs ih =>
          cases xs <;> [rfl; exact ih (List.cons_ne_nil _ _)]
      exact haux a ha_ne
    have hr := congrArg List.reverse hdl
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hge] at hr
    have htail := congrArg List.tail hr
    rw [List.tail_cons] at htail
    exact hr.symm.trans (congrArg (a.getLast! :: ·) htail)
  set J : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![0, 1]]
  have hJ : simpStepMatrix ((a.getLast! - 1 : ℕ) : ℤ) =
      J * simpStepMatrix (a.getLast! : ℤ) := by
    have hcast : ((a.getLast! - 1 : ℕ) : ℤ) = (a.getLast! : ℤ) - 1 := by omega
    rw [hcast]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  have hp_mat : continuantMatrix (p.map (Nat.cast : ℕ → ℤ)) =
      J * (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose *
        (simpStepMatrix (8 : ℤ) * simpStepMatrix (1 : ℤ)) := by
    have hAT : (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose =
        simpStepMatrix (a.getLast! : ℤ) *
          continuantMatrix (a.reverse.tail.map (Nat.cast : ℕ → ℤ)) := by
      conv_lhs =>
        rw [GenContFract.transpose_continuantMatrix, ← List.map_reverse, hrev_eq, List.map_cons,
          GenContFract.continuantMatrix_cons]
    rw [show p = [a.getLast! - 1] ++ a.reverse.tail ++ [8, 1] from rfl, List.map_append,
      List.map_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_append,
      show ([8, 1] : List ℕ).map (Nat.cast : ℕ → ℤ) = [(8 : ℤ)] ++ [(1 : ℤ)] from rfl,
      GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_singleton,
      GenContFract.continuantMatrix_singleton, show ([a.getLast! - 1] : List ℕ).map
        (Nat.cast : ℕ → ℤ) = [((a.getLast! - 1 : ℕ) : ℤ)] from rfl,
      GenContFract.continuantMatrix_singleton, hJ, Matrix.mul_assoc J, ← hAT]
  rw [continuant_tSingCF_matrix] at hp_mat
  have h81 : simpStepMatrix (8 : ℤ) * simpStepMatrix (1 : ℤ) =
      Matrix.of ![![9, 8], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hT : (Matrix.of ![![T.g ^ 2, T.g * T.wG + 1],
      ![T.g * T.wG - 1, T.g * T.vG - 9]]).transpose =
      Matrix.of ![![T.g ^ 2, T.g * T.wG - 1],
        ![T.g * T.wG + 1, T.g * T.vG - 9]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hp_ent : continuantMatrix (p.map (Nat.cast : ℕ → ℤ)) =
      Matrix.of ![![9 * T.g ^ 2 - 8 * T.g * T.wG - T.g * T.vG - 1,
          8 * T.g ^ 2 - 7 * T.g * T.wG - T.g * T.vG],
        ![9 * T.g * T.wG + T.g * T.vG, 8 * T.g * T.wG + T.g * T.vG - 1]] := by
    rw [hp_mat, h81, hT]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [J, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two] <;> ring
  have hp_ne : p ≠ [] := tPeriodRight_ne_nil T
  have hpZ_ne : p.map (Nat.cast : ℕ → ℤ) ≠ [] := by simp [hp_ne]
  have hp_len : 2 ≤ p.length := two_le_length_tPeriodRight T
  obtain ⟨x, r, hx⟩ := List.exists_cons_of_ne_nil hp_ne
  have hr_ne : r ≠ [] := fun h0 ↦ by rw [hx, h0] at hp_len; simp at hp_len
  have h11 : continuantMatrix (p.map (Nat.cast : ℕ → ℤ)) 1 1 =
      continuantMatrix (r.map (Nat.cast : ℕ → ℤ)) 0 1 := by
    rw [hx, List.map_cons, GenContFract.continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cast_continuant_Z, ← GenContFract.continuantMatrix_zero_zero, hp_ent]; rfl
  · rw [cast_continuant_Z, List.map_tail,
      ← GenContFract.continuantMatrix_one_zero_eq_tail hpZ_ne, hp_ent]; rfl
  · rw [cast_continuant_Z, List.map_dropLast,
      ← GenContFract.continuantMatrix_zero_one_eq_dropLast hpZ_ne, hp_ent]; rfl
  · rw [cast_continuant_Z, show p.tail.dropLast = r.dropLast by rw [hx, List.tail_cons],
      List.map_dropLast, ← GenContFract.continuantMatrix_zero_one_eq_dropLast (by simp [hr_ne]),
      ← h11, hp_ent]; rfl

private lemma nine_wG_sub_vG_pos (T : RegularMarkoffTriple) : 0 < 9 * T.wG - T.vG := by
  have hpos := continuant_nat_pos_of_pos fun x hx ↦
    tPeriodLeft_pos T x (List.mem_of_mem_tail hx)
  have hkt := (continuant_tSingCF_period_left T).2.1
  rw [← tPeriodLeft_def] at hkt
  have hmul : 0 < T.g * (9 * T.wG - T.vG) := by
    have : (0 : ℤ) < ((continuant (tPeriodLeft T).tail : ℕ) : ℤ) := by exact_mod_cast hpos
    linarith
  exact pos_of_mul_pos_right hmul T.g_pos.le

private lemma nine_wG_add_vG_pos (T : RegularMarkoffTriple) : 0 < 9 * T.wG + T.vG := by
  have hpos := continuant_nat_pos_of_pos fun x hx ↦
    tPeriodRight_pos T x (List.mem_of_mem_tail hx)
  have hkt := (tPeriodRight_continuants T).2.1
  have hmul : 0 < T.g * (9 * T.wG + T.vG) := by
    have : (0 : ℤ) < ((continuant (tPeriodRight T).tail : ℕ) : ℤ) := by exact_mod_cast hpos
    linarith
  exact pos_of_mul_pos_right hmul T.g_pos.le

/-- Quadratic T-spectrum formula for `p₁ = p L \bar{R}`
(`tPathLimit p₁ = purePeriodicVal (tPeriodLeft T)`
and radical expression in `(g, w_g, v_g)`). -/
theorem tPathLimit_left_const_R (T : RegularMarkoffTriple) :
    let p := pathOfTriple T; let p₁ := InfPath.prepend (p ++ [.L]) (.const .R)
    tPathLimit p₁ = purePeriodicVal (tPeriodLeft T) ∧
      tPathLimit p₁ =
        (9 * (T.g : ℝ) - 2 * T.wG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
          (2 * (9 * T.wG - T.vG)) := by
  dsimp only
  set p := pathOfTriple T; set p₁ := InfPath.prepend (p ++ [.L]) (.const .R)
  have hg0 : (0 : ℝ) < T.g := by exact_mod_cast T.g_pos
  have hg1 : (1 : ℝ) ≤ T.g := by exact_mod_cast (by linarith [T.five_le_g] : 1 ≤ T.g)
  have hden : (0 : ℝ) < 9 * T.wG - T.vG := by exact_mod_cast nine_wG_sub_vG_pos T
  have hwsq : (T.wG : ℝ) ^ 2 = -9 + T.vG * T.g := by exact_mod_cast T.wG_sq
  have h1 : (T.g : ℝ) * (1 / tPathLimit p₁) =
      ((T.wG : ℝ) - (9 * T.g - 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) / 2) := by
    have hp1 := (quadraticspectrum1 T).2.1
    have hw : (T.wG : ℝ) = 3 * T.rG - T.g := by exact_mod_cast (affine_transform T).2.1
    have hr_lt : (T.rG : ℝ) < T.g := by exact_mod_cast T.rG_lt
    have hsqR : (T.rG : ℝ) ^ 2 = -1 + T.sG * T.g := by exact_mod_cast T.rG_sq
    have hrt : √(9 * (T.g : ℝ) ^ 2 - 4) ^ 2 = 9 * (T.g : ℝ) ^ 2 - 4 :=
      Real.sq_sqrt (by nlinarith)
    have hrtn : 0 ≤ √(9 * (T.g : ℝ) ^ 2 - 4) := Real.sqrt_nonneg _
    rw [inv_tPathLimit_eq, one_div, hp1, inv_div, hw]
    generalize √(9 * (T.g : ℝ) ^ 2 - 4) = s at hrtn hrt ⊢
    have hnum : 3 * (T.g : ℝ) - 2 * T.rG + s ≠ 0 := by linarith
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hnum)
    calc (T.g : ℝ) * (3 * (2 * (3 * T.rG - T.sG) / (3 * T.g - 2 * T.rG + s)) - 1) *
          (2 * (3 * T.g - 2 * T.rG + s))
        = 6 * T.g * (2 * (3 * T.rG - T.sG) / (3 * T.g - 2 * T.rG + s) *
            (3 * T.g - 2 * T.rG + s)) - 2 * T.g * (3 * T.g - 2 * T.rG + s) := by ring
      _ = 6 * T.g * (2 * (3 * T.rG - T.sG)) - 2 * T.g * (3 * T.g - 2 * T.rG + s) := by
            rw [div_mul_cancel₀ _ hnum]
      _ = (2 * (3 * T.rG - T.g) - (9 * T.g - 3 * s)) * (3 * T.g - 2 * T.rG + s) := by
            ring_nf; simp only [hrt, hsqR]; ring
      _ = ((3 * T.rG - T.g) - (9 * T.g - 3 * s) / 2) * (2 * (3 * T.g - 2 * T.rG + s)) := by ring
  have hrad : tPathLimit p₁ =
      (9 * (T.g : ℝ) - 2 * T.wG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
        (2 * (9 * T.wG - T.vG)) := by
    rw [← inv_inv (tPathLimit p₁)]; refine inv_eq_of_mul_eq_one_right ?_
    have hinv := congrArg (· / (T.g : ℝ)) h1
    rw [mul_div_cancel_left₀ _ hg0.ne', one_div] at hinv
    have hrt : √(9 * (T.g : ℝ) ^ 2 - 4) ^ 2 = 9 * (T.g : ℝ) ^ 2 - 4 :=
      Real.sq_sqrt (by nlinarith)
    rw [hinv]
    generalize √(9 * (T.g : ℝ) ^ 2 - 4) = s at hrt ⊢
    rw [div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero hg0.ne' (mul_ne_zero two_ne_zero hden.ne'))]
    ring_nf; simp only [hrt, hwsq]; ring
  have hper : purePeriodicVal (tPeriodLeft T) =
      (9 * (T.g : ℝ) - 2 * T.wG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
        (2 * (9 * T.wG - T.vG)) := by
    have hs := purePeriodicVal_eq_sqrt (tPeriodLeft_ne_nil T) (tPeriodLeft_pos T)
    dsimp only at hs
    rw [ite_eq_right (not_le_of_gt (lt_of_lt_of_le (by omega) (two_le_length_tPeriodLeft T)))] at hs
    obtain ⟨hc1, hc2, hc3, hc4⟩ := continuant_tSingCF_period_left T
    have hc1' : ((continuant (tPeriodLeft T) : ℕ) : ℝ) =
        9 * (T.g : ℝ) ^ 2 - T.g * T.wG - 1 := by exact_mod_cast hc1
    have hc2' : ((continuant (tPeriodLeft T).tail : ℕ) : ℝ) =
        9 * (T.g : ℝ) * T.wG - T.g * T.vG := by exact_mod_cast hc2
    have hc3' : ((continuant (tPeriodLeft T).dropLast : ℕ) : ℝ) =
        (T.g : ℝ) ^ 2 := by exact_mod_cast hc3
    have hc4' : ((continuant (tPeriodLeft T).tail.dropLast : ℕ) : ℝ) =
        (T.g : ℝ) * T.wG - 1 := by exact_mod_cast hc4
    rw [hs, hc1', hc2', hc3', hc4']
    have hdisc : (9 * (T.g : ℝ) ^ 2 - T.g * T.wG - 1 - (T.g * T.wG - 1)) ^ 2 +
        4 * T.g ^ 2 * (9 * T.g * T.wG - T.g * T.vG) =
        (3 * (T.g : ℝ)) ^ 2 * (9 * (T.g : ℝ) ^ 2 - 4) := by
      linear_combination 4 * (T.g : ℝ) ^ 2 * hwsq
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    field_simp [hg0.ne', hden.ne']; ring
  exact ⟨hrad.trans hper.symm, hrad⟩

/-- Quadratic T-spectrum formula for `p₂ = p R \bar{L}`
(`tPathLimit p₂ = 1 + purePeriodicVal (tPeriodRight T)`
and radical formulas in `(g, w_g, v_g)`). -/
theorem tPathLimit_right_const_L (T : RegularMarkoffTriple) :
    let p := pathOfTriple T; let p₂ := InfPath.prepend (p ++ [.R]) (.const .L)
    tPathLimit p₂ = 1 + purePeriodicVal (tPeriodRight T) ∧
      tPathLimit p₂ - 1 =
        (9 * (T.g : ℝ) - 16 * T.wG - 2 * T.vG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
          (2 * (9 * T.wG + T.vG)) ∧
      tPathLimit p₂ =
        (9 * (T.g : ℝ) + 2 * T.wG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
          (2 * (9 * T.wG + T.vG)) := by
  dsimp only
  set p := pathOfTriple T; set p₂ := InfPath.prepend (p ++ [.R]) (.const .L)
  have hg0 : (0 : ℝ) < T.g := by exact_mod_cast T.g_pos
  have hg1 : (1 : ℝ) ≤ T.g := by exact_mod_cast (by linarith [T.five_le_g] : 1 ≤ T.g)
  have hden : (0 : ℝ) < 9 * T.wG + T.vG := by exact_mod_cast nine_wG_add_vG_pos T
  have hwsq : (T.wG : ℝ) ^ 2 = -9 + T.vG * T.g := by exact_mod_cast T.wG_sq
  have h1 : (T.g : ℝ) * (1 / tPathLimit p₂) =
      ((T.wG : ℝ) + (9 * T.g - 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) / 2) := by
    have hp2 := (quadraticspectrum1 T).2.2.2.2
    have hw : (T.wG : ℝ) = 3 * T.rG - T.g := by exact_mod_cast (affine_transform T).2.1
    have hr0 : (0 : ℝ) ≤ T.rG := by exact_mod_cast T.rG_nonneg
    have hsqR : (T.rG : ℝ) ^ 2 = -1 + T.sG * T.g := by exact_mod_cast T.rG_sq
    have hrt : √(9 * (T.g : ℝ) ^ 2 - 4) ^ 2 = 9 * (T.g : ℝ) ^ 2 - 4 :=
      Real.sq_sqrt (by nlinarith)
    have hrtn : 0 ≤ √(9 * (T.g : ℝ) ^ 2 - 4) := Real.sqrt_nonneg _
    rw [inv_tPathLimit_eq, one_div, hp2, inv_div, hw]
    generalize √(9 * (T.g : ℝ) ^ 2 - 4) = s at hrtn hrt ⊢
    have hnum : 3 * (T.g : ℝ) + 2 * T.rG + s ≠ 0 := by positivity
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hnum)
    calc (T.g : ℝ) * (3 * (2 * (3 * T.rG + T.sG) / (3 * T.g + 2 * T.rG + s)) - 1) *
          (2 * (3 * T.g + 2 * T.rG + s))
        = 6 * T.g * (2 * (3 * T.rG + T.sG) / (3 * T.g + 2 * T.rG + s) *
            (3 * T.g + 2 * T.rG + s)) - 2 * T.g * (3 * T.g + 2 * T.rG + s) := by ring
      _ = 6 * T.g * (2 * (3 * T.rG + T.sG)) - 2 * T.g * (3 * T.g + 2 * T.rG + s) := by
            rw [div_mul_cancel₀ _ hnum]
      _ = (2 * (3 * T.rG - T.g) + (9 * T.g - 3 * s)) * (3 * T.g + 2 * T.rG + s) := by
            ring_nf; simp only [hrt, hsqR]; ring
      _ = ((3 * T.rG - T.g) + (9 * T.g - 3 * s) / 2) * (2 * (3 * T.g + 2 * T.rG + s)) := by ring
  have hrad : tPathLimit p₂ =
      (9 * (T.g : ℝ) + 2 * T.wG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
        (2 * (9 * T.wG + T.vG)) := by
    rw [← inv_inv (tPathLimit p₂)]; refine inv_eq_of_mul_eq_one_right ?_
    have hinv := congrArg (· / (T.g : ℝ)) h1
    rw [mul_div_cancel_left₀ _ hg0.ne', one_div] at hinv
    have hrt : √(9 * (T.g : ℝ) ^ 2 - 4) ^ 2 = 9 * (T.g : ℝ) ^ 2 - 4 :=
      Real.sq_sqrt (by nlinarith)
    rw [hinv]
    generalize √(9 * (T.g : ℝ) ^ 2 - 4) = s at hrt ⊢
    rw [div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero hg0.ne' (mul_ne_zero two_ne_zero hden.ne'))]
    ring_nf; simp only [hrt, hwsq]; ring
  have hsub : tPathLimit p₂ - 1 =
      (9 * (T.g : ℝ) - 16 * T.wG - 2 * T.vG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
        (2 * (9 * T.wG + T.vG)) := by
    rw [hrad]; field_simp [hden.ne']; ring
  have hper : purePeriodicVal (tPeriodRight T) =
      (9 * (T.g : ℝ) - 16 * T.wG - 2 * T.vG + 3 * √(9 * (T.g : ℝ) ^ 2 - 4)) /
        (2 * (9 * T.wG + T.vG)) := by
    have hs := purePeriodicVal_eq_sqrt (tPeriodRight_ne_nil T) (tPeriodRight_pos T)
    dsimp only at hs
    rw [ite_eq_right (not_le_of_gt
      (lt_of_lt_of_le (by omega) (two_le_length_tPeriodRight T)))] at hs
    obtain ⟨hc1, hc2, hc3, hc4⟩ := tPeriodRight_continuants T
    have hc1' : ((continuant (tPeriodRight T) : ℕ) : ℝ) =
        9 * (T.g : ℝ) ^ 2 - 8 * T.g * T.wG - T.g * T.vG - 1 := by exact_mod_cast hc1
    have hc2' : ((continuant (tPeriodRight T).tail : ℕ) : ℝ) =
        9 * (T.g : ℝ) * T.wG + T.g * T.vG := by exact_mod_cast hc2
    have hc3' : ((continuant (tPeriodRight T).dropLast : ℕ) : ℝ) =
        8 * (T.g : ℝ) ^ 2 - 7 * T.g * T.wG - T.g * T.vG := by exact_mod_cast hc3
    have hc4' : ((continuant (tPeriodRight T).tail.dropLast : ℕ) : ℝ) =
        8 * (T.g : ℝ) * T.wG + T.g * T.vG - 1 := by exact_mod_cast hc4
    rw [hs, hc1', hc2', hc3', hc4']
    have hdisc : (9 * (T.g : ℝ) ^ 2 - 8 * T.g * T.wG - T.g * T.vG - 1 -
          (8 * T.g * T.wG + T.g * T.vG - 1)) ^ 2 +
        4 * (8 * T.g ^ 2 - 7 * T.g * T.wG - T.g * T.vG) *
          (9 * T.g * T.wG + T.g * T.vG) =
        (3 * (T.g : ℝ)) ^ 2 * (9 * (T.g : ℝ) ^ 2 - 4) := by
      linear_combination 4 * (T.g : ℝ) ^ 2 * hwsq
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    field_simp [hg0.ne', hden.ne']; ring
  exact ⟨by linarith, hsub, hrad⟩

/-- Root periods `tPeriodLeft rootTriple = [6, 3, 1, 8]` and
`tPeriodRight rootTriple = [3, 6, 8, 1]`. -/
@[simp] theorem tPeriod_rootTriple :
    tPeriodLeft RegularMarkoffTriple.rootTriple = [6, 3, 1, 8] ∧
      tPeriodRight RegularMarkoffTriple.rootTriple = [3, 6, 8, 1] := by
  rw [tPeriodLeft_def, tPeriodRight_def, tSingCF_rootTriple]; decide

/-- Limit along the Fibonacci branch `\bar{L}` equals
`(7 + 3√5) / 2 = 1 + purePeriodicVal [5, 1]`. -/
theorem tPathLimit_const_L :
    tPathLimit (.const .L) = (7 + 3 * √5) / 2 ∧
      tPathLimit (.const .L) = 1 + purePeriodicVal [5, 1] := by
  have h51 : purePeriodicVal [5, 1] = (5 + 3 * √5) / 2 := by
    have h := purePeriodicVal_eq_sqrt (p := [5, 1]) (by simp) (by decide)
    norm_num at h
    rw [h, show √(45 : ℝ) = 3 * √5 by
      rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]
  have ht : tPathLimit (.const .L) = (7 + 3 * √5) / 2 := by
    rw [tPathLimit_def, pathLimit_const_L]
    rw [one_div]; refine inv_eq_of_mul_eq_one_right ?_
    have hne : (3 + √(5 : ℝ)) / 2 ≠ 0 := by positivity
    field_simp [hne]
    linear_combination -3 * (Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num))
  exact ⟨ht, by rw [ht, h51]; ring⟩

/-- Limit along the Pell branch `\bar{R}` equals `(16 + 3√32) / 8 = purePeriodicVal [4, 8]`. -/
theorem tPathLimit_const_R :
    tPathLimit (.const .R) = (16 + 3 * √32) / 8 ∧
      tPathLimit (.const .R) = purePeriodicVal [4, 8] := by
  have h32 : √(32 : ℝ) = 4 * √2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h48 : purePeriodicVal [4, 8] = (16 + 3 * √32) / 8 := by
    have h := purePeriodicVal_eq_sqrt (p := [4, 8]) (by simp) (by decide)
    norm_num at h
    rw [h, show √(1152 : ℝ) = 24 * √2 by
      rw [show (1152 : ℝ) = 24 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)], h32]
    ring
  have ht : tPathLimit (.const .R) = (16 + 3 * √32) / 8 := by
    rw [tPathLimit_def, pathLimit_const_R]
    rw [one_div]; refine inv_eq_of_mul_eq_one_right ?_
    have hne : 1 + √(2 : ℝ) ≠ 0 := by positivity
    field_simp [hne]; rw [h32]; ring_nf
    rw [Real.sq_sqrt (by norm_num)]; ring
  exact ⟨ht, ht.trans h48.symm⟩

/-- Pointwise period-sum symmetry `x_i + y_i = 9` between `tPeriodLeft (markoffAt p)` and
`tPeriodRight (markoffAt (p.map flip))`. -/
theorem tPeriod_zipWith_add (p : TreePath) :
    List.zipWith (· + ·) (tPeriodLeft (markoffAt p))
        (tPeriodRight (markoffAt (p.map TreeDir.flip))) =
      List.replicate ((tSingCF (markoffAt p)).length + 2) 9 := by
  set T := markoffAt p; set T' := markoffAt (p.map TreeDir.flip)
  set a := tSingCF T; set b := tSingCF T'
  obtain ⟨hlen_ab, hzw⟩ := tSingCF_zipWith_add_reverse_flip p
  change a.length = b.length at hlen_ab
  change List.zipWith (· + ·) a b.reverse =
    [10] ++ List.replicate (a.length - 2) 9 ++ [10] at hzw
  have ha2 : 2 ≤ a.length := two_le_length_tSingCF T
  have hb2 : 2 ≤ b.length := two_le_length_tSingCF T'
  have hgetLast_eq : ∀ {l : List ℕ} (hl : l ≠ []), l.getLast hl = l.getLast! := by
    intro l hl
    induction l with | nil => exact absurd rfl hl | cons _ xs ih =>
      cases xs <;> [rfl; exact ih (List.cons_ne_nil _ _)]
  have hla : (tPeriodLeft T).length = a.length + 2 := by
    rw [tPeriodLeft_def]; change (a.dropLast ++ [a.getLast! - 1, 1, 8]).length = a.length + 2
    simp; omega
  have hlb : (tPeriodRight T').length = a.length + 2 := by
    rw [tPeriodRight_def]
    change ([b.getLast! - 1] ++ b.reverse.tail ++ [8, 1]).length = a.length + 2
    simp [← hlen_ab]; omega
  have ha_get : ∀ {j : ℕ} (hj : j < a.length - 1),
      (tPeriodLeft T)[j]'(by rw [hla]; omega) = a[j]'(by omega) := fun {j} hj ↦ by
    have hr : (tPeriodLeft T)[j]? = some a[j] := by
      rw [tPeriodLeft_def]
      change (a.dropLast ++ [a.getLast! - 1, 1, 8])[j]? = some a[j]
      rw [List.getElem?_append_left (by simp only [List.length_dropLast]; omega),
        List.getElem?_dropLast, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
  have ha_last : (tPeriodLeft T)[a.length - 1]'(by rw [hla]; omega) = a.getLast! - 1 := by
    have hr : (tPeriodLeft T)[a.length - 1]? = some (a.getLast! - 1) := by
      rw [tPeriodLeft_def]
      change (a.dropLast ++ [a.getLast! - 1, 1, 8])[a.length - 1]? = some (a.getLast! - 1)
      rw [List.getElem?_append_right (by simp only [List.length_dropLast]; omega),
        show a.length - 1 - a.dropLast.length = 0 by simp only [List.length_dropLast]; omega]
      rfl
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
  have hb_zero : (tPeriodRight T')[0]'(by rw [hlb]; omega) = b.getLast! - 1 := rfl
  have hb_mid : ∀ {j : ℕ} (hj0 : 1 ≤ j) (hj : j < a.length),
      (tPeriodRight T')[j]'(by rw [hlb]; omega) =
        b.reverse[j]'(by simp [← hlen_ab]; omega) := fun {j} hj0 hj ↦ by
    have hbt : b.reverse.tail.length = a.length - 1 := by simp [← hlen_ab]
    have hj' : j = (j - 1) + 1 := by omega
    have hlen_pre : ([b.getLast! - 1] ++ b.reverse.tail).length = a.length := by
      simp only [List.length_append, List.length_singleton, hbt]; omega
    have hr : (tPeriodRight T')[j]? = some (b.reverse[j]'(by simp [← hlen_ab]; omega)) := by
      rw [tPeriodRight_def]
      change ([b.getLast! - 1] ++ b.reverse.tail ++ [8, 1])[j]? = _
      rw [List.getElem?_append_left (hlen_pre ▸ hj)]
      conv_lhs =>
        rw [show ([b.getLast! - 1] ++ b.reverse.tail)[j]? =
            ((b.getLast! - 1) :: b.reverse.tail)[j]? from rfl, hj',
          List.getElem?_cons_succ, List.getElem?_tail]
      rw [← hj', List.getElem?_eq_getElem (by simp [← hlen_ab]; omega)]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
  have hsum : ∀ j (hj : j < a.length),
      a[j] + b.reverse[j]'(by simp [← hlen_ab]; omega) =
        if j = 0 ∨ j = a.length - 1 then 10 else 9 := fun j hj ↦ by
    have hgi := congrArg (·[j]?) hzw
    rw [List.getElem?_zipWith, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (by simp [← hlen_ab]; omega)] at hgi
    dsimp only at hgi
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
    · rw [ite_eq_left (Or.inl rfl)]
      conv_rhs at hgi =>
        rw [List.singleton_append, List.cons_append, List.getElem?_cons_zero]
      exact Option.some.inj hgi
    · by_cases hjl : j = a.length - 1
      · subst hjl
        have hlen_rep : (List.replicate (a.length - 2) 9).length = a.length - 2 := by simp
        rw [ite_eq_left (Or.inr rfl)]
        conv_rhs at hgi =>
          rw [List.singleton_append, List.cons_append,
            show a.length - 1 = (a.length - 2) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_right (by omega), hlen_rep, Nat.sub_self, List.getElem?_cons_zero]
        exact Option.some.inj hgi
      · rw [ite_eq_right (by omega)]
        conv_rhs at hgi =>
          rw [List.singleton_append, List.cons_append,
            show j = (j - 1) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
            ite_eq_left (by omega)]
        exact Option.some.inj hgi
  have ha_last_eq : a[a.length - 1] = a.getLast! := by
    have hne : a ≠ [] := tSingCF_ne_nil T
    have hdl := List.dropLast_append_getLast hne
    have hle : a.getLast hne = a.getLast! := hgetLast_eq hne
    have hr : a[a.length - 1]? = some a.getLast! := by
      have hidx : a.length - 1 = a.dropLast.length := by simp
      rw [hidx]; conv_lhs => arg 1; rw [← hdl]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, ← hle]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
  have hb_zero_eq : b.reverse[0]'(by simp [← hlen_ab]; omega) = b.getLast! := by
    have hne : b ≠ [] := tSingCF_ne_nil T'
    have hdl := List.dropLast_append_getLast hne
    have hle : b.getLast hne = b.getLast! := hgetLast_eq hne
    have hr : b.reverse[0]? = some b.getLast! := by
      conv_lhs => rw [← hdl, List.reverse_append]
      rw [List.reverse_singleton, List.singleton_append, List.getElem?_cons_zero, hle]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
  refine List.ext_getElem (by simp [hla, hlb]) fun i hi1 _ ↦ ?_
  have hi : i < a.length + 2 := by rw [List.length_zipWith, hla, hlb, min_self] at hi1; exact hi1
  rw [List.getElem_zipWith, List.getElem_replicate]
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
  · rw [ha_get (by omega), hb_zero]
    have h0 := hsum 0 (by omega); simp only [ite_true, true_or, hb_zero_eq] at h0
    have hl2 : 2 ≤ b.getLast! := two_le_getLast!_tSingCF T'
    omega
  · by_cases hi_mid : i < a.length - 1
    · rw [ha_get hi_mid, hb_mid (by omega) (by omega)]
      have hm := hsum i (by omega)
      simp only [show ¬ (i = 0 ∨ i = a.length - 1) by omega, ↓reduceIte] at hm
      exact hm
    · by_cases hi_last : i = a.length - 1
      · subst hi_last
        rw [ha_last, hb_mid (by omega) (by omega)]
        have hl := hsum (a.length - 1) (by omega)
        simp only [ite_true, or_true, ha_last_eq] at hl
        have hl2 : 2 ≤ a.getLast! := two_le_getLast!_tSingCF T
        omega
      · have hi_end : i = a.length ∨ i = a.length + 1 := by omega
        rcases hi_end with rfl | rfl
        · have ha_i : (tPeriodLeft T)[a.length]'(by rw [hla]; omega) = 1 := by
            have hr : (tPeriodLeft T)[a.length]? = some 1 := by
              rw [tPeriodLeft_def]
              change (a.dropLast ++ [a.getLast! - 1, 1, 8])[a.length]? = some 1
              rw [List.getElem?_append_right (by simp only [List.length_dropLast]; omega),
                show a.length - a.dropLast.length = 1 by simp only [List.length_dropLast]; omega]
              rfl
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
          have hb_i : (tPeriodRight T')[a.length]'(by rw [hlb]; omega) = 8 := by
            have hbt : ([b.getLast! - 1] ++ b.reverse.tail).length = a.length := by
              simp [← hlen_ab]; omega
            have hr : (tPeriodRight T')[a.length]? = some 8 := by
              rw [tPeriodRight_def]
              change ([b.getLast! - 1] ++ b.reverse.tail ++ [8, 1])[a.length]? = some 8
              rw [List.getElem?_append_right (by rw [hbt]), hbt, Nat.sub_self]; rfl
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
          rw [ha_i, hb_i]
        · have ha_i : (tPeriodLeft T)[a.length + 1]'(by rw [hla]; omega) = 8 := by
            have hr : (tPeriodLeft T)[a.length + 1]? = some 8 := by
              rw [tPeriodLeft_def]
              change (a.dropLast ++ [a.getLast! - 1, 1, 8])[a.length + 1]? = some 8
              rw [List.getElem?_append_right (by simp; omega),
                show a.length + 1 - a.dropLast.length = 2 by simp; omega]
              rfl
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
          have hb_i : (tPeriodRight T')[a.length + 1]'(by rw [hlb]; omega) = 1 := by
            have hbt : ([b.getLast! - 1] ++ b.reverse.tail).length = a.length := by
              simp [← hlen_ab]; omega
            have hr : (tPeriodRight T')[a.length + 1]? = some 1 := by
              rw [tPeriodRight_def]
              change ([b.getLast! - 1] ++ b.reverse.tail ++ [8, 1])[a.length + 1]? = some 1
              rw [List.getElem?_append_right (by omega), hbt, Nat.add_sub_cancel_left]; rfl
            exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hr)
          rw [ha_i, hb_i]

/-! ### 3. The T-Singularity Cantor Set `\mathfrak{T}` and Theorem `\label{tcantor}` -/

/-- Left T-gap endpoint `A^T_g = 1 / tPathLimit (p L \bar{R})` of a regular Markoff triple `T`. -/
noncomputable def tMarkoffA (T : RegularMarkoffTriple) : ℝ :=
  1 / tPathLimit (InfPath.prepend (pathOfTriple T ++ [.L]) (.const .R))
/-- Definitional formula for `tMarkoffA`. -/
theorem tMarkoffA_def (T : RegularMarkoffTriple) :
    tMarkoffA T = 1 / tPathLimit (InfPath.prepend (pathOfTriple T ++ [.L]) (.const .R)) := by rfl

/-- Right T-gap endpoint `B^T_g = 1 / tPathLimit (p R \bar{L})` of a regular Markoff triple `T`. -/
noncomputable def tMarkoffB (T : RegularMarkoffTriple) : ℝ :=
  1 / tPathLimit (InfPath.prepend (pathOfTriple T ++ [.R]) (.const .L))
/-- Definitional formula for `tMarkoffB`. -/
theorem tMarkoffB_def (T : RegularMarkoffTriple) :
    tMarkoffB T = 1 / tPathLimit (InfPath.prepend (pathOfTriple T ++ [.R]) (.const .L)) := by rfl

/-- Left tree-interval endpoint `1 / tPathLimit (p \bar{L})` at `p : TreePath`. -/
noncomputable def tLeftEnd (p : TreePath) : ℝ :=
  1 / tPathLimit (InfPath.prepend p (.const .L))
/-- Definitional formula for `tLeftEnd`. -/
theorem tLeftEnd_def (p : TreePath) :
    tLeftEnd p = 1 / tPathLimit (InfPath.prepend p (.const .L)) := by rfl

/-- Right tree-interval endpoint `1 / tPathLimit (p \bar{R})` at `p : TreePath`. -/
noncomputable def tRightEnd (p : TreePath) : ℝ :=
  1 / tPathLimit (InfPath.prepend p (.const .R))
/-- Definitional formula for `tRightEnd`. -/
theorem tRightEnd_def (p : TreePath) :
    tRightEnd p = 1 / tPathLimit (InfPath.prepend p (.const .R)) := by rfl

/-- Closed T-tree interval `I^T_g = [B^T_e, A^T_f]` attached to `T : RegularMarkoffTriple`. -/
noncomputable def tInterval (T : RegularMarkoffTriple) : Set ℝ :=
  Set.Icc (tLeftEnd (pathOfTriple T)) (tRightEnd (pathOfTriple T))
/-- Definitional `Set.Icc` formula for `tInterval`. -/
theorem tInterval_def (T : RegularMarkoffTriple) :
    tInterval T = Set.Icc (tLeftEnd (pathOfTriple T)) (tRightEnd (pathOfTriple T)) := by rfl

/-- Open middle T-gap `J^T_g = (A^T_g, B^T_g)` attached to `T : RegularMarkoffTriple`. -/
noncomputable def tGap (T : RegularMarkoffTriple) : Set ℝ :=
  Set.Ioo (tMarkoffA T) (tMarkoffB T)
/-- Definitional `Set.Ioo` formula for `tGap`. -/
theorem tGap_def (T : RegularMarkoffTriple) : tGap T = Set.Ioo (tMarkoffA T) (tMarkoffB T) := by rfl

/-- Affine relation `tMarkoffA T = 3 * markoffA T - 1`. -/
theorem tMarkoffA_eq_affine (T : RegularMarkoffTriple) : tMarkoffA T = 3 * markoffA T - 1 := by
  rw [tMarkoffA_def, inv_tPathLimit_eq, markoffA_def]

/-- Affine relation `tMarkoffB T = 3 * markoffB T - 1`. -/
theorem tMarkoffB_eq_affine (T : RegularMarkoffTriple) : tMarkoffB T = 3 * markoffB T - 1 := by
  rw [tMarkoffB_def, inv_tPathLimit_eq, markoffB_def]

/-- Affine relation `tLeftEnd p = 3 * markoffLeftEnd p - 1`. -/
theorem tLeftEnd_eq_affine (p : TreePath) : tLeftEnd p = 3 * markoffLeftEnd p - 1 := by
  rw [tLeftEnd_def, inv_tPathLimit_eq, markoffLeftEnd_def]

/-- Affine relation `tRightEnd p = 3 * markoffRightEnd p - 1`. -/
theorem tRightEnd_eq_affine (p : TreePath) : tRightEnd p = 3 * markoffRightEnd p - 1 := by
  rw [tRightEnd_def, inv_tPathLimit_eq, markoffRightEnd_def]

/-- Closed-form radical expressions for `tMarkoffA T`. -/
theorem tMarkoffA_eq (T : RegularMarkoffTriple) :
    tMarkoffA T = (T.wG : ℝ) / T.g - (3 / 2) * (3 - √(9 - 4 / (T.g : ℝ) ^ 2)) ∧
      tMarkoffA T = (T.wG : ℝ) / T.g - 3 * (3 * T.g - √(delta1 T.g)) / (2 * T.g) := by
  obtain ⟨h1, h2⟩ := markoffA_eq T
  have hts : (T.wG : ℝ) / T.g = 3 * ((T.rG : ℝ) / T.g) - 1 := tSlope_eq T
  rw [tMarkoffA_eq_affine]
  exact ⟨by rw [h1, hts]; ring, by rw [h2, hts]; ring⟩

/-- Closed-form radical expressions for `tMarkoffB T`. -/
theorem tMarkoffB_eq (T : RegularMarkoffTriple) :
    tMarkoffB T = (T.wG : ℝ) / T.g + (3 / 2) * (3 - √(9 - 4 / (T.g : ℝ) ^ 2)) ∧
      tMarkoffB T = (T.wG : ℝ) / T.g + 3 * (3 * T.g - √(delta1 T.g)) / (2 * T.g) := by
  obtain ⟨h1, h2⟩ := markoffB_eq T
  have hts : (T.wG : ℝ) / T.g = 3 * ((T.rG : ℝ) / T.g) - 1 := tSlope_eq T
  rw [tMarkoffB_eq_affine]
  exact ⟨by rw [h1, hts]; ring, by rw [h2, hts]; ring⟩

/-- T-interval length formula `|I^T_g| = 3 / (ef) * (Δ_{e,f} - g)`. -/
theorem tInterval_len (p : TreePath) :
    let T := markoffAt p
    tRightEnd p - tLeftEnd p = 3 / ((T.e : ℝ) * T.f) * (delta2 T.e T.f - T.g) := by
  dsimp only; rw [tRightEnd_eq_affine, tLeftEnd_eq_affine]
  have hlen := markoffInterval_len p; dsimp only at hlen
  rw [show 3 * markoffRightEnd p - 1 - (3 * markoffLeftEnd p - 1) =
    3 * (markoffRightEnd p - markoffLeftEnd p) by ring, hlen]
  ring

/-- T-gap length formula `|J^T_g| = 3 / g * (3g - √Δ_g)`. -/
theorem tGap_len (T : RegularMarkoffTriple) :
    tMarkoffB T - tMarkoffA T = 3 / (T.g : ℝ) * (3 * T.g - √(delta1 T.g)) := by
  rw [tMarkoffB_eq_affine, tMarkoffA_eq_affine,
    show 3 * markoffB T - 1 - (3 * markoffA T - 1) = 3 * (markoffB T - markoffA T) by ring,
    (markoffGap_center_len T).2.2.2.2]
  ring

/-- Root left endpoint `tLeftEnd [] = (7 - 3√5) / 2`. -/
@[simp] theorem tLeftEnd_nil : tLeftEnd [] = (7 - 3 * √5) / 2 := by
  rw [tLeftEnd_eq_affine, markoffLeftEnd_nil]; ring

/-- Root right endpoint `tRightEnd [] = 3√2 - 4`. -/
@[simp] theorem tRightEnd_nil : tRightEnd [] = 3 * √2 - 4 := by
  rw [tRightEnd_eq_affine, markoffRightEnd_nil]; ring

/-- Binary Cantor interval scheme realizing the T-slope intervals `I^T_g` on `ℝ`. -/
noncomputable def tCantorScheme : BinaryCantorScheme where
  left w := tLeftEnd (boolWordToPath w)
  right w := tRightEnd (boolWordToPath w)
  left_lt_right w := by
    rw [tLeftEnd_eq_affine, tRightEnd_eq_affine]
    have hlt := markoffCantorScheme.left_lt_right w
    rw [markoffCantorScheme_left, markoffCantorScheme_right] at hlt
    linarith
  left_false_eq w := by
    rw [boolWordToPath_snoc_false, tLeftEnd_eq_affine, tLeftEnd_eq_affine, markoffLeftEnd_snoc_L]
  right_false_lt_left_true w := by
    rw [boolWordToPath_snoc_false, boolWordToPath_snoc_true, tRightEnd_eq_affine,
      tLeftEnd_eq_affine, markoffRightEnd_snoc_L, markoffLeftEnd_snoc_R]
    linarith [(markoff_branch_order (boolWordToPath w)).2.1]
  right_true_eq w := by
    rw [boolWordToPath_snoc_true, tRightEnd_eq_affine, tRightEnd_eq_affine, markoffRightEnd_snoc_R]
  diam_tendsto_zero b := by
    have hdiff : ∀ n : ℕ, tRightEnd (boolWordToPath (prefixWord b n)) -
        tLeftEnd (boolWordToPath (prefixWord b n)) =
        3 * (markoffCantorScheme.right (prefixWord b n) -
          markoffCantorScheme.left (prefixWord b n)) := fun n ↦ by
      rw [tRightEnd_eq_affine, tLeftEnd_eq_affine, markoffCantorScheme_right,
        markoffCantorScheme_left]; ring
    simp_rw [hdiff]
    simpa using (markoffCantorScheme.diam_tendsto_zero b).const_mul 3

/-- The T-weight Cantor set `\mathfrak{T} = \{1 / \mathfrak{l}^T_p \mid p \in \mathfrak{P}\}`. -/
noncomputable def tCantorSet : Set ℝ := Set.range fun p : InfPath ↦ 1 / tPathLimit p
/-- Definitional range formula for `tCantorSet`. -/
theorem tCantorSet_def :
    tCantorSet = Set.range fun p : InfPath ↦ 1 / tPathLimit p := by rfl

/-- Affine image theorem `\mathfrak{T} = 3 \mathfrak{M} - 1`. -/
theorem tCantorSet_eq_image :
    tCantorSet = (fun x : ℝ ↦ 3 * x - 1) '' markoffCantorSet := by
  ext y; simp only [tCantorSet_def, markoffCantorSet_def, Set.mem_range, Set.mem_image,
    exists_exists_eq_and]
  exact exists_congr fun p ↦ by rw [inv_tPathLimit_eq, eq_comm]

/-- Coding identity `tCantorScheme.point b = 1 / tPathLimit (boolSeqToInfPath b)`. -/
theorem tCantorScheme_point (b : ℕ → Bool) :
    tCantorScheme.point b = 1 / tPathLimit (boolSeqToInfPath b) := by
  have h_eq : ∀ w : List Bool, tCantorScheme.interval w =
      (fun x : ℝ ↦ 3 * x - 1) '' markoffCantorScheme.interval w := fun w ↦ by
    ext y; simp only [BinaryCantorScheme.interval_def, Set.mem_Icc, Set.mem_image]
    change tLeftEnd (boolWordToPath w) ≤ y ∧ y ≤ tRightEnd (boolWordToPath w) ↔ _
    rw [tLeftEnd_eq_affine, tRightEnd_eq_affine, markoffCantorScheme_left,
      markoffCantorScheme_right]
    refine ⟨fun ⟨hl, hr⟩ ↦ ⟨(y + 1) / 3, ⟨by linarith, by linarith⟩, by ring⟩, ?_⟩
    rintro ⟨x, ⟨hl, hr⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  have hmem : 3 * markoffCantorScheme.point b - 1 ∈ ⋂ n : ℕ,
      tCantorScheme.interval (prefixWord b n) :=
    Set.mem_iInter.mpr fun n ↦ (h_eq _).symm ▸
      Set.mem_image_of_mem _ (markoffCantorScheme.point_mem_interval b n)
  rw [tCantorScheme.iInter_interval_prefixWord, Set.mem_singleton_iff] at hmem
  rw [← hmem, markoffCantorScheme_point, inv_tPathLimit_eq]

/-- `tCantorSet` coincides with `tCantorScheme.cantorSet`. -/
theorem tCantorSet_eq_cantorSet : tCantorSet = tCantorScheme.cantorSet := by
  rw [← tCantorScheme.range_point, tCantorSet_def]
  ext x; simp only [Set.mem_range, tCantorScheme_point]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨boolSeqEquivInfPath.symm p, by rw [boolSeqToInfPath_symm]; exact hp⟩,
    fun ⟨b, hb⟩ ↦ ⟨boolSeqToInfPath b, hb⟩⟩

private lemma tCantorScheme_interval_eq (w : List Bool) :
    tCantorScheme.interval w = tInterval (markoffAt (boolWordToPath w)) := by
  rw [BinaryCantorScheme.interval_def, tInterval_def, pathOfTriple_markoffAt]; rfl

private lemma tCantorScheme_gapInterval_eq (w : List Bool) :
    tCantorScheme.gapInterval w = tGap (markoffAt (boolWordToPath w)) := by
  rw [BinaryCantorScheme.gapInterval_def, tGap_def]; dsimp only [tCantorScheme]
  rw [boolWordToPath_snoc_false, boolWordToPath_snoc_true, tRightEnd_eq_affine, tLeftEnd_eq_affine,
    markoffRightEnd_snoc_L, markoffLeftEnd_snoc_R, tMarkoffA_eq_affine, tMarkoffB_eq_affine]

/-- Gap-complement formula `\mathfrak{T} = [(7 - 3√5)/2, 3√2 - 4] \setminus \bigcup_T J^T_g`. -/
theorem tCantorSet_eq_sdiff_iUnion_gap :
    tCantorSet = Set.Icc ((7 - 3 * √5) / 2) (3 * √2 - 4) \
      ⋃ T : RegularMarkoffTriple, tGap T := by
  rw [tCantorSet_eq_cantorSet, tCantorScheme.cantorSet_eq_interval_nil_sdiff_iUnion_gapInterval,
    show tCantorScheme.interval [] = Set.Icc ((7 - 3 * √5) / 2) (3 * √2 - 4) by
      rw [BinaryCantorScheme.interval_def]; dsimp only [tCantorScheme]
      rw [boolWordToPath_nil, tLeftEnd_nil, tRightEnd_nil]]
  congr 1; ext x; simp only [Set.mem_iUnion, tCantorScheme_gapInterval_eq]
  exact ⟨fun ⟨w, hx⟩ ↦ ⟨markoffAt (boolWordToPath w), hx⟩,
    fun ⟨T, hx⟩ ↦ ⟨boolWordEquivPath.symm (pathOfTriple T), by
      rw [boolWordToPath_symm, markoffAt_pathOfTriple]; exact hx⟩⟩

/-- Canonical homeomorphism `(tCantorSet) ≃ₜ cantorSet`. -/
theorem nonempty_homeomorph_tCantorSet : Nonempty (tCantorSet ≃ₜ cantorSet) :=
  tCantorScheme.nonempty_homeomorph_cantorSet.map fun h ↦
    (Homeomorph.setCongr tCantorSet_eq_cantorSet).trans h

private lemma tCantorScheme_len_eq (w : List Bool) :
    tCantorScheme.len w = 3 * markoffCantorScheme.len w := by
  rw [BinaryCantorScheme.len_def, BinaryCantorScheme.len_def]
  dsimp only [tCantorScheme]
  rw [markoffCantorScheme_right, markoffCantorScheme_left, tRightEnd_eq_affine, tLeftEnd_eq_affine]
  ring

private lemma tCantorScheme_ratio_eq (w : List Bool) (b : Bool) :
    tCantorScheme.ratio w b = markoffCantorScheme.ratio w b := by
  rw [BinaryCantorScheme.ratio_def, BinaryCantorScheme.ratio_def,
    tCantorScheme_len_eq, tCantorScheme_len_eq]
  exact mul_div_mul_left _ _ three_ne_zero

/-- `tCantorSet` has Lebesgue measure zero. -/
theorem volume_tCantorSet : volume tCantorSet = 0 := by
  rw [tCantorSet_eq_cantorSet]
  refine tCantorScheme.volume_cantorSet_eq_zero_of_ratio_sum_le (c := 2 / 3) (by norm_num)
    fun w ↦ ?_
  simp_rw [tCantorScheme_len_eq]
  linarith [markoffCantorScheme_len_children_le w]

/-- Every branch in `tCantorScheme` has local Hausdorff dimension zero. -/
theorem tCantorScheme_localHausdorffDim_eq_zero (b : ℕ → Bool) :
    tCantorScheme.localHausdorffDim b = 0 := by
  have hmeas : ∀ s : ℝ, tCantorScheme.localHausdorffMeasure s b =
      markoffCantorScheme.localHausdorffMeasure s b := fun s ↦ by
    simp [BinaryCantorScheme.localHausdorffMeasure_def, tCantorScheme_ratio_eq]
  simpa [BinaryCantorScheme.localHausdorffDim_def, hmeas] using
    markoffCantorScheme_localHausdorffDim_eq_zero b

/-- The Hausdorff dimension of `tCantorSet` is zero. -/
theorem dimH_tCantorSet : dimH tCantorSet = 0 := by
  rw [tCantorSet_eq_cantorSet]
  exact dimH_cantorSet_eq_zero_of_forall tCantorScheme tCantorScheme_localHausdorffDim_eq_zero

/-- The Jürgensen–Staiger local Hausdorff dimension vanishes identically on `tCantorSet`. -/
theorem jsLocalDimH_tCantorSet {x : ℝ} (hx : x ∈ tCantorSet) : jsLocalDimH tCantorSet x = 0 := by
  rw [tCantorSet_eq_cantorSet] at hx ⊢
  obtain ⟨b, rfl⟩ := tCantorScheme.range_point.symm.subset hx
  refine nonpos_iff_eq_zero.mp ?_
  calc jsLocalDimH tCantorScheme.cantorSet (tCantorScheme.point b)
      ≤ tCantorScheme.localHausdorffDim b :=
        jsLocalDimH_le_localHausdorffDim tCantorScheme b <| by
          rw [tCantorScheme_localHausdorffDim_eq_zero]
          exact nonpos_iff_eq_zero.mp ((iInf₂_le (1 : ℝ) zero_lt_one).trans
            (iSup₂_le fun q _ ↦ (tCantorScheme_localHausdorffDim_eq_zero q).le))
    _ = 0 := tCantorScheme_localHausdorffDim_eq_zero b

/-- Theorem 7.11: `\mathfrak{T}` is a Cantor set in `[(7 - 3√5)/2, 3√2 - 4]`
given by the complement of the open T-gaps `(w_g / g ± (3/2)(3 - √(9 - 4/g²)))`, with Lebesgue
measure zero and Hausdorff dimension zero. -/
theorem tcantor :
    tCantorSet ⊆ Set.Icc ((7 - 3 * √5) / 2) (3 * √2 - 4) ∧
    tCantorSet = Set.Icc ((7 - 3 * √5) / 2) (3 * √2 - 4) \
      ⋃ T : RegularMarkoffTriple,
        Set.Ioo ((T.wG : ℝ) / T.g - (3 / 2) * (3 - √(9 - 4 / (T.g : ℝ) ^ 2)))
          ((T.wG : ℝ) / T.g + (3 / 2) * (3 - √(9 - 4 / (T.g : ℝ) ^ 2))) ∧
    Nonempty (tCantorSet ≃ₜ cantorSet) ∧
    volume tCantorSet = 0 ∧
    dimH tCantorSet = 0 := by
  refine ⟨by rw [tCantorSet_eq_sdiff_iUnion_gap]; exact Set.sdiff_subset, ?_,
    nonempty_homeomorph_tCantorSet, volume_tCantorSet, dimH_tCantorSet⟩
  rw [tCantorSet_eq_sdiff_iUnion_gap]
  congr 1; refine Set.iUnion_congr fun T ↦ ?_
  rw [tGap_def, (tMarkoffA_eq T).1, (tMarkoffB_eq T).1]

end Papers.arxiv_2210_12982
