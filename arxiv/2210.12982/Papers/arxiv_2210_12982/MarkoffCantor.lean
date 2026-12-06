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

public import Papers.arxiv_2210_12982.LocalHausdorff
public import Papers.arxiv_2210_12982.MarkoffSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Markoff Slope Cantor Set, Measure Zero, Gap Sum, and Zero Hausdorff Dimension

Section 4, Part II (lines 1199–1372) of Markus Perling (`arXiv:2210.12982v1`):
- **Endpoints & intervals (lines 1199–1230)**: `markoffA`, `markoffB`, `markoffGap_center_len`,
  `markoffLeftEnd`, `markoffRightEnd`, `markoffInterval`, `markoffGap`, `markoffInterval_len`,
  `markoff_branch_order`, `markoff_path_dichotomy`.
- **Cantor scheme & `M` (lines 1231–1247)**: `markoffCantorScheme`, `markoffCantorSet`,
  `markoffCantorSet_eq_iInter_level`, `markoffCantorSet_eq_sdiff_iUnion_gap`,
  `infPathHomeomorphMarkoffCantorSet`, plus line-1238 discrepancy `iInter_markoffInterval_eq_empty`
  (`⋂_g I_g = ∅`) and repair `markoffCantorSet_eq_iInter_sdiff_gap`.
- **Measure zero, gap sum & Hausdorff dimension**: `lebesguetheorem`, `gapsum`, `hausdorfftheorem`.
-/

public section
open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2210_12982

/-! ### 1. Gap Endpoints `markoffA`, `markoffB` and Tree Intervals -/

private lemma delta1_eq (x : ℝ) : delta1 x = 9 * x ^ 2 - 4 := delta1_def x
private lemma delta2_eq (x y : ℝ) : delta2 x y = (x * √(delta1 y) + y * √(delta1 x)) / 2 :=
  delta2_def x y
private lemma delta1_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < delta1 x := by
  rw [delta1_eq]; nlinarith
private lemma sqrt_delta1_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < √(delta1 x) :=
  Real.sqrt_pos.mpr (delta1_pos_of_one_le hx)
private lemma sq_sqrt_delta1 {x : ℝ} (hx : 1 ≤ x) : √(delta1 x) ^ 2 = 9 * x ^ 2 - 4 :=
  (Real.sq_sqrt (delta1_pos_of_one_le hx).le).trans (delta1_eq x)
private lemma sqrt_delta1_lt_three_mul {x : ℝ} (hx : 1 ≤ x) : √(delta1 x) < 3 * x :=
  lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith [sq_sqrt_delta1 hx])
private lemma sqrt_nine_sub_four_div_sq {x : ℝ} (hx : 1 ≤ x) :
    √(9 - 4 / x ^ 2) = √(delta1 x) / x := by
  rw [show 9 - 4 / x ^ 2 = delta1 x / x ^ 2 by rw [delta1_eq]; field_simp [show x ≠ 0 by linarith],
    Real.sqrt_div (delta1_pos_of_one_le hx).le, Real.sqrt_sq (by linarith)]
private lemma prepend_append (p q : TreePath) (r : InfPath) :
    InfPath.prepend (p ++ q) r = InfPath.prepend p (InfPath.prepend q r) := by
  ext k; rcases lt_or_ge k p.length with hk | hk
  · rw [InfPath.prepend_lt (by simp; omega), InfPath.prepend_lt hk, List.getElem_append_left hk]
  · rw [InfPath.prepend_ge hk]; rcases lt_or_ge k (p ++ q).length with hkq | hkq
    · rw [InfPath.prepend_lt hkq, InfPath.prepend_lt (by simp at hkq; omega),
        List.getElem_append_right hk]
    · rw [InfPath.prepend_ge hkq, InfPath.prepend_ge (by simp at hkq; omega)]
      exact congrArg r (by simp; omega)
private lemma prepend_singleton_const (d : TreeDir) : InfPath.prepend [d] (.const d) = .const d :=
  funext fun k ↦ by cases k <;> [simp [InfPath.prepend_lt]; simp [InfPath.prepend_ge]]
private lemma lexLt_prepend (p : TreePath) {q₁ q₂ : InfPath} (h : InfPath.LexLt q₁ q₂) :
    InfPath.LexLt (InfPath.prepend p q₁) (InfPath.prepend p q₂) := by
  obtain ⟨k, hpref, hL, hR⟩ := (InfPath.lexLt_iff q₁ q₂).mp h
  refine (InfPath.lexLt_iff _ _).mpr ⟨p.length + k, fun i hi ↦ ?_,
    by simpa [InfPath.prepend_ge (Nat.le_add_right p.length k)] using hL,
    by simpa [InfPath.prepend_ge (Nat.le_add_right p.length k)] using hR⟩
  rcases lt_or_ge i p.length with hip | hip
  · rw [InfPath.prepend_lt hip, InfPath.prepend_lt hip]
  · rw [InfPath.prepend_ge hip, InfPath.prepend_ge hip]; exact hpref _ (by omega)
/-- Left gap endpoint `A_g = 1 / \mathfrak{l}_{p L \bar{R}}` of a regular Markoff triple `T`. -/
noncomputable def markoffA (T : RegularMarkoffTriple) : ℝ :=
  1 / pathLimit (InfPath.prepend (pathOfTriple T ++ [.L]) (.const .R))
/-- Definitional formula for `markoffA`. -/
theorem markoffA_def (T : RegularMarkoffTriple) :
    markoffA T = 1 / pathLimit (InfPath.prepend (pathOfTriple T ++ [.L]) (.const .R)) := by rfl
/-- Right gap endpoint `B_g = 1 / \mathfrak{l}_{p R \bar{L}}` of a regular Markoff triple `T`. -/
noncomputable def markoffB (T : RegularMarkoffTriple) : ℝ :=
  1 / pathLimit (InfPath.prepend (pathOfTriple T ++ [.R]) (.const .L))
/-- Definitional formula for `markoffB`. -/
theorem markoffB_def (T : RegularMarkoffTriple) :
    markoffB T = 1 / pathLimit (InfPath.prepend (pathOfTriple T ++ [.R]) (.const .L)) := by rfl
private lemma three_rG_sub_sG_pos (T : RegularMarkoffTriple) : 0 < 3 * T.rG - T.sG := by
  have hsq := T.rG_sq; have hr1 := T.rG_pos; have hrg := T.rG_lt
  nlinarith [show T.sG * T.g ≤ T.rG * T.g by nlinarith, T.g_pos]
/-- Closed-form radical expressions for the left gap endpoint `markoffA T`. -/
theorem markoffA_eq (T : RegularMarkoffTriple) :
    markoffA T = (T.rG : ℝ) / T.g - (3 - √(9 - 4 / (T.g : ℝ) ^ 2)) / 2 ∧
    markoffA T = (T.rG : ℝ) / T.g - (3 * T.g - √(delta1 T.g)) / (2 * T.g) := by
  have hg1 : (1 : ℝ) ≤ T.g := by exact_mod_cast (by linarith [T.five_le_g] : 1 ≤ T.g)
  have hg0 : (0 : ℝ) < T.g := by linarith
  have hden : (0 : ℝ) < 3 * T.rG - T.sG := by exact_mod_cast three_rG_sub_sG_pos T
  have hp1 := (quadraticspectrum1 T).2.1; rw [← delta1_eq] at hp1
  have h2 : markoffA T = (T.rG : ℝ) / T.g - (3 * T.g - √(delta1 T.g)) / (2 * T.g) := by
    rw [markoffA_def, one_div]; refine inv_eq_of_mul_eq_one_right ?_
    rw [hp1]; field_simp [hg0.ne', hden.ne']
    linear_combination sq_sqrt_delta1 hg1 -
      4 * (by exact_mod_cast T.rG_sq : (T.rG : ℝ) ^ 2 = -1 + T.sG * T.g)
  exact ⟨by rw [h2, sqrt_nine_sub_four_div_sq hg1]; field_simp [hg0.ne'], h2⟩
/-- Closed-form radical expressions for the right gap endpoint `markoffB T`. -/
theorem markoffB_eq (T : RegularMarkoffTriple) :
    markoffB T = (T.rG : ℝ) / T.g + (3 - √(9 - 4 / (T.g : ℝ) ^ 2)) / 2 ∧
    markoffB T = (T.rG : ℝ) / T.g + (3 * T.g - √(delta1 T.g)) / (2 * T.g) := by
  have hg1 : (1 : ℝ) ≤ T.g := by exact_mod_cast (by linarith [T.five_le_g] : 1 ≤ T.g)
  have hg0 : (0 : ℝ) < T.g := by linarith
  have hden : (0 : ℝ) < 3 * T.rG + T.sG := by
    have : 0 ≤ T.sG := by have := T.rG_sq; nlinarith [T.g_pos, sq_nonneg T.rG]
    exact_mod_cast (by linarith [T.rG_pos] : 0 < 3 * T.rG + T.sG)
  have hp2 := (quadraticspectrum1 T).2.2.2.2; rw [← delta1_eq] at hp2
  have h2 : markoffB T = (T.rG : ℝ) / T.g + (3 * T.g - √(delta1 T.g)) / (2 * T.g) := by
    rw [markoffB_def, one_div]; refine inv_eq_of_mul_eq_one_right ?_
    rw [hp2]; field_simp [hg0.ne', hden.ne']
    linear_combination -(sq_sqrt_delta1 hg1) +
      4 * (by exact_mod_cast T.rG_sq : (T.rG : ℝ) ^ 2 = -1 + T.sG * T.g)
  exact ⟨by rw [h2, sqrt_nine_sub_four_div_sq hg1]; field_simp [hg0.ne'], h2⟩
/-- Center `r_g / g`, separation, and length `3 - √(9 - 4 / g²)` of `[markoffA T, markoffB T]`. -/
theorem markoffGap_center_len (T : RegularMarkoffTriple) :
    markoffA T < (T.rG : ℝ) / T.g ∧ (T.rG : ℝ) / T.g < markoffB T ∧
    (markoffA T + markoffB T) / 2 = (T.rG : ℝ) / T.g ∧
    markoffB T - markoffA T = 3 - √(9 - 4 / (T.g : ℝ) ^ 2) ∧
    markoffB T - markoffA T = (3 * T.g - √(delta1 T.g)) / T.g := by
  have hg1 : (1 : ℝ) ≤ T.g := by exact_mod_cast (by linarith [T.five_le_g] : 1 ≤ T.g)
  have hg0 : (0 : ℝ) < T.g := by linarith
  have hhalf : 0 < (3 * T.g - √(delta1 T.g)) / (2 * T.g) :=
    div_pos (by linarith [sqrt_delta1_lt_three_mul hg1]) (by positivity)
  obtain ⟨ha1, ha2⟩ := markoffA_eq T; obtain ⟨hb1, hb2⟩ := markoffB_eq T
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by rw [ha2, hb2]; field_simp [hg0.ne']; ring⟩
/-- Left interval endpoint `1 / \mathfrak{l}_{p \bar{L}}` at finite path `p : TreePath`. -/
noncomputable def markoffLeftEnd (p : TreePath) : ℝ := 1 / pathLimit (InfPath.prepend p (.const .L))
/-- Definitional formula for `markoffLeftEnd`. -/
theorem markoffLeftEnd_def (p : TreePath) :
    markoffLeftEnd p = 1 / pathLimit (InfPath.prepend p (.const .L)) := by rfl
/-- Right interval endpoint `1 / \mathfrak{l}_{p \bar{R}}` at finite path `p : TreePath`. -/
noncomputable def markoffRightEnd (p : TreePath) : ℝ :=
  1 / pathLimit (InfPath.prepend p (.const .R))
/-- Definitional formula for `markoffRightEnd`. -/
theorem markoffRightEnd_def (p : TreePath) :
    markoffRightEnd p = 1 / pathLimit (InfPath.prepend p (.const .R)) := by rfl
private lemma markoffLeftEnd_eq_def (p : TreePath) :
    markoffLeftEnd p = 1 / pathLimit (InfPath.prepend p (.const .L)) := rfl
private lemma markoffRightEnd_eq_def (p : TreePath) :
    markoffRightEnd p = 1 / pathLimit (InfPath.prepend p (.const .R)) := rfl
/-- Closed tree interval `I_g = [B_e, A_f]` attached to a regular Markoff triple `T`. -/
noncomputable def markoffInterval (T : RegularMarkoffTriple) : Set ℝ :=
  Set.Icc (markoffLeftEnd (pathOfTriple T)) (markoffRightEnd (pathOfTriple T))
/-- Definitional `Set.Icc` formula for `markoffInterval`. -/
theorem markoffInterval_def (T : RegularMarkoffTriple) :
    markoffInterval T =
      Set.Icc (markoffLeftEnd (pathOfTriple T)) (markoffRightEnd (pathOfTriple T)) := by rfl
/-- Open middle gap `J_g = (A_g, B_g)` attached to a regular Markoff triple `T`. -/
noncomputable def markoffGap (T : RegularMarkoffTriple) : Set ℝ := Set.Ioo (markoffA T) (markoffB T)
/-- Definitional `Set.Ioo` formula for `markoffGap`. -/
theorem markoffGap_def (T : RegularMarkoffTriple) :
    markoffGap T = Set.Ioo (markoffA T) (markoffB T) := by rfl
/-- Root left endpoint `markoffLeftEnd [] = (3 - √5) / 2`. -/
@[simp] theorem markoffLeftEnd_nil : markoffLeftEnd [] = (3 - √5) / 2 := by
  rw [markoffLeftEnd_eq_def, InfPath.prepend_nil, pathLimit_const_L, one_div]
  exact inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)])
/-- Root right endpoint `markoffRightEnd [] = √2 - 1`. -/
@[simp] theorem markoffRightEnd_nil : markoffRightEnd [] = √2 - 1 := by
  rw [markoffRightEnd_eq_def, InfPath.prepend_nil, pathLimit_const_R, one_div]
  exact inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
/-- Left child preserves `markoffLeftEnd`. -/
@[simp] theorem markoffLeftEnd_snoc_L (p : TreePath) :
    markoffLeftEnd (p ++ [.L]) = markoffLeftEnd p := by
  rw [markoffLeftEnd_eq_def, prepend_append, prepend_singleton_const, ← markoffLeftEnd_eq_def]
/-- Left child right endpoint equals `markoffA (markoffAt p)`. -/
@[simp] theorem markoffRightEnd_snoc_L (p : TreePath) :
    markoffRightEnd (p ++ [.L]) = markoffA (markoffAt p) := by
  rw [markoffRightEnd_eq_def, markoffA_def, pathOfTriple_markoffAt]
/-- Right child left endpoint equals `markoffB (markoffAt p)`. -/
@[simp] theorem markoffLeftEnd_snoc_R (p : TreePath) :
    markoffLeftEnd (p ++ [.R]) = markoffB (markoffAt p) := by
  rw [markoffLeftEnd_eq_def, markoffB_def, pathOfTriple_markoffAt]
/-- Right child preserves `markoffRightEnd`. -/
@[simp] theorem markoffRightEnd_snoc_R (p : TreePath) :
    markoffRightEnd (p ++ [.R]) = markoffRightEnd p := by
  rw [markoffRightEnd_eq_def, prepend_append, prepend_singleton_const, ← markoffRightEnd_eq_def]
/-- Whenever `1 < (markoffAt p).e`, `markoffLeftEnd p = markoffB Te` for an ancestor `Te` with
`Te.g = (markoffAt p).e`. -/
theorem exists_markoffLeftEnd_eq_markoffB {p : TreePath} (he : 1 < (markoffAt p).e) :
    ∃ Te : RegularMarkoffTriple, Te.g = (markoffAt p).e ∧ markoffLeftEnd p = markoffB Te := by
  induction p using List.reverseRecOn with
  | nil => simp at he
  | append_singleton q d ih => cases d with
    | L => obtain ⟨T, hg, hB⟩ := ih (by simpa using he); exact ⟨T, by simpa using hg, by simp [hB]⟩
    | R => exact ⟨markoffAt q, by simp, by simp⟩
/-- Whenever `2 < (markoffAt p).f`, `markoffRightEnd p = markoffA Tf` for an ancestor `Tf` with
`Tf.g = (markoffAt p).f`. -/
theorem exists_markoffRightEnd_eq_markoffA {p : TreePath} (hf : 2 < (markoffAt p).f) :
    ∃ Tf : RegularMarkoffTriple, Tf.g = (markoffAt p).f ∧ markoffRightEnd p = markoffA Tf := by
  induction p using List.reverseRecOn with
  | nil => simp at hf
  | append_singleton q d ih => cases d with
    | L => exact ⟨markoffAt q, by simp, by simp⟩
    | R => obtain ⟨T, hg, hA⟩ := ih (by simpa using hf); exact ⟨T, by simpa using hg, by simp [hA]⟩
/-- Closed-form formula for `markoffLeftEnd p` in terms of `(T.e, T.rE)` (`T = markoffAt p`). -/
theorem markoffLeftEnd_eq (p : TreePath) :
    let T := markoffAt p
    markoffLeftEnd p = (T.rE : ℝ) / T.e + (3 * T.e - √(delta1 T.e)) / (2 * T.e) := by
  induction p using List.reverseRecOn with
  | nil => dsimp only; rw [markoffLeftEnd_nil, markoffAt_nil, RegularMarkoffTriple.rE_of_e_eq_one
      RegularMarkoffTriple.rootTriple_e, RegularMarkoffTriple.rootTriple_e, delta1_eq]; norm_num
  | append_singleton q d ih =>
    dsimp only at ih ⊢; cases d
    · rw [markoffLeftEnd_snoc_L, markoffAt_snoc_L, RegularMarkoffTriple.leftMut_e,
        (markoffAt q).leftMut_weights.1, ih]
    · rw [markoffLeftEnd_snoc_R, markoffAt_snoc_R, RegularMarkoffTriple.rightMut_e,
        (markoffAt q).rightMut_weights.2.1, (markoffB_eq (markoffAt q)).2]
/-- Closed-form formula for `markoffRightEnd p` in terms of `(T.f, T.rF)` (`T = markoffAt p`). -/
theorem markoffRightEnd_eq (p : TreePath) :
    let T := markoffAt p
    markoffRightEnd p = (T.rF : ℝ) / T.f - (3 * T.f - √(delta1 T.f)) / (2 * T.f) := by
  induction p using List.reverseRecOn with
  | nil =>
    dsimp only; have hcf := RegularMarkoffTriple.rootTriple.cofactor_g_rF_sub_f_rG
    have hrF0 := RegularMarkoffTriple.rootTriple.rF_nonneg
    have hrG0 := RegularMarkoffTriple.rootTriple.rG_nonneg
    have hrF2 := RegularMarkoffTriple.rootTriple.rF_lt
    simp only [RegularMarkoffTriple.rootTriple_g, RegularMarkoffTriple.rootTriple_f,
      RegularMarkoffTriple.rootTriple_e] at hcf hrF2
    rw [markoffRightEnd_nil, markoffAt_nil, show RegularMarkoffTriple.rootTriple.rF = 1 by omega,
      RegularMarkoffTriple.rootTriple_f, delta1_eq]; norm_num
    rw [show √(32 : ℝ) = 4 * √2 by rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]; ring
  | append_singleton q d ih =>
    dsimp only at ih ⊢; cases d
    · rw [markoffRightEnd_snoc_L, markoffAt_snoc_L, RegularMarkoffTriple.leftMut_f,
        (markoffAt q).leftMut_weights.2.1, (markoffA_eq (markoffAt q)).2]
    · rw [markoffRightEnd_snoc_R, markoffAt_snoc_R, RegularMarkoffTriple.rightMut_f,
        (markoffAt q).rightMut_weights.1, ih]
/-- Length formula `|I_g| = (Δ_{e,f} - g) / (ef)` for `markoffRightEnd p - markoffLeftEnd p`. -/
theorem markoffInterval_len (p : TreePath) :
    let T := markoffAt p
    markoffRightEnd p - markoffLeftEnd p = (delta2 T.e T.f - T.g) / ((T.e : ℝ) * T.f) := by
  dsimp only; have hR := markoffRightEnd_eq p; have hL := markoffLeftEnd_eq p; dsimp only at hR hL
  set T := markoffAt p; have he : (0 : ℝ) < T.e := by exact_mod_cast T.e_pos
  have hf : (0 : ℝ) < T.f := by exact_mod_cast T.f_pos
  rw [hR, hL, delta2_eq]; field_simp [he.ne', hf.ne']
  have hcof := T.cofactor_e_rF_sub_f_rE
  rw [RegularMarkoffTriple.parentG_def] at hcof
  linear_combination 2 * (by exact_mod_cast hcof :
    (T.e : ℝ) * T.rF - T.f * T.rE = 3 * T.e * T.f - T.g)
/-- Strict ordering `B_e < A_g < B_g < A_f` of the four extremal subtree branches at `p`. -/
theorem markoff_branch_order (p : TreePath) :
    markoffLeftEnd p < markoffA (markoffAt p) ∧ markoffA (markoffAt p) < markoffB (markoffAt p) ∧
    markoffB (markoffAt p) < markoffRightEnd p := by
  have h1 : InfPath.LexLt (.const .L) (InfPath.prepend [.L] (.const .R)) :=
    (InfPath.lexLt_iff _ _).mpr ⟨1, fun i hi ↦ by obtain rfl := Nat.lt_one_iff.mp hi
                                                  simp [InfPath.prepend_lt],
      InfPath.const_apply _ _, by simp [InfPath.prepend_ge]⟩
  have h2 : InfPath.LexLt (InfPath.prepend [.L] (.const .R)) (InfPath.prepend [.R] (.const .L)) :=
    (InfPath.lexLt_iff _ _).mpr ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      by simp [InfPath.prepend_lt], by simp [InfPath.prepend_lt]⟩
  have h3 : InfPath.LexLt (InfPath.prepend [.R] (.const .L)) (.const .R) :=
    (InfPath.lexLt_iff _ _).mpr ⟨1, fun i hi ↦ by obtain rfl := Nat.lt_one_iff.mp hi
                                                  simp [InfPath.prepend_lt],
      by simp [InfPath.prepend_ge], InfPath.const_apply _ _⟩
  rw [markoffLeftEnd_eq_def, markoffA_def, markoffB_def, markoffRightEnd_eq_def,
    pathOfTriple_markoffAt, prepend_append p [.L], prepend_append p [.R]]
  exact ⟨inv_pathLimit_strictMono_lex (lexLt_prepend p h1),
    inv_pathLimit_strictMono_lex (lexLt_prepend p h2),
    inv_pathLimit_strictMono_lex (lexLt_prepend p h3)⟩
private lemma lexLt_const_L_of_ne {q : InfPath} (hq : q ≠ .const .L) :
    InfPath.LexLt (.const .L) q :=
  (InfPath.lexLt_trichotomy (.const .L) q).elim id fun h ↦ h.elim (fun he ↦ absurd he.symm hq)
    fun h' ↦ by obtain ⟨_, -, -, hk⟩ := (InfPath.lexLt_iff _ _).mp h'
                rw [InfPath.const_apply] at hk; cases hk
private lemma lexLt_const_R_of_ne {q : InfPath} (hq : q ≠ .const .R) :
    InfPath.LexLt q (.const .R) :=
  (InfPath.lexLt_trichotomy q (.const .R)).elim id fun h ↦ h.elim (fun he ↦ absurd he hq)
    fun h' ↦ by obtain ⟨_, -, hk, -⟩ := (InfPath.lexLt_iff _ _).mp h'
                rw [InfPath.const_apply] at hk; cases hk
/-- Any path `InfPath.prepend p q` other than the four extremal branches lies strictly inside
`(B_e, A_g)` or `(B_g, A_f)`. -/
theorem markoff_path_dichotomy (p : TreePath) {q : InfPath}
    (hqL : q ≠ .const .L) (hq1 : q ≠ InfPath.prepend [.L] (.const .R))
    (hq2 : q ≠ InfPath.prepend [.R] (.const .L)) (hqR : q ≠ .const .R) :
    (markoffLeftEnd p < 1 / pathLimit (InfPath.prepend p q) ∧
      1 / pathLimit (InfPath.prepend p q) < markoffA (markoffAt p)) ∨
    (markoffB (markoffAt p) < 1 / pathLimit (InfPath.prepend p q) ∧
      1 / pathLimit (InfPath.prepend p q) < markoffRightEnd p) := by
  let q' : InfPath := fun k ↦ q (k + 1)
  have hq_eq : q = InfPath.prepend [q 0] q' :=
    funext fun k ↦ by cases k <;> [simp [InfPath.prepend_lt]; simp [InfPath.prepend_ge, q']]
  cases h0 : q 0
  · left; have hlt1 : InfPath.LexLt q (InfPath.prepend [.L] (.const .R)) := by
      rw [hq_eq, h0]
      exact lexLt_prepend [.L] (lexLt_const_R_of_ne fun h ↦ hq1 (by rw [hq_eq, h0, h]))
    rw [markoffLeftEnd_eq_def, markoffA_def, pathOfTriple_markoffAt, prepend_append]
    exact ⟨inv_pathLimit_strictMono_lex (lexLt_prepend p (lexLt_const_L_of_ne hqL)),
      inv_pathLimit_strictMono_lex (lexLt_prepend p hlt1)⟩
  · right; have hlt2 : InfPath.LexLt (InfPath.prepend [.R] (.const .L)) q := by
      rw [hq_eq, h0]
      exact lexLt_prepend [.R] (lexLt_const_L_of_ne fun h ↦ hq2 (by rw [hq_eq, h0, h]))
    rw [markoffB_def, markoffRightEnd_eq_def, pathOfTriple_markoffAt, prepend_append]
    exact ⟨inv_pathLimit_strictMono_lex (lexLt_prepend p hlt2),
      inv_pathLimit_strictMono_lex (lexLt_prepend p (lexLt_const_R_of_ne hqR))⟩

/-! ### 2. `markoffCantorScheme`, `markoffCantorSet`, Set Characterizations, and Cantor Topology -/

/-- Discrete topology on the two-element tree alphabet `TreeDir`. -/
instance instTopologicalSpaceTreeDir : TopologicalSpace TreeDir := ⊥
/-- `TreeDir` carries the discrete topology. -/
instance instDiscreteTopologyTreeDir : DiscreteTopology TreeDir := ⟨rfl⟩
/-- Map `Bool → TreeDir` sending `false ↦ L` and `true ↦ R`. -/
def boolToDir (b : Bool) : TreeDir := if b then .R else .L
/-- Inverse map `TreeDir → Bool` sending `L ↦ false` and `R ↦ true`. -/
def dirToBool (d : TreeDir) : Bool := TreeDir.toBool d
@[simp] private lemma boolToDir_false : boolToDir false = .L := rfl
@[simp] private lemma boolToDir_true : boolToDir true = .R := rfl
@[simp] private lemma dirToBool_boolToDir (b) : dirToBool (boolToDir b) = b := by cases b <;> rfl
@[simp] private lemma boolToDir_dirToBool (d) : boolToDir (dirToBool d) = d := by cases d <;> rfl
/-- Translate a finite binary word `List Bool` to a `TreePath`. -/
def boolWordToPath (w : List Bool) : TreePath := w.map boolToDir
/-- Translate an infinite binary sequence `ℕ → Bool` to an `InfPath`. -/
def boolSeqToInfPath (b : ℕ → Bool) : InfPath := fun n ↦ boolToDir (b n)
/-- Empty binary word maps to empty `TreePath`. -/
@[simp] theorem boolWordToPath_nil : boolWordToPath [] = [] := by rfl
/-- Appending `false` to a binary word appends `.L` to its `TreePath`. -/
theorem boolWordToPath_snoc_false (w : List Bool) :
    boolWordToPath (w ++ [false]) = boolWordToPath w ++ [.L] := by simp [boolWordToPath]
/-- Appending `true` to a binary word appends `.R` to its `TreePath`. -/
theorem boolWordToPath_snoc_true (w : List Bool) :
    boolWordToPath (w ++ [true]) = boolWordToPath w ++ [.R] := by simp [boolWordToPath]
/-- Equivalence between finite binary words `List Bool` and `TreePath`. -/
def boolWordEquivPath : List Bool ≃ TreePath :=
  ⟨boolWordToPath, fun p ↦ p.map dirToBool,
   fun w ↦ by simp [boolWordToPath, List.map_map, Function.comp_def],
   fun p ↦ by simp [boolWordToPath, List.map_map, Function.comp_def]⟩
/-- Equivalence between infinite binary sequences `ℕ → Bool` and `InfPath`. -/
def boolSeqEquivInfPath : (ℕ → Bool) ≃ InfPath :=
  ⟨boolSeqToInfPath, fun p n ↦ dirToBool (p n), fun b ↦ funext fun n ↦ dirToBool_boolToDir (b n),
   fun p ↦ funext fun n ↦ boolToDir_dirToBool (p n)⟩
/-- Right inverse cancellation for `boolWordToPath` and `boolWordEquivPath.symm`. -/
@[simp] theorem boolWordToPath_symm (p : TreePath) :
    boolWordToPath (boolWordEquivPath.symm p) = p := boolWordEquivPath.apply_symm_apply p
/-- Right inverse cancellation for `boolSeqToInfPath` and `boolSeqEquivInfPath.symm`. -/
@[simp] theorem boolSeqToInfPath_symm (p : InfPath) :
    boolSeqToInfPath (boolSeqEquivInfPath.symm p) = p := boolSeqEquivInfPath.apply_symm_apply p
private def boolSeqHomeomorphInfPath : (ℕ → Bool) ≃ₜ InfPath :=
  Homeomorph.piCongrRight fun _ ↦ (⟨boolToDir, dirToBool, dirToBool_boolToDir,
    boolToDir_dirToBool⟩ : Bool ≃ TreeDir).toHomeomorphOfDiscrete
private lemma boolWordToPath_prefixWord (b : ℕ → Bool) (n : ℕ) :
    boolWordToPath (prefixWord b n) = (boolSeqToInfPath b).prefixPath n :=
  List.ext_getElem (by simp [boolWordToPath]) fun i _ hi ↦ by
    rw [InfPath.getElem_prefixPath]
    exact (List.getElem_map _).trans (congrArg boolToDir (prefixWord_getElem b (by simpa using hi)))
private lemma markoffAt_g_ge_length_add_five (p : TreePath) :
    (p.length : ℤ) + 5 ≤ (markoffAt p).g := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih =>
    have he := (markoffAt u).e_pos; have hf2 := (markoffAt u).two_le_f
    have heg := (markoffAt u).e_lt_g; have hfg := (markoffAt u).f_lt_g
    cases d <;> simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      markoffAt_snoc_L, markoffAt_snoc_R, RegularMarkoffTriple.leftMut_g,
      RegularMarkoffTriple.rightMut_g] <;> nlinarith
private lemma markoff_len_lt_two_div_nine_sq (p : TreePath) :
    let T := markoffAt p
    markoffRightEnd p - markoffLeftEnd p < 2 / (9 * (T.e : ℝ) ^ 2 * (T.f : ℝ) ^ 2) := by
  dsimp only; have hlen := markoffInterval_len p; dsimp only at hlen; set T := markoffAt p
  have he : (0 : ℝ) < T.e := by exact_mod_cast T.e_pos
  have hf : (0 : ℝ) < T.f := by exact_mod_cast T.f_pos
  rw [hlen]; refine (div_lt_div_of_pos_right (by linarith [(somewhat_sharp_bound T).2.1.2] :
    delta2 T.e T.f - T.g < 2 / (9 * T.e * T.f)) (mul_pos he hf)).trans_eq ?_
  field_simp [he.ne', hf.ne']
private lemma markoff_diam_le (p : TreePath) :
    0 < markoffRightEnd p - markoffLeftEnd p ∧
    markoffRightEnd p - markoffLeftEnd p ≤ 1 / ((p.length : ℝ) + 1) := by
  obtain ⟨h1, h2, h3⟩ := markoff_branch_order p; refine ⟨by linarith, ?_⟩
  have hlen := markoffInterval_len p; dsimp only at hlen; set T := markoffAt p
  have he1 : (1 : ℝ) ≤ T.e := by exact_mod_cast T.e_pos
  have hf1 : (1 : ℝ) ≤ T.f := by exact_mod_cast T.f_pos
  have hg_ge : (p.length : ℝ) + 5 ≤ T.g := by exact_mod_cast markoffAt_g_ge_length_add_five p
  have hsb := (somewhat_sharp_bound T).2.1; have hg0 : (0 : ℝ) < T.g := by linarith
  have h1 : markoffRightEnd p - markoffLeftEnd p ≤ delta2 T.e T.f - T.g := by
    rw [hlen]; exact div_le_self (by linarith [(somewhat_sharp_bound T).1.2.1]) (by nlinarith)
  have h2' : delta2 T.e T.f - T.g ≤ 1 / (T.g : ℝ) := by
    linarith [hsb.1, hsb.2, show 2 / (3 * (T.g : ℝ)) ≤ 1 / (T.g : ℝ) by
      rw [div_le_div_iff₀ (by positivity) hg0]; linarith]
  exact (h1.trans h2').trans (one_div_le_one_div_of_le (by positivity) (by linarith))
/-- Binary Cantor interval scheme realizing the Markoff slope intervals `I_g` on `ℝ`. -/
noncomputable def markoffCantorScheme : BinaryCantorScheme where
  left w := markoffLeftEnd (boolWordToPath w)
  right w := markoffRightEnd (boolWordToPath w)
  left_lt_right w := sub_pos.mp (markoff_diam_le (boolWordToPath w)).1
  left_false_eq w := by simp [boolWordToPath]
  right_false_lt_left_true w := by
    simpa [boolWordToPath] using (markoff_branch_order (boolWordToPath w)).2.1
  right_true_eq w := by simp [boolWordToPath]
  diam_tendsto_zero b := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ (markoff_diam_le _).1.le) fun n ↦ by
      simpa [boolWordToPath] using (markoff_diam_le (boolWordToPath (prefixWord b n))).2
/-- Left endpoint of `markoffCantorScheme` at `w`. -/
@[simp] theorem markoffCantorScheme_left (w : List Bool) :
    markoffCantorScheme.left w = markoffLeftEnd (boolWordToPath w) := by rfl
/-- Right endpoint of `markoffCantorScheme` at `w`. -/
@[simp] theorem markoffCantorScheme_right (w : List Bool) :
    markoffCantorScheme.right w = markoffRightEnd (boolWordToPath w) := by rfl
/-- The Markoff slope Cantor set `\mathfrak{M} = \{1 / \mathfrak{l}_p \mid p \in \mathfrak{P}\}`. -/
noncomputable def markoffCantorSet : Set ℝ := Set.range fun p : InfPath ↦ 1 / pathLimit p
/-- Definitional range formula for `markoffCantorSet`. -/
theorem markoffCantorSet_def :
    markoffCantorSet = Set.range fun p : InfPath ↦ 1 / pathLimit p := by rfl
/-- Coding identity `markoffCantorScheme.point b = 1 / pathLimit (boolSeqToInfPath b)`. -/
theorem markoffCantorScheme_point (b : ℕ → Bool) :
    markoffCantorScheme.point b = 1 / pathLimit (boolSeqToInfPath b) := by
  let p := boolSeqToInfPath b
  have hmem : ∀ n : ℕ, 1 / pathLimit p ∈ markoffCantorScheme.interval (prefixWord b n) := fun n ↦ by
    rw [BinaryCantorScheme.interval_def]; dsimp only [markoffCantorScheme]
    rw [boolWordToPath_prefixWord]; let q : InfPath := fun k ↦ p (n + k)
    have hp_eq : p = InfPath.prepend (p.prefixPath n) q := by
      ext k; rcases lt_or_ge k n with hk | hk
      · rw [InfPath.prepend_lt (by simpa using hk), InfPath.getElem_prefixPath]
      · rw [InfPath.prepend_ge (by simpa using hk), InfPath.prefixPath_length]
        exact congrArg p (by omega)
    refine ⟨?_, ?_⟩
    · by_cases hqL : q = .const .L <;> rw [markoffLeftEnd_eq_def, hp_eq]
      · rw [hqL]
      · exact (inv_pathLimit_strictMono_lex (lexLt_prepend _ (lexLt_const_L_of_ne hqL))).le
    · by_cases hqR : q = .const .R <;> rw [markoffRightEnd_eq_def, hp_eq]
      · rw [hqR]
      · exact (inv_pathLimit_strictMono_lex (lexLt_prepend _ (lexLt_const_R_of_ne hqR))).le
  have hI := Set.mem_iInter.mpr hmem
  rw [markoffCantorScheme.iInter_interval_prefixWord, Set.mem_singleton_iff] at hI; exact hI.symm
/-- `markoffCantorSet` coincides with `markoffCantorScheme.cantorSet`. -/
theorem markoffCantorSet_eq_cantorSet : markoffCantorSet = markoffCantorScheme.cantorSet := by
  rw [← markoffCantorScheme.range_point, markoffCantorSet_def]
  ext x; simp only [Set.mem_range, markoffCantorScheme_point]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨boolSeqEquivInfPath.symm p, by simpa using hp⟩,
    fun ⟨b, hb⟩ ↦ ⟨boolSeqToInfPath b, hb⟩⟩
private lemma markoffCantorScheme_interval_eq (w : List Bool) :
    markoffCantorScheme.interval w = markoffInterval (markoffAt (boolWordToPath w)) := by
  rw [BinaryCantorScheme.interval_def, markoffInterval_def, pathOfTriple_markoffAt]; rfl
private lemma markoffCantorScheme_gapInterval_eq (w : List Bool) :
    markoffCantorScheme.gapInterval w = markoffGap (markoffAt (boolWordToPath w)) := by
  rw [BinaryCantorScheme.gapInterval_def, markoffGap_def]; dsimp only [markoffCantorScheme]
  simp [boolWordToPath]
/-- Level-intersection characterization `\mathfrak{M} = \bigcap_{n \geq 0} C_n`. -/
theorem markoffCantorSet_eq_iInter_level :
    markoffCantorSet =
      ⋂ n : ℕ, ⋃ p : {p : TreePath // p.length = n}, markoffInterval (markoffAt p.1) := by
  rw [markoffCantorSet_eq_cantorSet, BinaryCantorScheme.cantorSet_def]
  refine Set.iInter_congr fun n ↦ ?_
  ext x; simp only [BinaryCantorScheme.levelSet_def, Set.mem_iUnion, Subtype.exists,
    markoffCantorScheme_interval_eq]
  exact ⟨fun ⟨w, hw, hx⟩ ↦ ⟨boolWordToPath w, by simp [boolWordToPath, hw], hx⟩,
    fun ⟨p, hp, hx⟩ ↦ ⟨boolWordEquivPath.symm p, by simp [boolWordEquivPath, hp],
      by simpa using hx⟩⟩
/-- Gap-complement formula `\mathfrak{M} = [(3 - √5) / 2, √2 - 1] \setminus \bigcup_T J_g`. -/
theorem markoffCantorSet_eq_sdiff_iUnion_gap :
    markoffCantorSet =
      Set.Icc ((3 - √5) / 2) (√2 - 1) \ ⋃ T : RegularMarkoffTriple, markoffGap T := by
  rw [markoffCantorSet_eq_cantorSet,
    markoffCantorScheme.cantorSet_eq_interval_nil_sdiff_iUnion_gapInterval,
    show markoffCantorScheme.interval [] = Set.Icc ((3 - √5) / 2) (√2 - 1) by
      rw [BinaryCantorScheme.interval_def]; dsimp only [markoffCantorScheme]; simp [boolWordToPath]]
  congr 1; ext x; simp only [Set.mem_iUnion, markoffCantorScheme_gapInterval_eq]
  exact ⟨fun ⟨w, hx⟩ ↦ ⟨markoffAt (boolWordToPath w), hx⟩,
    fun ⟨T, hx⟩ ↦ ⟨boolWordEquivPath.symm (pathOfTriple T), by simpa using hx⟩⟩
/-- Repaired intersection over all `T : RegularMarkoffTriple`:
`\mathfrak{M} = \bigcap_T ([(3 - √5) / 2, √2 - 1] \setminus J_g)`. -/
theorem markoffCantorSet_eq_iInter_sdiff_gap :
    markoffCantorSet =
      ⋂ T : RegularMarkoffTriple, (Set.Icc ((3 - √5) / 2) (√2 - 1) \ markoffGap T) := by
  rw [markoffCantorSet_eq_sdiff_iUnion_gap]; ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_iInter, not_exists]
  exact ⟨fun ⟨h1, h2⟩ T ↦ ⟨h1, h2 T⟩,
    fun h ↦ ⟨(h RegularMarkoffTriple.rootTriple).1, fun T ↦ (h T).2⟩⟩
/-- Counterexample showing that the literal intersection `\bigcap_T I_g` over all regular Markoff
triples is empty (`I_{13} \cap I_{29} = \emptyset`) and hence distinct from `\mathfrak{M}`. -/
theorem iInter_markoffInterval_eq_empty :
    (⋂ T : RegularMarkoffTriple, markoffInterval T) = ∅ ∧
    (⋂ T : RegularMarkoffTriple, markoffInterval T) ≠ markoffCantorSet := by
  have hemp : (⋂ T : RegularMarkoffTriple, markoffInterval T) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hL := Set.mem_iInter.mp hx (markoffAt [.L])
      have hR := Set.mem_iInter.mp hx (markoffAt [.R])
      rw [markoffInterval_def, pathOfTriple_markoffAt, Set.mem_Icc] at hL hR
      exact not_lt_of_ge (hR.1.trans hL.2)
        ((markoffRightEnd_snoc_L []).trans_lt
          ((markoff_branch_order []).2.1.trans_eq (markoffLeftEnd_snoc_R []).symm))
  exact ⟨hemp, fun h0 ↦ Set.notMem_empty (1 / pathLimit (.const .L)) (hemp ▸ h0 ▸ ⟨.const .L, rfl⟩)⟩
private noncomputable def markoffPointHomeomorph : (ℕ → Bool) ≃ₜ markoffCantorSet :=
  markoffCantorScheme.homeomorph.trans (Homeomorph.setCongr markoffCantorSet_eq_cantorSet.symm)
/-- Canonical homeomorphism `InfPath ≃ₜ markoffCantorSet` sending `p ↦ 1 / pathLimit p`. -/
noncomputable def infPathHomeomorphMarkoffCantorSet : InfPath ≃ₜ markoffCantorSet :=
  boolSeqHomeomorphInfPath.symm.trans markoffPointHomeomorph
/-- Underlying real value `(infPathHomeomorphMarkoffCantorSet p : ℝ) = 1 / pathLimit p`. -/
@[simp] theorem infPathHomeomorphMarkoffCantorSet_apply (p : InfPath) :
    (infPathHomeomorphMarkoffCantorSet p : ℝ) = 1 / pathLimit p := by
  change (markoffCantorScheme.homeomorph (boolSeqHomeomorphInfPath.symm p) : ℝ) = _
  rw [BinaryCantorScheme.homeomorph_apply_coe, markoffCantorScheme_point]
  exact congrArg (fun q ↦ 1 / pathLimit q) (boolSeqHomeomorphInfPath.apply_symm_apply p)
/-- `markoffCantorSet` is homeomorphic to the ternary Cantor set `cantorSet`. -/
theorem nonempty_homeomorph_markoffCantorSet : Nonempty (markoffCantorSet ≃ₜ cantorSet) :=
  markoffCantorScheme.nonempty_homeomorph_cantorSet.map fun h ↦
    (Homeomorph.setCongr markoffCantorSet_eq_cantorSet).trans h
/-- `markoffCantorSet` is compact. -/
theorem isCompact_markoffCantorSet : IsCompact markoffCantorSet :=
  markoffCantorSet_eq_cantorSet ▸ markoffCantorScheme.isCompact_cantorSet
/-- `markoffCantorSet` is closed in `ℝ`. -/
theorem isClosed_markoffCantorSet : IsClosed markoffCantorSet :=
  markoffCantorSet_eq_cantorSet ▸ markoffCantorScheme.isClosed_cantorSet
/-- `markoffCantorSet` is totally disconnected. -/
theorem isTotallyDisconnected_markoffCantorSet : IsTotallyDisconnected markoffCantorSet :=
  markoffCantorSet_eq_cantorSet ▸ markoffCantorScheme.isTotallyDisconnected_cantorSet
/-- Every point of `markoffCantorSet` is a limit point (no isolated points). -/
theorem no_isolated_points_markoffCantorSet {x : ℝ} (hx : x ∈ markoffCantorSet)
    {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ markoffCantorSet, y ≠ x ∧ |y - x| < ε := by
  simpa only [markoffCantorSet_eq_cantorSet] using
    markoffCantorScheme.no_isolated_points_cantorSet (markoffCantorSet_eq_cantorSet ▸ hx) hε

/-! ### 3. Lebesgue Measure Zero and Gap-Sum Identity -/

/-- Fundamental gap dominance `|I_g| < 3 |J_g|` for every `T : RegularMarkoffTriple`. -/
theorem markoffInterval_len_lt_three_mul_gapLen (T : RegularMarkoffTriple) :
    markoffRightEnd (pathOfTriple T) - markoffLeftEnd (pathOfTriple T) <
      3 * (markoffB T - markoffA T) := by
  have hg1 : (1 : ℝ) ≤ T.g := by exact_mod_cast (by linarith [T.five_le_g] : 1 ≤ T.g)
  have hg0 : (0 : ℝ) < T.g := by linarith
  have hef : (0 : ℝ) < (T.e : ℝ) * T.f :=
    mul_pos (by exact_mod_cast T.e_pos) (by exact_mod_cast T.f_pos)
  have hg3 : (T.g : ℝ) < 3 * T.e * T.f := by
    have hp := T.parentG_pos; rw [RegularMarkoffTriple.parentG_def] at hp
    exact_mod_cast (by linarith : T.g < 3 * T.e * T.f)
  have hlen := markoffInterval_len (pathOfTriple T); dsimp only at hlen
  rw [markoffAt_pathOfTriple] at hlen; have hsb := (somewhat_sharp_bound T).2.1
  have h1 : (delta2 T.e T.f - T.g) / ((T.e : ℝ) * T.f) < 2 / (3 * T.e * T.f * T.g) := by
    refine (div_lt_div_of_pos_right (by linarith [hsb.1, hsb.2] : delta2 T.e T.f - T.g <
      2 / (3 * T.g)) hef).trans_eq ?_
    field_simp [hef.ne', hg0.ne']
  have h2 : 2 / (3 * (T.e : ℝ) * T.f * T.g) < 2 / (T.g : ℝ) ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hg0) (by nlinarith)
  have hprod : (3 * T.g + √(delta1 T.g)) * (3 * T.g - √(delta1 T.g)) = 4 := by
    linear_combination -(sq_sqrt_delta1 hg1)
  have h3 : 2 / (T.g : ℝ) ^ 2 < 3 * ((3 * T.g - √(delta1 T.g)) / T.g) := by
    rw [show 3 * ((3 * (T.g : ℝ) - √(delta1 T.g)) / T.g) = 3 * (3 * T.g - √(delta1 T.g)) / T.g by
      ring, div_lt_div_iff₀ (sq_pos_of_pos hg0) hg0]
    have hlt := sqrt_delta1_lt_three_mul hg1
    nlinarith [show (4 : ℝ) < 6 * T.g * (3 * T.g - √(delta1 T.g)) by
      rw [← hprod]; exact mul_lt_mul_of_pos_right (by linarith) (by linarith)]
  rw [hlen, (markoffGap_center_len T).2.2.2.2]; exact (h1.trans h2).trans h3
/-- Child-length contraction `|I_{wL}| + |I_{wR}| ≤ (2 / 3) |I_w|` in `markoffCantorScheme`. -/
theorem markoffCantorScheme_len_children_le (w : List Bool) :
    markoffCantorScheme.len (w ++ [false]) + markoffCantorScheme.len (w ++ [true]) ≤
      (2 / 3 : ℝ) * markoffCantorScheme.len w := by
  let T := markoffAt (boolWordToPath w); have hdec := markoffCantorScheme.len_decomp w
  have hgap : markoffCantorScheme.left (w ++ [true]) - markoffCantorScheme.right (w ++ [false]) =
      markoffB T - markoffA T := by dsimp only [markoffCantorScheme]; simp [boolWordToPath, T]
  have hlen : markoffCantorScheme.len w =
      markoffRightEnd (pathOfTriple T) - markoffLeftEnd (pathOfTriple T) := by
    rw [BinaryCantorScheme.len_def, pathOfTriple_markoffAt]; rfl
  linarith [markoffInterval_len_lt_three_mul_gapLen T]
/-- Child-ratio contraction `d_{wL} + d_{wR} ≤ 2 / 3` in `markoffCantorScheme`. -/
theorem markoffCantorScheme_ratio_sum_le (w : List Bool) :
    markoffCantorScheme.ratio w false + markoffCantorScheme.ratio w true ≤ 2 / 3 := by
  rw [BinaryCantorScheme.ratio_def, BinaryCantorScheme.ratio_def, ← add_div,
    div_le_iff₀ (markoffCantorScheme.len_pos w)]; exact markoffCantorScheme_len_children_le w
/-- `markoffCantorSet` has Lebesgue measure zero. -/
theorem volume_markoffCantorSet : volume markoffCantorSet = 0 := by
  rw [markoffCantorSet_eq_cantorSet]
  exact markoffCantorScheme.volume_cantorSet_eq_zero_of_ratio_sum_le (c := 2 / 3) (by norm_num)
    markoffCantorScheme_len_children_le
/-- `markoffCantorSet` is a Cantor set of Lebesgue measure zero inside `[(3 - √5)/2, √2 - 1]`. -/
theorem lebesguetheorem :
    markoffCantorSet ⊆ Set.Icc ((3 - √5) / 2) (√2 - 1) ∧
    Nonempty (markoffCantorSet ≃ₜ cantorSet) ∧ volume markoffCantorSet = 0 :=
  ⟨by rw [markoffCantorSet_eq_sdiff_iUnion_gap]; exact Set.sdiff_subset,
   nonempty_homeomorph_markoffCantorSet, volume_markoffCantorSet⟩
private lemma tsum_markoff_gap_eq :
    ∑' T : RegularMarkoffTriple, (3 - √(9 - 4 / (T.g : ℝ) ^ 2)) = (√2 - 1) - (3 - √5) / 2 := by
  have htsum := markoffCantorScheme.tsum_gapLen_eq_len_nil_of_volume_eq_zero
    (markoffCantorSet_eq_cantorSet ▸ volume_markoffCantorSet)
  let ev : List Bool ≃ RegularMarkoffTriple := boolWordEquivPath.trans markoffEquiv
  have hterm : ∀ w : List Bool, markoffCantorScheme.left (w ++ [true]) -
      markoffCantorScheme.right (w ++ [false]) = 3 - √(9 - 4 / ((ev w).g : ℝ) ^ 2) := fun w ↦
    (show _ = markoffB (ev w) - markoffA (ev w) by
      dsimp only [markoffCantorScheme, ev]; simp [boolWordToPath, boolWordEquivPath]).trans
      (markoffGap_center_len (ev w)).2.2.2.1
  simp_rw [hterm] at htsum
  rw [ev.tsum_eq (fun T : RegularMarkoffTriple ↦ 3 - √(9 - 4 / (T.g : ℝ) ^ 2))] at htsum
  rw [htsum, BinaryCantorScheme.len_def]; dsimp only [markoffCantorScheme]; simp [boolWordToPath]
/-- Summability of the gap-length series `3 - √(9 - 4 / g²)` over `RegularMarkoffTriple`. -/
theorem summable_markoff_gap :
    Summable fun T : RegularMarkoffTriple ↦ 3 - √(9 - 4 / (T.g : ℝ) ^ 2) := by
  by_contra hns; have h0 := (tsum_eq_zero_of_not_summable hns).symm.trans tsum_markoff_gap_eq
  have hp := markoffCantorScheme.len_pos []; rw [BinaryCantorScheme.len_def] at hp
  dsimp only [markoffCantorScheme] at hp
  linarith [show 0 < (√2 - 1) - (3 - √5) / 2 by simpa [boolWordToPath] using hp]
/-- Gap-sum identity `(3 - √5) + (3 - √8) + 2 ∑_T (3 - √(9 - 4 / g²)) = 1`. -/
theorem gapsum :
    (3 - √5) + (3 - √8) +
      2 * ∑' T : RegularMarkoffTriple, (3 - √(9 - 4 / (T.g : ℝ) ^ 2)) = 1 := by
  rw [tsum_markoff_gap_eq, show √(8 : ℝ) = 2 * √2 by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]]; ring

/-! ### 4. Zero Local and Global Hausdorff Dimension -/

/-- Baek's local `s`-dimensional Hausdorff measure `h^s(x)` at `x : markoffCantorSet`. -/
noncomputable def markoffLocalHausdorffMeasure (s : ℝ) (x : markoffCantorSet) : ℝ≥0∞ :=
  markoffCantorScheme.localHausdorffMeasure s (markoffPointHomeomorph.symm x)
/-- Baek's local Hausdorff dimension `h(x)` at `x : markoffCantorSet`. -/
noncomputable def markoffLocalHausdorffDim (x : markoffCantorSet) : ℝ≥0∞ :=
  markoffCantorScheme.localHausdorffDim (markoffPointHomeomorph.symm x)
/-- Agreement of `markoffLocalHausdorffMeasure` at `infPathHomeomorphMarkoffCantorSet p`. -/
@[simp] theorem markoffLocalHausdorffMeasure_infPath (s : ℝ) (p : InfPath) :
    markoffLocalHausdorffMeasure s (infPathHomeomorphMarkoffCantorSet p) =
      markoffCantorScheme.localHausdorffMeasure s (boolSeqEquivInfPath.symm p) := by
  simp [markoffLocalHausdorffMeasure, infPathHomeomorphMarkoffCantorSet]; rfl
/-- Agreement of `markoffLocalHausdorffDim` at `infPathHomeomorphMarkoffCantorSet p`. -/
@[simp] theorem markoffLocalHausdorffDim_infPath (p : InfPath) :
    markoffLocalHausdorffDim (infPathHomeomorphMarkoffCantorSet p) =
      markoffCantorScheme.localHausdorffDim (boolSeqEquivInfPath.symm p) := by
  simp [markoffLocalHausdorffDim, infPathHomeomorphMarkoffCantorSet]; rfl
private lemma ratio_side_bounds {r lenW a b g : ℝ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hg0 : 0 < g)
    (hbg : b < g) (hlenW : 2 / (g * √(delta1 a) * √(delta1 b)) < lenW)
    (hlenC : r * lenW < 2 / (9 * a ^ 2 * g ^ 2)) :
    r < (√(delta1 a) * √(delta1 b)) / (9 * a ^ 2 * g) ∧
    r < (√(delta1 a) / (3 * a ^ 2)) * (b / g) ∧ r < 1 / a := by
  have ha0 : 0 < a := by linarith
  have hSa := sqrt_delta1_pos_of_one_le ha1; have hSb := sqrt_delta1_pos_of_one_le hb1
  have hSa3 := sqrt_delta1_lt_three_mul ha1; have hSb3 := sqrt_delta1_lt_three_mul hb1
  have h1 : r < (√(delta1 a) * √(delta1 b)) / (9 * a ^ 2 * g) :=
    lt_of_mul_lt_mul_right (hlenC.trans <| by
      rw [show (2 : ℝ) / (9 * a ^ 2 * g ^ 2) = ((√(delta1 a) * √(delta1 b)) / (9 * a ^ 2 * g)) *
        (2 / (g * √(delta1 a) * √(delta1 b))) by field_simp [ha0.ne', hg0.ne', hSa.ne', hSb.ne']]
      exact mul_lt_mul_of_pos_left hlenW (by positivity)) (lt_trans (by positivity) hlenW).le
  have h2 : r < (√(delta1 a) / (3 * a ^ 2)) * (b / g) := h1.trans <| by
    rw [show (√(delta1 a) / (3 * a ^ 2)) * (b / g) = (√(delta1 a) * (3 * b)) / (9 * a ^ 2 * g) by
      field_simp [ha0.ne', hg0.ne']; ring]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hSb3 hSa) (by positivity)
  refine ⟨h1, h2, (h2.trans (mul_lt_of_lt_one_right (by positivity)
    ((div_lt_one hg0).mpr hbg))).trans ?_⟩
  rw [div_lt_div_iff₀ (by positivity) ha0]; nlinarith
/-- Sharp universal child-ratio upper bounds for `markoffCantorScheme.ratio w false` and `true`. -/
theorem markoffCantorScheme_ratio_bounds (w : List Bool) :
    let T := markoffAt (boolWordToPath w)
    markoffCantorScheme.ratio w false <
      (√(delta1 T.e) * √(delta1 T.f)) / (9 * (T.e : ℝ) ^ 2 * T.g) ∧
    markoffCantorScheme.ratio w false < (√(delta1 T.e) / (3 * (T.e : ℝ) ^ 2)) * (T.f / T.g) ∧
    markoffCantorScheme.ratio w false < 1 / (T.e : ℝ) ∧
    markoffCantorScheme.ratio w false < 5 / 6 ∧
    markoffCantorScheme.ratio w true <
      (√(delta1 T.e) * √(delta1 T.f)) / (9 * T.g * (T.f : ℝ) ^ 2) ∧
    markoffCantorScheme.ratio w true < (√(delta1 T.f) / (3 * (T.f : ℝ) ^ 2)) * (T.e / T.g) ∧
    markoffCantorScheme.ratio w true < 1 / (T.f : ℝ) ∧
    markoffCantorScheme.ratio w true < 1 / 2 := by
  dsimp only; set T := markoffAt (boolWordToPath w)
  have he1 : (1 : ℝ) ≤ T.e := by exact_mod_cast T.e_pos
  have hf1 : (1 : ℝ) ≤ T.f := by exact_mod_cast T.f_pos
  have hf2 : (2 : ℝ) ≤ T.f := by exact_mod_cast T.two_le_f
  have hg0 : (0 : ℝ) < T.g := by exact_mod_cast T.g_pos
  have heg : (T.e : ℝ) < T.g := by exact_mod_cast T.e_lt_g
  have hfg : (T.f : ℝ) < T.g := by exact_mod_cast T.f_lt_g
  have hSe_pos := sqrt_delta1_pos_of_one_le he1; have hSf_pos := sqrt_delta1_pos_of_one_le hf1
  have hlen_w : 2 / (T.g * √(delta1 T.e) * √(delta1 T.f)) < markoffCantorScheme.len w := by
    have hlen := markoffInterval_len (boolWordToPath w); dsimp only at hlen
    rw [BinaryCantorScheme.len_def]; dsimp only [markoffCantorScheme]; rw [hlen]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_lt_mul_of_pos_right (show 2 * (T.e * T.f : ℝ) /
      (T.g * √(delta1 T.e) * √(delta1 T.f)) < delta2 T.e T.f - T.g by
        linarith [(somewhat_sharp_bound T).2.2])
      (by positivity : (0 : ℝ) < T.g * √(delta1 T.e) * √(delta1 T.f))
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
  have hL := markoff_len_lt_two_div_nine_sq (boolWordToPath w ++ [.L]); dsimp only at hL
  simp only [markoffAt_snoc_L, RegularMarkoffTriple.leftMut_e,
    RegularMarkoffTriple.leftMut_f] at hL
  obtain ⟨hrL1, hrL2, hrL3⟩ := ratio_side_bounds he1 hf1 hg0 hfg hlen_w
    (by rw [markoffCantorScheme.ratio_mul_len w false, BinaryCantorScheme.len_def]
        dsimp only [markoffCantorScheme]; rwa [boolWordToPath_snoc_false])
  have hrL4 : markoffCantorScheme.ratio w false < 5 / 6 := by
    rcases T.e_eq_one_or_five_le with he_eq | he_ge5
    · refine (hrL2.trans (mul_lt_of_lt_one_right (by positivity)
        ((div_lt_one hg0).mpr hfg))).trans ?_
      rw [he_eq, Int.cast_one, delta1_eq]; norm_num
      linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity : (0 : ℝ) ≤ 5 / 2)
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num : √(5 : ℝ) ^ 2 < (5 / 2) ^ 2)]
    · exact hrL3.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast he_ge5 : (5 : ℝ) ≤ T.e)) (by norm_num))
  have hR := markoff_len_lt_two_div_nine_sq (boolWordToPath w ++ [.R]); dsimp only at hR
  simp only [markoffAt_snoc_R, RegularMarkoffTriple.rightMut_e,
    RegularMarkoffTriple.rightMut_f] at hR
  obtain ⟨hrR1', hrR2, hrR3⟩ := ratio_side_bounds hf1 he1 hg0 heg
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hlen_w)
    (by rw [markoffCantorScheme.ratio_mul_len w true, BinaryCantorScheme.len_def]
        dsimp only [markoffCantorScheme]; rw [boolWordToPath_snoc_true]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hR)
  exact ⟨hrL1, hrL2, hrL3, hrL4,
    by simpa [mul_comm, mul_left_comm, mul_assoc] using hrR1', hrR2, hrR3,
    hrR3.trans_le (one_div_le_one_div_of_le (by norm_num) hf2)⟩
private lemma markoffAt_prefixPath_mono_ef (p : InfPath) :
    Monotone (fun i ↦ (markoffAt (p.prefixPath i)).e) ∧
    Monotone (fun i ↦ (markoffAt (p.prefixPath i)).f) :=
  ⟨monotone_nat_of_le_succ fun i ↦ by rw [InfPath.prefixPath_succ]; cases p i <;>
      [simp; simp [(markoffAt (p.prefixPath i)).e_lt_g.le]],
   monotone_nat_of_le_succ fun i ↦ by rw [InfPath.prefixPath_succ]; cases p i <;>
      [simp [(markoffAt (p.prefixPath i)).f_lt_g.le]; simp]⟩
private lemma rpow_tendsto_zero_of_le_inv {d u : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (hd0 : ∀ i, 0 ≤ d i) (hu : Tendsto u atTop atTop) (hle : ∀ i, d i ≤ 1 / u i) :
    Tendsto (fun i ↦ d i ^ s) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [one_div, Real.zero_rpow hs.ne'] using
      (tendsto_inv_atTop_zero.comp hu).rpow_const (Or.inr hs.le))
    (fun i ↦ Real.rpow_nonneg (hd0 i) s) (fun i ↦ Real.rpow_le_rpow (hd0 i) (hle i) hs.le)
private lemma tendsto_atTop_of_mono_step {f : ℕ → ℤ} (hmono : Monotone f)
    (hstep : ∀ M : ℕ, ∃ k ≥ M, (k : ℤ) + 5 ≤ f (k + 1)) :
    Tendsto (fun i : ℕ ↦ (f i : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt B; obtain ⟨k, hkM, hfk⟩ := hstep M
    refine ⟨k + 1, fun i hi ↦ ?_⟩
    have hcast : (k : ℝ) + 5 ≤ f i := by exact_mod_cast hfk.trans (hmono hi)
    linarith [show (M : ℝ) ≤ k by exact_mod_cast hkM]
private lemma tendsto_e_of_freq_true {b : ℕ → Bool} (hfreq : ∀ M : ℕ, ∃ k ≥ M, b k = true) :
    Tendsto (fun i : ℕ ↦ ((markoffAt ((boolSeqToInfPath b).prefixPath i)).e : ℝ)) atTop atTop :=
  tendsto_atTop_of_mono_step (markoffAt_prefixPath_mono_ef _).1 fun M ↦ by
    set p := boolSeqToInfPath b; obtain ⟨k, hkM, hbk⟩ := hfreq M; refine ⟨k, hkM, ?_⟩
    have hg := markoffAt_g_ge_length_add_five (p.prefixPath k); rw [InfPath.prefixPath_length] at hg
    rw [InfPath.prefixPath_succ, show p k = .R by simp [p, boolSeqToInfPath, hbk]]; simpa using hg
private lemma tendsto_f_of_freq_false {b : ℕ → Bool} (hfreq : ∀ M : ℕ, ∃ k ≥ M, b k = false) :
    Tendsto (fun i : ℕ ↦ ((markoffAt ((boolSeqToInfPath b).prefixPath i)).f : ℝ)) atTop atTop :=
  tendsto_atTop_of_mono_step (markoffAt_prefixPath_mono_ef _).2 fun M ↦ by
    set p := boolSeqToInfPath b; obtain ⟨k, hkM, hbk⟩ := hfreq M; refine ⟨k, hkM, ?_⟩
    have hg := markoffAt_g_ge_length_add_five (p.prefixPath k); rw [InfPath.prefixPath_length] at hg
    rw [InfPath.prefixPath_succ, show p k = .L by simp [p, boolSeqToInfPath, hbk]]; simpa using hg
private lemma eventually_sum_rpow_lt_one {a b : ℕ → ℝ} {q s : ℝ} (hs : 0 < s) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (ha0 : ∀ i, 0 ≤ a i) (haq : ∀ i, a i ≤ q)
    (hb : Tendsto (fun i ↦ b i ^ s) atTop (𝓝 0)) :
    ∃ K : ℕ, ∃ c < 1, ∀ i ≥ K, a i ^ s + b i ^ s ≤ c := by
  have hqs : q ^ s < 1 := Real.rpow_lt_one hq0 hq1 hs
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hb.eventually (gt_mem_nhds (show 0 < (1 - q ^ s) / 2 by linarith)))
  exact ⟨K, (q ^ s + 1) / 2, by linarith, fun i hi ↦ by
    linarith [hK i hi, Real.rpow_le_rpow (ha0 i) (haq i) hs.le]⟩
/-- Every branch `b : ℕ → Bool` has zero local Hausdorff dimension in `markoffCantorScheme`. -/
theorem markoffCantorScheme_localHausdorffDim_eq_zero (b : ℕ → Bool) :
    markoffCantorScheme.localHausdorffDim b = 0 := by
  have hr0 := fun i c ↦ (markoffCantorScheme.ratio_pos (prefixWord b i) c).le
  have hleL : ∀ i, markoffCantorScheme.ratio (prefixWord b i) false ≤
      1 / ((markoffAt ((boolSeqToInfPath b).prefixPath i)).e : ℝ) := fun i ↦ by
    simpa [boolWordToPath_prefixWord] using
      (markoffCantorScheme_ratio_bounds (prefixWord b i)).2.2.1.le
  have hleR : ∀ i, markoffCantorScheme.ratio (prefixWord b i) true ≤
      1 / ((markoffAt ((boolSeqToInfPath b).prefixPath i)).f : ℝ) := fun i ↦ by
    simpa [boolWordToPath_prefixWord] using
      (markoffCantorScheme_ratio_bounds (prefixWord b i)).2.2.2.2.2.2.1.le
  by_cases hL : ∃ N : ℕ, ∀ i ≥ N, b i = false
  · obtain ⟨N, hN⟩ := hL
    have huf := tendsto_f_of_freq_false (b := b) fun M ↦
      ⟨max M N, le_max_left M N, hN _ (le_max_right M N)⟩
    exact markoffCantorScheme.localHausdorffDim_eq_zero_of_forall_eventually_le fun s hs ↦
      eventually_sum_rpow_lt_one hs (by norm_num) (show (5 / 6 : ℝ) < 1 by norm_num)
        (fun i ↦ hr0 i false) (fun i ↦ (markoffCantorScheme_ratio_bounds _).2.2.2.1.le)
        (rpow_tendsto_zero_of_le_inv hs (fun i ↦ hr0 i true) huf hleR)
  · by_cases hR : ∃ N : ℕ, ∀ i ≥ N, b i = true
    · obtain ⟨N, hN⟩ := hR
      have hue := tendsto_e_of_freq_true (b := b) fun M ↦
        ⟨max M N, le_max_left M N, hN _ (le_max_right M N)⟩
      refine markoffCantorScheme.localHausdorffDim_eq_zero_of_forall_eventually_le fun s hs ↦ ?_
      obtain ⟨K, c, hc, hKc⟩ := eventually_sum_rpow_lt_one hs (by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num) (fun i ↦ hr0 i true)
        (fun i ↦ (markoffCantorScheme_ratio_bounds _).2.2.2.2.2.2.2.le)
        (rpow_tendsto_zero_of_le_inv hs (fun i ↦ hr0 i false) hue hleL)
      exact ⟨K, c, hc, fun i hi ↦ by linarith [hKc i hi]⟩
    · push Not at hL hR
      have hue := tendsto_e_of_freq_true (b := b) fun M ↦ by
        obtain ⟨k, hk, hne⟩ := hL M; exact ⟨k, hk, by cases h : b k <;> [exact absurd h hne; rfl]⟩
      have huf := tendsto_f_of_freq_false (b := b) fun M ↦ by
        obtain ⟨k, hk, hne⟩ := hR M; exact ⟨k, hk, by cases h : b k <;> [rfl; exact absurd h hne]⟩
      exact markoffCantorScheme.localHausdorffDim_eq_zero_of_forall_tendsto fun s hs ↦ by
        simpa using (rpow_tendsto_zero_of_le_inv hs (fun i ↦ hr0 i false) hue hleL).add
          (rpow_tendsto_zero_of_le_inv hs (fun i ↦ hr0 i true) huf hleR)
/-- At every point `x : markoffCantorSet`, Baek's local Hausdorff dimension is `0`. -/
theorem markoffLocalHausdorffDim_eq_zero (x : markoffCantorSet) :
    markoffLocalHausdorffDim x = 0 :=
  markoffCantorScheme_localHausdorffDim_eq_zero (markoffPointHomeomorph.symm x)
/-- The Hausdorff dimension of `markoffCantorSet` is `0`. -/
theorem dimH_markoffCantorSet : dimH markoffCantorSet = 0 := by
  rw [markoffCantorSet_eq_cantorSet]
  exact dimH_cantorSet_eq_zero_of_forall markoffCantorScheme
    markoffCantorScheme_localHausdorffDim_eq_zero
/-- The Jürgensen–Staiger local Hausdorff dimension `jsLocalDimH markoffCantorSet x` vanishes at
every `x ∈ markoffCantorSet`. -/
theorem jsLocalDimH_markoffCantorSet {x : ℝ} (hx : x ∈ markoffCantorSet) :
    jsLocalDimH markoffCantorSet x = 0 := by
  rw [markoffCantorSet_eq_cantorSet] at hx ⊢
  obtain ⟨b, rfl⟩ := markoffCantorScheme.range_point.symm.subset hx
  refine nonpos_iff_eq_zero.mp ?_
  calc jsLocalDimH markoffCantorScheme.cantorSet (markoffCantorScheme.point b)
      ≤ markoffCantorScheme.localHausdorffDim b :=
        jsLocalDimH_le_localHausdorffDim markoffCantorScheme b <| by
          rw [markoffCantorScheme_localHausdorffDim_eq_zero]
          exact nonpos_iff_eq_zero.mp ((iInf₂_le (1 : ℝ) zero_lt_one).trans
            (iSup₂_le fun q _ ↦ (markoffCantorScheme_localHausdorffDim_eq_zero q).le))
    _ = 0 := markoffCantorScheme_localHausdorffDim_eq_zero b
/-- Both the global Hausdorff dimension `dimH \mathfrak{M}` and the local Hausdorff dimensions
`h(x)` and `jsLocalDimH \mathfrak{M} x` vanish identically on `markoffCantorSet`. -/
theorem hausdorfftheorem :
    dimH markoffCantorSet = 0 ∧
    (∀ x : markoffCantorSet, markoffLocalHausdorffDim x = 0) ∧
    (∀ x ∈ markoffCantorSet, jsLocalDimH markoffCantorSet x = 0) :=
  ⟨dimH_markoffCantorSet, markoffLocalHausdorffDim_eq_zero, fun _ hx ↦
    jsLocalDimH_markoffCantorSet hx⟩

end Papers.arxiv_2210_12982
