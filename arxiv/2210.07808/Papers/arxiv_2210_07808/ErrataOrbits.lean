module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Optimal AdaBoost
   Converges", arXiv:2210.07808 (v1), https://arxiv.org/abs/2210.07808. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07808.AsymptoticDynamics
public import Papers.arxiv_2210_07808.Counterexamples
public import Papers.arxiv_2210_07808.SupportVectors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique Support-Vector and Duplicate-Feature Counterexamples (`arXiv:2210.07808v1`)

Explicit `OptimalAdaBoostOrbit` witnesses addressing literal support-vector statements in
`main.tex` (`arXiv:2210.07808v1`):

1. `uniqueSupportVectorOrbit`: $9$-example orbit with $A_t \to \infty$ where index $0$ is the
   strictly unique support vector ($I(V) = \{0\}$, $|V| = 1$), directly refuting literal
   Proposition 2 (`main.tex:242`, whose `-` sign drives
   $\mathrm{mar}_{t,0} - \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \to +\infty$) and literal
   Theorem 1 (`|V| > 1`, `main.tex:392`) even when $V \ne \emptyset$ and $A_t \to \infty$, while
   $I(V_\infty) = \mathrm{Fin}\,9$ ($|I(V_\infty)| = 9 > 1$).
2. `duplicateFeatureOrbit`: $3$-example orbit on $2$ distinct features with $A_t \to \infty$ where
   $|I(V_\infty)| = 2 > 1$ yet $|V_\infty| = 1$, showing why feature injectivity is needed when
   counting unlabeled features in $V_\infty$.

## Source correspondence

In `main.tex` (`arXiv:2210.07808v1`):
- Proposition 2 (`\label{prop:up_low_bd}`, `main.tex:240–253`):
  `uniqueSupportVectorOrbit_prop2_counterexample`.
- Theorem 1 (`\label{thm:sup_vecs}`, `main.tex:391–410`):
  `uniqueSupportVectorOrbit_supportVectorIndices`,
  `duplicateFeatureOrbit_ncard_asymptoticSupportVectors`.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset

namespace Papers.arxiv_2210_07808

/-! ### 1. Unique support-vector orbit (`n = 9`, `A_t → ∞`, `I(V) = {0}`) -/

/-- First hypothesis in `uniqueSupportVectorOrbit`. -/
def uHyp₀ : Fin 9 → Bool :=
  ![true, false, false, false, false, true, true, true, true]

/-- Second hypothesis in `uniqueSupportVectorOrbit`. -/
def uHyp₁ : Fin 9 → Bool :=
  ![true, true, true, true, true, false, false, false, false]

/-- Third hypothesis in `uniqueSupportVectorOrbit`. -/
def uHyp₂ : Fin 9 → Bool :=
  ![false, true, true, true, true, true, true, true, true]

/-- State transition map on `(a, b, c)` triples for `uniqueSupportVectorOrbit`. -/
noncomputable def uStep (abc : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a := abc.1
  let b := abc.2.1
  let c := abc.2.2
  if b ≤ a ∧ b ≤ c then
    (a / (2 * (1 - b)), 1 / 2, c / (2 * (1 - b)))
  else if c ≤ a then
    (a / (2 * (1 - c)), b / (2 * (1 - c)), 1 / 2)
  else
    (1 / 2, b / (2 * (1 - a)), c / (2 * (1 - a)))

/-- Iterated triple sequence `(a_t, b_t, c_t)` for `uniqueSupportVectorOrbit`. -/
noncomputable def uState : ℕ → ℝ × ℝ × ℝ
  | 0 => (1 / 9, 4 / 9, 4 / 9)
  | t + 1 => uStep (uState t)

/-- State-dependent hypothesis selection rule for `uniqueSupportVectorOrbit`. -/
noncomputable def uSelState (abc : ℝ × ℝ × ℝ) : Fin 9 → Bool :=
  let a := abc.1
  let b := abc.2.1
  let c := abc.2.2
  if b ≤ a ∧ b ≤ c then uHyp₀
  else if c ≤ a then uHyp₁
  else uHyp₂

/-- Selected hypothesis at iteration `t` of `uniqueSupportVectorOrbit`. -/
noncomputable def uSel (t : ℕ) : Fin 9 → Bool :=
  uSelState (uState t)

/-- Closed-form sample weights at iteration `t` of `uniqueSupportVectorOrbit`. -/
noncomputable def uWeight (t : ℕ) (i : Fin 9) : ℝ :=
  let a := (uState t).1
  let b := (uState t).2.1
  let c := (uState t).2.2
  match i with
  | 0 => a
  | 1 | 2 | 3 | 4 => b / 4
  | 5 | 6 | 7 | 8 => c / 4

private lemma uState_one : uState 1 = (1 / 2, 1 / 4, 1 / 4) := by
  have h2 : ¬ ((4 / 9 : ℝ) ≤ 1 / 9) := by norm_num
  dsimp [uState, uStep]
  simp only [h2, ↓reduceIte]
  ext <;> norm_num

private lemma uState_succ_invariant {a b c : ℝ} (hsum : a + b + c = 1)
    (ha0 : 1 / 6 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 1 / 6 ≤ b) (hb1 : b ≤ 1 / 2)
    (hc0 : 1 / 6 ≤ c) (hc1 : c ≤ 1 / 2)
    (hmax : max a (max b c) = 1 / 2) (hmin : min a (min b c) ≤ 1 / 4) :
    let p := uStep (a, b, c)
    p.1 + p.2.1 + p.2.2 = 1 ∧
      1 / 6 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧
      1 / 6 ≤ p.2.1 ∧ p.2.1 ≤ 1 / 2 ∧
      1 / 6 ≤ p.2.2 ∧ p.2.2 ≤ 1 / 2 ∧
      max p.1 (max p.2.1 p.2.2) = 1 / 2 ∧
      min p.1 (min p.2.1 p.2.2) ≤ 1 / 4 := by
  dsimp [uStep]
  split_ifs with hbc hca
  · have hb_le_14 : b ≤ 1 / 4 := by
      have hm : min a (min b c) = b := by rw [min_eq_left hbc.2, min_eq_right hbc.1]
      linarith
    have hden_pos : 0 < 2 * (1 - b) := by linarith
    have h1 : a / (2 * (1 - b)) + 1 / 2 + c / (2 * (1 - b)) = 1 := by
      have hac : a + c = 1 - b := by linarith
      rw [add_right_comm, ← add_div, hac]
      field_simp [show 1 - b ≠ 0 by linarith]
      ring
    have ha_le : a / (2 * (1 - b)) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hc_le : c / (2 * (1 - b)) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hac_ge : 1 / 2 - b ≤ a ∧ 1 / 2 - b ≤ c := by
      have ha_or_c : a = 1 / 2 ∨ c = 1 / 2 := by
        rcases max_cases a (max b c) with ⟨h1', _⟩ | ⟨h1', _⟩
        · left; linarith
        · rcases max_cases b c with ⟨h2', _⟩ | ⟨h2', _⟩
          · linarith
          · right; linarith
      rcases ha_or_c with rfl | rfl <;> constructor <;> linarith
    have ha_ge : 1 / 6 ≤ a / (2 * (1 - b)) := by
      rw [le_div_iff₀ hden_pos]
      linarith [hac_ge.1]
    have hc_ge : 1 / 6 ≤ c / (2 * (1 - b)) := by
      rw [le_div_iff₀ hden_pos]
      linarith [hac_ge.2]
    have hmax' : max (a / (2 * (1 - b))) (max (1 / 2 : ℝ) (c / (2 * (1 - b)))) = 1 / 2 :=
      le_antisymm (max_le (by linarith) (max_le le_rfl (by linarith)))
        (le_max_of_le_right (le_max_left _ _))
    have hmin' : min (a / (2 * (1 - b))) (min (1 / 2 : ℝ) (c / (2 * (1 - b)))) ≤ 1 / 4 := by
      have hac_sum : a / (2 * (1 - b)) + c / (2 * (1 - b)) = 1 / 2 := by linarith
      have h2m : 2 * min (a / (2 * (1 - b))) (c / (2 * (1 - b))) ≤ 1 / 2 := by
        linarith [min_le_left (a / (2 * (1 - b))) (c / (2 * (1 - b))),
          min_le_right (a / (2 * (1 - b))) (c / (2 * (1 - b)))]
      exact le_trans (min_le_min_left _ (min_le_right _ _)) (by linarith)
    refine ⟨h1, ha_ge, by linarith, by norm_num, by norm_num, hc_ge, by linarith, hmax', hmin'⟩
  · have hc_le_ab : c ≤ a ∧ c ≤ b := by
      refine ⟨hca, ?_⟩
      by_contra! hbc'
      exact hbc ⟨by linarith, hbc'.le⟩
    have hc_le_14 : c ≤ 1 / 4 := by
      have hm : min a (min b c) = c := by rw [min_eq_right hc_le_ab.2, min_eq_right hc_le_ab.1]
      linarith
    have hden_pos : 0 < 2 * (1 - c) := by linarith
    have h1 : a / (2 * (1 - c)) + b / (2 * (1 - c)) + 1 / 2 = 1 := by
      have hab : a + b = 1 - c := by linarith
      rw [← add_div, hab]
      field_simp [show 1 - c ≠ 0 by linarith]
      ring
    have ha_le : a / (2 * (1 - c)) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hb_le : b / (2 * (1 - c)) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hab_ge : 1 / 2 - c ≤ a ∧ 1 / 2 - c ≤ b := by
      have ha_or_b : a = 1 / 2 ∨ b = 1 / 2 := by
        rcases max_cases a (max b c) with ⟨h1', _⟩ | ⟨h1', _⟩
        · left; linarith
        · rcases max_cases b c with ⟨h2', _⟩ | ⟨h2', _⟩
          · right; linarith
          · linarith
      rcases ha_or_b with rfl | rfl <;> constructor <;> linarith
    have ha_ge : 1 / 6 ≤ a / (2 * (1 - c)) := by
      rw [le_div_iff₀ hden_pos]
      linarith [hab_ge.1]
    have hb_ge : 1 / 6 ≤ b / (2 * (1 - c)) := by
      rw [le_div_iff₀ hden_pos]
      linarith [hab_ge.2]
    have hmax' : max (a / (2 * (1 - c))) (max (b / (2 * (1 - c))) (1 / 2 : ℝ)) = 1 / 2 :=
      le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
        (le_max_of_le_right (le_max_right _ _))
    have hmin' : min (a / (2 * (1 - c))) (min (b / (2 * (1 - c))) (1 / 2 : ℝ)) ≤ 1 / 4 := by
      have hab_sum : a / (2 * (1 - c)) + b / (2 * (1 - c)) = 1 / 2 := by linarith
      have h2m : 2 * min (a / (2 * (1 - c))) (b / (2 * (1 - c))) ≤ 1 / 2 := by
        linarith [min_le_left (a / (2 * (1 - c))) (b / (2 * (1 - c))),
          min_le_right (a / (2 * (1 - c))) (b / (2 * (1 - c)))]
      have hmin1 : min (a / (2 * (1 - c))) (min (b / (2 * (1 - c))) (1 / 2 : ℝ)) ≤
          min (a / (2 * (1 - c))) (b / (2 * (1 - c))) := by
        rw [← min_assoc]
        exact min_le_left _ _
      linarith
    refine ⟨h1, ha_ge, by linarith, hb_ge, by linarith, by norm_num, by norm_num, hmax', hmin'⟩
  · have ha_lt : a < b ∧ a < c := by
      push Not at hbc hca
      refine ⟨?_, hca⟩
      by_contra! hba
      exact hca.not_ge (le_trans (hbc hba).le hba)
    have ha_le_14 : a ≤ 1 / 4 := by
      have hm : min a (min b c) = a := min_eq_left (le_min ha_lt.1.le ha_lt.2.le)
      linarith
    have hden_pos : 0 < 2 * (1 - a) := by linarith
    have h1 : 1 / 2 + b / (2 * (1 - a)) + c / (2 * (1 - a)) = 1 := by
      have hbc' : b + c = 1 - a := by linarith
      rw [add_assoc, ← add_div, hbc']
      field_simp [show 1 - a ≠ 0 by linarith]
      ring
    have hb_le : b / (2 * (1 - a)) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hc_le : c / (2 * (1 - a)) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hbc_ge : 1 / 2 - a ≤ b ∧ 1 / 2 - a ≤ c := by
      have hb_or_c : b = 1 / 2 ∨ c = 1 / 2 := by
        rcases max_cases a (max b c) with ⟨h1', _⟩ | ⟨h1', _⟩
        · linarith
        · rcases max_cases b c with ⟨h2', _⟩ | ⟨h2', _⟩
          · left; linarith
          · right; linarith
      rcases hb_or_c with rfl | rfl <;> constructor <;> linarith
    have hb_ge : 1 / 6 ≤ b / (2 * (1 - a)) := by
      rw [le_div_iff₀ hden_pos]
      linarith [hbc_ge.1]
    have hc_ge : 1 / 6 ≤ c / (2 * (1 - a)) := by
      rw [le_div_iff₀ hden_pos]
      linarith [hbc_ge.2]
    have hmax' : max (1 / 2 : ℝ) (max (b / (2 * (1 - a))) (c / (2 * (1 - a)))) = 1 / 2 :=
      max_eq_left (max_le (by linarith) (by linarith))
    have hmin' : min (1 / 2 : ℝ) (min (b / (2 * (1 - a))) (c / (2 * (1 - a)))) ≤ 1 / 4 := by
      have hbc_sum : b / (2 * (1 - a)) + c / (2 * (1 - a)) = 1 / 2 := by linarith
      have h2m : 2 * min (b / (2 * (1 - a))) (c / (2 * (1 - a))) ≤ 1 / 2 := by
        linarith [min_le_left (b / (2 * (1 - a))) (c / (2 * (1 - a))),
          min_le_right (b / (2 * (1 - a))) (c / (2 * (1 - a)))]
      exact le_trans (min_le_right _ _) (by linarith)
    refine ⟨h1, by norm_num, by norm_num, hb_ge, by linarith, hc_ge, by linarith, hmax', hmin'⟩

private lemma uState_props_ge_one {t : ℕ} (ht : 1 ≤ t) :
    let p := uState t
    p.1 + p.2.1 + p.2.2 = 1 ∧
      1 / 6 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧
      1 / 6 ≤ p.2.1 ∧ p.2.1 ≤ 1 / 2 ∧
      1 / 6 ≤ p.2.2 ∧ p.2.2 ≤ 1 / 2 ∧
      max p.1 (max p.2.1 p.2.2) = 1 / 2 ∧
      min p.1 (min p.2.1 p.2.2) ≤ 1 / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  induction m with
  | zero =>
    rw [Nat.succ_eq_add_one, zero_add, uState_one]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact uState_succ_invariant h1 h2 h3 h4 h5 h6 h7 h8 h9

private lemma uState_sum_bounds (t : ℕ) :
    (uState t).1 + (uState t).2.1 + (uState t).2.2 = 1 ∧
      1 / 9 ≤ (uState t).1 ∧ (uState t).1 ≤ 1 / 2 ∧
      1 / 6 ≤ (uState t).2.1 ∧ (uState t).2.1 ≤ 1 / 2 ∧
      1 / 6 ≤ (uState t).2.2 ∧ (uState t).2.2 ≤ 1 / 2 ∧
      min (uState t).1 (min (uState t).2.1 (uState t).2.2) ≤ 1 / 4 := by
  rcases t with _ | t
  · norm_num [uState]
  · rcases uState_props_ge_one (by omega : 1 ≤ t + 1) with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩
    exact ⟨h1, by linarith, h3, h4, h5, h6, h7, h9⟩

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
  ring

private lemma mistakeSign_uHyp₀ (i : Fin 9) :
    mistakeSign (fun _ ↦ true) uHyp₀ id i =
      match i with
      | 0 | 5 | 6 | 7 | 8 => 1
      | 1 | 2 | 3 | 4 => -1 := by
  rw [mistakeSign_def, signVal_true, one_mul, id_eq]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

private lemma mistakeSign_uHyp₁ (i : Fin 9) :
    mistakeSign (fun _ ↦ true) uHyp₁ id i =
      match i with
      | 0 | 1 | 2 | 3 | 4 => 1
      | 5 | 6 | 7 | 8 => -1 := by
  rw [mistakeSign_def, signVal_true, one_mul, id_eq]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

private lemma mistakeSign_uHyp₂ (i : Fin 9) :
    mistakeSign (fun _ ↦ true) uHyp₂ id i =
      match i with
      | 0 => -1
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => 1 := by
  rw [mistakeSign_def, signVal_true, one_mul, id_eq]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl

private lemma uWeight_sum (t : ℕ) : ∑ i : Fin 9, uWeight t i = 1 := by
  rw [sum_fin9]
  have hsum := (uState_sum_bounds t).1
  dsimp [uWeight]
  linarith

private lemma uWeight_edge_hyp₀ (t : ℕ) :
    (∑ i : Fin 9, uWeight t i * mistakeSign (fun _ ↦ true) uHyp₀ id i) =
      1 - 2 * (uState t).2.1 := by
  rw [sum_fin9]
  simp_rw [mistakeSign_uHyp₀]
  have hsum := (uState_sum_bounds t).1
  dsimp [uWeight]
  linarith

private lemma uWeight_edge_hyp₁ (t : ℕ) :
    (∑ i : Fin 9, uWeight t i * mistakeSign (fun _ ↦ true) uHyp₁ id i) =
      1 - 2 * (uState t).2.2 := by
  rw [sum_fin9]
  simp_rw [mistakeSign_uHyp₁]
  have hsum := (uState_sum_bounds t).1
  dsimp [uWeight]
  linarith

private lemma uWeight_edge_hyp₂ (t : ℕ) :
    (∑ i : Fin 9, uWeight t i * mistakeSign (fun _ ↦ true) uHyp₂ id i) =
      1 - 2 * (uState t).1 := by
  rw [sum_fin9]
  simp_rw [mistakeSign_uHyp₂]
  have hsum := (uState_sum_bounds t).1
  dsimp [uWeight]
  linarith

private lemma uWeight_edge_sel (t : ℕ) :
    (∑ i : Fin 9, uWeight t i * mistakeSign (fun _ ↦ true) (uSel t) id i) =
      1 - 2 * min (uState t).1 (min (uState t).2.1 (uState t).2.2) := by
  dsimp [uSel, uSelState]
  split_ifs with hbc hca
  · rw [uWeight_edge_hyp₀, min_eq_left hbc.2, min_eq_right hbc.1]
  · rw [uWeight_edge_hyp₁]
    have hc_le : (uState t).2.2 ≤ (uState t).2.1 := by
      by_contra! hlt
      exact hbc ⟨by linarith, hlt.le⟩
    rw [min_eq_right hc_le, min_eq_right hca]
  · rw [uWeight_edge_hyp₂]
    push Not at hbc hca
    have ha_lt : (uState t).1 < (uState t).2.1 := by
      by_contra! hba
      exact hca.not_ge (le_trans (hbc hba).le hba)
    rw [min_eq_left (le_min ha_lt.le hca.le)]

private lemma uWeight_step (t : ℕ) (i : Fin 9) :
    uWeight (t + 1) i =
      uWeight t i / (1 + mistakeSign (fun _ ↦ true) (uSel t) id i *
        ∑ j : Fin 9, uWeight t j * mistakeSign (fun _ ↦ true) (uSel t) id j) := by
  rw [uWeight_edge_sel t]
  rcases uState_sum_bounds t with ⟨hsum, ha0, ha1, hb0, hb1, hc0, hc1, hmin⟩
  dsimp [uSel, uSelState, uWeight, uState, uStep]
  split_ifs with hbc hca
  · have hm : min (uState t).1 (min (uState t).2.1 (uState t).2.2) = (uState t).2.1 := by
      rw [min_eq_left hbc.2, min_eq_right hbc.1]
    rw [hm]
    have hb_pos : (uState t).2.1 ≠ 0 := by linarith
    have h1mb : 1 - (uState t).2.1 ≠ 0 := by linarith
    rw [mistakeSign_uHyp₀]
    have h1p : 1 + (1 : ℝ) * (1 - 2 * (uState t).2.1) = 2 * (1 - (uState t).2.1) := by ring
    have h1m : 1 + (-1 : ℝ) * (1 - 2 * (uState t).2.1) = 2 * (uState t).2.1 := by ring
    fin_cases i
    all_goals dsimp [uWeight]
    all_goals simp only [h1p, h1m]
    all_goals field_simp [hb_pos, h1mb]
  · have hc_le : (uState t).2.2 ≤ (uState t).2.1 := by
      by_contra! hlt
      exact hbc ⟨by linarith, hlt.le⟩
    have hm : min (uState t).1 (min (uState t).2.1 (uState t).2.2) = (uState t).2.2 := by
      rw [min_eq_right hc_le, min_eq_right hca]
    rw [hm]
    have hc_pos : (uState t).2.2 ≠ 0 := by linarith
    have h1mc : 1 - (uState t).2.2 ≠ 0 := by linarith
    rw [mistakeSign_uHyp₁]
    have h1p : 1 + (1 : ℝ) * (1 - 2 * (uState t).2.2) = 2 * (1 - (uState t).2.2) := by ring
    have h1m : 1 + (-1 : ℝ) * (1 - 2 * (uState t).2.2) = 2 * (uState t).2.2 := by ring
    fin_cases i
    all_goals dsimp [uWeight]
    all_goals simp only [h1p, h1m]
    all_goals field_simp [hc_pos, h1mc]
  · push Not at hbc hca
    have ha_lt : (uState t).1 < (uState t).2.1 := by
      by_contra! hba
      exact hca.not_ge (le_trans (hbc hba).le hba)
    have hm : min (uState t).1 (min (uState t).2.1 (uState t).2.2) = (uState t).1 :=
      min_eq_left (le_min ha_lt.le hca.le)
    rw [hm]
    have ha_pos : (uState t).1 ≠ 0 := by linarith
    have h1ma : 1 - (uState t).1 ≠ 0 := by linarith
    rw [mistakeSign_uHyp₂]
    have h1p : 1 + (1 : ℝ) * (1 - 2 * (uState t).1) = 2 * (1 - (uState t).1) := by ring
    have h1m : 1 + (-1 : ℝ) * (1 - 2 * (uState t).1) = 2 * (uState t).1 := by ring
    fin_cases i <;>
      · dsimp [uWeight]
        simp only [h1p, h1m]
        field_simp [ha_pos, h1ma]

/-- Nine-example Optimal AdaBoost orbit with injective features where $A_t \to \infty$ yet index
$0$ is the strictly unique support vector ($I(V) = \{0\}$, $|V| = 1$). -/
noncomputable def uniqueSupportVectorOrbit : OptimalAdaBoostOrbit (Fin 9) :=
  OptimalAdaBoostOrbit.ofRationalUpdate 9 (by decide) id (fun _ ↦ true)
    {uHyp₀, uHyp₁, uHyp₂} uSel uWeight
    (fun i ↦ by fin_cases i <;> norm_num [uWeight, uState])
    (fun t ↦ by exact uWeight_sum t)
    (fun t ↦ by
      dsimp [uSel, uSelState]
      split_ifs <;> simp)
    (fun t h hh ↦ by
      rw [uWeight_edge_sel t]
      rcases hh with rfl | rfl | rfl
      · rw [uWeight_edge_hyp₀]
        linarith [min_le_left (uState t).2.1 (uState t).2.2,
          min_le_right (uState t).1 (min (uState t).2.1 (uState t).2.2)]
      · rw [uWeight_edge_hyp₁]
        linarith [min_le_right (uState t).2.1 (uState t).2.2,
          min_le_right (uState t).1 (min (uState t).2.1 (uState t).2.2)]
      · rw [uWeight_edge_hyp₂]
        linarith [min_le_left (uState t).1 (min (uState t).2.1 (uState t).2.2)])
    (fun t ↦ by
      rw [uWeight_edge_sel t]
      linarith [(uState_sum_bounds t).2.2.2.2.2.2.2])
    (fun t ↦ by
      rw [uWeight_edge_sel t]
      rcases uState_sum_bounds t with ⟨_, ha0, _, hb0, _, hc0, _, _⟩
      have hm_pos : 0 < min (uState t).1 (min (uState t).2.1 (uState t).2.2) :=
        lt_min (by linarith) (lt_min (by linarith) (by linarith))
      linarith)
    (fun t i ↦ by exact uWeight_step t i)

private lemma uniqueSupportVectorOrbit_weight (t : ℕ) (i : Fin 9) :
    uniqueSupportVectorOrbit.weight t i = uWeight t i :=
  OptimalAdaBoostOrbit.weight_ofRationalUpdate t i

private lemma fin_u_cases (j : Fin uniqueSupportVectorOrbit.numExamples) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
  have hlt : j.1 < 9 := j.isLt
  rcases j with ⟨k, hk⟩
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

lemma uniqueSupportVectorOrbit_edge (t : ℕ) :
    uniqueSupportVectorOrbit.edge t =
      1 - 2 * min (uState t).1 (min (uState t).2.1 (uState t).2.2) := by
  rw [uniqueSupportVectorOrbit, OptimalAdaBoostOrbit.edge_ofRationalUpdate t]
  exact uWeight_edge_sel t

lemma uniqueSupportVectorOrbit_half_le_edge (t : ℕ) :
    (1 / 2 : ℝ) ≤ uniqueSupportVectorOrbit.edge t := by
  rw [uniqueSupportVectorOrbit_edge t]
  linarith [(uState_sum_bounds t).2.2.2.2.2.2.2]

/-- The cumulative learning coefficient diverges to $+\infty$ on `uniqueSupportVectorOrbit`. -/
theorem uniqueSupportVectorOrbit_tendsto_normConst :
    Tendsto uniqueSupportVectorOrbit.normConst atTop atTop := by
  have hα : ∀ k : ℕ, (1 / 2 : ℝ) ≤ uniqueSupportVectorOrbit.learningCoeff k := fun k ↦
    le_trans (uniqueSupportVectorOrbit_half_le_edge k)
      (uniqueSupportVectorOrbit.edge_le_learningCoeff k)
  have hge : ∀ t : ℕ, ((t : ℝ) + 1) / 2 ≤ uniqueSupportVectorOrbit.normConst t := by
    intro t
    rw [OptimalAdaBoostOrbit.normConst_def]
    calc
      ((t : ℝ) + 1) / 2 = ∑ _ ∈ Finset.range (t + 1), (1 / 2 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ k ∈ Finset.range (t + 1), uniqueSupportVectorOrbit.learningCoeff k :=
        Finset.sum_le_sum fun k _ ↦ hα k
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max (2 * b) 0), fun t ht ↦ ?_⟩
  have hb : 2 * b ≤ (t : ℝ) := le_trans (le_max_left (2 * b) 0) (Nat.le_of_ceil_le ht)
  linarith [hge t]

/-- Refutation of literal Theorem 1 (`|V| > 1`, `main.tex:392`) even when $A_t \to \infty$ and
$V \ne \emptyset$: on `uniqueSupportVectorOrbit`, $I(V) = \{0\}$ and $|V| = 1$, while
$I(V_\infty) = \mathrm{Fin}\,9$. -/
theorem uniqueSupportVectorOrbit_supportVectorIndices :
    uniqueSupportVectorOrbit.supportVectorIndices = {0} ∧
      uniqueSupportVectorOrbit.supportVectors.ncard = 1 ∧
      uniqueSupportVectorOrbit.asymptoticSupportVectorIndices = Finset.univ := by
  have hlt : ∀ t : ℕ, ∀ j : Fin uniqueSupportVectorOrbit.numExamples, j ≠ 0 →
      uniqueSupportVectorOrbit.weight (t + 1) j ≤ 1 / 8 ∧
        1 / 6 ≤ uniqueSupportVectorOrbit.weight (t + 1) 0 := by
    intro t j hj
    rcases uState_props_ge_one (by omega : 1 ≤ t + 1) with ⟨_, ha0, _, _, hb1, _, hc1, _, _⟩
    erw [uniqueSupportVectorOrbit_weight (t + 1) 0]
    refine ⟨?_, ha0⟩
    rcases fin_u_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hj rfl)
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 1]; dsimp [uWeight]; linarith
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 2]; dsimp [uWeight]; linarith
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 3]; dsimp [uWeight]; linarith
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 4]; dsimp [uWeight]; linarith
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 5]; dsimp [uWeight]; linarith
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 6]; dsimp [uWeight]; linarith
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 7]; dsimp [uWeight]; linarith
    · erw [uniqueSupportVectorOrbit_weight (t + 1) 8]; dsimp [uWeight]; linarith
  have his0 : uniqueSupportVectorOrbit.IsSupportVector 0 := by
    refine ⟨0, fun t _ ↦ ?_⟩
    rw [uniqueSupportVectorOrbit.normMargin_eq_minNormMargin_iff]
    intro j
    by_cases hj : j = 0
    · subst hj; exact le_rfl
    · rcases hlt t j hj with ⟨hj_le, h0_ge⟩
      exact (uniqueSupportVectorOrbit.normMargin_le_normMargin_iff_weight_le t 0 j).mpr
        (by linarith)
  have hnot_sv :
      ∀ j : Fin uniqueSupportVectorOrbit.numExamples, j ≠ 0 →
        ¬ uniqueSupportVectorOrbit.IsSupportVector j := by
    intro j hj ⟨t₀, ht₀⟩
    have hmin := ht₀ t₀ le_rfl
    have hle0 := hmin ▸ uniqueSupportVectorOrbit.minNormMargin_le t₀ 0
    have hw_le := (uniqueSupportVectorOrbit.normMargin_le_normMargin_iff_weight_le t₀ j 0).mp hle0
    rcases hlt t₀ j hj with ⟨hj_le, h0_ge⟩
    linarith
  have hsv_eq : uniqueSupportVectorOrbit.supportVectorIndices = {0} := by
    ext j
    rw [uniqueSupportVectorOrbit.mem_supportVectorIndices_iff, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      exact hnot_sv j hne hj
    · rintro rfl
      exact his0
  have hsv_set : uniqueSupportVectorOrbit.supportVectors = {0} := by
    ext x
    simp only [OptimalAdaBoostOrbit.mem_supportVectors_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp (hsv_eq ▸
        (uniqueSupportVectorOrbit.mem_supportVectorIndices_iff i).mpr hi)
      exact Fin.ext (congrArg Fin.val hi0)
    · rintro rfl
      exact ⟨0, his0, rfl⟩
  have hasv_all : uniqueSupportVectorOrbit.asymptoticSupportVectorIndices = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j ↦ ?_
    rw [uniqueSupportVectorOrbit.mem_asymptoticSupportVectorIndices_iff,
      uniqueSupportVectorOrbit.isAsymptoticSupportVector_iff_frequently_lt]
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    have hgap_bound : ∀ t : ℕ, uniqueSupportVectorOrbit.marginGap t j ≤
        Real.log 12 / uniqueSupportVectorOrbit.normConst t := by
      intro t
      have hA : 0 < uniqueSupportVectorOrbit.normConst t :=
        uniqueSupportVectorOrbit.normConst_pos t
      have hmin : uniqueSupportVectorOrbit.minNormMargin t =
          uniqueSupportVectorOrbit.normMargin t 0 := by
        rw [eq_comm, uniqueSupportVectorOrbit.normMargin_eq_minNormMargin_iff]
        intro k
        by_cases hk : k = 0
        · subst hk; exact le_rfl
        · rcases hlt t k hk with ⟨hk_le, h0_ge⟩
          exact (uniqueSupportVectorOrbit.normMargin_le_normMargin_iff_weight_le t 0 k).mpr
            (by linarith)
      have hw0_le : uniqueSupportVectorOrbit.weight (t + 1) 0 ≤ 1 / 2 := by
        erw [uniqueSupportVectorOrbit_weight (t + 1) 0]
        exact (uState_sum_bounds (t + 1)).2.2.1
      have hwj_ge : (1 / 24 : ℝ) ≤ uniqueSupportVectorOrbit.weight (t + 1) j := by
        rcases uState_props_ge_one (by omega : 1 ≤ t + 1) with ⟨_, ha0, _, hb0, _, hc0, _, _, _⟩
        rcases fin_u_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 0]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 1]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 2]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 3]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 4]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 5]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 6]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 7]; dsimp [uWeight]; linarith
        · erw [uniqueSupportVectorOrbit_weight (t + 1) 8]; dsimp [uWeight]; linarith
      have hratio : uniqueSupportVectorOrbit.weight (t + 1) 0 /
          uniqueSupportVectorOrbit.weight (t + 1) j ≤ 12 := by
        rw [div_le_iff₀ (uniqueSupportVectorOrbit.weight_pos (t + 1) j)]
        linarith
      have hmar : uniqueSupportVectorOrbit.margin t j - uniqueSupportVectorOrbit.margin t 0 ≤
          Real.log 12 := by
        have hexp := uniqueSupportVectorOrbit.weight_succ_div_weight_succ t j 0
        have hpos : 0 < uniqueSupportVectorOrbit.weight (t + 1) 0 /
            uniqueSupportVectorOrbit.weight (t + 1) j :=
          div_pos (uniqueSupportVectorOrbit.weight_pos (t + 1) 0)
            (uniqueSupportVectorOrbit.weight_pos (t + 1) j)
        calc
          uniqueSupportVectorOrbit.margin t j - uniqueSupportVectorOrbit.margin t 0
              = Real.log (uniqueSupportVectorOrbit.weight (t + 1) 0 /
                  uniqueSupportVectorOrbit.weight (t + 1) j) := by
                rw [hexp, Real.log_exp]
          _ ≤ Real.log 12 := Real.log_le_log hpos hratio
      rw [OptimalAdaBoostOrbit.marginGap_def, hmin, OptimalAdaBoostOrbit.normMargin_def,
        OptimalAdaBoostOrbit.normMargin_def, ← sub_div]
      exact div_le_div_of_nonneg_right hmar hA.le
    have hlim : Tendsto (fun t ↦ Real.log 12 / uniqueSupportVectorOrbit.normConst t)
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop uniqueSupportVectorOrbit_tendsto_normConst
    rcases eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε)) with ⟨M, hM⟩
    refine ⟨max N M, le_max_left N M, ?_⟩
    exact lt_of_le_of_lt (hgap_bound (max N M)) (hM (max N M) (le_max_right N M))
  refine ⟨hsv_eq, ?_, hasv_all⟩
  rw [hsv_set, Set.ncard_singleton]

/-- Refutation of literal Proposition 2 (`main.tex:242`): on `uniqueSupportVectorOrbit`,
index $0 \in I(V)$ satisfies $\frac{1}{6} \le w_{t+1,0} \le 1$ for all $t \in \mathbb{N}$, yet
$\mathrm{mar}_{t,0} - \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \to +\infty$ and is therefore
unbounded above. -/
theorem uniqueSupportVectorOrbit_prop2_counterexample :
    uniqueSupportVectorOrbit.IsSupportVector 0 ∧
      (∀ t : ℕ, (1 / 6 : ℝ) ≤ uniqueSupportVectorOrbit.weight (t + 1) 0) ∧
      Tendsto (fun t ↦ uniqueSupportVectorOrbit.margin t 0 -
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) *
          Real.log (1 - uniqueSupportVectorOrbit.edge k ^ 2)) atTop atTop := by
  have his0 : uniqueSupportVectorOrbit.IsSupportVector 0 :=
    (uniqueSupportVectorOrbit.mem_supportVectorIndices_iff 0).mp
      (uniqueSupportVectorOrbit_supportVectorIndices.1 ▸ Finset.mem_singleton_self 0)
  have hw0 : ∀ t : ℕ, (1 / 6 : ℝ) ≤ uniqueSupportVectorOrbit.weight (t + 1) 0 := by
    intro t
    erw [uniqueSupportVectorOrbit_weight (t + 1) 0]
    exact (uState_props_ge_one (by omega : 1 ≤ t + 1)).2.1
  refine ⟨his0, hw0, ?_⟩
  have hlow : ∀ t : ℕ, -Real.log 9 + ((t : ℝ) + 1) * Real.log (4 / 3) ≤
      uniqueSupportVectorOrbit.margin t 0 -
        ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) *
          Real.log (1 - uniqueSupportVectorOrbit.edge k ^ 2) := by
    intro t
    have hlog_id := uniqueSupportVectorOrbit.neg_log_weight_succ_eq_half_log t 0
    have hlog_w : Real.log (uniqueSupportVectorOrbit.weight (t + 1) 0) ≤ 0 :=
      Real.log_nonpos (uniqueSupportVectorOrbit.weight_pos (t + 1) 0).le
        (uniqueSupportVectorOrbit.weight_le_one (t + 1) 0)
    have hcard : (uniqueSupportVectorOrbit.numExamples : ℝ) = 9 := by
      dsimp [uniqueSupportVectorOrbit]
      rw [OptimalAdaBoostOrbit.numExamples_ofRationalUpdate]
      norm_num
    rw [hcard] at hlog_id
    have hsum_neg : ((t : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log (4 / 3)) ≤
        -∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) *
          Real.log (1 - uniqueSupportVectorOrbit.edge k ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      calc
        ((t : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log (4 / 3))
            = ∑ _ ∈ Finset.range (t + 1), ((1 / 2 : ℝ) * Real.log (4 / 3)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (t + 1),
              -((1 / 2 : ℝ) * Real.log (1 - uniqueSupportVectorOrbit.edge k ^ 2)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hr_ge : (1 / 2 : ℝ) ≤ uniqueSupportVectorOrbit.edge k :=
              uniqueSupportVectorOrbit_half_le_edge k
            have hr_lt : uniqueSupportVectorOrbit.edge k < 1 :=
              uniqueSupportVectorOrbit.edge_lt_one' k
            have h1mr : 0 < 1 - uniqueSupportVectorOrbit.edge k ^ 2 :=
              uniqueSupportVectorOrbit.one_sub_edge_sq_pos k
            have hle : 1 - uniqueSupportVectorOrbit.edge k ^ 2 ≤ 3 / 4 := by nlinarith
            have hlog_le : Real.log (1 - uniqueSupportVectorOrbit.edge k ^ 2) ≤
                Real.log (3 / 4) := Real.log_le_log h1mr hle
            have hlog_inv : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) := by
              rw [← Real.log_inv]
              norm_num
            linarith
    linarith
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  refine ⟨Nat.ceil (max ((b + Real.log 9) / Real.log (4 / 3)) 0), fun t ht ↦ ?_⟩
  have h1 : (b + Real.log 9) / Real.log (4 / 3) ≤ (t : ℝ) :=
    le_trans (le_max_left _ 0) (Nat.le_of_ceil_le ht)
  have h2 : b + Real.log 9 ≤ ((t : ℝ) + 1) * Real.log (4 / 3) := by
    have hmul : (b + Real.log 9) / Real.log (4 / 3) * Real.log (4 / 3) ≤
        (t : ℝ) * Real.log (4 / 3) := mul_le_mul_of_nonneg_right h1 hlog43.le
    rw [div_mul_cancel₀ _ hlog43.ne'] at hmul
    linarith
  linarith [hlow t]

/-! ### 2. Duplicate-feature orbit (`n = 3` examples on `2` features, `|V_∞| = 1`) -/

/-- Feature map for `duplicateFeatureOrbit`, mapping examples `0` and `2` to feature `0`. -/
def dupFeatures : Fin 3 → Fin 2 := ![0, 1, 0]

/-- Binary labels for `duplicateFeatureOrbit`. -/
def dupLabels : Fin 3 → Bool := ![true, true, false]

/-- Even-iteration hypothesis for `duplicateFeatureOrbit`. -/
def dupHypEven : Fin 2 → Bool := ![true, true]

/-- Odd-iteration hypothesis for `duplicateFeatureOrbit`. -/
def dupHypOdd : Fin 2 → Bool := ![false, true]

/-- Selected hypothesis at iteration `t` of `duplicateFeatureOrbit`. -/
def dupSel (t : ℕ) : Fin 2 → Bool :=
  if Even t then dupHypEven else dupHypOdd

private lemma dupHypEven_mistakeSign (i : Fin 3) :
    mistakeSign dupLabels dupHypEven dupFeatures i =
      mistakeSign (fun _ ↦ true) ![true, true, false] id i := by
  fin_cases i <;> simp [mistakeSign_def, dupLabels, dupHypEven, dupFeatures]

private lemma dupHypOdd_mistakeSign (i : Fin 3) :
    mistakeSign dupLabels dupHypOdd dupFeatures i =
      mistakeSign (fun _ ↦ true) ![false, true, true] id i := by
  fin_cases i <;> simp [mistakeSign_def, dupLabels, dupHypOdd, dupFeatures]

private lemma dupSel_mistakeSign (t : ℕ) (i : Fin 3) :
    mistakeSign dupLabels (dupSel t) dupFeatures i =
      tieOscillationOrbit.mistakeSign t i := by
  erw [tieOscillationOrbit_mistakeSign_eq]
  dsimp [dupSel]
  split_ifs with hev
  · exact dupHypEven_mistakeSign i
  · exact dupHypOdd_mistakeSign i

/-- Three-example orbit on `Fin 2` where features `0` and `2` coincide (`dupFeatures 0 = 0`,
`dupFeatures 2 = 0`), yielding $A_t \to \infty$ and $|I(V_\infty)| = 2 > 1$ while $|V_\infty| = 1$.
-/
noncomputable def duplicateFeatureOrbit : OptimalAdaBoostOrbit (Fin 2) :=
  OptimalAdaBoostOrbit.ofRationalUpdate 3 (by decide) dupFeatures dupLabels
    {dupHypEven, dupHypOdd} dupSel (fun t i ↦ tieOscillationOrbit.weight t i)
    (fun i ↦ tieOscillationOrbit_weight_zero i)
    (fun t ↦ tieOscillationOrbit_sum_weight_eq_one t)
    (fun t ↦ by dsimp [dupSel]; split_ifs <;> simp)
    (fun t h hh ↦ by
      have hsel : (∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign dupLabels (dupSel t) dupFeatures i) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dupSel_mistakeSign t i]
      rw [hsel]
      rcases hh with rfl | rfl
      · simp_rw [dupHypEven_mistakeSign]
        exact tieOscillationOrbit_edge_optimal_fin3 t (Or.inl rfl)
      · simp_rw [dupHypOdd_mistakeSign]
        exact tieOscillationOrbit_edge_optimal_fin3 t (Or.inr rfl))
    (fun t ↦ by
      have hsel : (∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign dupLabels (dupSel t) dupFeatures i) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dupSel_mistakeSign t i]
      rw [hsel]
      exact tieOscillationOrbit.edge_pos' t)
    (fun t ↦ by
      have hsel : (∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign dupLabels (dupSel t) dupFeatures i) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dupSel_mistakeSign t i]
      rw [hsel]
      exact tieOscillationOrbit.edge_lt_one' t)
    (fun t i ↦ by
      have hsel : (∑ j : Fin 3, tieOscillationOrbit.weight t j *
            mistakeSign dupLabels (dupSel t) dupFeatures j) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dupSel_mistakeSign t j]
      rw [hsel, dupSel_mistakeSign t i]
      exact tieOscillationOrbit_weight_succ_eq_div t i)

private lemma fin_dup_cases (i : Fin duplicateFeatureOrbit.numExamples) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  have hlt : i.1 < 3 := i.isLt
  rcases i with ⟨k, hk⟩
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- On `duplicateFeatureOrbit`, $A_t \to \infty$ and $|I(V_\infty)| > 1$, yet $|V_\infty| = 1$
because distinct indices $0$ and $2$ share the same feature $0 \in \mathrm{Fin}\,2$. -/
theorem duplicateFeatureOrbit_ncard_asymptoticSupportVectors :
    Tendsto duplicateFeatureOrbit.normConst atTop atTop ∧
      duplicateFeatureOrbit.asymptoticSupportVectorIndices = {0, 2} ∧
      duplicateFeatureOrbit.asymptoticSupportVectors = {0} ∧
      duplicateFeatureOrbit.asymptoticSupportVectors.ncard = 1 := by
  have hedge : ∀ t : ℕ, duplicateFeatureOrbit.edge t = tieOscillationOrbit.edge t := by
    intro t
    rw [duplicateFeatureOrbit, OptimalAdaBoostOrbit.edge_ofRationalUpdate t,
      tieOscillationOrbit_edge_eq_fin3 t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dupSel_mistakeSign t i]
  have hnorm : ∀ t : ℕ, duplicateFeatureOrbit.normConst t = tieOscillationOrbit.normConst t := by
    intro t
    rw [OptimalAdaBoostOrbit.normConst_def, OptimalAdaBoostOrbit.normConst_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [OptimalAdaBoostOrbit.learningCoeff_def, OptimalAdaBoostOrbit.learningCoeff_def, hedge k]
  have hA : Tendsto duplicateFeatureOrbit.normConst atTop atTop := by
    change Tendsto (fun t ↦ duplicateFeatureOrbit.normConst t) atTop atTop
    simp_rw [hnorm]
    exact tieOscillationOrbit_tendsto_normConst
  have hmar_eq : ∀ t : ℕ, ∀ i : Fin duplicateFeatureOrbit.numExamples,
      duplicateFeatureOrbit.normMargin t i = tieOscillationOrbit.normMargin t ⟨i.1, i.isLt⟩ := by
    intro t i
    rw [OptimalAdaBoostOrbit.normMargin_def, OptimalAdaBoostOrbit.normMargin_def, hnorm t,
      duplicateFeatureOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff,
      tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff]
    refine congrArg (· / tieOscillationOrbit.normConst t)
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hms : duplicateFeatureOrbit.mistakeSign k i =
        mistakeSign dupLabels (dupSel k) dupFeatures ⟨i.1, i.isLt⟩ := rfl
    rw [hms, dupSel_mistakeSign k ⟨i.1, i.isLt⟩, OptimalAdaBoostOrbit.learningCoeff_def,
      OptimalAdaBoostOrbit.learningCoeff_def, hedge k]
    rfl
  have hmin_eq : ∀ t : ℕ, duplicateFeatureOrbit.minNormMargin t =
      tieOscillationOrbit.minNormMargin t := by
    intro t
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      have hlt : i.1 < duplicateFeatureOrbit.numExamples := i.isLt
      exact (duplicateFeatureOrbit.minNormMargin_le t ⟨i.1, hlt⟩).trans_eq
        (hmar_eq t ⟨i.1, hlt⟩)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      exact (tieOscillationOrbit.minNormMargin_le t ⟨i.1, i.isLt⟩).trans_eq (hmar_eq t i).symm
  have hgap_eq : ∀ t : ℕ, ∀ i : Fin duplicateFeatureOrbit.numExamples,
      duplicateFeatureOrbit.marginGap t i = tieOscillationOrbit.marginGap t ⟨i.1, i.isLt⟩ :=
    fun t i ↦ by
      rw [OptimalAdaBoostOrbit.marginGap_def, OptimalAdaBoostOrbit.marginGap_def,
        hmar_eq t i, hmin_eq t]
  have hasv_iff : ∀ i : Fin duplicateFeatureOrbit.numExamples,
      duplicateFeatureOrbit.IsAsymptoticSupportVector i ↔
        tieOscillationOrbit.IsAsymptoticSupportVector ⟨i.1, i.isLt⟩ := fun i ↦ by
    simp only [OptimalAdaBoostOrbit.isAsymptoticSupportVector_def, hgap_eq]
  have htie_idx : tieOscillationOrbit.asymptoticSupportVectorIndices = {0, 2} :=
    tieOscillationOrbit_asymptoticSupportVectorIndices_eq
  have hasv_idx : duplicateFeatureOrbit.asymptoticSupportVectorIndices = {0, 2} := by
    ext i
    rw [duplicateFeatureOrbit.mem_asymptoticSupportVectorIndices_iff, hasv_iff i,
      ← tieOscillationOrbit.mem_asymptoticSupportVectorIndices_iff ⟨i.1, i.isLt⟩, htie_idx]
    have hdn : duplicateFeatureOrbit.numExamples = 3 := rfl
    have htn : tieOscillationOrbit.numExamples = 3 := rfl
    rcases fin_dup_cases i with rfl | rfl | rfl <;> simp [Fin.ext_iff, hdn, htn]
  have hset : duplicateFeatureOrbit.asymptoticSupportVectors = {0} := by
    ext x
    simp only [OptimalAdaBoostOrbit.mem_asymptoticSupportVectors_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hmem : i ∈ ({0, 2} : Finset (Fin duplicateFeatureOrbit.numExamples)) :=
        hasv_idx ▸ (duplicateFeatureOrbit.mem_asymptoticSupportVectorIndices_iff i).mpr hi
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · rfl
      · rw [Finset.mem_singleton.mp hmem]
        rfl
    · rintro rfl
      have h0 : duplicateFeatureOrbit.IsAsymptoticSupportVector 0 := by
        rw [← duplicateFeatureOrbit.mem_asymptoticSupportVectorIndices_iff, hasv_idx]
        simp
      exact ⟨0, h0, rfl⟩
  refine ⟨hA, hasv_idx, hset, ?_⟩
  rw [hset, Set.ncard_singleton]

end Papers.arxiv_2210_07808
