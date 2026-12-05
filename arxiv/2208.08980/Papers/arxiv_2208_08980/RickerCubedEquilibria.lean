module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.RickerCubedBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Points, Fixed Points, and Alternating Signs of $f_{7/2}^3$

This module locates all seven critical points and all seven positive fixed points of the third
iterate $(f_{7/2})^3$ of the Ricker map $f_{7/2}(x) = x e^{(7/2)(1 - x)}$ from Example
`\label{ex:Ricker3}` of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria
and cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».ricker35C1`, `Papers.«arxiv-2208.08980».ricker35C2`,
  `Papers.«arxiv-2208.08980».ricker35C3`, `Papers.«arxiv-2208.08980».ricker35C5`,
  `Papers.«arxiv-2208.08980».ricker35C6`, `Papers.«arxiv-2208.08980».ricker35C7`: the six
  non-`2 / 7` critical points of $(f_{7/2})^3$ on $(0, \infty)$ satisfying
  $0 < c_1 < c_2 < c_3 < 2 / 7 < c_5 < 1 < c_6 < c_7$.
* `Papers.«arxiv-2208.08980».ricker35K1`, `Papers.«arxiv-2208.08980».ricker35K2`,
  `Papers.«arxiv-2208.08980».ricker35K3`, `Papers.«arxiv-2208.08980».ricker35K4`,
  `Papers.«arxiv-2208.08980».ricker35K6`, `Papers.«arxiv-2208.08980».ricker35K7`: the six
  non-unit positive fixed points $0 < K_1 < K_2 < K_3 < K_4 < 1 < K_6 < K_7$, forming the two
  period-3 orbits $(K_1, K_3, K_7)$ and $(K_2, K_4, K_6)$ of $f_{7/2}$.
* `Papers.«arxiv-2208.08980».isFixedPt_ricker35Cube_iff`: complete classification of all positive
  fixed points of $(f_{7/2})^3$.
* `Papers.«arxiv-2208.08980».ricker35Cube_gt_on_Ioo_0_K1`,
  `Papers.«arxiv-2208.08980».ricker35Cube_lt_on_Ioo_K1_K2`,
  `Papers.«arxiv-2208.08980».ricker35Cube_gt_on_Ioo_K2_K3`,
  `Papers.«arxiv-2208.08980».ricker35Cube_lt_on_Ioo_K3_K4`,
  `Papers.«arxiv-2208.08980».ricker35Cube_gt_on_Ioo_K4_one`,
  `Papers.«arxiv-2208.08980».ricker35Cube_lt_on_Ioo_one_K6`,
  `Papers.«arxiv-2208.08980».ricker35Cube_gt_on_Ioo_K6_K7`,
  `Papers.«arxiv-2208.08980».ricker35Cube_lt_on_Ioi_K7`: strict alternating signs of
  $f_{7/2}^3(x) - x$ across all eight open intervals.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Certified One-Step Bounds and the Seven Critical Points -/

private lemma ricker35_89_10000_lt : rickerMap (7 / 2) (89 / 10000) < 2 / 7 := by
  have he := ricker35_exp_iv_pos (x₁ := 89 / 10000) (x₂ := 89 / 10000)
    (a := 32099 / 1000) (b := 321 / 10) 13 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hf := ricker35_mem_of_exp (by norm_num) he
  linarith [hf.2]

private lemma ricker35_9_1000_gt : (2 / 7 : ℝ) < rickerMap (7 / 2) (9 / 1000) := by
  have he := ricker35_exp_iv_pos (x₁ := 9 / 1000) (x₂ := 9 / 1000)
    (a := 4011 / 125) (b := 32089 / 1000) 13 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hf := ricker35_mem_of_exp (by norm_num) he
  linarith [hf.1]

private lemma ricker35_73_50_gt : (2 / 7 : ℝ) < rickerMap (7 / 2) (73 / 50) := by
  have he := ricker35_exp_iv_neg (x₁ := 73 / 50) (x₂ := 73 / 50)
    (a := 199 / 1000) (b := 1 / 5) 7 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hf := ricker35_mem_of_exp (by norm_num) he
  linarith [hf.1]

private lemma ricker35_147_100_lt : rickerMap (7 / 2) (147 / 100) < 2 / 7 := by
  have he := ricker35_exp_iv_neg (x₁ := 147 / 100) (x₂ := 147 / 100)
    (a := 193 / 1000) (b := 97 / 500) 7 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hf := ricker35_mem_of_exp (by norm_num) he
  linarith [hf.2]

private lemma ricker35_263_100_lt : rickerMap (7 / 2) (263 / 100) < 89 / 10000 := by
  have he := ricker35_exp_iv_neg (x₁ := 263 / 100) (x₂ := 263 / 100)
    (a := 83 / 25000) (b := 333 / 100000) 23 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hf := ricker35_mem_of_exp (by norm_num) he
  linarith [hf.2]

private lemma exists_ricker35_eq_of_Ioo_inc {a b y : ℝ} (hab : a < b)
    (ha : rickerMap (7 / 2) a < y) (hb : y < rickerMap (7 / 2) b) :
    ∃ c ∈ Set.Ioo a b, rickerMap (7 / 2) c = y := by
  have hmem : y ∈ Set.Icc (rickerMap (7 / 2) a) (rickerMap (7 / 2) b) := ⟨ha.le, hb.le⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab.le (continuous_rickerMap (7 / 2)).continuousOn
    hmem
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hfc⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma exists_ricker35_eq_of_Ioo_dec {a b y : ℝ} (hab : a < b)
    (hb : rickerMap (7 / 2) b < y) (ha : y < rickerMap (7 / 2) a) :
    ∃ c ∈ Set.Ioo a b, rickerMap (7 / 2) c = y := by
  have hmem : y ∈ Set.Icc (rickerMap (7 / 2) b) (rickerMap (7 / 2) a) := ⟨hb.le, ha.le⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab.le (continuous_rickerMap (7 / 2)).continuousOn
    hmem
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hfc⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- Existence of the critical point $c_2 \in (89 / 10000, 9 / 1000)$ with
$f_{7/2}(c_2) = 2 / 7$. -/
lemma exists_ricker35C2 :
    ∃ c ∈ Set.Ioo (89 / 10000 : ℝ) (9 / 1000), rickerMap (7 / 2) c = 2 / 7 :=
  exists_ricker35_eq_of_Ioo_inc (by norm_num) ricker35_89_10000_lt ricker35_9_1000_gt

/-- Critical point $c_2 \in (89 / 10000, 9 / 1000)$ of $(f_{7/2})^3$ satisfying
$f_{7/2}(c_2) = 2 / 7$. -/
noncomputable def ricker35C2 : ℝ := Classical.choose exists_ricker35C2

/-- Definitional unfolding of `ricker35C2`. -/
lemma ricker35C2_def : ricker35C2 = Classical.choose exists_ricker35C2 := by rfl

/-- Defining enclosure and identity $f_{7/2}(c_2) = 2 / 7$ for `ricker35C2`. -/
theorem ricker35C2_spec :
    ricker35C2 ∈ Set.Ioo (89 / 10000 : ℝ) (9 / 1000) ∧ rickerMap (7 / 2) ricker35C2 = 2 / 7 :=
  Classical.choose_spec exists_ricker35C2

/-- Existence of the critical point $c_6 \in (73 / 50, 147 / 100)$ with
$f_{7/2}(c_6) = 2 / 7$. -/
lemma exists_ricker35C6 :
    ∃ c ∈ Set.Ioo (73 / 50 : ℝ) (147 / 100), rickerMap (7 / 2) c = 2 / 7 :=
  exists_ricker35_eq_of_Ioo_dec (by norm_num) ricker35_147_100_lt ricker35_73_50_gt

/-- Critical point $c_6 \in (73 / 50, 147 / 100)$ of $(f_{7/2})^3$ satisfying
$f_{7/2}(c_6) = 2 / 7$. -/
noncomputable def ricker35C6 : ℝ := Classical.choose exists_ricker35C6

/-- Definitional unfolding of `ricker35C6`. -/
lemma ricker35C6_def : ricker35C6 = Classical.choose exists_ricker35C6 := by rfl

/-- Defining enclosure and identity $f_{7/2}(c_6) = 2 / 7$ for `ricker35C6`. -/
theorem ricker35C6_spec :
    ricker35C6 ∈ Set.Ioo (73 / 50 : ℝ) (147 / 100) ∧ rickerMap (7 / 2) ricker35C6 = 2 / 7 :=
  Classical.choose_spec exists_ricker35C6

/-- Existence of the critical point $c_1 \in (0, c_2)$ with $f_{7/2}(c_1) = c_2$. -/
lemma exists_ricker35C1 :
    ∃ c ∈ Set.Ioo (0 : ℝ) ricker35C2, rickerMap (7 / 2) c = ricker35C2 := by
  have hc2 := ricker35C2_spec
  refine exists_ricker35_eq_of_Ioo_inc (by linarith [hc2.1.1]) ?_ ?_
  · rw [rickerMap_zero]; linarith [hc2.1.1]
  · rw [hc2.2]; linarith [hc2.1.2]

/-- Critical point $c_1 \in (0, c_2)$ of $(f_{7/2})^3$ satisfying $f_{7/2}(c_1) = c_2$. -/
noncomputable def ricker35C1 : ℝ := Classical.choose exists_ricker35C1

/-- Definitional unfolding of `ricker35C1`. -/
lemma ricker35C1_def : ricker35C1 = Classical.choose exists_ricker35C1 := by rfl

/-- Defining enclosure and identity $f_{7/2}(c_1) = c_2$ for `ricker35C1`. -/
theorem ricker35C1_spec :
    ricker35C1 ∈ Set.Ioo (0 : ℝ) ricker35C2 ∧ rickerMap (7 / 2) ricker35C1 = ricker35C2 :=
  Classical.choose_spec exists_ricker35C1

/-- Existence of the critical point $c_3 \in (c_2, 2 / 7)$ with $f_{7/2}(c_3) = c_6$. -/
lemma exists_ricker35C3 :
    ∃ c ∈ Set.Ioo ricker35C2 (2 / 7), rickerMap (7 / 2) c = ricker35C6 := by
  have hc2 := ricker35C2_spec
  have hc6 := ricker35C6_spec
  have hpeak := ricker35_two_div_seven_gt_three
  refine exists_ricker35_eq_of_Ioo_inc (by linarith [hc2.1.2]) ?_ ?_
  · rw [hc2.2]; linarith [hc6.1.1]
  · linarith [hc6.1.2]

/-- Critical point $c_3 \in (c_2, 2 / 7)$ of $(f_{7/2})^3$ satisfying $f_{7/2}(c_3) = c_6$. -/
noncomputable def ricker35C3 : ℝ := Classical.choose exists_ricker35C3

/-- Definitional unfolding of `ricker35C3`. -/
lemma ricker35C3_def : ricker35C3 = Classical.choose exists_ricker35C3 := by rfl

/-- Defining enclosure and identity $f_{7/2}(c_3) = c_6$ for `ricker35C3`. -/
theorem ricker35C3_spec :
    ricker35C3 ∈ Set.Ioo ricker35C2 (2 / 7) ∧ rickerMap (7 / 2) ricker35C3 = ricker35C6 :=
  Classical.choose_spec exists_ricker35C3

/-- Existence of the critical point $c_5 \in (2 / 7, 1)$ with $f_{7/2}(c_5) = c_6$. -/
lemma exists_ricker35C5 :
    ∃ c ∈ Set.Ioo (2 / 7 : ℝ) 1, rickerMap (7 / 2) c = ricker35C6 := by
  have hc6 := ricker35C6_spec
  have hpeak := ricker35_two_div_seven_gt_three
  refine exists_ricker35_eq_of_Ioo_dec (by norm_num) ?_ ?_
  · rw [rickerMap_one]; linarith [hc6.1.1]
  · linarith [hc6.1.2]

/-- Critical point $c_5 \in (2 / 7, 1)$ of $(f_{7/2})^3$ satisfying $f_{7/2}(c_5) = c_6$. -/
noncomputable def ricker35C5 : ℝ := Classical.choose exists_ricker35C5

/-- Definitional unfolding of `ricker35C5`. -/
lemma ricker35C5_def : ricker35C5 = Classical.choose exists_ricker35C5 := by rfl

/-- Defining enclosure and identity $f_{7/2}(c_5) = c_6$ for `ricker35C5`. -/
theorem ricker35C5_spec :
    ricker35C5 ∈ Set.Ioo (2 / 7 : ℝ) 1 ∧ rickerMap (7 / 2) ricker35C5 = ricker35C6 :=
  Classical.choose_spec exists_ricker35C5

/-- Existence of the critical point $c_7 \in (c_6, 263 / 100)$ with
$f_{7/2}(c_7) = c_2$. -/
lemma exists_ricker35C7 :
    ∃ c ∈ Set.Ioo ricker35C6 (263 / 100), rickerMap (7 / 2) c = ricker35C2 := by
  have hc2 := ricker35C2_spec
  have hc6 := ricker35C6_spec
  refine exists_ricker35_eq_of_Ioo_dec (by linarith [hc6.1.2]) ?_ ?_
  · linarith [ricker35_263_100_lt, hc2.1.1]
  · rw [hc6.2]; linarith [hc2.1.2]

/-- Critical point $c_7 \in (c_6, 263 / 100)$ of $(f_{7/2})^3$ satisfying
$f_{7/2}(c_7) = c_2$. -/
noncomputable def ricker35C7 : ℝ := Classical.choose exists_ricker35C7

/-- Definitional unfolding of `ricker35C7`. -/
lemma ricker35C7_def : ricker35C7 = Classical.choose exists_ricker35C7 := by rfl

/-- Defining enclosure and identity $f_{7/2}(c_7) = c_2$ for `ricker35C7`. -/
theorem ricker35C7_spec :
    ricker35C7 ∈ Set.Ioo ricker35C6 (263 / 100) ∧ rickerMap (7 / 2) ricker35C7 = ricker35C2 :=
  Classical.choose_spec exists_ricker35C7

/-- Strict ordering of the seven critical points of $(f_{7/2})^3$ on $(0, \infty)$. -/
lemma ricker35C_order :
    0 < ricker35C1 ∧ ricker35C1 < ricker35C2 ∧ ricker35C2 < ricker35C3 ∧
    ricker35C3 < 2 / 7 ∧ (2 / 7 : ℝ) < ricker35C5 ∧ ricker35C5 < 1 ∧
    1 < ricker35C6 ∧ ricker35C6 < ricker35C7 ∧ ricker35C7 < 263 / 100 := by
  have hc1 := ricker35C1_spec.1
  have hc2 := ricker35C2_spec.1
  have hc3 := ricker35C3_spec.1
  have hc5 := ricker35C5_spec.1
  have hc6 := ricker35C6_spec.1
  have hc7 := ricker35C7_spec.1
  exact ⟨hc1.1, hc1.2, hc3.1, hc3.2, hc5.1, hc5.2, by linarith [hc6.1], hc7.1, hc7.2⟩

private lemma ricker35_sq_c1 : (rickerMap (7 / 2))^[2] ricker35C1 = 2 / 7 := by
  change rickerMap (7 / 2) (rickerMap (7 / 2) ricker35C1) = 2 / 7
  rw [ricker35C1_spec.2, ricker35C2_spec.2]

private lemma ricker35_sq_c3 : (rickerMap (7 / 2))^[2] ricker35C3 = 2 / 7 := by
  change rickerMap (7 / 2) (rickerMap (7 / 2) ricker35C3) = 2 / 7
  rw [ricker35C3_spec.2, ricker35C6_spec.2]

private lemma ricker35_sq_c5 : (rickerMap (7 / 2))^[2] ricker35C5 = 2 / 7 := by
  change rickerMap (7 / 2) (rickerMap (7 / 2) ricker35C5) = 2 / 7
  rw [ricker35C5_spec.2, ricker35C6_spec.2]

private lemma ricker35_sq_c7 : (rickerMap (7 / 2))^[2] ricker35C7 = 2 / 7 := by
  change rickerMap (7 / 2) (rickerMap (7 / 2) ricker35C7) = 2 / 7
  rw [ricker35C7_spec.2, ricker35C2_spec.2]

/-- Exact value `(rickerMap (7 / 2))^[3] ricker35C1 = rickerMap (7 / 2) (2 / 7) > 3`. -/
lemma ricker35Cube_c1_eq : (rickerMap (7 / 2))^[3] ricker35C1 = rickerMap (7 / 2) (2 / 7) := by
  rw [Function.iterate_succ_apply', ricker35_sq_c1]

/-- Exact value `(rickerMap (7 / 2))^[3] ricker35C3 = rickerMap (7 / 2) (2 / 7) > 3`. -/
lemma ricker35Cube_c3_eq : (rickerMap (7 / 2))^[3] ricker35C3 = rickerMap (7 / 2) (2 / 7) := by
  rw [Function.iterate_succ_apply', ricker35_sq_c3]

/-- Exact value `(rickerMap (7 / 2))^[3] ricker35C5 = rickerMap (7 / 2) (2 / 7) > 3`. -/
lemma ricker35Cube_c5_eq : (rickerMap (7 / 2))^[3] ricker35C5 = rickerMap (7 / 2) (2 / 7) := by
  rw [Function.iterate_succ_apply', ricker35_sq_c5]

/-- Exact value `(rickerMap (7 / 2))^[3] ricker35C7 = rickerMap (7 / 2) (2 / 7) > 3`. -/
lemma ricker35Cube_c7_eq : (rickerMap (7 / 2))^[3] ricker35C7 = rickerMap (7 / 2) (2 / 7) := by
  rw [Function.iterate_succ_apply', ricker35_sq_c7]

private lemma ricker35_sq_two_div_seven_lt_c2 :
    (rickerMap (7 / 2))^[2] (2 / 7) < ricker35C2 := by
  have hc := ricker35C_order
  have hpeak := ricker35_two_div_seven_gt_three
  have hlt : ricker35C7 < rickerMap (7 / 2) (2 / 7) := by linarith
  have hanti := strictAntiOn_ricker35
    (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1]))
    (Set.mem_Ici.mpr (by linarith)) hlt
  rw [ricker35C7_spec.2] at hanti
  exact hanti

private lemma ricker35Cube_c2_lt : (rickerMap (7 / 2))^[3] ricker35C2 < ricker35C2 := by
  have h : (rickerMap (7 / 2))^[3] ricker35C2 = (rickerMap (7 / 2))^[2] (2 / 7) := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, ricker35C2_spec.2]
  rw [h]
  exact ricker35_sq_two_div_seven_lt_c2

private lemma ricker35Cube_c4_lt : (rickerMap (7 / 2))^[3] (2 / 7) < 2 / 7 := by
  have hlt := ricker35_sq_two_div_seven_lt_c2
  have hc2 := ricker35C2_spec
  have hmono := strictMonoOn_ricker35
    (Set.mem_Iic.mpr (by linarith [hc2.1.2]))
    (Set.mem_Iic.mpr (by linarith [hc2.1.2])) hlt
  rw [hc2.2] at hmono
  simpa [Function.iterate_succ_apply'] using hmono

private lemma ricker35Cube_c6_lt : (rickerMap (7 / 2))^[3] ricker35C6 < ricker35C6 := by
  have h : (rickerMap (7 / 2))^[3] ricker35C6 = (rickerMap (7 / 2))^[2] (2 / 7) := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, ricker35C6_spec.2]
  rw [h]
  have hc := ricker35C_order
  linarith [ricker35_sq_two_div_seven_lt_c2, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
    hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]

/-! ### 2. Sign Table of $(f_{7/2}^3)'$ and Piece-wise Strict Monotonicity -/

private lemma ricker35_lt_two_div_seven_of_lt_c2 {x : ℝ} (hx : x < ricker35C2) :
    rickerMap (7 / 2) x < 2 / 7 := by
  have hc2 := ricker35C2_spec
  have h := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hc2.1.2]))
    (Set.mem_Iic.mpr (by linarith [hc2.1.2])) hx
  rwa [hc2.2] at h

private lemma ricker35_lt_two_div_seven_of_gt_c6 {x : ℝ} (hx : ricker35C6 < x) :
    rickerMap (7 / 2) x < 2 / 7 := by
  have hc6 := ricker35C6_spec
  have h := strictAntiOn_ricker35 (Set.mem_Ici.mpr (by linarith [hc6.1.1]))
    (Set.mem_Ici.mpr (by linarith [hc6.1.1])) hx
  rwa [hc6.2] at h

private lemma two_div_seven_lt_ricker35_of_Ioo {x : ℝ}
    (hx1 : ricker35C2 < x) (hx2 : x < ricker35C6) : 2 / 7 < rickerMap (7 / 2) x := by
  have hc2 := ricker35C2_spec
  have hc6 := ricker35C6_spec
  rcases le_total x (2 / 7) with hle | hge
  · have h := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hc2.1.2]))
      (Set.mem_Iic.mpr hle) hx1
    rwa [hc2.2] at h
  · have h := strictAntiOn_ricker35 (Set.mem_Ici.mpr hge)
      (Set.mem_Ici.mpr (by linarith [hc6.1.1])) hx2
    rwa [hc6.2] at h

private lemma ricker35_mem_Ioo_c2_c6_of_Ioo_c1_c3 {x : ℝ}
    (hx1 : ricker35C1 < x) (hx2 : x < ricker35C3) :
    ricker35C2 < rickerMap (7 / 2) x ∧ rickerMap (7 / 2) x < ricker35C6 := by
  have hc := ricker35C_order
  have h1 := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1]))
    (Set.mem_Iic.mpr (by linarith [hc.2.2.2.1])) hx1
  have h2 := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hc.2.2.2.1]))
    (Set.mem_Iic.mpr hc.2.2.2.1.le) hx2
  rw [ricker35C1_spec.2] at h1
  rw [ricker35C3_spec.2] at h2
  exact ⟨h1, h2⟩

private lemma ricker35_gt_c6_of_Ioo_c3_c5 {x : ℝ}
    (hx1 : ricker35C3 < x) (hx2 : x < ricker35C5) : ricker35C6 < rickerMap (7 / 2) x := by
  have hc := ricker35C_order
  rcases le_total x (2 / 7) with hle | hge
  · have h := strictMonoOn_ricker35 (Set.mem_Iic.mpr hc.2.2.2.1.le) (Set.mem_Iic.mpr hle) hx1
    rwa [ricker35C3_spec.2] at h
  · have h := strictAntiOn_ricker35 (Set.mem_Ici.mpr hge)
      (Set.mem_Ici.mpr hc.2.2.2.2.1.le) hx2
    rwa [ricker35C5_spec.2] at h

private lemma ricker35_mem_Ioo_c2_c6_of_Ioo_c5_c7 {x : ℝ}
    (hx1 : ricker35C5 < x) (hx2 : x < ricker35C7) :
    ricker35C2 < rickerMap (7 / 2) x ∧ rickerMap (7 / 2) x < ricker35C6 := by
  have hc := ricker35C_order
  have h1 := strictAntiOn_ricker35 (Set.mem_Ici.mpr hc.2.2.2.2.1.le)
    (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.1])) hx1
  have h2 := strictAntiOn_ricker35 (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.1]))
    (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1])) hx2
  rw [ricker35C5_spec.2] at h1
  rw [ricker35C7_spec.2] at h2
  exact ⟨h2, h1⟩

private lemma ricker35_lt_c2_of_gt_c7 {x : ℝ} (hx : ricker35C7 < x) :
    rickerMap (7 / 2) x < ricker35C2 := by
  have hc := ricker35C_order
  have hc7_ge : 2 / 7 ≤ ricker35C7 := by
    linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]
  have h := strictAntiOn_ricker35 (Set.mem_Ici.mpr hc7_ge)
    (Set.mem_Ici.mpr (by linarith)) hx
  rwa [ricker35C7_spec.2] at h

private lemma ricker35Deriv_pos_of_lt {t : ℝ} (ht : t < 2 / 7) : 0 < ricker35Deriv t := by
  rw [ricker35Deriv_apply]
  exact mul_pos (by linarith) (Real.exp_pos _)

private lemma ricker35Deriv_neg_of_gt {t : ℝ} (ht : 2 / 7 < t) : ricker35Deriv t < 0 := by
  rw [ricker35Deriv_apply]
  exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

private lemma strictAntiOn_ricker35Cube_of_deriv_neg {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ interior s, ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
      ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x < 0) :
    StrictAntiOn (rickerMap (7 / 2))^[3] s :=
  strictAntiOn_of_hasDerivWithinAt_neg hs continuous_ricker35Cube.continuousOn
    (fun x _ ↦ (hasDerivAt_ricker35Cube x).hasDerivWithinAt) hd

private lemma strictMonoOn_ricker35Cube_of_deriv_pos {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ interior s, 0 < ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
      ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x) :
    StrictMonoOn (rickerMap (7 / 2))^[3] s :=
  strictMonoOn_of_hasDerivWithinAt_pos hs continuous_ricker35Cube.continuousOn
    (fun x _ ↦ (hasDerivAt_ricker35Cube x).hasDerivWithinAt) hd

/-- Strict antitonicity of $(f_{7/2})^3$ on $[c_1, c_2]$. -/
theorem strictAntiOn_ricker35Cube_Icc_c1_c2 :
    StrictAntiOn (rickerMap (7 / 2))^[3] (Set.Icc ricker35C1 ricker35C2) := by
  have hc := ricker35C_order
  refine strictAntiOn_ricker35Cube_of_deriv_neg (convex_Icc _ _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hfx_lt : rickerMap (7 / 2) x < 2 / 7 := ricker35_lt_two_div_seven_of_lt_c2 hx.2
  have hfx_Ioo := ricker35_mem_Ioo_c2_c6_of_Ioo_c1_c3 hx.1 (lt_trans hx.2 hc.2.2.1)
  have hf2_gt : 2 / 7 < (rickerMap (7 / 2))^[2] x :=
    two_div_seven_lt_ricker35_of_Ioo hfx_Ioo.1 hfx_Ioo.2
  have hd0 : 0 < ricker35Deriv x :=
    ricker35Deriv_pos_of_lt (by linarith [hx.2, hc.2.2.1, hc.2.2.2.1])
  have hd1 : 0 < ricker35Deriv (rickerMap (7 / 2) x) := ricker35Deriv_pos_of_lt hfx_lt
  have hd2 : ricker35Deriv ((rickerMap (7 / 2))^[2] x) < 0 := ricker35Deriv_neg_of_gt hf2_gt
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd2 hd1) hd0

/-- Strict monotonicity of $(f_{7/2})^3$ on $[c_2, c_3]$. -/
theorem strictMonoOn_ricker35Cube_Icc_c2_c3 :
    StrictMonoOn (rickerMap (7 / 2))^[3] (Set.Icc ricker35C2 ricker35C3) := by
  have hc := ricker35C_order
  refine strictMonoOn_ricker35Cube_of_deriv_pos (convex_Icc _ _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hfx_gt : 2 / 7 < rickerMap (7 / 2) x :=
    two_div_seven_lt_ricker35_of_Ioo hx.1 (by linarith [hx.2, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1])
  have hfx_Ioo := ricker35_mem_Ioo_c2_c6_of_Ioo_c1_c3 (lt_trans hc.2.1 hx.1) hx.2
  have hf2_gt : 2 / 7 < (rickerMap (7 / 2))^[2] x :=
    two_div_seven_lt_ricker35_of_Ioo hfx_Ioo.1 hfx_Ioo.2
  have hd0 : 0 < ricker35Deriv x := ricker35Deriv_pos_of_lt (lt_trans hx.2 hc.2.2.2.1)
  have hd1 : ricker35Deriv (rickerMap (7 / 2) x) < 0 := ricker35Deriv_neg_of_gt hfx_gt
  have hd2 : ricker35Deriv ((rickerMap (7 / 2))^[2] x) < 0 := ricker35Deriv_neg_of_gt hf2_gt
  exact mul_pos (mul_pos_of_neg_of_neg hd2 hd1) hd0

/-- Strict antitonicity of $(f_{7/2})^3$ on $[c_3, 2 / 7]$. -/
theorem strictAntiOn_ricker35Cube_Icc_c3_c4 :
    StrictAntiOn (rickerMap (7 / 2))^[3] (Set.Icc ricker35C3 (2 / 7)) := by
  have hc := ricker35C_order
  refine strictAntiOn_ricker35Cube_of_deriv_neg (convex_Icc _ _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hfx_gt : 2 / 7 < rickerMap (7 / 2) x :=
    two_div_seven_lt_ricker35_of_Ioo (lt_trans hc.2.2.1 hx.1)
      (by linarith [hx.2, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1])
  have hf2_lt : (rickerMap (7 / 2))^[2] x < 2 / 7 :=
    ricker35_lt_two_div_seven_of_gt_c6
      (ricker35_gt_c6_of_Ioo_c3_c5 hx.1 (lt_trans hx.2 hc.2.2.2.2.1))
  have hd0 : 0 < ricker35Deriv x := ricker35Deriv_pos_of_lt hx.2
  have hd1 : ricker35Deriv (rickerMap (7 / 2) x) < 0 := ricker35Deriv_neg_of_gt hfx_gt
  have hd2 : 0 < ricker35Deriv ((rickerMap (7 / 2))^[2] x) := ricker35Deriv_pos_of_lt hf2_lt
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd2 hd1) hd0

/-- Strict monotonicity of $(f_{7/2})^3$ on $[2 / 7, c_5]$. -/
theorem strictMonoOn_ricker35Cube_Icc_c4_c5 :
    StrictMonoOn (rickerMap (7 / 2))^[3] (Set.Icc (2 / 7) ricker35C5) := by
  have hc := ricker35C_order
  refine strictMonoOn_ricker35Cube_of_deriv_pos (convex_Icc _ _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hfx_gt : 2 / 7 < rickerMap (7 / 2) x :=
    two_div_seven_lt_ricker35_of_Ioo (by linarith [hx.1, hc.2.2.1, hc.2.2.2.1])
      (by linarith [hx.2, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1])
  have hf2_lt : (rickerMap (7 / 2))^[2] x < 2 / 7 :=
    ricker35_lt_two_div_seven_of_gt_c6
      (ricker35_gt_c6_of_Ioo_c3_c5 (lt_trans hc.2.2.2.1 hx.1) hx.2)
  have hd0 : ricker35Deriv x < 0 := ricker35Deriv_neg_of_gt hx.1
  have hd1 : ricker35Deriv (rickerMap (7 / 2) x) < 0 := ricker35Deriv_neg_of_gt hfx_gt
  have hd2 : 0 < ricker35Deriv ((rickerMap (7 / 2))^[2] x) := ricker35Deriv_pos_of_lt hf2_lt
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hd2 hd1) hd0

/-- Strict antitonicity of $(f_{7/2})^3$ on $[c_5, c_6]$. -/
theorem strictAntiOn_ricker35Cube_Icc_c5_c6 :
    StrictAntiOn (rickerMap (7 / 2))^[3] (Set.Icc ricker35C5 ricker35C6) := by
  have hc := ricker35C_order
  refine strictAntiOn_ricker35Cube_of_deriv_neg (convex_Icc _ _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hfx_gt : 2 / 7 < rickerMap (7 / 2) x :=
    two_div_seven_lt_ricker35_of_Ioo
      (by linarith [hx.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]) hx.2
  have hfx_Ioo := ricker35_mem_Ioo_c2_c6_of_Ioo_c5_c7 hx.1 (lt_trans hx.2 hc.2.2.2.2.2.2.2.1)
  have hf2_gt : 2 / 7 < (rickerMap (7 / 2))^[2] x :=
    two_div_seven_lt_ricker35_of_Ioo hfx_Ioo.1 hfx_Ioo.2
  have hd0 : ricker35Deriv x < 0 := ricker35Deriv_neg_of_gt (lt_trans hc.2.2.2.2.1 hx.1)
  have hd1 : ricker35Deriv (rickerMap (7 / 2) x) < 0 := ricker35Deriv_neg_of_gt hfx_gt
  have hd2 : ricker35Deriv ((rickerMap (7 / 2))^[2] x) < 0 := ricker35Deriv_neg_of_gt hf2_gt
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hd2 hd1) hd0

/-- Strict monotonicity of $(f_{7/2})^3$ on $[c_6, c_7]$. -/
theorem strictMonoOn_ricker35Cube_Icc_c6_c7 :
    StrictMonoOn (rickerMap (7 / 2))^[3] (Set.Icc ricker35C6 ricker35C7) := by
  have hc := ricker35C_order
  refine strictMonoOn_ricker35Cube_of_deriv_pos (convex_Icc _ _) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hfx_lt : rickerMap (7 / 2) x < 2 / 7 := ricker35_lt_two_div_seven_of_gt_c6 hx.1
  have hfx_Ioo := ricker35_mem_Ioo_c2_c6_of_Ioo_c5_c7
    (by linarith [hx.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]) hx.2
  have hf2_gt : 2 / 7 < (rickerMap (7 / 2))^[2] x :=
    two_div_seven_lt_ricker35_of_Ioo hfx_Ioo.1 hfx_Ioo.2
  have hd0 : ricker35Deriv x < 0 :=
    ricker35Deriv_neg_of_gt (by linarith [hx.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1])
  have hd1 : 0 < ricker35Deriv (rickerMap (7 / 2) x) := ricker35Deriv_pos_of_lt hfx_lt
  have hd2 : ricker35Deriv ((rickerMap (7 / 2))^[2] x) < 0 := ricker35Deriv_neg_of_gt hf2_gt
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hd2 hd1) hd0

/-- Strict antitonicity of $(f_{7/2})^3$ on $[c_7, \infty)$. -/
theorem strictAntiOn_ricker35Cube_Ici_c7 :
    StrictAntiOn (rickerMap (7 / 2))^[3] (Set.Ici ricker35C7) := by
  have hc := ricker35C_order
  refine strictAntiOn_ricker35Cube_of_deriv_neg (convex_Ici _) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hfx_lt_c2 : rickerMap (7 / 2) x < ricker35C2 := ricker35_lt_c2_of_gt_c7 hx
  have hfx_lt : rickerMap (7 / 2) x < 2 / 7 := by
    linarith [hfx_lt_c2, hc.2.2.1, hc.2.2.2.1]
  have hf2_lt : (rickerMap (7 / 2))^[2] x < 2 / 7 :=
    ricker35_lt_two_div_seven_of_lt_c2 hfx_lt_c2
  have hd0 : ricker35Deriv x < 0 :=
    ricker35Deriv_neg_of_gt (by linarith [Set.mem_Ioi.mp hx, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1])
  have hd1 : 0 < ricker35Deriv (rickerMap (7 / 2) x) := ricker35Deriv_pos_of_lt hfx_lt
  have hd2 : 0 < ricker35Deriv ((rickerMap (7 / 2))^[2] x) := ricker35Deriv_pos_of_lt hf2_lt
  exact mul_neg_of_pos_of_neg (mul_pos hd2 hd1) hd0

/-- Strict inequality $x < (f_{7/2})^3(x)$ for every $x \in (0, c_1]$. -/
lemma ricker35Cube_gt_of_Ioc_0_c1 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ ricker35C1) :
    x < (rickerMap (7 / 2))^[3] x := by
  have hc := ricker35C_order
  have hlt1 : ∀ t : ℝ, 0 < t → t < 1 → t < rickerMap (7 / 2) t := fun t ht0 ht1 ↦ by
    rw [rickerMap_apply]
    have hexp : 1 < Real.exp (7 / 2 * (1 - t)) := Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith
  have hx_lt1 : x < 1 := by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have h1 : x < rickerMap (7 / 2) x := hlt1 x hx0 hx_lt1
  have hfx_le : rickerMap (7 / 2) x ≤ ricker35C2 := by
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1]))
      (Set.mem_Iic.mpr (by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1])) hx1
    rwa [ricker35C1_spec.2] at h
  have hfx_lt1 : rickerMap (7 / 2) x < 1 := by
    linarith [hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1]
  have h2 : rickerMap (7 / 2) x < (rickerMap (7 / 2))^[2] x :=
    hlt1 _ (lt_trans hx0 h1) hfx_lt1
  have hf2_le : (rickerMap (7 / 2))^[2] x ≤ 2 / 7 := by
    have h := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (by linarith [hc.2.2.1, hc.2.2.2.1]))
      (Set.mem_Iic.mpr (by linarith [hc.2.2.1, hc.2.2.2.1])) hfx_le
    rwa [ricker35C2_spec.2] at h
  have h3 : (rickerMap (7 / 2))^[2] x < (rickerMap (7 / 2))^[3] x := by
    simpa [Function.iterate_succ_apply'] using hlt1 _ (lt_trans (lt_trans hx0 h1) h2) (by linarith)
  linarith

/-! ### 3. Decreasing-Branch Fixed Points $K_1, K_3, 1, K_7$ and Their Period-3 Orbit -/

private lemma existsUnique_fixedPt_of_strictAntiOn {a b : ℝ} (hab : a < b)
    (hanti : StrictAntiOn (rickerMap (7 / 2))^[3] (Set.Icc a b))
    (ha : a < (rickerMap (7 / 2))^[3] a) (hb : (rickerMap (7 / 2))^[3] b < b) :
    ∃! K, K ∈ Set.Ioo a b ∧ Function.IsFixedPt (rickerMap (7 / 2))^[3] K := by
  have hcont : Continuous (fun x : ℝ ↦ (rickerMap (7 / 2))^[3] x - x) :=
    continuous_ricker35Cube.sub continuous_id
  have hmem : (0 : ℝ) ∈ Set.Icc ((rickerMap (7 / 2))^[3] b - b)
      ((rickerMap (7 / 2))^[3] a - a) := ⟨by linarith, by linarith⟩
  obtain ⟨K, hKIcc, hK0⟩ := intermediate_value_Icc' hab.le hcont.continuousOn hmem
  have hKfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] K := sub_eq_zero.mp hK0
  have hKIoo : K ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hKIcc.1 (by rintro rfl; linarith [hKfix.eq]),
    lt_of_le_of_ne hKIcc.2 (by rintro rfl; linarith [hKfix.eq])⟩
  refine ⟨K, ⟨hKIoo, hKfix⟩, ?_⟩
  rintro y ⟨hyIoo, hyfix⟩
  rcases lt_trichotomy y K with hlt | rfl | hgt
  · have := hanti (Set.Ioo_subset_Icc_self hyIoo) hKIcc hlt
    linarith [hyfix.eq, hKfix.eq]
  · rfl
  · have := hanti hKIcc (Set.Ioo_subset_Icc_self hyIoo) hgt
    linarith [hyfix.eq, hKfix.eq]

private lemma fixedPt_eq_of_strictAntiOn {s : Set ℝ}
    (hanti : StrictAntiOn (rickerMap (7 / 2))^[3] s) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s)
    (hfx : Function.IsFixedPt (rickerMap (7 / 2))^[3] x)
    (hfy : Function.IsFixedPt (rickerMap (7 / 2))^[3] y) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · linarith [hanti hx hy hlt, hfx.eq, hfy.eq]
  · rfl
  · linarith [hanti hy hx hgt, hfx.eq, hfy.eq]

/-- Existence of the fixed point $K_1 \in (c_1, c_2)$ of $(f_{7/2})^3$. -/
lemma exists_ricker35K1 :
    ∃ K ∈ Set.Ioo ricker35C1 ricker35C2, Function.IsFixedPt (rickerMap (7 / 2))^[3] K := by
  have hc := ricker35C_order
  have hpeak := ricker35_two_div_seven_gt_three
  have h1 : ricker35C1 < (rickerMap (7 / 2))^[3] ricker35C1 := by
    rw [ricker35Cube_c1_eq]
    linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1]
  exact (existsUnique_fixedPt_of_strictAntiOn hc.2.1 strictAntiOn_ricker35Cube_Icc_c1_c2 h1
    ricker35Cube_c2_lt).exists

/-- Smallest positive fixed point $K_1 \in (c_1, c_2)$ of $(f_{7/2})^3$. -/
noncomputable def ricker35K1 : ℝ := Classical.choose exists_ricker35K1

/-- Definitional unfolding of `ricker35K1`. -/
lemma ricker35K1_def : ricker35K1 = Classical.choose exists_ricker35K1 := by rfl

/-- Interval enclosure and fixed-point property for `ricker35K1`. -/
theorem ricker35K1_spec :
    ricker35K1 ∈ Set.Ioo ricker35C1 ricker35C2 ∧
    Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K1 :=
  Classical.choose_spec exists_ricker35K1

/-- Existence of the fixed point $K_3 \in (c_3, 2 / 7)$ of $(f_{7/2})^3$. -/
lemma exists_ricker35K3 :
    ∃ K ∈ Set.Ioo ricker35C3 (2 / 7), Function.IsFixedPt (rickerMap (7 / 2))^[3] K := by
  have hc := ricker35C_order
  have hpeak := ricker35_two_div_seven_gt_three
  have h3 : ricker35C3 < (rickerMap (7 / 2))^[3] ricker35C3 := by
    rw [ricker35Cube_c3_eq]; linarith [hc.2.2.2.1]
  exact (existsUnique_fixedPt_of_strictAntiOn hc.2.2.2.1 strictAntiOn_ricker35Cube_Icc_c3_c4 h3
    ricker35Cube_c4_lt).exists

/-- Third positive fixed point $K_3 \in (c_3, 2 / 7)$ of $(f_{7/2})^3$. -/
noncomputable def ricker35K3 : ℝ := Classical.choose exists_ricker35K3

/-- Definitional unfolding of `ricker35K3`. -/
lemma ricker35K3_def : ricker35K3 = Classical.choose exists_ricker35K3 := by rfl

/-- Interval enclosure and fixed-point property for `ricker35K3`. -/
theorem ricker35K3_spec :
    ricker35K3 ∈ Set.Ioo ricker35C3 (2 / 7) ∧
    Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K3 :=
  Classical.choose_spec exists_ricker35K3

/-- Existence of the fixed point $K_7 \in (c_7, 4)$ of $(f_{7/2})^3$. -/
lemma exists_ricker35K7 :
    ∃ K ∈ Set.Ioo ricker35C7 4, Function.IsFixedPt (rickerMap (7 / 2))^[3] K := by
  have hc := ricker35C_order
  have hpeak := ricker35_two_div_seven_gt_three
  have h7 : ricker35C7 < (rickerMap (7 / 2))^[3] ricker35C7 := by
    rw [ricker35Cube_c7_eq]; linarith [hc.2.2.2.2.2.2.2.2]
  have h4 : (rickerMap (7 / 2))^[3] 4 < 4 := by linarith [ricker35Cube_le_max 4]
  have hanti : StrictAntiOn (rickerMap (7 / 2))^[3] (Set.Icc ricker35C7 4) :=
    strictAntiOn_ricker35Cube_Ici_c7.mono fun x hx ↦ hx.1
  exact (existsUnique_fixedPt_of_strictAntiOn (by linarith [hc.2.2.2.2.2.2.2.2]) hanti h7
    h4).exists

/-- Largest positive fixed point $K_7 \in (c_7, 4)$ of $(f_{7/2})^3$. -/
noncomputable def ricker35K7 : ℝ := Classical.choose exists_ricker35K7

/-- Definitional unfolding of `ricker35K7`. -/
lemma ricker35K7_def : ricker35K7 = Classical.choose exists_ricker35K7 := by rfl

/-- Interval enclosure and fixed-point property for `ricker35K7`. -/
theorem ricker35K7_spec :
    ricker35K7 ∈ Set.Ioo ricker35C7 4 ∧
    Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K7 :=
  Classical.choose_spec exists_ricker35K7

/-- Certified orbit at `1427 / 500` (`2.854`). -/
private lemma ptOrbit_2854 :
    Ricker35PtOrbit (1427 / 500) (19 / 12500) (1521 / 1000000)
      (2169 / 500000) (4341 / 1000000) (32615953 / 1000000) (8154121 / 250000)
      (8843 / 62500) (141589 / 1000000) (20174883 / 1000000) (20182019 / 1000000) :=
  mk_ricker35PtOrbit
    (ricker35_exp_iv_neg 26 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 13 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 12 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num)

/-- Certified orbit at `143 / 50` (`2.86`). -/
private lemma ptOrbit_286 :
    Ricker35PtOrbit (143 / 50) (37 / 25000) (149 / 100000)
      (423 / 100000) (427 / 100000) (652481 / 20000) (1631441 / 50000)
      (13799 / 100000) (13933 / 100000) (1016751 / 50000) (2043063 / 100000) :=
  mk_ricker35PtOrbit
    (ricker35_exp_iv_neg 27 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 13 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 12 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num)

/-- Certified orbit at `141 / 1000` (`0.141`). -/
private lemma ptOrbit_141 :
    Ricker35PtOrbit (141 / 1000) (2021651 / 100000) (505413 / 25000)
      (71263 / 25000) (285053 / 100000) (153 / 100000) (77 / 50000)
      (109 / 25000) (439 / 100000) (815259 / 25000) (1630699 / 50000) :=
  mk_ricker35PtOrbit
    (ricker35_exp_iv_pos 12 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_neg 26 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 13 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num)

/-- Certified orbit at `71 / 500` (`0.142`). -/
private lemma ptOrbit_142 :
    Ricker35PtOrbit (71 / 500) (503647 / 25000) (2014589 / 100000)
      (286071 / 100000) (35759 / 12500) (37 / 25000) (149 / 100000)
      (423 / 100000) (427 / 100000) (652481 / 20000) (1631441 / 50000) :=
  mk_ricker35PtOrbit
    (ricker35_exp_iv_pos 12 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_neg 27 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 13 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num)

/-- Tight rational enclosure `ricker35K7 ∈ Set.Ioo (1427 / 500) (143 / 50)`. -/
theorem ricker35K7_bounds : ricker35K7 ∈ Set.Ioo (1427 / 500 : ℝ) (143 / 50) := by
  have hc := ricker35C_order
  have hK7 := ricker35K7_spec
  have hlo : (1427 / 500 : ℝ) < (rickerMap (7 / 2))^[3] (1427 / 500) := by
    have hm := f3_mem_of_ricker35PtOrbit ptOrbit_2854 (by norm_num) (by norm_num)
    linarith [hm.1]
  have hhi : (rickerMap (7 / 2))^[3] (143 / 50) < 143 / 50 := by
    have hm := f3_mem_of_ricker35PtOrbit ptOrbit_286 (by norm_num) (by norm_num)
    linarith [hm.2]
  constructor
  · by_contra hle
    have hle' : ricker35K7 ≤ 1427 / 500 := not_lt.mp hle
    have hge := strictAntiOn_ricker35Cube_Ici_c7.antitoneOn
      (Set.mem_Ici.mpr hK7.1.1.le) (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.2.2.2.2])) hle'
    linarith [hK7.2.eq]
  · by_contra hle
    have hge' : 143 / 50 ≤ ricker35K7 := not_lt.mp hle
    have hge := strictAntiOn_ricker35Cube_Ici_c7.antitoneOn
      (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.2.2.2.2])) (Set.mem_Ici.mpr hK7.1.1.le) hge'
    linarith [hK7.2.eq]

/-- Tight rational enclosure `ricker35K3 ∈ Set.Ioo (141 / 1000) (71 / 500)`. -/
theorem ricker35K3_bounds : ricker35K3 ∈ Set.Ioo (141 / 1000 : ℝ) (71 / 500) := by
  have hc6 := ricker35C6_spec
  have hK3 := ricker35K3_spec
  have hc3_lt : ricker35C3 < 141 / 1000 := by
    have hf141 : ricker35C6 < rickerMap (7 / 2) (141 / 1000) := by
      have hp := ptOrbit_141
      rw [ricker35PtOrbit_def] at hp
      linarith [hp.2.1.1, hc6.1.2]
    by_contra hle
    have hmono := strictMonoOn_ricker35.monotoneOn
      (Set.mem_Iic.mpr (by norm_num)) (Set.mem_Iic.mpr ricker35C3_spec.1.2.le)
      (by linarith : (141 / 1000 : ℝ) ≤ ricker35C3)
    rw [ricker35C3_spec.2] at hmono
    linarith
  have hlo : (141 / 1000 : ℝ) < (rickerMap (7 / 2))^[3] (141 / 1000) := by
    have hm := f3_mem_of_ricker35PtOrbit ptOrbit_141 (by norm_num) (by norm_num)
    linarith [hm.1]
  have hhi : (rickerMap (7 / 2))^[3] (71 / 500) < 71 / 500 := by
    have hm := f3_mem_of_ricker35PtOrbit ptOrbit_142 (by norm_num) (by norm_num)
    linarith [hm.2]
  constructor
  · by_contra hle
    have hge := strictAntiOn_ricker35Cube_Icc_c3_c4.antitoneOn
      ⟨hK3.1.1.le, hK3.1.2.le⟩ ⟨hc3_lt.le, by norm_num⟩ (not_lt.mp hle)
    linarith [hK3.2.eq]
  · by_contra hle
    have hge := strictAntiOn_ricker35Cube_Icc_c3_c4.antitoneOn
      ⟨by linarith, by norm_num⟩ ⟨hK3.1.1.le, hK3.1.2.le⟩ (not_lt.mp hle)
    linarith [hK3.2.eq]

private lemma isFixedPt_ricker35_of_cube {x : ℝ}
    (hx : Function.IsFixedPt (rickerMap (7 / 2))^[3] x) :
    Function.IsFixedPt (rickerMap (7 / 2))^[3] (rickerMap (7 / 2) x) := by
  change (rickerMap (7 / 2))^[3] (rickerMap (7 / 2) x) = rickerMap (7 / 2) x
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx.eq]

/-- Period-3 relation $f_{7/2}(K_7) = K_1$. -/
theorem ricker35_K7_eq_K1 : rickerMap (7 / 2) ricker35K7 = ricker35K1 := by
  have hc := ricker35C_order
  have hK7 := ricker35K7_spec
  have hK7b := ricker35K7_bounds
  have hK1 := ricker35K1_spec
  have hfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] (rickerMap (7 / 2) ricker35K7) :=
    isFixedPt_ricker35_of_cube hK7.2
  have hpos : 0 < rickerMap (7 / 2) ricker35K7 :=
    rickerMap_pos (7 / 2) (by linarith [hK7b.1])
  have hlt_c2 : rickerMap (7 / 2) ricker35K7 < ricker35C2 := ricker35_lt_c2_of_gt_c7 hK7.1.1
  have hgt_c1 : ricker35C1 < rickerMap (7 / 2) ricker35K7 := by
    by_contra hle
    have := ricker35Cube_gt_of_Ioc_0_c1 hpos (not_lt.mp hle)
    linarith [hfix.eq]
  exact fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Icc_c1_c2
    ⟨hgt_c1.le, hlt_c2.le⟩ ⟨hK1.1.1.le, hK1.1.2.le⟩ hfix hK1.2

/-- Period-3 relation $f_{7/2}(K_3) = K_7$. -/
theorem ricker35_K3_eq_K7 : rickerMap (7 / 2) ricker35K3 = ricker35K7 := by
  have hc := ricker35C_order
  have hK3 := ricker35K3_spec
  have hK3b := ricker35K3_bounds
  have hK7 := ricker35K7_spec
  have hfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] (rickerMap (7 / 2) ricker35K3) :=
    isFixedPt_ricker35_of_cube hK3.2
  have hgt_c7 : ricker35C7 < rickerMap (7 / 2) ricker35K3 := by
    have hmono := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by norm_num))
      (Set.mem_Iic.mpr hK3.1.2.le) hK3b.1
    have hp := ptOrbit_141
    rw [ricker35PtOrbit_def] at hp
    linarith [hp.2.1.1, hc.2.2.2.2.2.2.2.2]
  exact fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Ici_c7
    (Set.mem_Ici.mpr hgt_c7.le) (Set.mem_Ici.mpr hK7.1.1.le) hfix hK7.2

/-- Period-3 relation $f_{7/2}(K_1) = K_3$. -/
theorem ricker35_K1_eq_K3 : rickerMap (7 / 2) ricker35K1 = ricker35K3 := by
  have h := ricker35K3_spec.2.eq
  have h3 : (rickerMap (7 / 2))^[3] ricker35K3 =
      rickerMap (7 / 2) (rickerMap (7 / 2) (rickerMap (7 / 2) ricker35K3)) := rfl
  rw [h3, ricker35_K3_eq_K7, ricker35_K7_eq_K1] at h
  exact h

/-- Rational enclosure `ricker35K1 ∈ Set.Ioo (4 / 1000) (5 / 1000)`. -/
theorem ricker35K1_bounds : ricker35K1 ∈ Set.Ioo (4 / 1000 : ℝ) (5 / 1000) := by
  have hK7b := ricker35K7_bounds
  rw [← ricker35_K7_eq_K1]
  have hlo := strictAntiOn_ricker35 (Set.mem_Ici.mpr (by linarith [hK7b.1]))
    (Set.mem_Ici.mpr (by norm_num)) hK7b.2
  have hhi := strictAntiOn_ricker35 (Set.mem_Ici.mpr (by norm_num))
    (Set.mem_Ici.mpr (by linarith [hK7b.1])) hK7b.1
  have hp286 := ptOrbit_286
  have hp2854 := ptOrbit_2854
  rw [ricker35PtOrbit_def] at hp286 hp2854
  exact ⟨by linarith [hp286.2.1.1], by linarith [hp2854.2.1.2]⟩

/-! ### 4. Increasing-Branch Fixed Points $K_6, K_2, K_4$ and Uniqueness -/

private lemma ptOrbit_9_4 :
    Ricker35PtOrbit (9 / 4) (629 / 50000) (1259 / 100000)
      (283 / 10000) (2833 / 100000) (2998941 / 100000) (2999259 / 100000)
      (8487 / 10000) (8497 / 10000) (169223 / 100000) (169817 / 100000) :=
  mk_ricker35PtOrbit
    (ricker35_exp_iv_neg 18 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 13 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 2 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num)

private lemma ptOrbit_241 :
    Ricker35PtOrbit (241 / 100) (71 / 10000) (9 / 1250)
      (171 / 10000) (87 / 5000) (77897 / 2500) (311917 / 10000)
      (333 / 625) (1357 / 2500) (2477 / 500) (10261 / 2000) :=
  mk_ricker35PtOrbit
    (ricker35_exp_iv_neg 20 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 13 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (ricker35_exp_iv_pos 6 (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num)

private lemma ricker35Cube_9_4_lt_c6 : (rickerMap (7 / 2))^[3] (9 / 4) < ricker35C6 := by
  have hm := f3_mem_of_ricker35PtOrbit ptOrbit_9_4 (by norm_num) (by norm_num)
  linarith [hm.2, ricker35C6_spec.1.1]

private lemma ricker35Cube_241_gt_c7 : ricker35C7 < (rickerMap (7 / 2))^[3] (241 / 100) := by
  have hm := f3_mem_of_ricker35PtOrbit ptOrbit_241 (by norm_num) (by norm_num)
  linarith [hm.1, ricker35C7_spec.1.2]

private lemma strictMonoOn_sub_9_4_241 :
    StrictMonoOn (fun x : ℝ ↦ (rickerMap (7 / 2))^[3] x - x) (Set.Icc (9 / 4 : ℝ) (241 / 100)) := by
  refine strictMonoOn_ricker35Cube_sub_of_deriv_gt_one fun x hx ↦ ?_
  have hd := ricker35Cube_deriv_ge_case3
    (d0₁ := -47 / 500) (d0₂ := -6 / 125)
    (d1₁ := 5403 / 200) (d1₂ := 1173 / 40)
    (d2₁ := -1266 / 125) (d2₂ := -1463 / 1000)
    (d21₁ := -74251 / 250) (d21₂ := -19761 / 500) (c := 3 / 2)
    ptOrbit_9_4 ptOrbit_241
    (by norm_num [ricker35BoxIcc_iff, ricker35Prod3Lo_iff]) x hx
  linarith

private lemma ricker35_241_lt_c7 : (241 / 100 : ℝ) < ricker35C7 := by
  have hp := ptOrbit_241
  rw [ricker35PtOrbit_def] at hp
  have hc2 := ricker35C2_spec.1
  have hgt : ricker35C2 < rickerMap (7 / 2) (241 / 100) := by linarith [hp.2.1.1, hc2.2]
  by_contra hle
  have hc := ricker35C_order
  have hanti := strictAntiOn_ricker35.antitoneOn
    (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1]))
    (Set.mem_Ici.mpr (by norm_num)) (not_lt.mp hle)
  rw [ricker35C7_spec.2] at hanti
  linarith

/-- Existence of the fixed point $K_6 \in (9 / 4, 241 / 100)$ of $(f_{7/2})^3$. -/
lemma exists_ricker35K6 :
    ∃ K ∈ Set.Ioo (9 / 4 : ℝ) (241 / 100), Function.IsFixedPt (rickerMap (7 / 2))^[3] K := by
  have hc6 := ricker35C6_spec.1
  have hlo : (rickerMap (7 / 2))^[3] (9 / 4) - 9 / 4 < 0 := by
    linarith [ricker35Cube_9_4_lt_c6, hc6.2]
  have hhi : 0 < (rickerMap (7 / 2))^[3] (241 / 100) - 241 / 100 := by
    linarith [ricker35Cube_241_gt_c7, ricker35_241_lt_c7]
  have hcont : Continuous (fun x : ℝ ↦ (rickerMap (7 / 2))^[3] x - x) :=
    continuous_ricker35Cube.sub continuous_id
  obtain ⟨K, hKIcc, hK0⟩ := intermediate_value_Icc (by norm_num : (9 / 4 : ℝ) ≤ 241 / 100)
    hcont.continuousOn ⟨hlo.le, hhi.le⟩
  have hKfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] K := sub_eq_zero.mp hK0
  refine ⟨K, ⟨lt_of_le_of_ne hKIcc.1 ?_, lt_of_le_of_ne hKIcc.2 ?_⟩, hKfix⟩
  · rintro rfl; linarith [hKfix.eq]
  · rintro rfl; linarith [hKfix.eq]

/-- Sixth positive fixed point $K_6 \in (9 / 4, 241 / 100) \subset (c_6, c_7)$ of
$(f_{7/2})^3$. -/
noncomputable def ricker35K6 : ℝ := Classical.choose exists_ricker35K6

/-- Definitional unfolding of `ricker35K6`. -/
lemma ricker35K6_def : ricker35K6 = Classical.choose exists_ricker35K6 := by rfl

/-- Tight rational enclosure and fixed-point property for `ricker35K6`. -/
theorem ricker35K6_bounds :
    ricker35K6 ∈ Set.Ioo (9 / 4 : ℝ) (241 / 100) ∧
    Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K6 :=
  Classical.choose_spec exists_ricker35K6

/-- Enclosure $K_6 \in (c_6, c_7)$ and fixed-point property. -/
theorem ricker35K6_spec :
    ricker35K6 ∈ Set.Ioo ricker35C6 ricker35C7 ∧
    Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K6 := by
  have h6 := ricker35K6_bounds
  exact ⟨⟨by linarith [h6.1.1, ricker35C6_spec.1.2], lt_trans h6.1.2 ricker35_241_lt_c7⟩, h6.2⟩

/-- Uniqueness of `ricker35K6` among all fixed points of $(f_{7/2})^3$ in $[c_6, c_7]$. -/
lemma eq_ricker35K6_of_mem_Icc_c6_c7 {x : ℝ} (hx : x ∈ Set.Icc ricker35C6 ricker35C7)
    (hfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] x) : x = ricker35K6 := by
  have hc6 := ricker35C6_spec.1
  have h241 := ricker35_241_lt_c7
  have hx_ge : 9 / 4 ≤ x := by
    by_contra hlt
    have hle := strictMonoOn_ricker35Cube_Icc_c6_c7.monotoneOn hx
      ⟨by linarith [hc6.2], by linarith⟩ (not_le.mp hlt).le
    linarith [ricker35Cube_9_4_lt_c6, hfix.eq, hx.1]
  have hx_le : x ≤ 241 / 100 := by
    by_contra hgt
    have hge := strictMonoOn_ricker35Cube_Icc_c6_c7.monotoneOn
      ⟨by linarith [hc6.2], h241.le⟩ hx (not_le.mp hgt).le
    linarith [ricker35Cube_241_gt_c7, hfix.eq, hx.2]
  have hK6 := ricker35K6_bounds
  rcases lt_trichotomy x ricker35K6 with hlt | rfl | hgt
  · have := strictMonoOn_sub_9_4_241 ⟨hx_ge, hx_le⟩ ⟨hK6.1.1.le, hK6.1.2.le⟩ hlt
    linarith [hfix.eq, hK6.2.eq]
  · rfl
  · have := strictMonoOn_sub_9_4_241 ⟨hK6.1.1.le, hK6.1.2.le⟩ ⟨hx_ge, hx_le⟩ hgt
    linarith [hfix.eq, hK6.2.eq]

/-- Second positive fixed point $K_2 = f_{7/2}(K_6) \in (c_2, c_3)$ of $(f_{7/2})^3$. -/
noncomputable def ricker35K2 : ℝ := rickerMap (7 / 2) ricker35K6

/-- Definitional unfolding of `ricker35K2`. -/
lemma ricker35K2_def : ricker35K2 = rickerMap (7 / 2) ricker35K6 := by rfl

/-- Fourth positive fixed point $K_4 = f_{7/2}(K_2) \in (2 / 7, c_5)$ of $(f_{7/2})^3$. -/
noncomputable def ricker35K4 : ℝ := rickerMap (7 / 2) ricker35K2

/-- Definitional unfolding of `ricker35K4`. -/
lemma ricker35K4_def : ricker35K4 = rickerMap (7 / 2) ricker35K2 := by rfl

/-- Period-3 relation $f_{7/2}(K_6) = K_2$. -/
lemma ricker35_K6_eq_K2 : rickerMap (7 / 2) ricker35K6 = ricker35K2 := by rfl

/-- Period-3 relation $f_{7/2}(K_2) = K_4$. -/
lemma ricker35_K2_eq_K4 : rickerMap (7 / 2) ricker35K2 = ricker35K4 := by rfl

/-- Period-3 relation $f_{7/2}(K_4) = K_6$. -/
theorem ricker35_K4_eq_K6 : rickerMap (7 / 2) ricker35K4 = ricker35K6 := by
  rw [ricker35K4_def, ricker35K2_def]
  exact ricker35K6_spec.2.eq

/-- Enclosure $K_2 \in (c_2, c_3)$ and fixed-point property. -/
theorem ricker35K2_spec :
    ricker35K2 ∈ Set.Ioo ricker35C2 ricker35C3 ∧
    Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K2 := by
  have hc := ricker35C_order
  have hK6 := ricker35K6_spec
  have hfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K2 :=
    isFixedPt_ricker35_of_cube hK6.2
  have hc6_ge : 2 / 7 ≤ ricker35C6 := by
    linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]
  have hgt_c2 : ricker35C2 < ricker35K2 := by
    have h := strictAntiOn_ricker35 (Set.mem_Ici.mpr (by linarith [hK6.1.1]))
      (Set.mem_Ici.mpr (by linarith [hc.2.2.2.2.2.2.2.1])) hK6.1.2
    rwa [ricker35C7_spec.2] at h
  have hlt_c4 : ricker35K2 < 2 / 7 := by
    have h := strictAntiOn_ricker35 (Set.mem_Ici.mpr hc6_ge)
      (Set.mem_Ici.mpr (by linarith [hK6.1.1])) hK6.1.1
    rwa [ricker35C6_spec.2] at h
  have hlt_c3 : ricker35K2 < ricker35C3 := by
    by_contra hge
    have hK3 := ricker35K3_spec
    have heq : ricker35K2 = ricker35K3 :=
      fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Icc_c3_c4
        ⟨not_lt.mp hge, hlt_c4.le⟩ ⟨hK3.1.1.le, hK3.1.2.le⟩ hfix hK3.2
    have hK6_eq : ricker35K6 = ricker35K1 := by
      rw [← ricker35_K4_eq_K6, ricker35K4_def, heq, ricker35_K3_eq_K7, ricker35_K7_eq_K1]
    linarith [hK6.1.1, ricker35K1_spec.1.2, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]
  exact ⟨⟨hgt_c2, hlt_c3⟩, hfix⟩

/-- Enclosure $K_4 \in (2 / 7, c_5)$ and fixed-point property. -/
theorem ricker35K4_spec :
    ricker35K4 ∈ Set.Ioo (2 / 7) ricker35C5 ∧
    Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K4 := by
  have hc := ricker35C_order
  have hK2 := ricker35K2_spec
  have hfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] ricker35K4 :=
    isFixedPt_ricker35_of_cube hK2.2
  have hgt_c4 : 2 / 7 < ricker35K4 := by
    have h := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hc.2.2.1, hc.2.2.2.1]))
      (Set.mem_Iic.mpr (by linarith [hK2.1.2, hc.2.2.2.1])) hK2.1.1
    rwa [ricker35C2_spec.2] at h
  have hlt_c6 : ricker35K4 < ricker35C6 := by
    have h := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hK2.1.2, hc.2.2.2.1]))
      (Set.mem_Iic.mpr hc.2.2.2.1.le) hK2.1.2
    rwa [ricker35C3_spec.2] at h
  have hlt_c5 : ricker35K4 < ricker35C5 := by
    by_contra hge
    have hfix1 : Function.IsFixedPt (rickerMap (7 / 2))^[3] (1 : ℝ) := by
      change (rickerMap (7 / 2))^[3] 1 = 1
      simp [Function.iterate_succ_apply']
    have heq : ricker35K4 = 1 :=
      fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Icc_c5_c6
        ⟨not_lt.mp hge, hlt_c6.le⟩ ⟨hc.2.2.2.2.2.1.le, hc.2.2.2.2.2.2.1.le⟩ hfix hfix1
    have hK6_eq : ricker35K6 = 1 := by
      rw [← ricker35_K4_eq_K6, heq, rickerMap_one]
    linarith [ricker35K6_spec.1.1, hc.2.2.2.2.2.2.1]
  exact ⟨⟨hgt_c4, hlt_c5⟩, hfix⟩

private lemma eq_ricker35K4_of_mem_Icc_c4_c5 {x : ℝ} (hx : x ∈ Set.Icc (2 / 7) ricker35C5)
    (hfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] x) : x = ricker35K4 := by
  have hc := ricker35C_order
  have hx_gt : 2 / 7 < x :=
    lt_of_le_of_ne hx.1 (by rintro rfl; linarith [ricker35Cube_c4_lt, hfix.eq])
  have hx_lt : x < ricker35C5 := lt_of_le_of_ne hx.2 fun heq ↦ by
    subst heq
    have hpeak := ricker35_two_div_seven_gt_three
    linarith [ricker35Cube_c5_eq, hfix.eq, hc.2.2.2.2.2.1]
  have hfx_gt : ricker35C6 < rickerMap (7 / 2) x := by
    have h := strictAntiOn_ricker35 (Set.mem_Ici.mpr hx.1)
      (Set.mem_Ici.mpr hc.2.2.2.2.1.le) hx_lt
    rwa [ricker35C5_spec.2] at h
  have hfx_fix : Function.IsFixedPt (rickerMap (7 / 2))^[3] (rickerMap (7 / 2) x) :=
    isFixedPt_ricker35_of_cube hfix
  have hfx_le_c7 : rickerMap (7 / 2) x ≤ ricker35C7 := by
    by_contra hgt
    have hK7 := ricker35K7_spec
    have heq : rickerMap (7 / 2) x = ricker35K7 :=
      fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Ici_c7
        (Set.mem_Ici.mpr (not_le.mp hgt).le) (Set.mem_Ici.mpr hK7.1.1.le) hfx_fix hK7.2
    have hx_eq : x = ricker35K3 := by
      have h3 := hfix.eq.symm
      change x = rickerMap (7 / 2) (rickerMap (7 / 2) (rickerMap (7 / 2) x)) at h3
      rw [heq, ricker35_K7_eq_K1, ricker35_K1_eq_K3] at h3
      exact h3
    linarith [ricker35K3_spec.1.2, hx_gt]
  have hfx_eq : rickerMap (7 / 2) x = ricker35K6 :=
    eq_ricker35K6_of_mem_Icc_c6_c7 ⟨hfx_gt.le, hfx_le_c7⟩ hfx_fix
  have h3 := hfix.eq.symm
  change x = rickerMap (7 / 2) (rickerMap (7 / 2) (rickerMap (7 / 2) x)) at h3
  rw [hfx_eq, ricker35_K6_eq_K2, ricker35_K2_eq_K4] at h3
  exact h3

private lemma eq_ricker35K2_of_mem_Icc_c2_c3 {x : ℝ} (hx : x ∈ Set.Icc ricker35C2 ricker35C3)
    (hfix : Function.IsFixedPt (rickerMap (7 / 2))^[3] x) : x = ricker35K2 := by
  have hc := ricker35C_order
  have hx_gt : ricker35C2 < x := lt_of_le_of_ne hx.1 fun heq ↦ by
    subst heq; linarith [ricker35Cube_c2_lt, hfix.eq]
  have hx_lt : x < ricker35C3 := lt_of_le_of_ne hx.2 fun heq ↦ by
    subst heq
    have hpeak := ricker35_two_div_seven_gt_three
    linarith [ricker35Cube_c3_eq, hfix.eq, hc.2.2.2.1]
  have hfx_gt : 2 / 7 < rickerMap (7 / 2) x := by
    have h := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hc.2.2.1, hc.2.2.2.1]))
      (Set.mem_Iic.mpr (by linarith [hc.2.2.2.1])) hx_gt
    rwa [ricker35C2_spec.2] at h
  have hfx_lt : rickerMap (7 / 2) x < ricker35C6 := by
    have h := strictMonoOn_ricker35 (Set.mem_Iic.mpr (by linarith [hc.2.2.2.1]))
      (Set.mem_Iic.mpr hc.2.2.2.1.le) hx_lt
    rwa [ricker35C3_spec.2] at h
  have hfx_fix : Function.IsFixedPt (rickerMap (7 / 2))^[3] (rickerMap (7 / 2) x) :=
    isFixedPt_ricker35_of_cube hfix
  have hfx_le_c5 : rickerMap (7 / 2) x ≤ ricker35C5 := by
    by_contra hgt
    have hfix1 : Function.IsFixedPt (rickerMap (7 / 2))^[3] (1 : ℝ) := by
      change (rickerMap (7 / 2))^[3] 1 = 1
      simp [Function.iterate_succ_apply']
    have heq : rickerMap (7 / 2) x = 1 :=
      fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Icc_c5_c6
        ⟨(not_le.mp hgt).le, hfx_lt.le⟩ ⟨hc.2.2.2.2.2.1.le, hc.2.2.2.2.2.2.1.le⟩ hfx_fix hfix1
    have hx_eq : x = 1 := by
      have h3 := hfix.eq.symm
      change x = rickerMap (7 / 2) (rickerMap (7 / 2) (rickerMap (7 / 2) x)) at h3
      rw [heq, rickerMap_one, rickerMap_one] at h3
      exact h3
    linarith [hx_lt, hc.2.2.2.1]
  have hfx_eq : rickerMap (7 / 2) x = ricker35K4 :=
    eq_ricker35K4_of_mem_Icc_c4_c5 ⟨hfx_gt.le, hfx_le_c5⟩ hfx_fix
  have h3 := hfix.eq.symm
  change x = rickerMap (7 / 2) (rickerMap (7 / 2) (rickerMap (7 / 2) x)) at h3
  rw [hfx_eq, ricker35_K4_eq_K6, ricker35_K6_eq_K2] at h3
  exact h3

/-! ### 5. Complete Fixed-Point Characterization and Strict Alternating Signs -/

/-- Strict interlacing of the seven critical points and seven positive fixed points of
$(f_{7/2})^3$. -/
theorem ricker35K_order :
    0 < ricker35K1 ∧ ricker35K1 < ricker35K2 ∧ ricker35K2 < ricker35K3 ∧
    ricker35K3 < ricker35K4 ∧ ricker35K4 < 1 ∧ 1 < ricker35K6 ∧ ricker35K6 < ricker35K7 := by
  have hc := ricker35C_order
  have h1 := ricker35K1_spec.1
  have h2 := ricker35K2_spec.1
  have h3 := ricker35K3_spec.1
  have h4 := ricker35K4_spec.1
  have h6 := ricker35K6_spec.1
  have h7 := ricker35K7_spec.1
  exact ⟨lt_trans hc.1 h1.1, lt_trans h1.2 h2.1, lt_trans h2.2 h3.1, lt_trans h3.2 h4.1,
    lt_trans h4.2 hc.2.2.2.2.2.1, lt_trans hc.2.2.2.2.2.2.1 h6.1, lt_trans h6.2 h7.1⟩

/-- Complete classification of positive fixed points of `(rickerMap (7 / 2))^[3]`: the seven
equilibria $0 < K_1 < K_2 < K_3 < K_4 < 1 < K_6 < K_7$ are the only fixed points on
$(0, \infty)$. -/
theorem isFixedPt_ricker35Cube_iff {x : ℝ} (hx : 0 < x) :
    Function.IsFixedPt (rickerMap (7 / 2))^[3] x ↔
      x = ricker35K1 ∨ x = ricker35K2 ∨ x = ricker35K3 ∨ x = ricker35K4 ∨
      x = 1 ∨ x = ricker35K6 ∨ x = ricker35K7 := by
  constructor
  · intro hfix
    have hc := ricker35C_order
    by_cases h1 : x ≤ ricker35C1
    · exfalso; linarith [ricker35Cube_gt_of_Ioc_0_c1 hx h1, hfix.eq]
    by_cases h2 : x ≤ ricker35C2
    · left
      exact fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Icc_c1_c2
        ⟨(not_le.mp h1).le, h2⟩ ⟨ricker35K1_spec.1.1.le, ricker35K1_spec.1.2.le⟩
        hfix ricker35K1_spec.2
    by_cases h3 : x ≤ ricker35C3
    · right; left
      exact eq_ricker35K2_of_mem_Icc_c2_c3 ⟨(not_le.mp h2).le, h3⟩ hfix
    by_cases h4 : x ≤ 2 / 7
    · right; right; left
      exact fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Icc_c3_c4
        ⟨(not_le.mp h3).le, h4⟩ ⟨ricker35K3_spec.1.1.le, ricker35K3_spec.1.2.le⟩
        hfix ricker35K3_spec.2
    by_cases h5 : x ≤ ricker35C5
    · right; right; right; left
      exact eq_ricker35K4_of_mem_Icc_c4_c5 ⟨(not_le.mp h4).le, h5⟩ hfix
    by_cases h6 : x ≤ ricker35C6
    · right; right; right; right; left
      have hfix1 : Function.IsFixedPt (rickerMap (7 / 2))^[3] (1 : ℝ) := by
        change (rickerMap (7 / 2))^[3] 1 = 1
        simp [Function.iterate_succ_apply']
      exact fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Icc_c5_c6
        ⟨(not_le.mp h5).le, h6⟩ ⟨hc.2.2.2.2.2.1.le, hc.2.2.2.2.2.2.1.le⟩ hfix hfix1
    by_cases h7 : x ≤ ricker35C7
    · right; right; right; right; right; left
      exact eq_ricker35K6_of_mem_Icc_c6_c7 ⟨(not_le.mp h6).le, h7⟩ hfix
    · right; right; right; right; right; right
      exact fixedPt_eq_of_strictAntiOn strictAntiOn_ricker35Cube_Ici_c7
        (Set.mem_Ici.mpr (not_le.mp h7).le) (Set.mem_Ici.mpr ricker35K7_spec.1.1.le)
        hfix ricker35K7_spec.2
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ricker35K1_spec.2
    · exact ricker35K2_spec.2
    · exact ricker35K3_spec.2
    · exact ricker35K4_spec.2
    · change (rickerMap (7 / 2))^[3] 1 = 1; simp [Function.iterate_succ_apply']
    · exact ricker35K6_spec.2
    · exact ricker35K7_spec.2

private lemma ricker35Cube_gt_of_no_fixedPt_Ioo {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hgt₀ : x₀ < (rickerMap (7 / 2))^[3] x₀)
    (hno : ∀ x ∈ Set.Ioo a b, ¬ Function.IsFixedPt (rickerMap (7 / 2))^[3] x) :
    ∀ x ∈ Set.Ioo a b, x < (rickerMap (7 / 2))^[3] x := fun x hx ↦ by
  by_contra hle
  have hle' : (rickerMap (7 / 2))^[3] x ≤ x := not_lt.mp hle
  have hcont : Continuous (fun t : ℝ ↦ (rickerMap (7 / 2))^[3] t - t) :=
    continuous_ricker35Cube.sub continuous_id
  have hmem : (0 : ℝ) ∈ Set.Icc ((rickerMap (7 / 2))^[3] x - x)
      ((rickerMap (7 / 2))^[3] x₀ - x₀) := ⟨by linarith, by linarith⟩
  rcases le_total x x₀ with hxx₀ | hx₀x
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxx₀ hcont.continuousOn hmem
    exact hno z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ (sub_eq_zero.mp hz0)
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx₀x hcont.continuousOn hmem
    exact hno z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ (sub_eq_zero.mp hz0)

private lemma ricker35Cube_lt_of_no_fixedPt_Ioo {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hlt₀ : (rickerMap (7 / 2))^[3] x₀ < x₀)
    (hno : ∀ x ∈ Set.Ioo a b, ¬ Function.IsFixedPt (rickerMap (7 / 2))^[3] x) :
    ∀ x ∈ Set.Ioo a b, (rickerMap (7 / 2))^[3] x < x := fun x hx ↦ by
  by_contra hge
  have hge' : x ≤ (rickerMap (7 / 2))^[3] x := not_lt.mp hge
  have hcont : Continuous (fun t : ℝ ↦ (rickerMap (7 / 2))^[3] t - t) :=
    continuous_ricker35Cube.sub continuous_id
  have hmem : (0 : ℝ) ∈ Set.Icc ((rickerMap (7 / 2))^[3] x₀ - x₀)
      ((rickerMap (7 / 2))^[3] x - x) := ⟨by linarith, by linarith⟩
  rcases le_total x x₀ with hxx₀ | hx₀x
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxx₀ hcont.continuousOn hmem
    exact hno z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ (sub_eq_zero.mp hz0)
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx₀x hcont.continuousOn hmem
    exact hno z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ (sub_eq_zero.mp hz0)

/-- Strict inequality $x < (f_{7/2})^3(x)$ on $(0, K_1)$. -/
theorem ricker35Cube_gt_on_Ioo_0_K1 {x : ℝ} (hx : x ∈ Set.Ioo 0 ricker35K1) :
    x < (rickerMap (7 / 2))^[3] x := by
  have hc := ricker35C_order
  have hK := ricker35K_order
  have hpeak := ricker35_two_div_seven_gt_three
  refine ricker35Cube_gt_of_no_fixedPt_Ioo (x₀ := ricker35C1) ⟨hc.1, ricker35K1_spec.1.1⟩
    (by rw [ricker35Cube_c1_eq]; linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1]) ?_ x hx
  intro t ht hfix
  rw [isFixedPt_ricker35Cube_iff ht.1] at hfix
  rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [ht.2, hK.2.1, hK.2.2.1,
    hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2]

/-- Strict inequality $(f_{7/2})^3(x) < x$ on $(K_1, K_2)$. -/
theorem ricker35Cube_lt_on_Ioo_K1_K2 {x : ℝ} (hx : x ∈ Set.Ioo ricker35K1 ricker35K2) :
    (rickerMap (7 / 2))^[3] x < x := by
  have hK := ricker35K_order
  refine ricker35Cube_lt_of_no_fixedPt_Ioo (x₀ := ricker35C2)
    ⟨ricker35K1_spec.1.2, ricker35K2_spec.1.1⟩ ricker35Cube_c2_lt ?_ x hx
  intro t ht hfix
  rw [isFixedPt_ricker35Cube_iff (lt_trans hK.1 ht.1)] at hfix
  rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [ht.1, ht.2, hK.2.2.1,
    hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2]

/-- Strict inequality $x < (f_{7/2})^3(x)$ on $(K_2, K_3)$. -/
theorem ricker35Cube_gt_on_Ioo_K2_K3 {x : ℝ} (hx : x ∈ Set.Ioo ricker35K2 ricker35K3) :
    x < (rickerMap (7 / 2))^[3] x := by
  have hc := ricker35C_order
  have hK := ricker35K_order
  have hpeak := ricker35_two_div_seven_gt_three
  refine ricker35Cube_gt_of_no_fixedPt_Ioo (x₀ := ricker35C3)
    ⟨ricker35K2_spec.1.2, ricker35K3_spec.1.1⟩
    (by rw [ricker35Cube_c3_eq]; linarith [hc.2.2.2.1]) ?_ x hx
  intro t ht hfix
  rw [isFixedPt_ricker35Cube_iff (lt_trans (lt_trans hK.1 hK.2.1) ht.1)] at hfix
  rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [ht.1, ht.2, hK.2.1,
    hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2]

/-- Strict inequality $(f_{7/2})^3(x) < x$ on $(K_3, K_4)$. -/
theorem ricker35Cube_lt_on_Ioo_K3_K4 {x : ℝ} (hx : x ∈ Set.Ioo ricker35K3 ricker35K4) :
    (rickerMap (7 / 2))^[3] x < x := by
  have hK := ricker35K_order
  refine ricker35Cube_lt_of_no_fixedPt_Ioo (x₀ := 2 / 7)
    ⟨ricker35K3_spec.1.2, ricker35K4_spec.1.1⟩ ricker35Cube_c4_lt ?_ x hx
  intro t ht hfix
  rw [isFixedPt_ricker35Cube_iff (by linarith [ht.1, hK.1, hK.2.1, hK.2.2.1])] at hfix
  rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [ht.1, ht.2, hK.2.1,
    hK.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2]

/-- Strict inequality $x < (f_{7/2})^3(x)$ on $(K_4, 1)$. -/
theorem ricker35Cube_gt_on_Ioo_K4_one {x : ℝ} (hx : x ∈ Set.Ioo ricker35K4 1) :
    x < (rickerMap (7 / 2))^[3] x := by
  have hc := ricker35C_order
  have hK := ricker35K_order
  have hpeak := ricker35_two_div_seven_gt_three
  refine ricker35Cube_gt_of_no_fixedPt_Ioo (x₀ := ricker35C5)
    ⟨ricker35K4_spec.1.2, hc.2.2.2.2.2.1⟩
    (by rw [ricker35Cube_c5_eq]; linarith [hc.2.2.2.2.2.1]) ?_ x hx
  intro t ht hfix
  rw [isFixedPt_ricker35Cube_iff (by linarith [ht.1, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1])] at hfix
  rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [ht.1, ht.2, hK.2.1,
    hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2]

/-- Strict inequality $(f_{7/2})^3(x) < x$ on $(1, K_6)$. -/
theorem ricker35Cube_lt_on_Ioo_one_K6 {x : ℝ} (hx : x ∈ Set.Ioo 1 ricker35K6) :
    (rickerMap (7 / 2))^[3] x < x := by
  have hc := ricker35C_order
  have hK := ricker35K_order
  refine ricker35Cube_lt_of_no_fixedPt_Ioo (x₀ := ricker35C6)
    ⟨hc.2.2.2.2.2.2.1, ricker35K6_spec.1.1⟩ ricker35Cube_c6_lt ?_ x hx
  intro t ht hfix
  rw [isFixedPt_ricker35Cube_iff (by linarith [ht.1])] at hfix
  rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [ht.1, ht.2, hK.2.1,
    hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.2]

/-- Strict inequality $x < (f_{7/2})^3(x)$ on $(K_6, K_7)$. -/
theorem ricker35Cube_gt_on_Ioo_K6_K7 {x : ℝ} (hx : x ∈ Set.Ioo ricker35K6 ricker35K7) :
    x < (rickerMap (7 / 2))^[3] x := by
  have hc := ricker35C_order
  have hK := ricker35K_order
  have hpeak := ricker35_two_div_seven_gt_three
  refine ricker35Cube_gt_of_no_fixedPt_Ioo (x₀ := ricker35C7)
    ⟨ricker35K6_spec.1.2, ricker35K7_spec.1.1⟩
    (by rw [ricker35Cube_c7_eq]; linarith [hc.2.2.2.2.2.2.2.2]) ?_ x hx
  intro t ht hfix
  rw [isFixedPt_ricker35Cube_iff (by linarith [ht.1, hK.2.2.2.2.2.1])] at hfix
  rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [ht.1, ht.2, hK.2.1,
    hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1]

/-- Strict inequality $(f_{7/2})^3(x) < x$ on $(K_7, \infty)$. -/
theorem ricker35Cube_lt_on_Ioi_K7 {x : ℝ} (hx : ricker35K7 < x) :
    (rickerMap (7 / 2))^[3] x < x := by
  have hK7 := ricker35K7_spec
  have hanti := strictAntiOn_ricker35Cube_Ici_c7 (Set.mem_Ici.mpr hK7.1.1.le)
    (Set.mem_Ici.mpr (le_trans hK7.1.1.le hx.le)) hx
  linarith [hK7.2.eq]

end Papers.arxiv_2208_08980
