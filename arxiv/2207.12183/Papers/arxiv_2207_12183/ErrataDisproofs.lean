module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Sara Zal, "Comparison of
   solutions resulted from direct problems formulated as FRE", arXiv:2207.12183,
   https://arxiv.org/abs/2207.12183. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12183.ComparisonBounds
public import Papers.arxiv_2207_12183.PeaMelonExample

/-!
# Source Discrepancy Counterexamples for Direct FRE Solutions

This module formalizes concrete counterexamples on `unitInterval`, `SNorm`, `TNorm`, and `Matrix`
carriers documenting four discrepancies in `main.tex`
(`arXiv:2207.12183`).

## Main declarations

- `Papers.arxiv_2207_12183.diffMaxCol_xDDot_banana_ne_printed_val`: inequality in `unitInterval`
  between `diffMaxCol xDDot peaMelonMatrix 2` (`0.901`) and the printed value `0.974`.
- `Papers.arxiv_2207_12183.not_assoc_convexMaxDrastic`,
  `Papers.arxiv_2207_12183.not_isSNorm_literalConvexMinDrastic`,
  `Papers.arxiv_2207_12183.convexMaxDrasticAgg_ne_iterated_convexMaxDrastic`: failure of
  associativity of `convexMaxDrastic lam` at `(0.2, 0.3, 0.4)` for every $0 < \lambda < 1$, failure
  of `IsSNorm` for the literal $\max\{\min(a, b)\}$ formula at $(0, 1/2)$ for every $0 < \lambda$,
  and disagreement between the $3$-ary aggregation `convexMaxDrasticAgg` and both iterated binary
  applications at $\lambda = 1/2$.
- `Papers.arxiv_2207_12183.printedLambda`, `Papers.arxiv_2207_12183.printedLambda_def`,
  `Papers.arxiv_2207_12183.coe_printedLambda_of_lt`,
  `Papers.arxiv_2207_12183.printedLambda_eq_symm_interpWeight`,
  `Papers.arxiv_2207_12183.printedLambdaCol`, `Papers.arxiv_2207_12183.printedLambdaCol_def`,
  `Papers.arxiv_2207_12183.printedLambdaCol_apply`,
  `Papers.arxiv_2207_12183.printedLambdaCol_ne_diffMaxCol`: the printed ratio $(b - a)/(c - a)$,
  its symmetry identity $\sigma(\mathrm{interpWeight})$, and a `Fin 2 × Fin 1` counterexample where
  `printedLambdaCol` fails to recover `diffMaxCol`.
- `Papers.arxiv_2207_12183.interpWeightCol_xDot_pea_ne_melon`,
  `Papers.arxiv_2207_12183.not_exists_uniform_lam_peaMelon_xDot`,
  `Papers.arxiv_2207_12183.twoIndex_interpWeight_ne_fullCol`,
  `Papers.arxiv_2207_12183.theorem2_denom_zero_witness`: column-dependence of `interpWeightCol` on
  the pea–melon example, nonexistence of a single uniform parameter across all four columns for
  `xDot`, divergence between the 2-index interpolation weight and the full-column weight, and a
  concrete two-nonzero-entry witness with zero denominator $c - a = 0$.

## Source correspondence

All references refer to `main.tex` (`arXiv:2207.12183`):

- Section 3, $\ddot{b}_3$ (line 170):
  `Papers.arxiv_2207_12183.diffMaxCol_xDDot_banana_ne_printed_val`.
- Section 3, $S_{a,b}$ and Theorem 2 (lines 239, 247):
  `Papers.arxiv_2207_12183.not_assoc_convexMaxDrastic`,
  `Papers.arxiv_2207_12183.not_isSNorm_literalConvexMinDrastic`,
  `Papers.arxiv_2207_12183.convexMaxDrasticAgg_ne_iterated_convexMaxDrastic`.
- Section 3, $(*)$, $(**)$, and Theorem 2 (lines 238, 242, 248, 250):
  `Papers.arxiv_2207_12183.printedLambda`, `Papers.arxiv_2207_12183.printedLambda_def`,
  `Papers.arxiv_2207_12183.coe_printedLambda_of_lt`,
  `Papers.arxiv_2207_12183.printedLambda_eq_symm_interpWeight`,
  `Papers.arxiv_2207_12183.printedLambdaCol`, `Papers.arxiv_2207_12183.printedLambdaCol_def`,
  `Papers.arxiv_2207_12183.printedLambdaCol_apply`,
  `Papers.arxiv_2207_12183.printedLambdaCol_ne_diffMaxCol`.
- Section 3, $(*)$, $(**)$, and Theorem 2 scope (lines 236–250):
  `Papers.arxiv_2207_12183.interpWeightCol_xDot_pea_ne_melon`,
  `Papers.arxiv_2207_12183.not_exists_uniform_lam_peaMelon_xDot`,
  `Papers.arxiv_2207_12183.twoIndex_interpWeight_ne_fullCol`,
  `Papers.arxiv_2207_12183.theorem2_denom_zero_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12183

open unitInterval

section PrivateHelpers

private lemma coe_max_unit (u v : unitInterval) :
    ((max u v : unitInterval) : ℝ) = max (u : ℝ) (v : ℝ) := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, max_eq_right (Subtype.coe_le_coe.mpr huv)]
  · rw [max_eq_left hvu, max_eq_left (Subtype.coe_le_coe.mpr hvu)]

private lemma coe_min_unit (u v : unitInterval) :
    ((min u v : unitInterval) : ℝ) = min (u : ℝ) (v : ℝ) := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, min_eq_left (Subtype.coe_le_coe.mpr huv)]
  · rw [min_eq_right hvu, min_eq_right (Subtype.coe_le_coe.mpr hvu)]

private lemma fin2_sup_unit (f : Fin 2 → unitInterval) :
    Finset.univ.sup f = max (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i
    fin_cases i <;> simp
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]

private lemma fin3_sup_unit (f : Fin 3 → unitInterval) :
    Finset.univ.sup f = max (f 0) (max (f 1) (f 2)) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by
    ext i
    fin_cases i <;> simp
  rw [huniv, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]

private lemma coe_convexMaxDrastic_of_ne_zero (lam : unitInterval) {a b : unitInterval}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (convexMaxDrastic lam a b : ℝ) =
      (lam : ℝ) * max (a : ℝ) (b : ℝ) + (1 - (lam : ℝ)) := by
  classical
  have hmin : min a b ≠ 0 := mt unitInterval.min_eq_zero_iff.mp (not_or.mpr ⟨ha, hb⟩)
  rw [coe_convexMaxDrastic, SNorm.drastic_apply]
  simp only [hmin, ↓reduceIte, Set.Icc.coe_one, mul_one]

private lemma convexMaxDrastic_ne_zero_of_left {lam a b : unitInterval} (ha : a ≠ 0) :
    convexMaxDrastic lam a b ≠ 0 := by
  have hpos : (0 : unitInterval) < a := lt_of_le_of_ne nonneg' ha.symm
  exact (hpos.trans_le ((le_max_left a b).trans (max_le_convexMaxDrastic lam a b))).ne'

private lemma min_ne_zero_of_coe_pos {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) : min u v ≠ 0 :=
  mt unitInterval.min_eq_zero_iff.mp (not_or.mpr
    ⟨fun h ↦ hu.ne' (congrArg Subtype.val h), fun h ↦ hv.ne' (congrArg Subtype.val h)⟩)

private lemma coe_convexMaxDrasticAgg_min (lam : unitInterval) {n : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin 1) unitInterval) :
    (convexMaxDrasticAgg lam (fun i ↦ min (x i) (A i 0)) : ℝ) =
      (lam : ℝ) * (freMaxCol TNorm.godel x A 0 : ℝ) +
        (1 - (lam : ℝ)) * (freCol SNorm.drastic TNorm.godel x A 0 : ℝ) := by
  have h1 : snormFold SNorm.drastic Finset.univ (fun i ↦ min (x i) (A i 0)) =
      freCol SNorm.drastic TNorm.godel x A 0 := by
    rw [freCol_apply]
    exact snormFold_congr SNorm.drastic fun i _ ↦ (TNorm.godel_apply (x i) (A i 0)).symm
  have h2 : Finset.univ.sup (fun i ↦ min (x i) (A i 0)) = freMaxCol TNorm.godel x A 0 := by
    rw [freMaxCol_apply]
    exact Finset.sup_congr rfl fun i _ ↦ (TNorm.godel_apply (x i) (A i 0)).symm
  rw [coe_convexMaxDrasticAgg, h1, h2]

end PrivateHelpers

section ErratumOne

/-- The true Banana (`j = 2`) entry of `diffMaxCol xDDot peaMelonMatrix` is distinct from the
printed value `0.974`. -/
theorem diffMaxCol_xDDot_banana_ne_printed_val :
    diffMaxCol xDDot peaMelonMatrix 2 ≠ ⟨974 / 1000, by norm_num, by norm_num⟩ := by
  intro h
  exact diffMaxCol_xDDot_banana_ne_printed (congrArg Subtype.val h)

end ErratumOne

section ErratumTwoA

/-- For every interior parameter $0 < \lambda < 1$, `convexMaxDrastic lam` fails associativity at
$(0.2, 0.3, 0.4) \in [0, 1]^3$. -/
theorem not_assoc_convexMaxDrastic {lam : unitInterval} (hpos : 0 < lam) (hlt : lam < 1) :
    ∃ a b c : unitInterval,
      convexMaxDrastic lam (convexMaxDrastic lam a b) c ≠
        convexMaxDrastic lam a (convexMaxDrastic lam b c) := by
  let a : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
  let c : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
  refine ⟨a, b, c, ?_⟩
  have ha0 : a ≠ 0 := by norm_num [a, Subtype.ext_iff]
  have hb0 : b ≠ 0 := by norm_num [b, Subtype.ext_iff]
  have hc0 : c ≠ 0 := by norm_num [c, Subtype.ext_iff]
  have hab0 : convexMaxDrastic lam a b ≠ 0 := convexMaxDrastic_ne_zero_of_left ha0
  have hbc0 : convexMaxDrastic lam b c ≠ 0 := convexMaxDrastic_ne_zero_of_left hb0
  have hab_coe : (convexMaxDrastic lam a b : ℝ) = (lam : ℝ) * (3 / 10) + (1 - (lam : ℝ)) := by
    rw [coe_convexMaxDrastic_of_ne_zero lam ha0 hb0]
    norm_num [a, b, max_def]
  have hbc_coe : (convexMaxDrastic lam b c : ℝ) = (lam : ℝ) * (2 / 5) + (1 - (lam : ℝ)) := by
    rw [coe_convexMaxDrastic_of_ne_zero lam hb0 hc0]
    norm_num [b, c, max_def]
  have hlam0 : (0 : ℝ) < lam := hpos
  have hlam1 : (lam : ℝ) < 1 := hlt
  have h_ab_lt_bc : (convexMaxDrastic lam a b : ℝ) < (convexMaxDrastic lam b c : ℝ) := by
    linarith
  have h_c_lt_bc : (c : ℝ) < (convexMaxDrastic lam b c : ℝ) := by
    rw [show (c : ℝ) = 2 / 5 from rfl, hbc_coe]
    linarith
  have hmax_lt : max (convexMaxDrastic lam a b : ℝ) (c : ℝ) <
      max (a : ℝ) (convexMaxDrastic lam b c : ℝ) :=
    (max_lt h_ab_lt_bc h_c_lt_bc).trans_le (le_max_right _ _)
  have hlhs : (convexMaxDrastic lam (convexMaxDrastic lam a b) c : ℝ) =
      (lam : ℝ) * max (convexMaxDrastic lam a b : ℝ) (c : ℝ) + (1 - (lam : ℝ)) :=
    coe_convexMaxDrastic_of_ne_zero lam hab0 hc0
  have hrhs : (convexMaxDrastic lam a (convexMaxDrastic lam b c) : ℝ) =
      (lam : ℝ) * max (a : ℝ) (convexMaxDrastic lam b c : ℝ) + (1 - (lam : ℝ)) :=
    coe_convexMaxDrastic_of_ne_zero lam ha0 hbc0
  have hlt_val : (convexMaxDrastic lam (convexMaxDrastic lam a b) c : ℝ) <
      (convexMaxDrastic lam a (convexMaxDrastic lam b c) : ℝ) := by
    rw [hlhs, hrhs]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hmax_lt hlam0) (1 - (lam : ℝ))
  exact fun h ↦ hlt_val.ne (congrArg Subtype.val h)

/-- For every positive parameter $0 < \lambda$, the literal formula using $\min(a, b)$ in place of
$\max(a, b)$ violates left zero-neutrality at $(0, 1/2)$ and is therefore not a triangular conorm.
-/
theorem not_isSNorm_literalConvexMinDrastic {lam : unitInterval} (hpos : 0 < lam) :
    ¬ IsSNorm (fun a b ↦ Set.Icc.convexComb (SNorm.drastic a b) (min a b) lam) := by
  intro hsn
  have h0 := congrArg Subtype.val (hsn.2.2.2 halfUnitInterval)
  rw [Set.Icc.coe_convexComb, SNorm.drastic.zero_left, min_eq_left nonneg',
    Set.Icc.coe_zero, coe_halfUnitInterval] at h0
  have hlam : (0 : ℝ) < lam := hpos
  linarith

/-- For $\lambda = 1/2$ and $v = (0.2, 0.3, 0.4)$, the $3$-ary convex max-drastic aggregation
`convexMaxDrasticAgg` (`0.7`) differs from both the left-associated (`0.825`) and right-associated
(`0.85`) iterated binary applications of `convexMaxDrastic`. -/
theorem convexMaxDrasticAgg_ne_iterated_convexMaxDrastic :
    let v : Fin 3 → unitInterval :=
      ![⟨1 / 5, by norm_num, by norm_num⟩, ⟨3 / 10, by norm_num, by norm_num⟩,
        ⟨2 / 5, by norm_num, by norm_num⟩]
    convexMaxDrasticAgg halfUnitInterval v ≠
      convexMaxDrastic halfUnitInterval
        (convexMaxDrastic halfUnitInterval (v 0) (v 1)) (v 2) ∧
    convexMaxDrasticAgg halfUnitInterval v ≠
      convexMaxDrastic halfUnitInterval (v 0)
        (convexMaxDrastic halfUnitInterval (v 1) (v 2)) := by
  intro v
  have hv0 : v 0 ≠ 0 := by norm_num [v, Subtype.ext_iff]
  have hv1 : v 1 ≠ 0 := by norm_num [v, Subtype.ext_iff]
  have hv2 : v 2 ≠ 0 := by norm_num [v, Subtype.ext_iff]
  have h01_ne : convexMaxDrastic halfUnitInterval (v 0) (v 1) ≠ 0 :=
    convexMaxDrastic_ne_zero_of_left hv0
  have h12_ne : convexMaxDrastic halfUnitInterval (v 1) (v 2) ≠ 0 :=
    convexMaxDrastic_ne_zero_of_left hv1
  have hagg_fold : snormFold SNorm.drastic Finset.univ v = 1 :=
    snormFold_drastic_eq_one_of_two_ne_zero
      ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, by decide, hv0, hv1⟩
  have hagg : (convexMaxDrasticAgg halfUnitInterval v : ℝ) = 7 / 10 := by
    rw [coe_convexMaxDrasticAgg, fin3_sup_unit, coe_max_unit, coe_max_unit, hagg_fold,
      coe_halfUnitInterval, Set.Icc.coe_one]
    change (1 / 2 : ℝ) * max (1 / 5 : ℝ) (max (3 / 10 : ℝ) (2 / 5 : ℝ)) +
        (1 - 1 / 2) * 1 = 7 / 10
    norm_num [max_def]
  have h01 : (convexMaxDrastic halfUnitInterval (v 0) (v 1) : ℝ) = 13 / 20 := by
    rw [coe_convexMaxDrastic_of_ne_zero halfUnitInterval hv0 hv1, coe_halfUnitInterval]
    change (1 / 2 : ℝ) * max (1 / 5 : ℝ) (3 / 10 : ℝ) + (1 - 1 / 2) = 13 / 20
    norm_num [max_def]
  have h12 : (convexMaxDrastic halfUnitInterval (v 1) (v 2) : ℝ) = 7 / 10 := by
    rw [coe_convexMaxDrastic_of_ne_zero halfUnitInterval hv1 hv2, coe_halfUnitInterval]
    change (1 / 2 : ℝ) * max (3 / 10 : ℝ) (2 / 5 : ℝ) + (1 - 1 / 2) = 7 / 10
    norm_num [max_def]
  have hlhs : (convexMaxDrastic halfUnitInterval
      (convexMaxDrastic halfUnitInterval (v 0) (v 1)) (v 2) : ℝ) = 33 / 40 := by
    rw [coe_convexMaxDrastic_of_ne_zero halfUnitInterval h01_ne hv2, coe_halfUnitInterval, h01]
    change (1 / 2 : ℝ) * max (13 / 20 : ℝ) (2 / 5 : ℝ) + (1 - 1 / 2) = 33 / 40
    norm_num [max_def]
  have hrhs : (convexMaxDrastic halfUnitInterval (v 0)
      (convexMaxDrastic halfUnitInterval (v 1) (v 2)) : ℝ) = 17 / 20 := by
    rw [coe_convexMaxDrastic_of_ne_zero halfUnitInterval hv0 h12_ne, coe_halfUnitInterval, h12]
    change (1 / 2 : ℝ) * max (1 / 5 : ℝ) (7 / 10 : ℝ) + (1 - 1 / 2) = 17 / 20
    norm_num [max_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg Subtype.val h
    rw [hagg, hlhs] at hv
    norm_num at hv
  · have hv := congrArg Subtype.val h
    rw [hagg, hrhs] at hv
    norm_num at hv

end ErratumTwoA

section ErratumTwoB

/-- The printed interpolation ratio $\frac{b - a}{c - a} \in [0, 1]$ when $a \le b \le c$ and
$a < c$, defaulting to `0` otherwise. -/
noncomputable def printedLambda (a b c : unitInterval) : unitInterval := by
  classical
  exact if h : a ≤ b ∧ b ≤ c ∧ a < c then
    ⟨((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)),
      div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.2.le),
      div_le_one_of_le₀ (sub_le_sub_right (Subtype.coe_le_coe.mpr h.2.1) (a : ℝ))
        (sub_nonneg.mpr h.2.2.le)⟩
  else 0

/-- Definitional unfolding of `printedLambda`. -/
lemma printedLambda_def (a b c : unitInterval) :
    printedLambda a b c =
      (by classical
       exact if h : a ≤ b ∧ b ≤ c ∧ a < c then
         ⟨((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)),
           div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.2.le),
           div_le_one_of_le₀ (sub_le_sub_right (Subtype.coe_le_coe.mpr h.2.1) (a : ℝ))
             (sub_nonneg.mpr h.2.2.le)⟩
       else 0) := rfl

/-- Real-valued formula for `printedLambda a b c` when $a \le b \le c$ and $a < c$. -/
lemma coe_printedLambda_of_lt {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) :
    (printedLambda a b c : ℝ) = ((b : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) := by
  classical
  rw [printedLambda_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hab, hbc, hac⟩)

/-- When $a \le b \le c$ and $a < c$, `printedLambda a b c` equals `1 - interpWeight a b c`
(`σ (interpWeight a b c)`). -/
theorem printedLambda_eq_symm_interpWeight {a b c : unitInterval}
    (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) :
    printedLambda a b c = σ (interpWeight a b c) := by
  apply Subtype.ext
  rw [coe_printedLambda_of_lt hab hbc hac, coe_symm_eq, coe_interpWeight_of_lt hab hbc hac]
  have hne : (c : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr hac).ne'
  field_simp
  ring

/-- Columnwise printed interpolation ratio $\lambda_j = \frac{b_j - a_j}{c_j - a_j}$ formed from
`freMaxCol TNorm.godel`, `diffMaxCol`, and `freCol SNorm.drastic TNorm.godel`. -/
noncomputable def printedLambdaCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) : unitInterval :=
  printedLambda (freMaxCol TNorm.godel x A j) (diffMaxCol x A j)
    (freCol SNorm.drastic TNorm.godel x A j)

/-- Function-level definitional unfolding of `printedLambdaCol`. -/
lemma printedLambdaCol_def {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    printedLambdaCol x A = fun j ↦
      printedLambda (freMaxCol TNorm.godel x A j) (diffMaxCol x A j)
        (freCol SNorm.drastic TNorm.godel x A j) := rfl

/-- Pointwise evaluation of `printedLambdaCol`. -/
@[simp, grind =]
lemma printedLambdaCol_apply {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    printedLambdaCol x A j =
      printedLambda (freMaxCol TNorm.godel x A j) (diffMaxCol x A j)
        (freCol SNorm.drastic TNorm.godel x A j) := rfl

/-- Concrete `Fin 2 × Fin 1` witness (`x = [1/5, 1/5]`, `A = [[4/5], [4/5]]`) where both rows
have nonzero `min (x i) (A i 0)` and `freMaxCol TNorm.godel x A 0 < freCol SNorm.drastic
TNorm.godel x A 0`, yet `convexMaxDrasticAgg` with `printedLambdaCol x A 0` (`1/4`) evaluates to
`4/5 ≠ 2/5 = diffMaxCol x A 0`, whereas `interpWeightCol x A 0` (`3/4`) recovers `diffMaxCol`. -/
theorem printedLambdaCol_ne_diffMaxCol :
    let x : Fin 2 → unitInterval :=
      ![⟨1 / 5, by norm_num, by norm_num⟩, ⟨1 / 5, by norm_num, by norm_num⟩]
    let A : Matrix (Fin 2) (Fin 1) unitInterval :=
      Matrix.of fun _ _ ↦ ⟨4 / 5, by norm_num, by norm_num⟩
    (0 : Fin 2) ≠ 1 ∧ min (x 0) (A 0 0) ≠ 0 ∧ min (x 1) (A 1 0) ≠ 0 ∧
      freMaxCol TNorm.godel x A 0 < freCol SNorm.drastic TNorm.godel x A 0 ∧
      convexMaxDrasticAgg (printedLambdaCol x A 0) (fun i ↦ min (x i) (A i 0)) ≠
        diffMaxCol x A 0 ∧
      convexMaxDrasticAgg (interpWeightCol x A 0) (fun i ↦ min (x i) (A i 0)) =
        diffMaxCol x A 0 := by
  intro x A
  have hmin0 : min (x 0) (A 0 0) ≠ 0 := by
    refine min_ne_zero_of_coe_pos ?_ ?_ <;> norm_num [x, A]
  have hmin1 : min (x 1) (A 1 0) ≠ 0 := by
    refine min_ne_zero_of_coe_pos ?_ ?_ <;> norm_num [x, A]
  have htwo : ∃ i₁ i₂ : Fin 2, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ 0) ≠ 0 ∧ min (x i₂) (A i₂ 0) ≠ 0 :=
    ⟨0, 1, by decide, hmin0, hmin1⟩
  have hfmax : (freMaxCol TNorm.godel x A 0 : ℝ) = 1 / 5 := by
    rw [freMaxCol_apply, fin2_sup_unit, coe_max_unit, TNorm.coe_godel, TNorm.coe_godel]
    change max (min (1 / 5 : ℝ) (4 / 5 : ℝ)) (min (1 / 5 : ℝ) (4 / 5 : ℝ)) = 1 / 5
    norm_num [min_def, max_def]
  have hdiff : (diffMaxCol x A 0 : ℝ) = 2 / 5 := by
    rw [diffMaxCol_apply, fin2_sup_unit, coe_max_unit, coe_lukasiewiczBiResid,
      coe_lukasiewiczBiResid]
    change max (1 - |(1 / 5 : ℝ) - (4 / 5 : ℝ)|) (1 - |(1 / 5 : ℝ) - (4 / 5 : ℝ)|) = 2 / 5
    norm_num [max_def]
  have hfc : freCol SNorm.drastic TNorm.godel x A 0 = 1 :=
    freCol_drastic_godel_eq_one_of_two_ne_zero x A 0 htwo
  have hlt : freMaxCol TNorm.godel x A 0 < freCol SNorm.drastic TNorm.godel x A 0 := by
    rw [← Subtype.coe_lt_coe, hfmax, hfc, Set.Icc.coe_one]
    norm_num
  have hprinted : (printedLambdaCol x A 0 : ℝ) = 1 / 4 := by
    rw [printedLambdaCol_apply, coe_printedLambda_of_lt (freMaxCol_godel_le_diffMaxCol x A 0)
      (diffMaxCol_le_freCol_drastic_of_two_ne_zero x A 0 htwo) hlt, hfmax, hdiff, hfc,
      Set.Icc.coe_one]
    norm_num
  have hne : convexMaxDrasticAgg (printedLambdaCol x A 0) (fun i ↦ min (x i) (A i 0)) ≠
      diffMaxCol x A 0 := by
    intro h
    have hv := congrArg Subtype.val h
    rw [coe_convexMaxDrasticAgg_min, hprinted, hfmax, hfc, Set.Icc.coe_one, hdiff] at hv
    norm_num at hv
  exact ⟨by decide, hmin0, hmin1, hlt, hne,
    convexMaxDrasticAgg_interpWeightCol_eq_diffMaxCol x A 0 htwo⟩

end ErratumTwoB

section ErratumTwoC

/-- On the pea–melon example for `xDot`, the canonical interpolation weight at Pea (`j = 0`, equal
to `1/997`) differs from the canonical interpolation weight at Melon (`j = 3`, equal to `58/83`). -/
theorem interpWeightCol_xDot_pea_ne_melon :
    interpWeightCol xDot peaMelonMatrix 0 ≠ interpWeightCol xDot peaMelonMatrix 3 := by
  have hfc0 : freCol SNorm.drastic TNorm.godel xDot peaMelonMatrix 0 = 1 :=
    freCol_drastic_godel_eq_one_of_two_ne_zero xDot peaMelonMatrix 0
      (xDot_exists_two_nonzero_min 0)
  have hfc3 : freCol SNorm.drastic TNorm.godel xDot peaMelonMatrix 3 = 1 :=
    freCol_drastic_godel_eq_one_of_two_ne_zero xDot peaMelonMatrix 3
      (xDot_exists_two_nonzero_min 3)
  have hfmax0 : (freMaxCol TNorm.godel xDot peaMelonMatrix 0 : ℝ) = 3 / 1000 := by
    rw [← freMaxSolve_apply, freMaxSolve_godel_xDot]
    norm_num
  have hfmax3 : (freMaxCol TNorm.godel xDot peaMelonMatrix 3 : ℝ) = 4 / 1000 := by
    rw [← freMaxSolve_apply, freMaxSolve_godel_xDot]
    norm_num
  have hdiff0 : (diffMaxCol xDot peaMelonMatrix 0 : ℝ) = 999 / 1000 := by
    rw [← diffMaxSolve_apply, diffMaxSolve_xDot]
    norm_num
  have hdiff3 : (diffMaxCol xDot peaMelonMatrix 3 : ℝ) = 304 / 1000 := by
    rw [← diffMaxSolve_apply, diffMaxSolve_xDot]
    norm_num
  have hlt0 : freMaxCol TNorm.godel xDot peaMelonMatrix 0 <
      freCol SNorm.drastic TNorm.godel xDot peaMelonMatrix 0 := by
    rw [← Subtype.coe_lt_coe, hfmax0, hfc0, Set.Icc.coe_one]
    norm_num
  have hlt3 : freMaxCol TNorm.godel xDot peaMelonMatrix 3 <
      freCol SNorm.drastic TNorm.godel xDot peaMelonMatrix 3 := by
    rw [← Subtype.coe_lt_coe, hfmax3, hfc3, Set.Icc.coe_one]
    norm_num
  intro h
  have hv := congrArg Subtype.val h
  rw [interpWeightCol_apply, interpWeightCol_apply,
    coe_interpWeight_of_lt (freMaxCol_godel_le_diffMaxCol xDot peaMelonMatrix 0)
      (diffMaxCol_le_freCol_drastic_of_two_ne_zero xDot peaMelonMatrix 0
        (xDot_exists_two_nonzero_min 0)) hlt0,
    coe_interpWeight_of_lt (freMaxCol_godel_le_diffMaxCol xDot peaMelonMatrix 3)
      (diffMaxCol_le_freCol_drastic_of_two_ne_zero xDot peaMelonMatrix 3
        (xDot_exists_two_nonzero_min 3)) hlt3,
    hfmax0, hfmax3, hdiff0, hdiff3, hfc0, hfc3, Set.Icc.coe_one] at hv
  norm_num at hv

/-- On the pea–melon example for `xDot`, no single parameter $\lambda \in [0, 1]$ simultaneously
matches `convexMaxDrasticAgg lam` to `diffMaxCol xDot peaMelonMatrix j` across all four columns
$j \in \mathrm{Fin}\ 4$. -/
theorem not_exists_uniform_lam_peaMelon_xDot :
    ¬ ∃ lam : unitInterval, ∀ j : Fin 4,
      convexMaxDrasticAgg lam (fun i ↦ min (xDot i) (peaMelonMatrix i j)) =
        diffMaxCol xDot peaMelonMatrix j := by
  rintro ⟨lam, hlam⟩
  have hlt0 : freMaxCol TNorm.godel xDot peaMelonMatrix 0 < 1 := by
    rw [← Subtype.coe_lt_coe, ← freMaxSolve_apply, freMaxSolve_godel_xDot, Set.Icc.coe_one]
    norm_num
  have hlt3 : freMaxCol TNorm.godel xDot peaMelonMatrix 3 < 1 := by
    rw [← Subtype.coe_lt_coe, ← freMaxSolve_apply, freMaxSolve_godel_xDot, Set.Icc.coe_one]
    norm_num
  have heq0 := eq_interpWeightCol_of_convexMaxDrasticAgg_eq xDot peaMelonMatrix 0 lam
    (xDot_exists_two_nonzero_min 0) hlt0 (hlam 0)
  have heq3 := eq_interpWeightCol_of_convexMaxDrasticAgg_eq xDot peaMelonMatrix 3 lam
    (xDot_exists_two_nonzero_min 3) hlt3 (hlam 3)
  exact interpWeightCol_xDot_pea_ne_melon (heq0.symm.trans heq3)

/-- Concrete `Fin 3 × Fin 1` witness (`x = [1/5, 1/5, 1/2]`, `A = [[3/10], [3/10], [3/5]]`) where
indices `0 ≠ 1` both have nonzero `min (x i) (A i 0)`, the 2-index interpolation weight on
`{0, 1}` equals `1/8` and differs from the full-column weight `interpWeightCol x A 0 = 1/5`, and
`convexMaxDrasticAgg` with `1/8` evaluates to `15/16 ≠ 9/10 = diffMaxCol x A 0`. -/
theorem twoIndex_interpWeight_ne_fullCol :
    let x : Fin 3 → unitInterval :=
      ![⟨1 / 5, by norm_num, by norm_num⟩, ⟨1 / 5, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩]
    let A : Matrix (Fin 3) (Fin 1) unitInterval :=
      Matrix.of fun i _ ↦ match i with
        | 0 => ⟨3 / 10, by norm_num, by norm_num⟩
        | 1 => ⟨3 / 10, by norm_num, by norm_num⟩
        | 2 => ⟨3 / 5, by norm_num, by norm_num⟩
    let lam2 : unitInterval := interpWeight
      (({0, 1} : Finset (Fin 3)).sup fun i ↦ min (x i) (A i 0))
      (({0, 1} : Finset (Fin 3)).sup fun i ↦ lukasiewiczBiResid (x i) (A i 0))
      (snormFold SNorm.drastic ({0, 1} : Finset (Fin 3)) fun i ↦ min (x i) (A i 0))
    let w18 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    (0 : Fin 3) ≠ 1 ∧ min (x 0) (A 0 0) ≠ 0 ∧ min (x 1) (A 1 0) ≠ 0 ∧
      lam2 = w18 ∧ w18 ≠ interpWeightCol x A 0 ∧
      convexMaxDrasticAgg w18 (fun i ↦ min (x i) (A i 0)) ≠ diffMaxCol x A 0 := by
  intro x A lam2 w18
  have hmin0 : min (x 0) (A 0 0) ≠ 0 := by
    refine min_ne_zero_of_coe_pos ?_ ?_ <;> norm_num [x, A]
  have hmin1 : min (x 1) (A 1 0) ≠ 0 := by
    refine min_ne_zero_of_coe_pos ?_ ?_ <;> norm_num [x, A]
  have htwo : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ 0) ≠ 0 ∧ min (x i₂) (A i₂ 0) ≠ 0 :=
    ⟨0, 1, by decide, hmin0, hmin1⟩
  let s2 : Finset (Fin 3) := {0, 1}
  have hs2_min : ((s2.sup fun i ↦ min (x i) (A i 0) : unitInterval) : ℝ) = 1 / 5 := by
    rw [show s2 = insert 0 {1} from rfl, Finset.sup_insert, Finset.sup_singleton, coe_max_unit,
      coe_min_unit, coe_min_unit]
    change max (min (1 / 5 : ℝ) (3 / 10 : ℝ)) (min (1 / 5 : ℝ) (3 / 10 : ℝ)) = 1 / 5
    norm_num [min_def, max_def]
  have hs2_diff :
      ((s2.sup fun i ↦ lukasiewiczBiResid (x i) (A i 0) : unitInterval) : ℝ) = 9 / 10 := by
    rw [show s2 = insert 0 {1} from rfl, Finset.sup_insert, Finset.sup_singleton, coe_max_unit,
      coe_lukasiewiczBiResid, coe_lukasiewiczBiResid]
    change max (1 - |(1 / 5 : ℝ) - (3 / 10 : ℝ)|) (1 - |(1 / 5 : ℝ) - (3 / 10 : ℝ)|) = 9 / 10
    norm_num [max_def]
  have hs2_sd : snormFold SNorm.drastic s2 (fun i ↦ min (x i) (A i 0)) = 1 :=
    snormFold_drastic_eq_one_of_two_ne_zero
      ⟨0, by simp [s2], 1, by simp [s2], by decide, hmin0, hmin1⟩
  have hle2_ab : (s2.sup fun i ↦ min (x i) (A i 0)) ≤
      (s2.sup fun i ↦ lukasiewiczBiResid (x i) (A i 0)) := by
    rw [← Subtype.coe_le_coe, hs2_min, hs2_diff]
    norm_num
  have hle2_bc : (s2.sup fun i ↦ lukasiewiczBiResid (x i) (A i 0)) ≤
      snormFold SNorm.drastic s2 (fun i ↦ min (x i) (A i 0)) := by
    rw [hs2_sd]
    exact le_one'
  have hlt2_ac : (s2.sup fun i ↦ min (x i) (A i 0)) <
      snormFold SNorm.drastic s2 (fun i ↦ min (x i) (A i 0)) := by
    rw [← Subtype.coe_lt_coe, hs2_min, hs2_sd, Set.Icc.coe_one]
    norm_num
  have hlam2_eq : lam2 = w18 := by
    apply Subtype.ext
    change (interpWeight (s2.sup fun i ↦ min (x i) (A i 0))
      (s2.sup fun i ↦ lukasiewiczBiResid (x i) (A i 0))
      (snormFold SNorm.drastic s2 fun i ↦ min (x i) (A i 0)) : ℝ) = (w18 : ℝ)
    rw [coe_interpWeight_of_lt hle2_ab hle2_bc hlt2_ac, hs2_min, hs2_diff, hs2_sd,
      Set.Icc.coe_one]
    norm_num [w18]
  have hfmax : (freMaxCol TNorm.godel x A 0 : ℝ) = 1 / 2 := by
    rw [freMaxCol_apply, fin3_sup_unit, coe_max_unit, coe_max_unit, TNorm.coe_godel,
      TNorm.coe_godel, TNorm.coe_godel]
    change max (min (1 / 5 : ℝ) (3 / 10 : ℝ))
      (max (min (1 / 5 : ℝ) (3 / 10 : ℝ)) (min (1 / 2 : ℝ) (3 / 5 : ℝ))) = 1 / 2
    norm_num [min_def, max_def]
  have hdiff : (diffMaxCol x A 0 : ℝ) = 9 / 10 := by
    rw [diffMaxCol_apply, fin3_sup_unit, coe_max_unit, coe_max_unit, coe_lukasiewiczBiResid,
      coe_lukasiewiczBiResid, coe_lukasiewiczBiResid]
    change max (1 - |(1 / 5 : ℝ) - (3 / 10 : ℝ)|)
      (max (1 - |(1 / 5 : ℝ) - (3 / 10 : ℝ)|) (1 - |(1 / 2 : ℝ) - (3 / 5 : ℝ)|)) = 9 / 10
    norm_num [max_def]
  have hfc : freCol SNorm.drastic TNorm.godel x A 0 = 1 :=
    freCol_drastic_godel_eq_one_of_two_ne_zero x A 0 htwo
  have hlt_full : freMaxCol TNorm.godel x A 0 < freCol SNorm.drastic TNorm.godel x A 0 := by
    rw [← Subtype.coe_lt_coe, hfmax, hfc, Set.Icc.coe_one]
    norm_num
  have hne_weight : w18 ≠ interpWeightCol x A 0 := by
    intro h
    have hv := congrArg Subtype.val h
    rw [interpWeightCol_apply, coe_interpWeight_of_lt (freMaxCol_godel_le_diffMaxCol x A 0)
      (diffMaxCol_le_freCol_drastic_of_two_ne_zero x A 0 htwo) hlt_full, hfmax, hdiff, hfc,
      Set.Icc.coe_one] at hv
    norm_num [w18] at hv
  have hne_agg : convexMaxDrasticAgg w18 (fun i ↦ min (x i) (A i 0)) ≠ diffMaxCol x A 0 := by
    intro h
    have hv := congrArg Subtype.val h
    rw [coe_convexMaxDrasticAgg_min, hfmax, hfc, Set.Icc.coe_one, hdiff] at hv
    norm_num [w18] at hv
  exact ⟨by decide, hmin0, hmin1, hlam2_eq, hne_weight, hne_agg⟩

/-- Concrete `Fin 2 × Fin 1` witness (`x = [1, 1/2]`, `A = [[1], [1/2]]`) where two distinct rows
satisfy `min (x i) (A i 0) ≠ 0`, yet `freCol SNorm.drastic TNorm.godel x A 0` and
`freMaxCol TNorm.godel x A 0` are both `1`, so their difference in $\mathbb{R}$ is `0`. -/
theorem theorem2_denom_zero_witness :
    let x : Fin 2 → unitInterval := ![1, ⟨1 / 2, by norm_num, by norm_num⟩]
    let A : Matrix (Fin 2) (Fin 1) unitInterval :=
      Matrix.of fun i _ ↦ if i = 0 then 1 else ⟨1 / 2, by norm_num, by norm_num⟩
    (0 : Fin 2) ≠ 1 ∧ min (x 0) (A 0 0) ≠ 0 ∧ min (x 1) (A 1 0) ≠ 0 ∧
      (freCol SNorm.drastic TNorm.godel x A 0 : ℝ) -
        (freMaxCol TNorm.godel x A 0 : ℝ) = 0 := by
  intro x A
  have hmin0 : min (x 0) (A 0 0) ≠ 0 := by
    refine min_ne_zero_of_coe_pos ?_ ?_ <;> norm_num [x, A]
  have hmin1 : min (x 1) (A 1 0) ≠ 0 := by
    refine min_ne_zero_of_coe_pos ?_ ?_ <;> norm_num [x, A]
  have hfc : freCol SNorm.drastic TNorm.godel x A 0 = 1 :=
    freCol_drastic_godel_eq_one_of_two_ne_zero x A 0 ⟨0, 1, by decide, hmin0, hmin1⟩
  have hfmax : (freMaxCol TNorm.godel x A 0 : ℝ) = 1 := by
    rw [freMaxCol_apply, fin2_sup_unit, coe_max_unit, TNorm.coe_godel, TNorm.coe_godel]
    change max (min (1 : ℝ) (1 : ℝ)) (min (1 / 2 : ℝ) (1 / 2 : ℝ)) = 1
    norm_num [min_def, max_def]
  refine ⟨by decide, hmin0, hmin1, ?_⟩
  rw [hfc, Set.Icc.coe_one, hfmax, sub_self]

end ErratumTwoC

end Papers.arxiv_2207_12183
