module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Sara Zal, "A fast
   algorithm for the linear programming problem constrained with the Weighted power mean-Fuzzy
   Relational Equalities (WPM-FRE)", arXiv:2207.06378 (v1), https://arxiv.org/abs/2207.06378.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Weighted Power Mean Operator and Single-Coordinate Equations

This module formalizes the weighted power mean (WPM) operator
$\varphi(x, y) = (w x^p + (1 - w) y^p)^{1/p}$ on the unit interval $[0, 1]$, the max-WPM
relational composition $A \varphi x$, and the single-coordinate solvability analysis of Section 2
of Amin Ghodousian and Sara Zal, *A fast algorithm for the linear programming problem constrained
with the Weighted power mean-Fuzzy Relational Equalities (WPM-FRE)* (`arXiv:2207.06378v1`).

## Main declarations

- `Papers.arxiv_2207_06378.wpm`: the weighted power mean operator on `unitInterval`.
- `Papers.arxiv_2207_06378.rowWpmComp`, `Papers.arxiv_2207_06378.matWpmComp`: max-WPM row and
  matrix compositions.
- `Papers.arxiv_2207_06378.rowFeasibleSet`, `Papers.arxiv_2207_06378.feasibleSet`: feasible
  solution sets $S(a_i, b_i)$ and $S(A, b)$ in $[0, 1]^n$.
- `Papers.arxiv_2207_06378.lemma1_empty_of_gt_div_rpow`: infeasibility when
  $a_{i j_0} > b_i / w^{1/p}$ (Lemma 1).
- `Papers.arxiv_2207_06378.lemma2_lt_of_lt_threshold`: strict upper bound
  $\varphi(a_{i j_0}, x_{j_0}) < b_i$ for all $x_{j_0} \in [0, 1]$ (Lemma 2).
- `Papers.arxiv_2207_06378.solveCoord`, `Papers.arxiv_2207_06378.lemma3_unique_sol`: unique
  solution $x_{j_0} = ((b_i^p - w a_{i j_0}^p)/(1 - w))^{1/p} \in [0, 1]$ to
  $\varphi(a_{i j_0}, x_{j_0}) = b_i$ (Lemma 3).

## Source correspondence

- Equation (1)–(2): `wpm`, `rowWpmComp`,
  `matWpmComp`, `rowFeasibleSet`, `feasibleSet`.
- Section 2, Lemma 1 (`main.tex:93`): `lemma1_empty_of_gt_div_rpow`.
- Section 2, Lemma 2 (`main.tex:100`): `lemma2_lt_of_lt_threshold`.
- Section 2, Lemma 3 (`main.tex:106`): `solveCoord`, `lemma3_unique_sol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_06378

open unitInterval

section WpmOperator

/-- Real-valued weighted power mean formula $(w x^p + (1 - w) y^p)^{1/p}$. -/
noncomputable def wpmReal (w p x y : ℝ) : ℝ :=
  (w * x ^ p + (1 - w) * y ^ p) ^ (1 / p)

/-- Unapplied definitional equation for `wpmReal`. -/
lemma wpmReal_def :
    wpmReal = fun w p x y : ℝ ↦ (w * x ^ p + (1 - w) * y ^ p) ^ (1 / p) := by
  unfold wpmReal; rfl

/-- Helper showing that `wpmReal w p x y` lies in `[0, 1]` for `w ∈ (0, 1)`, `p > 0`, and
`x, y ∈ [0, 1]`. -/
lemma wpmReal_mem_unitInterval {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    wpmReal w p x y ∈ unitInterval := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hy0 : 0 ≤ y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hp0 : 0 ≤ p := hp.le
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  have hxp_nonneg : 0 ≤ x ^ p := Real.rpow_nonneg hx0 p
  have hyp_nonneg : 0 ≤ y ^ p := Real.rpow_nonneg hy0 p
  have hxp_le : x ^ p ≤ 1 := Real.rpow_le_one hx0 hx1 hp0
  have hyp_le : y ^ p ≤ 1 := Real.rpow_le_one hy0 hy1 hp0
  have hsum_nonneg : 0 ≤ w * x ^ p + (1 - w) * y ^ p := by
    nlinarith
  have hsum_le : w * x ^ p + (1 - w) * y ^ p ≤ 1 := by
    nlinarith
  refine ⟨Real.rpow_nonneg hsum_nonneg (1 / p), ?_⟩
  exact Real.rpow_le_one hsum_nonneg hsum_le h1p.le

/-- The weighted power mean operator $\varphi(x, y) = (w x^p + (1 - w) y^p)^{1/p}$ on
`unitInterval` for $w \in (0, 1)$ and $p > 0$. -/
noncomputable def wpm (w p : ℝ) (x y : unitInterval) : unitInterval :=
  ⟨min 1 (max 0 (wpmReal w p x y)), ⟨by simp, min_le_left _ _⟩⟩

/-- When `w ∈ (0, 1)` and `p > 0`, the real coercion of `wpm w p x y` equals
$(w x^p + (1 - w) y^p)^{1/p}$. -/
lemma wpm_val {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p) (x y : unitInterval) :
    (wpm w p x y : ℝ) = (w * (x : ℝ) ^ p + (1 - w) * (y : ℝ) ^ p) ^ (1 / p) := by
  have hmem := wpmReal_mem_unitInterval hw0 hw1 hp x.2 y.2
  simp only [wpm]
  rw [max_eq_right hmem.1, min_eq_right hmem.2, wpmReal]

/-- Raising `wpm w p x y` to the `p`-th power yields $w x^p + (1 - w) y^p$. -/
lemma wpm_rpow_p {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p) (x y : unitInterval) :
    (wpm w p x y : ℝ) ^ p = w * (x : ℝ) ^ p + (1 - w) * (y : ℝ) ^ p := by
  rw [wpm_val hw0 hw1 hp]
  have hsum : 0 ≤ w * (x : ℝ) ^ p + (1 - w) * (y : ℝ) ^ p := by
    have := Real.rpow_nonneg x.2.1 p
    have := Real.rpow_nonneg y.2.1 p
    nlinarith
  rw [← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Strict left monotonicity of `wpm w p` on `unitInterval`. -/
lemma wpm_strictMono_left {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {x₁ x₂ : unitInterval} (hx : x₁ < x₂) (y : unitInterval) :
    wpm w p x₁ y < wpm w p x₂ y := by
  rw [← Subtype.coe_lt_coe, wpm_val hw0 hw1 hp, wpm_val hw0 hw1 hp]
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  have hx' : (x₁ : ℝ) < (x₂ : ℝ) := hx
  have hxp : (x₁ : ℝ) ^ p < (x₂ : ℝ) ^ p := Real.rpow_lt_rpow x₁.2.1 hx' hp
  have hsum_nonneg : 0 ≤ w * (x₁ : ℝ) ^ p + (1 - w) * (y : ℝ) ^ p := by
    have := Real.rpow_nonneg x₁.2.1 p
    have := Real.rpow_nonneg y.2.1 p
    nlinarith
  exact Real.rpow_lt_rpow hsum_nonneg (by nlinarith) h1p

/-- Left monotonicity of `wpm w p` on `unitInterval`. -/
lemma wpm_mono_left {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {x₁ x₂ : unitInterval} (hx : x₁ ≤ x₂) (y : unitInterval) :
    wpm w p x₁ y ≤ wpm w p x₂ y := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact (wpm_strictMono_left hw0 hw1 hp hlt y).le

/-- Strict right monotonicity of `wpm w p` on `unitInterval`. -/
lemma wpm_strictMono_right {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (x : unitInterval) {y₁ y₂ : unitInterval} (hy : y₁ < y₂) :
    wpm w p x y₁ < wpm w p x y₂ := by
  rw [← Subtype.coe_lt_coe, wpm_val hw0 hw1 hp, wpm_val hw0 hw1 hp]
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  have hy' : (y₁ : ℝ) < (y₂ : ℝ) := hy
  have hyp : (y₁ : ℝ) ^ p < (y₂ : ℝ) ^ p := Real.rpow_lt_rpow y₁.2.1 hy' hp
  have hsum_nonneg : 0 ≤ w * (x : ℝ) ^ p + (1 - w) * (y₁ : ℝ) ^ p := by
    have := Real.rpow_nonneg x.2.1 p
    have := Real.rpow_nonneg y₁.2.1 p
    nlinarith
  exact Real.rpow_lt_rpow hsum_nonneg (by nlinarith) h1p

/-- Right monotonicity of `wpm w p` on `unitInterval`. -/
lemma wpm_mono_right {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (x : unitInterval) {y₁ y₂ : unitInterval} (hy : y₁ ≤ y₂) :
    wpm w p x y₁ ≤ wpm w p x y₂ := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact le_rfl
  · exact (wpm_strictMono_right hw0 hw1 hp x hlt).le

/-- Evaluation of `wpm w p x 0` equals $w^{1/p} x$. -/
lemma wpm_zero_right {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p) (x : unitInterval) :
    (wpm w p x 0 : ℝ) = w ^ (1 / p) * (x : ℝ) := by
  rw [wpm_val hw0 hw1 hp]
  simp only [Set.Icc.coe_zero, one_div, Real.zero_rpow hp.ne', mul_zero, add_zero]
  rw [Real.mul_rpow hw0.le (Real.rpow_nonneg x.2.1 p), ← Real.rpow_mul x.2.1,
    mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Evaluation of `wpm w p x 1` equals $(w x^p + (1 - w))^{1/p}$. -/
lemma wpm_one_right {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p) (x : unitInterval) :
    (wpm w p x 1 : ℝ) = (w * (x : ℝ) ^ p + (1 - w)) ^ (1 / p) := by
  rw [wpm_val hw0 hw1 hp]
  simp

/-- Comparison `wpm w p x y < b` is equivalent to $w x^p + (1 - w) y^p < b^p$. -/
lemma wpm_lt_iff_rpow_lt {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (x y b : unitInterval) :
    wpm w p x y < b ↔ w * (x : ℝ) ^ p + (1 - w) * (y : ℝ) ^ p < (b : ℝ) ^ p := by
  rw [← Subtype.coe_lt_coe, ← Real.rpow_lt_rpow_iff (wpm w p x y).2.1 b.2.1 hp,
    wpm_rpow_p hw0 hw1 hp]

/-- Equality `wpm w p x y = b` is equivalent to $w x^p + (1 - w) y^p = b^p$. -/
lemma wpm_eq_iff_rpow_eq {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (x y b : unitInterval) :
    wpm w p x y = b ↔ w * (x : ℝ) ^ p + (1 - w) * (y : ℝ) ^ p = (b : ℝ) ^ p := by
  rw [← Subtype.coe_inj, ← Real.rpow_left_inj (wpm w p x y).2.1 b.2.1 hp.ne',
    wpm_rpow_p hw0 hw1 hp]

/-- Comparison `wpm w p x y ≤ b` is equivalent to $w x^p + (1 - w) y^p ≤ b^p$. -/
lemma wpm_le_iff_rpow_le {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (x y b : unitInterval) :
    wpm w p x y ≤ b ↔ w * (x : ℝ) ^ p + (1 - w) * (y : ℝ) ^ p ≤ (b : ℝ) ^ p := by
  rw [← Subtype.coe_le_coe, ← Real.rpow_le_rpow_iff (wpm w p x y).2.1 b.2.1 hp,
    wpm_rpow_p hw0 hw1 hp]

end WpmOperator

section CompositionAndFeasibleSets

/-- Row max-WPM composition $\varphi(a_i, x) = \max_{j \in J} \varphi(a_{ij}, x_j)$. -/
noncomputable def rowWpmComp {n : ℕ} (w p : ℝ) (a x : Fin n → unitInterval) : unitInterval :=
  Finset.univ.sup fun j ↦ wpm w p (a j) (x j)

/-- Unapplied definitional equation for `rowWpmComp`. -/
lemma rowWpmComp_def {n : ℕ} (w p : ℝ) :
    rowWpmComp (n := n) w p = fun a x ↦ Finset.univ.sup fun j ↦ wpm w p (a j) (x j) := by
  unfold rowWpmComp; rfl

/-- Each coordinate term is bounded above by `rowWpmComp w p a x`. -/
lemma le_rowWpmComp {n : ℕ} (w p : ℝ) (a x : Fin n → unitInterval) (j : Fin n) :
    wpm w p (a j) (x j) ≤ rowWpmComp w p a x :=
  Finset.le_sup (f := fun k ↦ wpm w p (a k) (x k)) (Finset.mem_univ j)

/-- `rowWpmComp w p a x ≤ b` iff every coordinate term is `≤ b`. -/
@[simp, grind =]
lemma rowWpmComp_le_iff {n : ℕ} (w p : ℝ) (a x : Fin n → unitInterval) (b : unitInterval) :
    rowWpmComp w p a x ≤ b ↔ ∀ j : Fin n, wpm w p (a j) (x j) ≤ b := by
  simp [rowWpmComp]

/-- Left monotonicity of `rowWpmComp`. -/
lemma rowWpmComp_mono_left {n : ℕ} {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a₁ a₂ : Fin n → unitInterval} (ha : a₁ ≤ a₂) (x : Fin n → unitInterval) :
    rowWpmComp w p a₁ x ≤ rowWpmComp w p a₂ x :=
  Finset.sup_mono_fun fun j _ ↦ wpm_mono_left hw0 hw1 hp (ha j) (x j)

/-- Right monotonicity of `rowWpmComp`. -/
lemma rowWpmComp_mono_right {n : ℕ} {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    (a : Fin n → unitInterval) {x₁ x₂ : Fin n → unitInterval} (hx : x₁ ≤ x₂) :
    rowWpmComp w p a x₁ ≤ rowWpmComp w p a x₂ :=
  Finset.sup_mono_fun fun j _ ↦ wpm_mono_right hw0 hw1 hp (a j) (hx j)

/-- Matrix max-WPM composition $(A \varphi x)_i = \varphi(a_i, x)$. -/
noncomputable def matWpmComp {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (x : Fin n → unitInterval) :
    Fin m → unitInterval :=
  fun i ↦ rowWpmComp w p (A i) x

/-- Coordinate evaluation of `matWpmComp`. -/
@[simp, grind =]
lemma matWpmComp_apply {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (x : Fin n → unitInterval) (i : Fin m) :
    matWpmComp w p A x i = rowWpmComp w p (A i) x := by
  unfold matWpmComp; rfl

/-- Feasible solution set $S(a_i, b_i) = \{x \in [0, 1]^n : \varphi(a_i, x) = b_i\}$ of the
`i`-th fuzzy relational equation. -/
def rowFeasibleSet {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval) (b : unitInterval) :
    Set (Fin n → unitInterval) :=
  {x | rowWpmComp w p a x = b}

/-- Feasible solution set $S(A, b) = \{x \in [0, 1]^n : A \varphi x = b\}$ of Problem (1). -/
def feasibleSet {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval) :
    Set (Fin n → unitInterval) :=
  {x | matWpmComp w p A x = b}

/-- Characterization of membership in `rowFeasibleSet`. -/
@[simp, grind =]
lemma mem_rowFeasibleSet_iff {n : ℕ} (w p : ℝ) (a : Fin n → unitInterval) (b : unitInterval)
    (x : Fin n → unitInterval) :
    x ∈ rowFeasibleSet w p a b ↔ rowWpmComp w p a x = b := by
  unfold rowFeasibleSet; rfl

/-- Characterization of membership in `feasibleSet`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval)
    (x : Fin n → unitInterval) :
    x ∈ feasibleSet w p A b ↔ matWpmComp w p A x = b := by
  unfold feasibleSet; rfl

/-- $S(A, b) = \bigcap_{i \in I} S(a_i, b_i)$. -/
lemma feasibleSet_eq_iInter {m n : ℕ} (w p : ℝ)
    (A : Matrix (Fin m) (Fin n) unitInterval) (b : Fin m → unitInterval) :
    feasibleSet w p A b = ⋂ i : Fin m, rowFeasibleSet w p (A i) (b i) := by
  ext x
  simp [feasibleSet, rowFeasibleSet, matWpmComp, funext_iff]

/-- When $n > 0$, `rowWpmComp w p a x = b` iff every term is $\le b$ and some term equals $b$. -/
lemma rowWpmComp_eq_iff {n : ℕ} [NeZero n] (w p : ℝ) (a x : Fin n → unitInterval)
    (b : unitInterval) :
    rowWpmComp w p a x = b ↔
      (∀ j : Fin n, wpm w p (a j) (x j) ≤ b) ∧ ∃ j₀ : Fin n, wpm w p (a j₀) (x j₀) = b := by
  constructor
  · intro h
    have hle : ∀ j : Fin n, wpm w p (a j) (x j) ≤ b := fun j ↦
      h ▸ le_rowWpmComp w p a x j
    refine ⟨hle, ?_⟩
    by_contra! hlt
    have hstrict : ∀ j ∈ (Finset.univ : Finset (Fin n)), wpm w p (a j) (x j) < b := fun j _ ↦
      lt_of_le_of_ne (hle j) (hlt j)
    have hsup : rowWpmComp w p a x < b :=
      (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (by
        intro hb0
        have j0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
        have h0 : wpm w p (a j0) (x j0) ≤ ⊥ := hb0 ▸ hle j0
        exact (hlt j0) (le_bot_iff.mp h0 |>.trans hb0.symm)))).mpr hstrict
    exact hsup.ne h
  · rintro ⟨hle, j₀, hj₀⟩
    exact le_antisymm ((rowWpmComp_le_iff w p a x b).mpr hle)
      (hj₀ ▸ le_rowWpmComp w p a x j₀)

end CompositionAndFeasibleSets

section SingleCoordinateLemmas

/-- **Lemma 1** (`main.tex:93`): if $a_{i j_0} > b_i / w^{1/p}$ for some $j_0 \in J$, then
$S(a_i, b_i) = \emptyset$. -/
theorem lemma1_empty_of_gt_div_rpow {n : ℕ} {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a : Fin n → unitInterval} {b : unitInterval} {j₀ : Fin n}
    (hgt : (b : ℝ) / w ^ (1 / p) < (a j₀ : ℝ)) :
    rowFeasibleSet w p a b = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_rowFeasibleSet_iff]
  intro hx
  have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
  have hb_lt : (b : ℝ) < w ^ (1 / p) * (a j₀ : ℝ) := by
    have := (div_lt_iff₀ hw_rpow_pos).mp hgt
    linarith
  have hbp_lt : (b : ℝ) ^ p < w * (a j₀ : ℝ) ^ p := by
    have h1 := Real.rpow_lt_rpow b.2.1 hb_lt hp
    rw [Real.mul_rpow hw_rpow_pos.le (a j₀).2.1, ← Real.rpow_mul hw0.le,
      one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  have hy_nonneg : 0 ≤ (1 - w) * (x j₀ : ℝ) ^ p :=
    mul_nonneg (sub_nonneg.mpr hw1.le) (Real.rpow_nonneg (x j₀).2.1 p)
  have hlt_b : b < wpm w p (a j₀) (x j₀) := by
    rw [← Subtype.coe_lt_coe, ← Real.rpow_lt_rpow_iff b.2.1 (wpm w p (a j₀) (x j₀)).2.1 hp,
      wpm_rpow_p hw0 hw1 hp]
    linarith
  have hle_sup : wpm w p (a j₀) (x j₀) ≤ rowWpmComp w p a x :=
    le_rowWpmComp w p a x j₀
  rw [hx] at hle_sup
  exact not_lt_of_ge hle_sup hlt_b

/-- **Lemma 2** (`main.tex:100`): if $b_i^p \ge 1 - w$ and
$a_{i j_0} < ((b_i^p + w - 1)/w)^{1/p}$ (which implies $a_{i j_0} < b_i / w^{1/p}$ since
$w < 1$), then $\varphi(a_{i j_0}, y) < b_i$ for all $y \in [0, 1]$. -/
theorem lemma2_lt_of_lt_threshold {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a_ij b_i : unitInterval}
    (hbp : 1 - w ≤ (b_i : ℝ) ^ p)
    (hlt : (a_ij : ℝ) < (((b_i : ℝ) ^ p + w - 1) / w) ^ (1 / p))
    (y : unitInterval) :
    wpm w p a_ij y < b_i := by
  rw [wpm_lt_iff_rpow_lt hw0 hw1 hp]
  have hnum_nonneg : 0 ≤ ((b_i : ℝ) ^ p + w - 1) / w :=
    div_nonneg (by linarith) hw0.le
  have ha_rpow : (a_ij : ℝ) ^ p < ((b_i : ℝ) ^ p + w - 1) / w := by
    have h1 := Real.rpow_lt_rpow a_ij.2.1 hlt hp
    rw [← Real.rpow_mul hnum_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  have hwa : w * (a_ij : ℝ) ^ p < (b_i : ℝ) ^ p + w - 1 :=
    (lt_div_iff₀' hw0).mp ha_rpow
  have hyp : (1 - w) * (y : ℝ) ^ p ≤ 1 - w :=
    mul_le_of_le_one_right (sub_nonneg.mpr hw1.le) (Real.rpow_le_one y.2.1 y.2.2 hp.le)
  linarith

/-- Unique candidate coordinate value $((b_i^p - w a_{ij}^p)/(1 - w))^{1/p}$ clamped to
`unitInterval`. -/
noncomputable def solveCoord (w p : ℝ) (a_ij b_i : unitInterval) : unitInterval :=
  let raw := (((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w)) ^ (1 / p)
  ⟨min 1 (max 0 raw), ⟨by simp, min_le_left _ _⟩⟩

/-- Under the hypotheses of Lemma 3, the real coercion of `solveCoord w p a_ij b_i` equals
$((b_i^p - w a_{ij}^p)/(1 - w))^{1/p}$. -/
lemma solveCoord_val {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a_ij b_i : unitInterval}
    (hle : (a_ij : ℝ) ≤ (b_i : ℝ) / w ^ (1 / p))
    (hbranch : (b_i : ℝ) ^ p < 1 - w ∨
      (((b_i : ℝ) ^ p + w - 1) / w) ^ (1 / p) ≤ (a_ij : ℝ)) :
    (solveCoord w p a_ij b_i : ℝ) =
      (((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w)) ^ (1 / p) := by
  have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
  have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
  have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp
  have ha_mul : w ^ (1 / p) * (a_ij : ℝ) ≤ (b_i : ℝ) := by
    have := (le_div_iff₀ hw_rpow_pos).mp hle
    linarith
  have hwa_le : w * (a_ij : ℝ) ^ p ≤ (b_i : ℝ) ^ p := by
    have h1 := Real.rpow_le_rpow (mul_nonneg hw_rpow_pos.le a_ij.2.1) ha_mul hp.le
    rw [Real.mul_rpow hw_rpow_pos.le a_ij.2.1, ← Real.rpow_mul hw0.le,
      one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  have hfrac_nonneg : 0 ≤ ((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w) :=
    div_nonneg (sub_nonneg.mpr hwa_le) h1w_pos.le
  have hfrac_le_one : ((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w) ≤ 1 := by
    rw [div_le_one h1w_pos]
    rcases hbranch with hbp_lt | ha_ge
    · have hwa_nonneg : 0 ≤ w * (a_ij : ℝ) ^ p :=
        mul_nonneg hw0.le (Real.rpow_nonneg a_ij.2.1 p)
      linarith
    · by_cases hbp_lt : (b_i : ℝ) ^ p < 1 - w
      · have hwa_nonneg : 0 ≤ w * (a_ij : ℝ) ^ p :=
          mul_nonneg hw0.le (Real.rpow_nonneg a_ij.2.1 p)
        linarith
      · push Not at hbp_lt
        have hnum_nonneg : 0 ≤ ((b_i : ℝ) ^ p + w - 1) / w :=
          div_nonneg (by linarith) hw0.le
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnum_nonneg (1 / p)) ha_ge hp.le
        rw [← Real.rpow_mul hnum_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one] at h1
        have hwa_ge : (b_i : ℝ) ^ p + w - 1 ≤ w * (a_ij : ℝ) ^ p :=
          (div_le_iff₀' hw0).mp h1
        linarith
  have hraw_nonneg :
      0 ≤ (((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w)) ^ (1 / p) :=
    Real.rpow_nonneg hfrac_nonneg (1 / p)
  have hraw_le_one :
      (((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w)) ^ (1 / p) ≤ 1 :=
    Real.rpow_le_one hfrac_nonneg hfrac_le_one h1p_pos.le
  simp only [solveCoord]
  rw [max_eq_right hraw_nonneg, min_eq_right hraw_le_one]

/-- `wpm w p a_ij (solveCoord w p a_ij b_i) = b_i` under the hypotheses of Lemma 3. -/
lemma wpm_solveCoord_eq {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a_ij b_i : unitInterval}
    (hle : (a_ij : ℝ) ≤ (b_i : ℝ) / w ^ (1 / p))
    (hbranch : (b_i : ℝ) ^ p < 1 - w ∨
      (((b_i : ℝ) ^ p + w - 1) / w) ^ (1 / p) ≤ (a_ij : ℝ)) :
    wpm w p a_ij (solveCoord w p a_ij b_i) = b_i := by
  rw [wpm_eq_iff_rpow_eq hw0 hw1 hp, solveCoord_val hw0 hw1 hp hle hbranch]
  have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
  have hfrac_nonneg : 0 ≤ ((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w) := by
    have hval := solveCoord_val hw0 hw1 hp hle hbranch
    have hnonneg := (solveCoord w p a_ij b_i).2.1
    rw [hval] at hnonneg
    have h1 := Real.rpow_nonneg hnonneg p
    rw [← Real.rpow_mul (by
      have hw_rpow_pos : 0 < w ^ (1 / p) := Real.rpow_pos_of_pos hw0 (1 / p)
      have ha_mul : w ^ (1 / p) * (a_ij : ℝ) ≤ (b_i : ℝ) := by
        have := (le_div_iff₀ hw_rpow_pos).mp hle
        linarith
      have hwa_le : w * (a_ij : ℝ) ^ p ≤ (b_i : ℝ) ^ p := by
        have h2 := Real.rpow_le_rpow (mul_nonneg hw_rpow_pos.le a_ij.2.1) ha_mul hp.le
        rw [Real.mul_rpow hw_rpow_pos.le a_ij.2.1, ← Real.rpow_mul hw0.le,
          one_div_mul_cancel hp.ne', Real.rpow_one] at h2
        exact h2
      exact div_nonneg (sub_nonneg.mpr hwa_le) h1w_pos.le),
      one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  rw [← Real.rpow_mul hfrac_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one,
    mul_div_cancel₀ _ h1w_pos.ne']
  ring

/-- **Lemma 3** (`main.tex:106`): under the hypotheses of Lemma 3, `solveCoord w p a_ij b_i` is
the unique solution $y \in [0, 1]$ to $\varphi(a_{i j_0}, y) = b_i$, given explicitly by
$y = ((b_i^p - w a_{i j_0}^p)/(1 - w))^{1/p}$. -/
theorem lemma3_unique_sol {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a_ij b_i : unitInterval}
    (hle : (a_ij : ℝ) ≤ (b_i : ℝ) / w ^ (1 / p))
    (hbranch : (b_i : ℝ) ^ p < 1 - w ∨
      (((b_i : ℝ) ^ p + w - 1) / w) ^ (1 / p) ≤ (a_ij : ℝ)) :
    (∃! y : unitInterval, wpm w p a_ij y = b_i) ∧
      ∀ y : unitInterval, wpm w p a_ij y = b_i ↔
        (y : ℝ) = (((b_i : ℝ) ^ p - w * (a_ij : ℝ) ^ p) / (1 - w)) ^ (1 / p) := by
  have hsol := wpm_solveCoord_eq hw0 hw1 hp hle hbranch
  have hval := solveCoord_val hw0 hw1 hp hle hbranch
  have hiff : ∀ y : unitInterval, wpm w p a_ij y = b_i ↔ y = solveCoord w p a_ij b_i := by
    intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hsol⟩
    rcases lt_trichotomy y (solveCoord w p a_ij b_i) with hlt | rfl | hgt
    · exact absurd (hy.trans hsol.symm) (wpm_strictMono_right hw0 hw1 hp a_ij hlt).ne
    · rfl
    · exact absurd (hy.trans hsol.symm) (wpm_strictMono_right hw0 hw1 hp a_ij hgt).ne'
  refine ⟨⟨solveCoord w p a_ij b_i, hsol, fun y hy ↦ (hiff y).mp hy⟩, fun y ↦ ?_⟩
  rw [hiff y, ← hval]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

/-- Under Lemma 3's hypotheses, `wpm w p a_ij y ≤ b_i ↔ y ≤ solveCoord w p a_ij b_i`. -/
lemma wpm_le_iff_le_solveCoord {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a_ij b_i : unitInterval}
    (hle : (a_ij : ℝ) ≤ (b_i : ℝ) / w ^ (1 / p))
    (hbranch : (b_i : ℝ) ^ p < 1 - w ∨
      (((b_i : ℝ) ^ p + w - 1) / w) ^ (1 / p) ≤ (a_ij : ℝ))
    (y : unitInterval) :
    wpm w p a_ij y ≤ b_i ↔ y ≤ solveCoord w p a_ij b_i := by
  have hsol := wpm_solveCoord_eq hw0 hw1 hp hle hbranch
  constructor
  · intro h
    by_contra! hgt
    have hstrict := wpm_strictMono_right hw0 hw1 hp a_ij hgt
    rw [hsol] at hstrict
    exact not_lt_of_ge h hstrict
  · intro h
    calc wpm w p a_ij y ≤ wpm w p a_ij (solveCoord w p a_ij b_i) :=
          wpm_mono_right hw0 hw1 hp a_ij h
      _ = b_i := hsol

/-- Under Lemma 3's hypotheses, `wpm w p a_ij y < b_i ↔ y < solveCoord w p a_ij b_i`. -/
lemma wpm_lt_iff_lt_solveCoord {w p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hp : 0 < p)
    {a_ij b_i : unitInterval}
    (hle : (a_ij : ℝ) ≤ (b_i : ℝ) / w ^ (1 / p))
    (hbranch : (b_i : ℝ) ^ p < 1 - w ∨
      (((b_i : ℝ) ^ p + w - 1) / w) ^ (1 / p) ≤ (a_ij : ℝ))
    (y : unitInterval) :
    wpm w p a_ij y < b_i ↔ y < solveCoord w p a_ij b_i := by
  have hsol := wpm_solveCoord_eq hw0 hw1 hp hle hbranch
  constructor
  · intro h
    by_contra! hge
    have hmono := wpm_mono_right hw0 hw1 hp a_ij hge
    rw [hsol] at hmono
    exact not_lt_of_ge hmono h
  · intro h
    calc wpm w p a_ij y < wpm w p a_ij (solveCoord w p a_ij b_i) :=
          wpm_strictMono_right hw0 hw1 hp a_ij h
      _ = b_i := hsol

end SingleCoordinateLemmas

end Papers.arxiv_2207_06378
