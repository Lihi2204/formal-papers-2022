module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Daniel Nieves Roldán,
   "On the relationship between Lozi maps and max-type difference equations", arXiv:2209.03582
   (v1), https://arxiv.org/abs/2209.03582, DOI: https://doi.org/10.1080/10236198.2022.2120393.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03582.Defs
public import Papers.arxiv_2209_03582.Transformation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamics of the Cubic Max-Type Family and Its Conjugate Lozi Map

Formalization of Section 3 of Antonio Linero Bas and Daniel Nieves Roldán,
*On the relationship between Lozi maps and max-type difference equations* (`arXiv:2209.03582v1`).

## Main results

- `eqLexMap`: companion map on $\mathbb{R}^2$ for the generalized Lozi equation
  $y_{n+1} = \frac{3}{2}|y_n| + \frac{1}{2}y_n - y_{n-1}$ (`Eq_Lex`).
- `eqLexMap_isFixedPt_iff`: Proposition 3 characterizing the fixed points of `eqLexMap` as
  $\{(\bar{x}, \bar{x}) : \bar{x} \ge 0\}$.
- `eqLexMap_tendsto_atTop_of_not_isFixedPt`, `eqLexMap_tendsto_atTop_pair_of_not_isFixedPt`:
  Theorem 1 proving that every non-equilibrium orbit of `eqLexMap` diverges to $+\infty$, via the
  six-case analysis of initial conditions.
- `maxCubicMap_isFixedPt_iff`, `maxCubicMap_tendsto_atTop_of_not_isFixedPt`,
  `maxCubicMap_tendsto_atTop_pair_of_not_isFixedPt`, `cor_max_cubic_dichotomy`: Corollary 2
  transferring the equilibrium characterization and divergence dichotomy to the one-parameter
  max-type family $x_{n+1} = \max\{x_n^3, A\} / (x_n x_{n-1})$ ($A > 0$) via
  `eqLex_isTopologicalConjugacy_maxFamily`.
-/

namespace Papers.arxiv_2209_03582

open Filter Function Set

public section

/-! ### The generalized Lozi map `y_{n+1} = (3/2)|y_n| + (1/2)y_n - y_{n-1}` -/

/-- Companion map on `ℝ²` for the generalized Lozi equation
`y_{n+1} = (3 / 2) * |y_n| + (1 / 2) * y_n - y_{n-1}`. -/
noncomputable def eqLexMap (p : ℝ × ℝ) : ℝ × ℝ :=
  genLoziMap (3 / 2) (1 / 2) (-1) 0 p

lemma eqLexMap_def : eqLexMap = genLoziMap (3 / 2) (1 / 2) (-1) 0 := by rfl

@[simp] lemma eqLexMap_apply (x y : ℝ) :
    eqLexMap (x, y) = (y, 3 / 2 * |y| + 1 / 2 * y - x) := by
  simp [eqLexMap, genLoziMap_apply]
  ring

private lemma eqLexMap_fst (p : ℝ × ℝ) : (eqLexMap p).1 = p.2 := by
  rcases p with ⟨x, y⟩
  simp

/-- Fixed points of `eqLexMap` are precisely the points `(x, x)` with `x ≥ 0`. -/
theorem eqLexMap_isFixedPt_iff {p : ℝ × ℝ} :
    IsFixedPt eqLexMap p ↔ p.1 = p.2 ∧ 0 ≤ p.1 := by
  rcases p with ⟨x, y⟩
  constructor
  · intro hp
    have hp' : (y, 3 / 2 * |y| + 1 / 2 * y - x) = (x, y) := by
      simpa [IsFixedPt, eqLexMap_apply] using hp
    rcases Prod.mk.inj hp' with ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    by_contra hx
    push Not at hx
    have hy : y < 0 := h1.symm ▸ hx
    rw [abs_of_neg hy] at h2
    linarith
  · rintro ⟨hxy, hx⟩
    dsimp at hxy hx
    have hy : 0 ≤ y := hxy ▸ hx
    simp only [IsFixedPt, eqLexMap_apply, abs_of_nonneg hy]
    exact Prod.ext hxy.symm (by linarith)

/-! ### Six-case divergence proof for non-equilibrium orbits -/

private lemma eqLexMap_tendsto_of_iterate {p : ℝ × ℝ} {k : ℕ}
    (h : Tendsto (fun n ↦ (eqLexMap^[n] (eqLexMap^[k] p)).1) atTop atTop) :
    Tendsto (fun n ↦ (eqLexMap^[n] p).1) atTop atTop := by
  have hEq : (fun n ↦ (eqLexMap^[n + k] p).1) = fun n ↦ (eqLexMap^[n] (eqLexMap^[k] p)).1 := by
    ext n
    rw [Function.iterate_add_apply]
  exact (tendsto_add_atTop_iff_nat k).mp (hEq ▸ h)

private lemma eqLexMap_tendsto_of_step {p : ℝ × ℝ}
    (h : Tendsto (fun n ↦ (eqLexMap^[n] (eqLexMap p)).1) atTop atTop) :
    Tendsto (fun n ↦ (eqLexMap^[n] p).1) atTop atTop :=
  eqLexMap_tendsto_of_iterate (k := 1) (by simpa using h)

private lemma eqLexMap_iterate_case1 {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (n : ℕ) :
    eqLexMap^[n] (x, y) = (x + (n : ℝ) * (y - x), x + ((n : ℝ) + 1) * (y - x)) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, eqLexMap_apply]
    have hnonneg : 0 ≤ x + ((k : ℝ) + 1) * (y - x) := by
      have : 0 ≤ ((k : ℝ) + 1) * (y - x) := by positivity
      linarith
    rw [abs_of_nonneg hnonneg]
    push_cast
    exact Prod.ext rfl (by ring)

private lemma eqLexMap_tendsto_case1 {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Tendsto (fun n ↦ (eqLexMap^[n] (x, y)).1) atTop atTop := by
  have hEq : (fun n ↦ (eqLexMap^[n] (x, y)).1) = fun n : ℕ ↦ x + (n : ℝ) * (y - x) := by
    ext n
    rw [eqLexMap_iterate_case1 hx hxy n]
  rw [hEq]
  exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hxy))

private lemma eqLexMap_tendsto_case2 {x y : ℝ} (h : (x ≤ 0 ∧ 0 < y) ∨ (x < 0 ∧ 0 ≤ y)) :
    Tendsto (fun n ↦ (eqLexMap^[n] (x, y)).1) atTop atTop := by
  apply eqLexMap_tendsto_of_step
  have hy : 0 ≤ y := by rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
  have hstep : eqLexMap (x, y) = (y, 2 * y - x) := by
    rw [eqLexMap_apply, abs_of_nonneg hy]
    exact Prod.ext rfl (by ring)
  rw [hstep]
  apply eqLexMap_tendsto_case1 hy
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

private lemma eqLexMap_tendsto_case3 {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0)
    (hne : x < 0 ∨ y < 0) :
    Tendsto (fun n ↦ (eqLexMap^[n] (x, y)).1) atTop atTop := by
  apply eqLexMap_tendsto_of_step
  have hstep : eqLexMap (x, y) = (y, -y - x) := by
    rw [eqLexMap_apply, abs_of_nonpos hy]
    exact Prod.ext rfl (by ring)
  rw [hstep]
  apply eqLexMap_tendsto_case2
  left
  refine ⟨hy, ?_⟩
  rcases hne with hx | hy' <;> linarith

private lemma eqLexMap_tendsto_case5 {x y : ℝ} (hyx : y ≤ x) (hx : x ≤ 0)
    (hne : x < 0 ∨ y < 0) :
    Tendsto (fun n ↦ (eqLexMap^[n] (x, y)).1) atTop atTop := by
  apply eqLexMap_tendsto_of_step
  have hy : y ≤ 0 := le_trans hyx hx
  have hstep : eqLexMap (x, y) = (y, -y - x) := by
    rw [eqLexMap_apply, abs_of_nonpos hy]
    exact Prod.ext rfl (by ring)
  rw [hstep]
  apply eqLexMap_tendsto_case2
  left
  refine ⟨hy, ?_⟩
  rcases hne with hx' | hy' <;> linarith

private lemma eqLexMap_tendsto_case4 {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) :
    Tendsto (fun n ↦ (eqLexMap^[n] (x, y)).1) atTop atTop := by
  set ε : ℝ := x - y
  have hε : 0 < ε := by dsimp [ε]; linarith
  set N : ℕ := ⌊y / ε⌋₊
  have hN_le : (N : ℝ) * ε ≤ y := by
    have h1 : (N : ℝ) ≤ y / ε := Nat.floor_le (div_nonneg hy hε.le)
    exact (le_div_iff₀ hε).mp h1
  have hN_lt : y < ((N : ℝ) + 1) * ε := by
    have h1 : y / ε < (N : ℝ) + 1 := Nat.lt_floor_add_one (y / ε)
    exact (div_lt_iff₀ hε).mp h1
  have hiter : ∀ k : ℕ, k ≤ N + 1 →
      eqLexMap^[k] (x, y) = (x - (k : ℝ) * ε, y - (k : ℝ) * ε) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ N := Nat.lt_succ_iff.mp hk
      rw [iterate_succ_apply', ih (Nat.le_succ_of_le hm), eqLexMap_apply]
      have hm_le : (m : ℝ) * ε ≤ y := by
        have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
        exact le_trans (mul_le_mul_of_nonneg_right hmN hε.le) hN_le
      rw [abs_of_nonneg (by linarith)]
      push_cast
      exact Prod.ext (by dsimp [ε]; ring) (by dsimp [ε]; ring)
  have hN1 := hiter (N + 1) le_rfl
  set u : ℝ := x - ((N + 1 : ℕ) : ℝ) * ε
  set v : ℝ := y - ((N + 1 : ℕ) : ℝ) * ε
  have hu : 0 ≤ u := by
    have : u = y - (N : ℝ) * ε := by dsimp [u, ε]; push_cast; ring
    linarith
  have hv : v < 0 := by
    have : v = y - ((N : ℝ) + 1) * ε := by dsimp [v]; push_cast; ring
    linarith
  apply eqLexMap_tendsto_of_iterate (k := N + 1)
  rw [hN1]
  apply eqLexMap_tendsto_of_step
  have hstep1 : eqLexMap (u, v) = (v, -v - u) := by
    rw [eqLexMap_apply, abs_of_neg hv]
    exact Prod.ext rfl (by ring)
  rw [hstep1]
  rcases le_or_gt 0 (-v - u) with hvu | hvu
  · exact eqLexMap_tendsto_case2 (Or.inr ⟨hv, hvu⟩)
  · apply eqLexMap_tendsto_of_step
    have hstep2 : eqLexMap (v, -v - u) = (-v - u, u) := by
      rw [eqLexMap_apply, abs_of_neg hvu]
      exact Prod.ext rfl (by ring)
    rw [hstep2]
    exact eqLexMap_tendsto_case2 (Or.inr ⟨hvu, hu⟩)

private lemma eqLexMap_tendsto_case6 {x y : ℝ} (hy : y < 0) :
    Tendsto (fun n ↦ (eqLexMap^[n] (x, y)).1) atTop atTop := by
  apply eqLexMap_tendsto_of_step
  have hstep : eqLexMap (x, y) = (y, -y - x) := by
    rw [eqLexMap_apply, abs_of_neg hy]
    exact Prod.ext rfl (by ring)
  rw [hstep]
  rcases lt_or_ge (x + y) 0 with hsum | hsum
  · exact eqLexMap_tendsto_case2 (Or.inl ⟨hy.le, by linarith⟩)
  · rcases le_total y (-y - x) with hcmp | hcmp
    · exact eqLexMap_tendsto_case3 hcmp (by linarith) (Or.inl hy)
    · exact eqLexMap_tendsto_case5 hcmp hy.le (Or.inl hy)

/-- Every non-equilibrium orbit of `eqLexMap` has first coordinate diverging to `+∞`. -/
theorem eqLexMap_tendsto_atTop_of_not_isFixedPt {p : ℝ × ℝ} (hp : ¬ IsFixedPt eqLexMap p) :
    Tendsto (fun n ↦ (eqLexMap^[n] p).1) atTop atTop := by
  rcases p with ⟨x, y⟩
  rw [eqLexMap_isFixedPt_iff] at hp
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact eqLexMap_tendsto_case1 hx hxy
    · exact False.elim (hp ⟨rfl, hx⟩)
    · exact eqLexMap_tendsto_case4 hy hyx
  · rcases eq_or_lt_of_le hx with rfl | _
    · exact eqLexMap_tendsto_case5 hy.le le_rfl (Or.inr hy)
    · exact eqLexMap_tendsto_case6 hy
  · exact eqLexMap_tendsto_case2 (Or.inr ⟨hx, hy⟩)
  · rcases le_total x y with hxy | hyx
    · exact eqLexMap_tendsto_case3 hxy hy.le (Or.inl hx)
    · exact eqLexMap_tendsto_case5 hyx hx.le (Or.inl hx)

/-- Every non-equilibrium orbit of `eqLexMap` has both coordinates diverging to `+∞`. -/
theorem eqLexMap_tendsto_atTop_pair_of_not_isFixedPt {p : ℝ × ℝ} (hp : ¬ IsFixedPt eqLexMap p) :
    Tendsto (fun n ↦ (eqLexMap^[n] p).1) atTop atTop ∧
      Tendsto (fun n ↦ (eqLexMap^[n] p).2) atTop atTop := by
  have h1 := eqLexMap_tendsto_atTop_of_not_isFixedPt hp
  refine ⟨h1, ?_⟩
  have hEq : (fun n ↦ (eqLexMap^[n] p).2) = fun n ↦ (eqLexMap^[n + 1] p).1 := by
    ext n
    rw [iterate_succ_apply', eqLexMap_fst]
  rw [hEq]
  exact (tendsto_add_atTop_iff_nat 1).mpr h1

/-! ### Dynamics of the max-type family `x_{n+1} = max{x_n^3, A} / (x_n x_{n-1})` -/

/-- Fixed points of `x_{n+1} = max{x_n^3, A} / (x_n x_{n-1})` in `(0, ∞)²` are precisely the
diagonal points `(x, x)` with `A^(1/3) ≤ x`. -/
theorem maxCubicMap_isFixedPt_iff {A : ℝ} (hA : 0 < A) {p : Ioi (0 : ℝ) × Ioi (0 : ℝ)} :
    IsFixedPt (maxTypeMap 3 1 1 A 1 hA zero_lt_one) p ↔
      p.1 = p.2 ∧ A ^ ((1 : ℝ) / 3) ≤ p.1.1 := by
  have hconj := eqLex_isTopologicalConjugacy_maxFamily hA
  rw [← eqLexMap_def] at hconj
  rw [hconj.isFixedPt_iff, eqLexMap_isFixedPt_iff]
  simp only [logAffineHomeomorph_fst, logAffineHomeomorph_snd]
  have hlog : ∀ u : Ioi (0 : ℝ),
      Real.logb (Real.exp 1) (u.1 ^ ((3 : ℝ) / 2)) + -Real.log A / 2 =
        (3 / 2) * (Real.log u.1 - Real.log (A ^ ((1 : ℝ) / 3))) := by
    intro u
    rw [Real.logb, Real.log_exp, div_one, Real.log_rpow u.2, Real.log_rpow hA]
    ring
  rw [hlog p.1, hlog p.2]
  constructor
  · rintro ⟨heq, hge⟩
    have hlogeq : Real.log p.1.1 = Real.log p.2.1 := by linarith
    have hval : p.1.1 = p.2.1 := Real.log_injOn_pos p.1.2 p.2.2 hlogeq
    have hlogle : Real.log (A ^ ((1 : ℝ) / 3)) ≤ Real.log p.1.1 := by linarith
    exact ⟨Subtype.ext hval,
      (Real.log_le_log_iff (Real.rpow_pos_of_pos hA _) p.1.2).mp hlogle⟩
  · rintro ⟨h12, hle⟩
    have hlogle : Real.log (A ^ ((1 : ℝ) / 3)) ≤ Real.log p.1.1 :=
      (Real.log_le_log_iff (Real.rpow_pos_of_pos hA _) p.1.2).mpr hle
    exact ⟨by rw [h12], by linarith⟩

/-- Every non-equilibrium orbit of `x_{n+1} = max{x_n^3, A} / (x_n x_{n-1})` in `(0, ∞)²` has
first coordinate diverging to `+∞`. -/
theorem maxCubicMap_tendsto_atTop_of_not_isFixedPt {A : ℝ} (hA : 0 < A)
    {p : Ioi (0 : ℝ) × Ioi (0 : ℝ)}
    (hp : ¬ IsFixedPt (maxTypeMap 3 1 1 A 1 hA zero_lt_one) p) :
    Tendsto (fun n ↦ ((maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n] p).1.1) atTop atTop := by
  have hconj := eqLex_isTopologicalConjugacy_maxFamily hA
  rw [← eqLexMap_def] at hconj
  set φ := logAffineHomeomorph (A := Real.exp 1) (p := -Real.log A / 2) (q := (3 : ℝ) / 2)
    (Real.exp_pos 1) (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)) (by norm_num)
  have hp' : ¬ IsFixedPt eqLexMap (φ p) := fun h ↦ hp (hconj.isFixedPt_iff.mpr h)
  have hlim := eqLexMap_tendsto_atTop_of_not_isFixedPt hp'
  have hEq : (fun n ↦ ((maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n] p).1.1) =
      fun n ↦ Real.exp (((eqLexMap^[n] (φ p)).1 - (-Real.log A / 2)) / (3 / 2)) := by
    ext n
    have hiter : (maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n] p = φ.symm (eqLexMap^[n] (φ p)) := by
      have heq := (hconj.iterate n).eq p
      exact (φ.symm_apply_apply _).symm.trans (congrArg φ.symm heq)
    rw [hiter, logAffineHomeomorph_symm_fst, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp,
      one_mul]
  rw [hEq]
  have harg : Tendsto (fun n ↦ ((eqLexMap^[n] (φ p)).1 - (-Real.log A / 2)) / (3 / 2))
      atTop atTop := by
    have hsub : Tendsto (fun n ↦ (eqLexMap^[n] (φ p)).1 + Real.log A / 2) atTop atTop :=
      hlim.atTop_add tendsto_const_nhds
    have hdiv := hsub.atTop_mul_const (show (0 : ℝ) < (3 / 2)⁻¹ by norm_num)
    simpa [sub_neg_eq_add, div_eq_mul_inv] using hdiv
  exact Real.tendsto_exp_atTop.comp harg

/-- Every non-equilibrium orbit of `x_{n+1} = max{x_n^3, A} / (x_n x_{n-1})` in `(0, ∞)²` has
both coordinates diverging to `+∞`. -/
theorem maxCubicMap_tendsto_atTop_pair_of_not_isFixedPt {A : ℝ} (hA : 0 < A)
    {p : Ioi (0 : ℝ) × Ioi (0 : ℝ)}
    (hp : ¬ IsFixedPt (maxTypeMap 3 1 1 A 1 hA zero_lt_one) p) :
    Tendsto (fun n ↦ ((maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n] p).1.1) atTop atTop ∧
      Tendsto (fun n ↦ ((maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n] p).2.1) atTop atTop := by
  have h1 := maxCubicMap_tendsto_atTop_of_not_isFixedPt hA hp
  refine ⟨h1, ?_⟩
  have hEq : (fun n ↦ ((maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n] p).2.1) =
      fun n ↦ ((maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n + 1] p).1.1 := by
    ext n
    rw [iterate_succ_apply', maxTypeMap_fst]
  rw [hEq]
  exact (tendsto_add_atTop_iff_nat 1).mpr h1

/-- Dichotomy for `x_{n+1} = max{x_n^3, A} / (x_n x_{n-1})` ($A > 0$): every positive initial
condition is either an equilibrium point `(x, x)` with `x ≥ A^(1/3)` or generates an orbit
diverging to `+∞`. -/
theorem cor_max_cubic_dichotomy {A : ℝ} (hA : 0 < A) (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    IsFixedPt (maxTypeMap 3 1 1 A 1 hA zero_lt_one) p ∨
      Tendsto (fun n ↦ ((maxTypeMap 3 1 1 A 1 hA zero_lt_one)^[n] p).1.1) atTop atTop := by
  by_cases hp : IsFixedPt (maxTypeMap 3 1 1 A 1 hA zero_lt_one) p
  · exact Or.inl hp
  · exact Or.inr (maxCubicMap_tendsto_atTop_of_not_isFixedPt hA hp)

end

end Papers.arxiv_2209_03582
