module

public import Papers.arxiv_2205_15033.Defs

import Mathlib.Analysis.Convex.Topology

/-!
# Interpolation Conditions for `L`-`QG⁺` Convex Functions

Formalization of the interpolation / extension characterization for `L`-`QG⁺` convex functions from
Baptiste Goujaud, Adrien Taylor, and Aymeric Dieuleveut, *Optimal first-order methods for convex
functions with a quadratic upper bound* (`arXiv:2205.15033`, math.OC, 2022), Section 2.4 and
Appendix E, together with compiling counterexamples to the unamended sufficiency statement.

## Main declarations

* `Papers.arxiv_2205_15033.interp_conditions_of_exists_qg`: necessary conditions for a family
  `(x_i, g_i, f_i)_{i ∈ I}` to be interpolated by an `L`-`QG⁺` convex function — convex
  subgradient consistency, the `QG⁺` co-coercive inequality at stationary indices, and strict
  suboptimality of non-stationary points.
* `Papers.arxiv_2205_15033.interp_counterexample_finite_zero_subopt`: finite (`Fin 2`)
  counterexample in `ℝ¹` showing that the two unamended inequalities do not suffice when a
  non-stationary point shares the minimum value.
* `Papers.arxiv_2205_15033.interp_counterexample_infinite_index`: infinite (`ℕ`) counterexample
  in `ℝ¹` showing that even with strict suboptimality, finiteness of the index set is needed for
  sufficiency.
* `Papers.arxiv_2205_15033.convexOn_infDist_sq`: convexity of `z ↦ (Metric.infDist z C) ^ 2` for
  any nonempty convex set `C` in a real normed space.
* `Papers.arxiv_2205_15033.exists_convex_isQuadUpperBounded_interp_iff`: sharp necessary and
  sufficient interpolation characterization for finite index sets `[Finite I]` on any real inner
  product space, assuming nonempty stationary set `∃ k, g k = 0`.

## Source correspondence

From `core.tex` and `appendix.tex` (`arXiv:2205.15033`):

* Section `\label{subsec:Interpol}` & Appendix `\label{apx:interpolation_conditions}`
  (`\label{thm:interp}`, `core.tex:352-362`, `appendix.tex:446-506`):
  `interp_conditions_of_exists_qg`, `interp_counterexample_finite_zero_subopt`,
  `interp_counterexample_infinite_index`, `convexOn_infDist_sq`,
  `exists_convex_isQuadUpperBounded_interp_iff`.

## Formalization Notes

In `\label{thm:interp}` (`core.tex:352-362`, `appendix.tex:446-506`), the sufficiency direction
requires two additional conditions absent from the printed statement: (1) strict suboptimality
`fv k < fv i` whenever `g k = 0` and `g i ≠ 0` (otherwise the constructive parameter `μ` vanishes,
witnessed by `interp_counterexample_finite_zero_subopt`), and (2) finiteness of the index set `I`
(otherwise the infimum defining `μ` may vanish even under strict suboptimality, witnessed by
`interp_counterexample_infinite_index`). Both conditions are included in the sharp biconditional
`exists_convex_isQuadUpperBounded_interp_iff`. See `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2205_15033

/-! ### Forward interpolation conditions -/

section Forward

/-- Necessary conditions for a family `(x_i, g_i, fv_i)_{i ∈ I}` in a real inner product space to
be interpolated by a convex `L`-`QG⁺` function (`L > 0`): subgradient consistency, the `QG⁺`
co-coercive inequality at stationary points (`g i = 0`), and strict suboptimality `fv k < fv i`
whenever `g k = 0` and `g i ≠ 0`. -/
theorem interp_conditions_of_exists_qg {I : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 < L) {x g : I → E} {fv : I → ℝ}
    (hex : ∃ f : E → ℝ, ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded L f ∧
      ∀ i, f (x i) = fv i ∧ g i ∈ Optimization.hilbertSubdiff f (x i)) :
    (∀ i j, fv j + ⟪g j, x i - x j⟫ ≤ fv i) ∧
      (∀ i j, g i = 0 → fv j + ⟪g j, x i - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fv i) ∧
      (∀ i k, g k = 0 → g i ≠ 0 → fv k < fv i) := by
  obtain ⟨f, _, hf_qg, hinterp⟩ := hex
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hinterp j).2 (x i)
    rwa [(hinterp j).1, (hinterp i).1] at hsub
  · intro i j hgi
    have hxi_min : x i ∈ minimizerSet f := by
      rw [mem_minimizerSet_iff_zero_mem_hilbertSubdiff, ← hgi]
      exact (hinterp i).2
    have hsub := hf_qg.subgrad_ineq hL hxi_min (hinterp j).2
    rwa [(hinterp j).1, (hinterp i).1] at hsub
  · intro i k hgk hgi
    have hxk_min : x k ∈ minimizerSet f := by
      rw [mem_minimizerSet_iff_zero_mem_hilbertSubdiff, ← hgk]
      exact (hinterp k).2
    have hle : fv k ≤ fv i := by
      rw [← (hinterp k).1, ← (hinterp i).1]
      exact le_of_mem_minimizerSet hxk_min (x i)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hxi_min : x i ∈ minimizerSet f := by
      rw [mem_minimizerSet_iff]
      intro y
      rw [(hinterp i).1, ← heq, ← (hinterp k).1]
      exact le_of_mem_minimizerSet hxk_min y
    have hsing := hf_qg.hilbertSubdiff_eq_singleton_zero hxi_min
    have hmem : g i ∈ ({0} : Set E) := hsing ▸ (hinterp i).2
    exact hgi (Set.mem_singleton_iff.mp hmem)

end Forward

/-! ### Counterexamples to the unamended sufficiency statement -/

section Counterexamples

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) :
    ⟪u, v⟫ = u 0 * v 0 := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

private lemma norm_sq_fin1 (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Finite (`Fin 2`) counterexample in `ℝ¹` to unamended sufficiency with `L = 1`:
`x = ![0, 2]`, `g = ![0, 1]`, `fv = ![0, 0]` satisfy both printed interpolation inequalities and
`∃ k, g k = 0`, yet admit no convex `1`-`QG⁺` interpolant because `g 1 ≠ 0` while `fv 1 = fv 0`. -/
theorem interp_counterexample_finite_zero_subopt :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let fv : Fin 2 → ℝ := ![0, 0]
    (∃ k : Fin 2, g k = 0) ∧
      (∀ i j : Fin 2, fv j + ⟪g j, x i - x j⟫ ≤ fv i) ∧
      (∀ i j : Fin 2, g i = 0 →
        fv j + ⟪g j, x i - x j⟫ + (1 / (2 * (1 : ℝ))) * ‖g j‖ ^ 2 ≤ fv i) ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded 1 f ∧
        ∀ i, f (x i) = fv i ∧ g i ∈ Optimization.hilbertSubdiff f (x i) := by
  intro x g fv
  have hg0 : g 0 = 0 := by
    ext j
    fin_cases j
    simp [g]
  have hg1_ne : g 1 ≠ 0 := by
    intro h
    have h0 : (g 1) 0 = 0 := by rw [h]; rfl
    simp [g] at h0
  refine ⟨⟨0, hg0⟩, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [x, g, fv, inner_fin1, PiLp.sub_apply]
  · intro i j hgi
    fin_cases i
    · fin_cases j <;> simp [x, g, fv, inner_fin1, norm_sq_fin1, PiLp.sub_apply]
      norm_num
    · exact False.elim (hg1_ne hgi)
  · intro hex
    have hstrict := (interp_conditions_of_exists_qg zero_lt_one hex).2.2 1 0 hg0 hg1_ne
    simp [fv] at hstrict

/-- Infinite (`ℕ`) counterexample in `ℝ¹` to unamended sufficiency with `L = 2`:
`(x 0, g 0, fv 0) = (0, 0, 0)` and `(x (n+1), g (n+1), fv (n+1)) = (1 + 1/(n+1), 1, 1/(n+1))`
satisfy both printed interpolation inequalities, `∃ k, g k = 0`, and strict suboptimality
`g k = 0 → g i ≠ 0 → fv k < fv i`, yet admit no convex `2`-`QG⁺` interpolant. -/
theorem interp_counterexample_infinite_index :
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
      match n with
      | 0 => 0
      | m + 1 => WithLp.toLp 2 ![1 + 1 / (m + 1 : ℝ)]
    let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
      match n with
      | 0 => 0
      | _ + 1 => WithLp.toLp 2 ![1]
    let fv : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 0
      | m + 1 => 1 / (m + 1 : ℝ)
    (∃ k : ℕ, g k = 0) ∧
      (∀ i j : ℕ, fv j + ⟪g j, x i - x j⟫ ≤ fv i) ∧
      (∀ i j : ℕ, g i = 0 →
        fv j + ⟪g j, x i - x j⟫ + (1 / (2 * (2 : ℝ))) * ‖g j‖ ^ 2 ≤ fv i) ∧
      (∀ i k : ℕ, g k = 0 → g i ≠ 0 → fv k < fv i) ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded 2 f ∧
        ∀ i, f (x i) = fv i ∧ g i ∈ Optimization.hilbertSubdiff f (x i) := by
  intro x g fv
  have hg_succ_ne : ∀ m : ℕ, g (m + 1) ≠ 0 := fun m h ↦ by
    have h0 : (g (m + 1)) 0 = 0 := by rw [h]; rfl
    simp [g] at h0
  refine ⟨⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases j with
    | zero =>
      cases i with
      | zero => simp [x, g, fv]
      | succ n =>
        simp only [x, g, fv, inner_zero_left, add_zero]
        positivity
    | succ m =>
      cases i with
      | zero =>
        simp only [x, g, fv, inner_fin1, PiLp.sub_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, one_mul]
        linarith
      | succ n =>
        simp only [x, g, fv, inner_fin1, PiLp.sub_apply, Matrix.cons_val_zero, one_mul]
        linarith
  · intro i j hgi
    cases i with
    | zero =>
      cases j with
      | zero => simp [x, g, fv]
      | succ m =>
        simp only [x, g, fv, inner_fin1, norm_sq_fin1, PiLp.sub_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, one_mul]
        linarith
    | succ n => exact False.elim (hg_succ_ne n hgi)
  · intro i k hgk hgi
    cases k with
    | zero =>
      cases i with
      | zero => exact False.elim (hgi rfl)
      | succ n =>
        simp only [fv]
        positivity
    | succ m => exact False.elim (hg_succ_ne m hgk)
  · rintro ⟨f, hf_conv, hf_qg, hinterp⟩
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    have hx0_min : x 0 ∈ minimizerSet f := by
      rw [mem_minimizerSet_iff_zero_mem_hilbertSubdiff]
      exact (hinterp 0).2
    have hfx0 : f (x 0) = 0 := (hinterp 0).1
    have hfp_ge : 0 ≤ f p := by
      have := le_of_mem_minimizerSet hx0_min p
      rwa [hfx0] at this
    have hfp_le : ∀ n : ℕ, f p ≤ 1 / (n + 2 : ℝ) := fun n ↦ by
      have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      set a : ℝ := 1 / (n + 2 : ℝ)
      set b : ℝ := (n + 1 : ℝ) / (n + 2 : ℝ)
      have ha : 0 ≤ a := by positivity
      have hb : 0 ≤ b := by positivity
      have hab : a + b = 1 := by
        simp only [a, b]
        field_simp [hn2.ne']
        ring
      have hp_comb : p = a • x 0 + b • x (n + 1) := by
        ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simp only [p, x, a, b, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          mul_zero, zero_add, Matrix.cons_val_zero]
        field_simp [hn1.ne', hn2.ne']
        ring
      have hconv := hf_conv.2 (mem_univ (x 0)) (mem_univ (x (n + 1))) ha hb hab
      rw [← hp_comb, hfx0, (hinterp (n + 1)).1] at hconv
      simp only [fv, smul_eq_mul, mul_zero, zero_add, b] at hconv
      have hrhs : (n + 1 : ℝ) / (n + 2 : ℝ) * (1 / (n + 1 : ℝ)) = 1 / (n + 2 : ℝ) := by
        field_simp [hn1.ne', hn2.ne']
      linarith
    have hfp_zero : f p = 0 := by
      refine le_antisymm ?_ hfp_ge
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / f p)
      have h1 : 1 / (n + 2 : ℝ) < f p := by
        have hlt : 1 / f p < (n + 2 : ℝ) := by linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
        have hmul := (div_lt_iff₀ hpos).mp hlt
        linarith
      linarith [hfp_le n]
    have hp_min : p ∈ minimizerSet f := by
      rw [mem_minimizerSet_iff]
      intro y
      rw [hfp_zero, ← hfx0]
      exact le_of_mem_minimizerSet hx0_min y
    have hsub := hf_qg.subgrad_ineq (by norm_num : (0 : ℝ) < 2) hp_min (hinterp 1).2
    rw [(hinterp 1).1, hfp_zero] at hsub
    simp only [x, g, fv, p, inner_fin1, norm_sq_fin1, PiLp.sub_apply,
      Matrix.cons_val_zero, Nat.cast_zero, zero_add, div_one] at hsub
    norm_num at hsub

end Counterexamples

/-! ### Convexity of squared distance to a convex set -/

section DistanceConvexity

/-- For any nonempty convex set `C` in a real seminormed space, the distance function
`z ↦ Metric.infDist z C` is convex on `Set.univ`. -/
theorem convexOn_infDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hne : C.Nonempty) (hC : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun z ↦ Metric.infDist z C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨p, hp, hxp⟩ :=
    (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (Metric.infDist x C) hε2)
  obtain ⟨q, hq, hyq⟩ :=
    (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (Metric.infDist y C) hε2)
  have hpq : a • p + b • q ∈ C := hC hp hq ha hb hab
  have hle : Metric.infDist (a • x + b • y) C ≤ ‖(a • x + b • y) - (a • p + b • q)‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := a • x + b • y) hpq
  have hsplit : (a • x + b • y) - (a • p + b • q) = a • (x - p) + b • (y - q) := by
    rw [smul_sub, smul_sub]
    abel
  have hnorm : ‖(a • x + b • y) - (a • p + b • q)‖ ≤ a * dist x p + b * dist y q := by
    rw [hsplit]
    calc ‖a • (x - p) + b • (y - q)‖
        ≤ ‖a • (x - p)‖ + ‖b • (y - q)‖ := norm_add_le _ _
      _ = a * ‖x - p‖ + b * ‖y - q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * dist x p + b * dist y q := by simp only [dist_eq_norm]
  have hbound : a * dist x p + b * dist y q ≤
      a * (Metric.infDist x C + ε / 2) + b * (Metric.infDist y C + ε / 2) :=
    add_le_add (mul_le_mul_of_nonneg_left hxp.le ha) (mul_le_mul_of_nonneg_left hyq.le hb)
  have hsum : a * (Metric.infDist x C + ε / 2) + b * (Metric.infDist y C + ε / 2) =
      a * Metric.infDist x C + b * Metric.infDist y C + ε / 2 := by
    calc a * (Metric.infDist x C + ε / 2) + b * (Metric.infDist y C + ε / 2)
        = a * Metric.infDist x C + b * Metric.infDist y C + (a + b) * (ε / 2) := by ring
      _ = a * Metric.infDist x C + b * Metric.infDist y C + ε / 2 := by rw [hab, one_mul]
  linarith

/-- For any nonempty convex set `C` in a real seminormed space, the squared distance function
`z ↦ (Metric.infDist z C) ^ 2` is convex on `Set.univ`. -/
theorem convexOn_infDist_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hne : C.Nonempty) (hC : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun z ↦ (Metric.infDist z C) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : Metric.infDist (a • x + b • y) C ≤
      a * Metric.infDist x C + b * Metric.infDist y C := by
    simpa only [smul_eq_mul] using
      (convexOn_infDist hne hC).2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 : (Metric.infDist (a • x + b • y) C) ^ 2 ≤
      (a * Metric.infDist x C + b * Metric.infDist y C) ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg h1 2
  have h3 : (a * Metric.infDist x C + b * Metric.infDist y C) ^ 2 ≤
      a * (Metric.infDist x C) ^ 2 + b * (Metric.infDist y C) ^ 2 := by
    have hdiff : a * (Metric.infDist x C) ^ 2 + b * (Metric.infDist y C) ^ 2 -
        (a * Metric.infDist x C + b * Metric.infDist y C) ^ 2 =
        a * b * (Metric.infDist x C - Metric.infDist y C) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (Metric.infDist x C - Metric.infDist y C)]
  exact h2.trans h3

end DistanceConvexity

/-! ### Repaired biconditional interpolation theorem -/

section Biconditional

private lemma affine_combo_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (hab : a + b = 1) (u v w : E) :
    (a • u + b • v) - w = a • (u - w) + b • (v - w) := by
  calc (a • u + b • v) - w = a • u + b • v - (a + b) • w := by rw [hab, one_smul]
    _ = a • u + b • v - (a • w + b • w) := by rw [add_smul]
    _ = a • (u - w) + b • (v - w) := by rw [smul_sub, smul_sub]; abel

private lemma le_add_half_mul_infDist_sq {E : Type*} [SeminormedAddCommGroup E]
    {L a b : ℝ} (hL : 0 < L) {C : Set E} (hne : C.Nonempty) {y : E}
    (hbound : ∀ z ∈ C, a ≤ b + (L / 2) * ‖y - z‖ ^ 2) :
    a ≤ b + (L / 2) * (Metric.infDist y C) ^ 2 := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set d : ℝ := Metric.infDist y C
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  set δ : ℝ := min 1 (ε / (L * (d + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  obtain ⟨z, hz, hyz⟩ := (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right d hδ_pos)
  rw [dist_eq_norm] at hyz
  have hsq : ‖y - z‖ ^ 2 < (d + δ) ^ 2 := pow_lt_pow_left₀ hyz (norm_nonneg _) two_ne_zero
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (L * (d + 1)) := min_le_right _ _
  have hprod : L * (d + 1) * δ ≤ ε := (le_div_iff₀' (by positivity)).mp hδ_le2
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith [hδ_pos.le, hδ_le1]
  have hdiff : (L / 2) * (d + δ) ^ 2 - (L / 2) * d ^ 2 ≤ ε := by
    have h1 : (L / 2) * (d + δ) ^ 2 - (L / 2) * d ^ 2 = L * d * δ + (L / 2) * δ ^ 2 := by ring
    rw [h1]
    have h2 : (L / 2) * δ ^ 2 ≤ L * δ := by nlinarith [hδ_sq, hδ_pos.le, hL.le]
    nlinarith
  have hlt : (L / 2) * ‖y - z‖ ^ 2 < (L / 2) * (d + δ) ^ 2 :=
    mul_lt_mul_of_pos_left hsq (by positivity)
  linarith [hbound z hz]

private lemma convexOn_finset_sup' {I E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset I} (hs : s.Nonempty) {φ : I → E → ℝ}
    (hφ : ∀ j ∈ s, ConvexOn ℝ Set.univ (φ j)) :
    ConvexOn ℝ Set.univ (fun z ↦ s.sup' hs fun j ↦ φ j z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine Finset.sup'_le hs _ fun j hj ↦ ?_
  have hconv : φ j (a • x + b • y) ≤ a * φ j x + b * φ j y := by
    simpa only [smul_eq_mul] using (hφ j hj).2 (mem_univ x) (mem_univ y) ha hb hab
  have hle_x : φ j x ≤ s.sup' hs fun i ↦ φ i x := Finset.le_sup' (fun i ↦ φ i x) hj
  have hle_y : φ j y ≤ s.sup' hs fun i ↦ φ i y := Finset.le_sup' (fun i ↦ φ i y) hj
  exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hle_x ha)
    (mul_le_mul_of_nonneg_left hle_y hb))

private lemma interp_halfspace_le_on_hull {I E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L fStar : ℝ} {x g : I → E} {fv : I → ℝ}
    (hstat_val : ∀ k, g k = 0 → fv k = fStar)
    (hqg : ∀ i j, g i = 0 → fv j + ⟪g j, x i - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fv i)
    {j : I} {z : E} (hz : z ∈ convexHull ℝ (x '' {k : I | g k = 0})) :
    fv j + ⟪g j, z - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar := by
  let H : Set E := {w : E | fv j + ⟪g j, w - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar}
  have hH_conv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    change fv j + ⟪g j, (a • u + b • v) - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar
    rw [affine_combo_sub hab u v (x j), inner_add_right, inner_smul_right, inner_smul_right]
    have hu' : fv j + ⟪g j, u - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar := hu
    have hv' : fv j + ⟪g j, v - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar := hv
    have hcomb : a * (fv j + ⟪g j, u - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2) +
        b * (fv j + ⟪g j, v - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2) ≤
        a * fStar + b * fStar :=
      add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
    have hlhs : a * (fv j + ⟪g j, u - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2) +
        b * (fv j + ⟪g j, v - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2) =
        (a + b) * fv j + a * ⟪g j, u - x j⟫ + b * ⟪g j, v - x j⟫ +
          (a + b) * ((1 / (2 * L)) * ‖g j‖ ^ 2) := by ring
    rw [hlhs, hab, one_mul] at hcomb
    have hrhs : a * fStar + b * fStar = fStar := by
      calc a * fStar + b * fStar = (a + b) * fStar := by ring
        _ = fStar := by rw [hab, one_mul]
    linarith
  have hsub : x '' {k : I | g k = 0} ⊆ H := by
    rintro _ ⟨k, hk, rfl⟩
    change fv j + ⟪g j, x k - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar
    rw [← hstat_val k hk]
    exact hqg k j hk
  exact convexHull_min hsub hH_conv hz

private lemma interp_affine_le_quad_infDist {I E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L fStar : ℝ} (hL : 0 < L) {x g : I → E} {fv : I → ℝ}
    {XStar : Set E} (hXStar_ne : XStar.Nonempty)
    (hhull : ∀ j, ∀ z ∈ XStar, fv j + ⟪g j, z - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar)
    (j : I) (y : E) :
    fv j + ⟪g j, y - x j⟫ ≤ fStar + (L / 2) * (Metric.infDist y XStar) ^ 2 := by
  refine le_add_half_mul_infDist_sq hL hXStar_ne fun z hz ↦ ?_
  have h1 := hhull j z hz
  have hsq_nn : 0 ≤ (L / 2) * ‖(y - z) - (1 / L) • g j‖ ^ 2 := by positivity
  have hexp : ‖(y - z) - (1 / L) • g j‖ ^ 2 =
      ‖y - z‖ ^ 2 - 2 * ⟪y - z, (1 / L) • g j⟫ + ‖(1 / L) • g j‖ ^ 2 :=
    norm_sub_sq_real (y - z) ((1 / L) • g j)
  rw [hexp, inner_smul_right, real_inner_comm (g j) (y - z), norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow] at hsq_nn
  have hLne : L ≠ 0 := hL.ne'
  have halg : (L / 2) * (‖y - z‖ ^ 2 - 2 * (1 / L * ⟪g j, y - z⟫) + (1 / L) ^ 2 * ‖g j‖ ^ 2) =
      (L / 2) * ‖y - z‖ ^ 2 - ⟪g j, y - z⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 := by
    field_simp [hLne]
  rw [halg] at hsq_nn
  have hsplit : ⟪g j, y - x j⟫ = ⟪g j, y - z⟫ + ⟪g j, z - x j⟫ := by
    have : y - x j = (y - z) + (z - x j) := by abel
    rw [this, inner_add_right]
  linarith

private lemma exists_convex_isQuadUpperBounded_of_interp_conditions {I E : Type*} [Finite I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 < L)
    {x g : I → E} {fv : I → ℝ} (hIstar : ∃ k : I, g k = 0)
    (hconv : ∀ i j, fv j + ⟪g j, x i - x j⟫ ≤ fv i)
    (hqg : ∀ i j, g i = 0 → fv j + ⟪g j, x i - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fv i)
    (hstrict : ∀ i k, g k = 0 → g i ≠ 0 → fv k < fv i) :
    ∃ f : E → ℝ, ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded L f ∧
      ∀ i, f (x i) = fv i ∧ g i ∈ Optimization.hilbertSubdiff f (x i) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨k₀, hk₀⟩ := hIstar
  set fStar : ℝ := fv k₀
  have hle_all : ∀ i, fStar ≤ fv i := fun i ↦ by
    have h := hconv i k₀
    rw [hk₀, inner_zero_left, add_zero] at h
    exact h
  have hstat_val : ∀ k, g k = 0 → fv k = fStar := fun k hk ↦ by
    have h1 := hconv k₀ k
    rw [hk, inner_zero_left, add_zero] at h1
    exact le_antisymm h1 (hle_all k)
  let XStar : Set E := convexHull ℝ (x '' {k : I | g k = 0})
  have hXStar_ne : XStar.Nonempty := ⟨x k₀, subset_convexHull ℝ _ ⟨k₀, hk₀, rfl⟩⟩
  have hXStar_conv : Convex ℝ XStar := convex_convexHull ℝ _
  have hXStar_closed : IsClosed XStar :=
    ((Set.toFinite {k : I | g k = 0}).image x).isClosed_convexHull ℝ
  have hhull : ∀ j, ∀ z ∈ XStar, fv j + ⟪g j, z - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fStar :=
    fun _ _ hz ↦ interp_halfspace_le_on_hull hstat_val hqg hz
  have hquad_dom : ∀ j y, fv j + ⟪g j, y - x j⟫ ≤ fStar + (L / 2) * (Metric.infDist y XStar) ^ 2 :=
    fun j y ↦ interp_affine_le_quad_infDist hL hXStar_ne hhull j y
  have hdist_pos : ∀ i, g i ≠ 0 → 0 < Metric.infDist (x i) XStar := fun i hgi ↦ by
    rw [← Metric.infDist_pos_iff_notMem_closure hXStar_ne, hXStar_closed.closure_eq]
    intro hmem
    have h := hhull i (x i) hmem
    rw [sub_self, inner_zero_right, add_zero] at h
    have hpos : 0 < (1 / (2 * L)) * ‖g i‖ ^ 2 := by
      have : 0 < ‖g i‖ := norm_pos_iff.mpr hgi
      positivity
    linarith [hle_all i]
  have hratio_pos : ∀ i, g i ≠ 0 → 0 < 2 * (fv i - fStar) / (Metric.infDist (x i) XStar) ^ 2 :=
    fun i hgi ↦ by
      have hd := hdist_pos i hgi
      have hfv := hstrict i k₀ hk₀ hgi
      positivity
  have hratio_le : ∀ i, g i ≠ 0 → 2 * (fv i - fStar) / (Metric.infDist (x i) XStar) ^ 2 ≤ L :=
    fun i hgi ↦ by
      have hd := hdist_pos i hgi
      have hq := hquad_dom i (x i)
      rw [sub_self, inner_zero_right, add_zero] at hq
      rw [div_le_iff₀ (by positivity)]
      linarith
  let Snz : Finset I := Finset.univ.filter fun i : I ↦ g i ≠ 0
  let μ : ℝ :=
    if h : Snz.Nonempty then
      Snz.inf' h fun i ↦ 2 * (fv i - fStar) / (Metric.infDist (x i) XStar) ^ 2
    else L
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro i hi
      exact hratio_pos i (Finset.mem_filter.mp hi).2
    · exact hL
  have hμ_le : μ ≤ L := by
    dsimp only [μ]
    split_ifs with h
    · obtain ⟨i₀, hi₀⟩ := h
      exact (Finset.inf'_le _ hi₀).trans (hratio_le i₀ (Finset.mem_filter.mp hi₀).2)
    · exact le_rfl
  have hμ_bound : ∀ i : I, fStar + (μ / 2) * (Metric.infDist (x i) XStar) ^ 2 ≤ fv i := fun i ↦ by
    by_cases hgi : g i = 0
    · have hmem : x i ∈ XStar := subset_convexHull ℝ _ ⟨i, hgi, rfl⟩
      rw [Metric.infDist_zero_of_mem hmem, hstat_val i hgi]
      simp
    · have hi_mem : i ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      have hne_nz : Snz.Nonempty := ⟨i, hi_mem⟩
      have hμi : μ ≤ 2 * (fv i - fStar) / (Metric.infDist (x i) XStar) ^ 2 := by
        simp only [μ, hne_nz, ↓reduceDIte]
        exact Finset.inf'_le _ hi_mem
      have hd_sq : 0 < (Metric.infDist (x i) XStar) ^ 2 := pow_pos (hdist_pos i hgi) 2
      have hmul := (le_div_iff₀ hd_sq).mp hμi
      linarith
  have hneI : (Finset.univ : Finset I).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  let affMax : E → ℝ := fun z ↦ Finset.univ.sup' hneI fun j ↦ fv j + ⟪g j, z - x j⟫
  let quadTerm : E → ℝ := fun z ↦ fStar + (μ / 2) * (Metric.infDist z XStar) ^ 2
  let f : E → ℝ := fun z ↦ max (affMax z) (quadTerm z)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have haff : ConvexOn ℝ Set.univ affMax := by
      refine convexOn_finset_sup' hneI fun j _ ↦ ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      rw [affine_combo_sub hab u v (x j), inner_add_right, inner_smul_right, inner_smul_right]
      have heq : a * (fv j + ⟪g j, u - x j⟫) + b * (fv j + ⟪g j, v - x j⟫) =
          (a + b) * fv j + a * ⟪g j, u - x j⟫ + b * ⟪g j, v - x j⟫ := by ring
      rw [heq, hab, one_mul]
      linarith
    have hquad : ConvexOn ℝ Set.univ quadTerm := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [quadTerm, smul_eq_mul]
      have hc := (convexOn_infDist_sq hXStar_ne hXStar_conv).2 (mem_univ u) (mem_univ v) ha hb hab
      simp only [smul_eq_mul] at hc
      have hscale : (μ / 2) * (Metric.infDist (a • u + b • v) XStar) ^ 2 ≤
          a * ((μ / 2) * (Metric.infDist u XStar) ^ 2) +
            b * ((μ / 2) * (Metric.infDist v XStar) ^ 2) := by
        nlinarith [hμ_pos]
      have hconst : a * fStar + b * fStar = fStar := by
        calc a * fStar + b * fStar = (a + b) * fStar := by ring
          _ = fStar := by rw [hab, one_mul]
      linarith
    exact haff.sup hquad
  have hf_ge : ∀ z, fStar ≤ f z := fun z ↦ by
    have h1 : fStar ≤ quadTerm z := by
      simp only [quadTerm]
      have : 0 ≤ (μ / 2) * (Metric.infDist z XStar) ^ 2 := by positivity
      linarith
    exact h1.trans (le_max_right _ _)
  have hf_on_XStar : ∀ z ∈ XStar, f z = fStar := fun z hz ↦ by
    refine le_antisymm (max_le ?_ ?_) (hf_ge z)
    · refine Finset.sup'_le hneI _ fun j _ ↦ ?_
      have h := hhull j z hz
      have hnn : 0 ≤ (1 / (2 * L)) * ‖g j‖ ^ 2 := by positivity
      linarith
    · simp [quadTerm, Metric.infDist_zero_of_mem hz]
  have hmin_eq : minimizerSet f = XStar := by
    ext z
    simp only [mem_minimizerSet_iff]
    constructor
    · intro hz
      have hle : f z ≤ fStar := by
        have h := hz (x k₀)
        rwa [hf_on_XStar (x k₀) (subset_convexHull ℝ _ ⟨k₀, hk₀, rfl⟩)] at h
      have hq : fStar + (μ / 2) * (Metric.infDist z XStar) ^ 2 ≤ fStar :=
        (le_max_right (affMax z) (quadTerm z)).trans hle
      have hsq : (Metric.infDist z XStar) ^ 2 ≤ 0 := by nlinarith
      have hzero : Metric.infDist z XStar = 0 := by nlinarith [sq_nonneg (Metric.infDist z XStar)]
      by_contra hnot
      have hpos : 0 < Metric.infDist z XStar := by
        rw [← Metric.infDist_pos_iff_notMem_closure hXStar_ne, hXStar_closed.closure_eq]
        exact hnot
      linarith
    · intro hz y
      rw [hf_on_XStar z hz]
      exact hf_ge y
  have hf_qg : IsQuadUpperBounded L f := by
    refine isQuadUpperBounded_iff.mpr ⟨hL.le, by rw [hmin_eq]; exact hXStar_ne, ?_⟩
    intro z xStar hxStar
    rw [hmin_eq] at hxStar ⊢
    rw [hf_on_XStar xStar hxStar]
    have hle : f z ≤ fStar + (L / 2) * (Metric.infDist z XStar) ^ 2 := by
      refine max_le (Finset.sup'_le hneI _ fun j _ ↦ hquad_dom j z) ?_
      simp only [quadTerm]
      have : (μ / 2) * (Metric.infDist z XStar) ^ 2 ≤ (L / 2) * (Metric.infDist z XStar) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    linarith
  have hf_val : ∀ i, f (x i) = fv i := fun i ↦ by
    refine le_antisymm (max_le (Finset.sup'_le hneI _ fun j _ ↦ hconv i j) (hμ_bound i)) ?_
    have h1 : fv i ≤ affMax (x i) := by
      have hle := Finset.le_sup' (fun j ↦ fv j + ⟪g j, x i - x j⟫) (Finset.mem_univ i)
      simpa [sub_self, inner_zero_right, add_zero] using hle
    exact h1.trans (le_max_left _ _)
  refine ⟨f, hf_conv, hf_qg, fun i ↦ ⟨hf_val i, ?_⟩⟩
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [hf_val i]
  exact (Finset.le_sup' (fun j ↦ fv j + ⟪g j, y - x j⟫) (Finset.mem_univ i)).trans
    (le_max_left _ _)

/-- Sharp necessary and sufficient interpolation characterization for `L`-`QG⁺` convex functions:
for a finite index set `[Finite I]` with at least one stationary point `∃ k, g k = 0` and `L > 0`,
a family `(x_i, g_i, fv_i)_{i ∈ I}` in a real inner product space is interpolated by a convex
`L`-`QG⁺` function if and only if it satisfies convex subgradient consistency, the `QG⁺`
co-coercive inequality at stationary indices, and strict suboptimality `fv k < fv i` whenever
`g k = 0` and `g i ≠ 0`. -/
theorem exists_convex_isQuadUpperBounded_interp_iff {I E : Type*} [Finite I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 < L)
    {x g : I → E} {fv : I → ℝ} (hIstar : ∃ k : I, g k = 0) :
    (∃ f : E → ℝ, ConvexOn ℝ Set.univ f ∧ IsQuadUpperBounded L f ∧
        ∀ i, f (x i) = fv i ∧ g i ∈ Optimization.hilbertSubdiff f (x i)) ↔
      (∀ i j, fv j + ⟪g j, x i - x j⟫ ≤ fv i) ∧
        (∀ i j, g i = 0 → fv j + ⟪g j, x i - x j⟫ + (1 / (2 * L)) * ‖g j‖ ^ 2 ≤ fv i) ∧
        (∀ i k, g k = 0 → g i ≠ 0 → fv k < fv i) :=
  ⟨interp_conditions_of_exists_qg hL, fun ⟨hconv, hqg, hstrict⟩ ↦
    exists_convex_isQuadUpperBounded_of_interp_conditions hL hIstar hconv hqg hstrict⟩

end Biconditional

end Papers.arxiv_2205_15033
