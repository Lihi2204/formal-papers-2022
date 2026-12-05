module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.RadialEpiderivative
public import PaperLib.Optimization.VariationalAnalysis.Subderivative
public import PaperLib.Optimization.VariationalAnalysis.WeakSubdifferential

import Papers.arxiv_2209_02118.Preliminaries

/-!
# Generalized Derivatives and Optimality Conditions on Piecewise Quadratic-Linear Examples

Formalization of the closing worked example in Section 6
of Gulcin Dinc Yalcin and Refail Kasimbeyli, *On radially epidifferentiable functions and
regularity conditions in nonconvex optimization* (`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), verified under
standard Lean axioms:

1. **Unbounded discontinuous piecewise quadratic-linear function `ex8Fun` (`f_8`)**:
   `ex8Fun x = x ^ 2` for `x ≤ 0` and `-x + 1` for `x > 0`. At `x₀ = 0`, `ex8Fun` is radially
   epidifferentiable with `radialEpideriv ... 0 h = 0` for `h ≤ 0` and `-h` for `h > 0`, which
   tends to `⊥` (`-∞`) as `h → +∞`; correspondingly, `ex8Fun` is unbounded from below and has no
   global minimizer on `ℝ`. Meanwhile, `rockafellarSubderiv ... 0 h = 0` for `h ≤ 0` and `⊤` for
   `h > 0`, while `clarkeDirDeriv ex8Fun 0 h = -h` for `h ≤ 0` and `⊤` for `h > 0`. Although `0`
   is a strict local minimizer (`isLocalMin_ex8Fun_zero`) and Clarke stationary point
   (`zero_mem_clarkeSubdiff_ex8Fun_zero`), it is not a global minimizer
   (`not_isMinOn_univ_ex8Fun_zero`), and both the radial-epiderivative and weak-subdifferential
   global optimality conditions exclude `0`.
2. **Coercive discontinuous piecewise quadratic-linear function `ex9Fun` (`f_9`)**:
   `ex9Fun x = x ^ 2` for `x ≤ 0` and `x + 1` for `x > 0`. At `x₀ = 0`, `ex9Fun` is radially
   epidifferentiable with `radialEpideriv ... 0 h = 0` for `h ≤ 0` and `h` for `h > 0`, which
   attains its global minimum at `h = 0`; correspondingly, `ex9Fun` attains its global minimum on
   `ℝ` at `x₀ = 0` and `(0, 0) ∈ innerWeakSubdiff ... 0`. On directions `h > 0`, both
   `rockafellarSubderiv` and `clarkeDirDeriv` equal `⊤` for `ex8Fun` and `ex9Fun` alike, whereas
   `radialEpideriv` distinguishes global descent (`-h < 0`) from global optimality (`h > 0`).

## Main declarations

- **Unbounded example `ex8Fun` (`f_8`)**: `ex8Fun`, `radialEpideriv_ex8Fun_zero`,
  `isRadiallyEpidifferentiableAt_ex8Fun_zero`, `tendsto_radialEpideriv_ex8Fun_atTop`,
  `not_bddBelow_range_ex8Fun`, `not_exists_isMinOn_univ_ex8Fun`, `isLocalMin_ex8Fun_zero`,
  `not_isMinOn_univ_ex8Fun_zero`, `rockafellarSubderiv_ex8Fun_zero`,
  `clarkeDirDeriv_ex8Fun_zero_neg_one`, `clarkeDirDeriv_ex8Fun_zero`,
  `zero_mem_clarkeSubdiff_ex8Fun_zero`.
- **Coercive example `ex9Fun` (`f_9`) and positive-direction comparison**: `ex9Fun`,
  `radialEpideriv_ex9Fun_zero`, `isRadiallyEpidifferentiableAt_ex9Fun_zero`,
  `isMinOn_univ_radialEpideriv_ex9Fun_zero`, `isMinOn_univ_ex9Fun_zero`,
  `zero_mem_innerWeakSubdiff_ex9Fun_zero`, `rockafellarSubderiv_ex9Fun_zero`,
  `clarkeDirDeriv_ex9Fun_zero`, `ex8Fun_ex9Fun_subderiv_clarkeDirDeriv_pos_eq`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 6, , Example , lines 1470–1545,
and Figures  and ), illustrating Theorem
 and global optimality relations `\eqref{optcondzeroweaksubgrad}`
and `\eqref{optcondzeroradepider}`:

- First part of Example  (`f_8`, lines 1473–1511):
  `ex8Fun`, `ex8Fun_def`, `ex8Fun_le_zero`, `ex8Fun_gt_zero`, `radialEpideriv_ex8Fun_zero`,
  `isRadiallyEpidifferentiableAt_ex8Fun_zero`, `tendsto_radialEpideriv_ex8Fun_atTop`,
  `not_bddBelow_range_ex8Fun`, `not_exists_isMinOn_univ_ex8Fun`, `isLocalMin_ex8Fun_zero`,
  `not_isMinOn_univ_ex8Fun_zero`, `not_isMinOn_univ_radialEpideriv_ex8Fun_zero`,
  `zero_notMem_innerWeakSubdiff_ex8Fun_zero`, `rockafellarSubderiv_ex8Fun_zero`,
  `clarkeDirDeriv_ex8Fun_zero_pos`, `clarkeDirDeriv_ex8Fun_zero_neg_one`,
  `clarkeDirDeriv_ex8Fun_zero`, `zero_mem_clarkeSubdiff_ex8Fun_zero`.
- Second part of Example  (`f_9` and positive-direction comparison, lines
  1512–1544):
  `ex9Fun`, `ex9Fun_def`, `ex9Fun_le_zero`, `ex9Fun_gt_zero`, `radialEpideriv_ex9Fun_zero`,
  `isRadiallyEpidifferentiableAt_ex9Fun_zero`, `isMinOn_univ_radialEpideriv_ex9Fun_zero`,
  `isMinOn_univ_ex9Fun_zero`, `zero_mem_innerWeakSubdiff_ex9Fun_zero`,
  `rockafellarSubderiv_ex9Fun_zero`, `clarkeDirDeriv_ex9Fun_zero_pos`,
  `clarkeDirDeriv_ex9Fun_zero`, `clarkeDirDeriv_ex9Fun_zero_eq_rockafellarSubderiv`,
  `ex8Fun_ex9Fun_subderiv_clarkeDirDeriv_pos_eq`.

## Formalization Notes

In Example  (line 1510 of `arXiv:2209.02118v1`), the text writes
`f_8^\circ(0; h) = \mathrm{d}f_8(0; h)`. While both equal `⊤` (`+∞`) for `h > 0`
(`rockafellarSubderiv_ex8Fun_zero`, `clarkeDirDeriv_ex8Fun_zero_pos`) and `0` at `h = 0`, for
`h < 0` approaching `0` from `y > 0` where `f_8(y) = -y + 1` has slope `-1` gives
`f_8^\circ(0; h) = -h > 0 = \mathrm{d}f_8(0; h)` (`clarkeDirDeriv_ex8Fun_zero` and
`clarkeDirDeriv_ex8Fun_zero_neg_one`, matching the true slope `-1` on `x > 0` rather than the
paper's stated `f_8^\circ = df_8` and plotted curve in Figure `\ref{figure:f_1}`). Even
so, `f_8^\circ(0; h) ≥ 0` for all `h`, so `0` is indeed a Clarke stationary point of `f_8`
(`zero_mem_clarkeSubdiff_ex8Fun_zero`). In addition, the branch conditions in the displayed
formulas for `\mathrm{d}f_8(0; h)` and `f_9^r(0; h)` (lines 1505–1506 and 1535–1536) print
`x ≤ 0` / `x > 0` as a typographical slip for `h ≤ 0` / `h > 0`.
-/

public section

open Filter Set
open scoped Topology
open VariationalAnalysis

namespace Papers.arxiv_2209_02118

/-! ### Private Helpers -/

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_le_liminf_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.liminf u l := by
  refine le_of_eq_of_le (Filter.liminf_const (f := l) a).symm ?_
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (h.and ha).mono fun _ ⟨h₁, h₂⟩ ↦ h₂.trans h₁

private lemma liminf_le_liminf_comp_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma radialEpideriv_zero_le_of_seq {f : ℝ → ℝ} (hf0 : f 0 = 0) {h a : ℝ}
    {l x : ℕ → ℝ} (hl : ∀ n, 0 < l n)
    (hx : Tendsto (fun n ↦ l n * x n) atTop (𝓝 h))
    (hy : Tendsto (fun n ↦ l n * f (x n)) atTop (𝓝 a)) :
    radialEpideriv (fun z ↦ (f z : EReal)) 0 h ≤ (a : EReal) := by
  rw [radialEpideriv_le_iff (f := fun z ↦ (f z : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _), EReal.toReal_coe, hf0,
    mem_closedRadialCone_iff_exists_seq]
  refine ⟨l, fun n ↦ (x n, f (x n)), hl, fun n ↦ by simp [mem_epigraph_iff], ?_⟩
  exact (hx.prodMk_nhds hy).congr fun n ↦ by ext <;> simp [smul_eq_mul]

private lemma radialEpideriv_zero_ge_of_global {f : ℝ → ℝ} (hf0 : f 0 = 0) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_cone : ∀ c : ℝ, 0 ≤ c → ∀ x : ℝ, g (c * x) = c * g x)
    (hle : ∀ x : ℝ, g x ≤ f x) (h : ℝ) :
    ((g h : ℝ) : EReal) ≤ radialEpideriv (fun z ↦ (f z : EReal)) 0 h := by
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | g p.1 ≤ p.2}
  have hC : IsClosed C := isClosed_le (hg_cont.comp continuous_fst) continuous_snd
  have hcone : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃v : ℝ × ℝ⦄, v ∈ C → c • v ∈ C := fun c hc v hv ↦ by
    have hv' : g v.1 ≤ v.2 := hv
    change g (c * v.1) ≤ c * v.2
    rw [hg_cone c hc v.1]
    exact mul_le_mul_of_nonneg_left hv' hc
  have hsub : closedRadialCone (epigraph (fun z ↦ (f z : EReal))) (0, f 0) ⊆ C := by
    refine closedRadialCone_subset_of_sub_mem hC hcone fun p hp ↦ ?_
    have hp' : f p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp
    change g (p.1 - 0) ≤ p.2 - f 0
    rw [sub_zero, hf0, sub_zero]
    exact (hle p.1).trans hp'
  rw [radialEpideriv_coe]
  exact le_sInf fun z ⟨y, hy_eq, hy⟩ ↦ hy_eq ▸ EReal.coe_le_coe_iff.mpr (hsub hy)

private lemma radialEpideriv_zero_of_piecewise_sq {f : ℝ → ℝ}
    (hle0 : ∀ x : ℝ, x ≤ 0 → f x = x ^ 2) {s : ℝ}
    (hgt0 : ∀ x : ℝ, 0 < x → f x = s * x + 1) (h : ℝ) :
    radialEpideriv (fun z ↦ (f z : EReal)) 0 h =
      ((if h ≤ 0 then (0 : ℝ) else s * h) : EReal) := by
  have hf0 : f 0 = 0 := by rw [hle0 0 le_rfl]; ring
  refine le_antisymm ?_ ?_
  · split_ifs with hh
    · rcases eq_or_lt_of_le hh with rfl | hh_neg
      · simpa using radialEpideriv_zero_right_le (f := fun z ↦ (f z : EReal))
          (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      · let l : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
        let x : ℕ → ℝ := fun n ↦ h / ((n : ℝ) + 1)
        refine radialEpideriv_zero_le_of_seq hf0 (l := l) (x := x) (fun n ↦ by positivity) ?_ ?_
        · refine tendsto_const_nhds.congr fun n ↦ ?_
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          dsimp only [l, x]; field_simp [hn]
        · have h0 : Tendsto (fun n : ℕ ↦ h ^ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
            simpa [mul_zero] using
              tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine h0.congr fun n ↦ ?_
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          have hx_le : x n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hh_neg.le (by positivity)
          rw [hle0 _ hx_le]; dsimp only [l, x]; field_simp [hn]
    · have hh_pos : 0 < h := not_le.mp hh
      let l : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      let x : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * h
      refine radialEpideriv_zero_le_of_seq hf0 (l := l) (x := x) (fun n ↦ by positivity) ?_ ?_
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [l, x]; field_simp [hn]
      · have hlim : Tendsto (fun n : ℕ ↦ s * h + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s * h)) := by
          simpa [add_zero] using
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine hlim.congr fun n ↦ ?_
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have hx_pos : 0 < x n := by dsimp only [x]; positivity
        rw [hgt0 _ hx_pos]; dsimp only [l, x]; field_simp [hn]
  · let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else s * x
    have hg_eq : g = fun x : ℝ ↦ s * max 0 x := by
      ext x; dsimp only [g]
      split_ifs with hx
      · rw [max_eq_left hx, mul_zero]
      · rw [max_eq_right (not_le.mp hx).le]
    have hg_cont : Continuous g := by
      rw [hg_eq]; exact continuous_const.mul (continuous_const.max continuous_id)
    have hg_cone : ∀ c : ℝ, 0 ≤ c → ∀ x : ℝ, g (c * x) = c * g x := fun c hc x ↦ by
      dsimp only [g]
      rcases hc.eq_or_lt with rfl | hc_pos
      · simp
      · by_cases hx : x ≤ 0
        · have hcx : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hx
          simp [hx, hcx]
        · have hcx : ¬ c * x ≤ 0 := not_le.mpr (mul_pos hc_pos (not_le.mp hx))
          simp [hx, hcx, mul_left_comm]
    have hle : ∀ x : ℝ, g x ≤ f x := fun x ↦ by
      dsimp only [g]
      split_ifs with hx
      · rw [hle0 x hx]; exact sq_nonneg x
      · rw [hgt0 x (not_le.mp hx)]; linarith
    have hge := radialEpideriv_zero_ge_of_global hf0 hg_cont hg_cone hle h
    dsimp only [g] at hge
    split_ifs at hge ⊢
    · exact hge
    · rwa [EReal.coe_mul] at hge

private lemma rockafellarSubderiv_zero_of_piecewise_sq {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hle : ∀ x : ℝ, x ≤ 0 → f x = x ^ 2)
    (hgt : ∀ x : ℝ, 0 < x → x < 1 / 2 → (1 / 2 : ℝ) ≤ f x) (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 h =
      if h ≤ 0 then 0 else ⊤ := by
  split_ifs with hh
  · have hnonneg : (0 : EReal) ≤ rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 h := by
      rw [rockafellarSubderiv_coe]
      refine ereal_le_liminf_of_eventually_le ?_
      have ht_bd : (0 : ℝ) < (1 / 2 / (|h| + 2) : ℝ) :=
        div_pos (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds h zero_lt_one)
        (Ioo_mem_nhdsGT ht_bd)] with p ⟨hu_ball, ht_pos, ht_small⟩
      rw [EReal.coe_nonneg]
      refine div_nonneg (sub_nonneg.mpr ?_) ht_pos.le
      rw [hf0, zero_add, smul_eq_mul]
      rcases le_or_gt (p.2 * p.1) 0 with hprod | hprod
      · rw [hle _ hprod]
        exact sq_nonneg _
      · have hu_abs : |p.1| < |h| + 1 := by
          have hd : |p.1 - h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu_ball
          linarith [abs_sub_abs_le_abs_sub p.1 h]
        have hprod_lt : p.2 * p.1 < 1 / 2 := by
          have h1 : p.2 * p.1 ≤ p.2 * |p.1| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
          have h2 : p.2 * |p.1| < p.2 * (|h| + 2) :=
            mul_lt_mul_of_pos_left (by linarith) ht_pos
          have h3 : p.2 * (|h| + 2) < (1 / 2 / (|h| + 2)) * (|h| + 2) :=
            mul_lt_mul_of_pos_right ht_small (by positivity)
          have h4 : (1 / 2 / (|h| + 2)) * (|h| + 2) = 1 / 2 :=
            div_mul_cancel₀ _ (by positivity)
          linarith
        linarith [hgt _ hprod hprod_lt]
    refine le_antisymm ?_ hnonneg
    rcases eq_or_lt_of_le hh with rfl | hh_neg
    · have hemb : Tendsto (fun n : ℕ ↦ ((-1 / ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) := by
        refine Tendsto.prodMk ?_ (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
          simpa only [neg_zero, neg_div] using h0
        · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        · exact Filter.Eventually.of_forall fun n ↦
            show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity
      rw [rockafellarSubderiv_coe]
      have hcomp := liminf_le_liminf_comp_of_tendsto hemb
        (fun p : ℝ × ℝ ↦ (((f (0 + p.2 • p.1) - f 0) / p.2 : ℝ) : EReal))
      have htend : Tendsto (fun n : ℕ ↦
          (((f (0 + (1 / ((n : ℝ) + 1)) • (-1 / ((n : ℝ) + 1))) - f 0) /
            (1 / ((n : ℝ) + 1)) : ℝ) : EReal))
          atTop (𝓝 (0 : EReal)) := by
        have hreal : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 3) atTop (𝓝 0) := by
          simpa only [zero_pow (by norm_num : 3 ≠ 0)] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
        refine ((continuous_coe_real_ereal.tendsto 0).comp hreal).congr fun n ↦ ?_
        change (((1 / ((n : ℝ) + 1)) ^ 3 : ℝ) : EReal) =
          (((f (0 + (1 / ((n : ℝ) + 1)) • (-1 / ((n : ℝ) + 1))) - f 0) /
            (1 / ((n : ℝ) + 1)) : ℝ) : EReal)
        congr 1
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hneg_le : -1 / ((n : ℝ) + 1) ≤ 0 := by
          rw [neg_div]
          linarith
        have hprod_le : (1 / ((n : ℝ) + 1)) * (-1 / ((n : ℝ) + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hneg_le
        rw [zero_add, smul_eq_mul, hle _ hprod_le, hf0, sub_zero]
        field_simp [hn]
      exact hcomp.trans_eq htend.liminf_eq
    · have hdir : HasDirDerivAt f 0 0 h := by
        rw [hasDirDerivAt_iff]
        have hcont : Continuous (fun t : ℝ ↦ t * h ^ 2) := continuous_id.mul continuous_const
        have hlin : Tendsto (fun t : ℝ ↦ t * h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ t * h ^ 2) (𝓝 0) (𝓝 0) := by
            simpa [zero_mul] using hcont.tendsto (0 : ℝ)
          exact h0.mono_left nhdsWithin_le_nhds
        refine hlin.congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
        have hth : t * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hh_neg.le
        rw [zero_add, smul_eq_mul, hle _ hth, hf0, sub_zero]
        field_simp [ht.ne']
      simpa using hdir.rockafellarSubderiv_le
  · have hh_pos : 0 < h := not_le.mp hh
    rw [rockafellarSubderiv_coe]
    refine (EReal.eq_top_iff_forall_lt _).mpr fun r ↦ ?_
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one r)) ?_
    refine ereal_le_liminf_of_eventually_le ?_
    let B : ℝ := max 1 (2 * (|r| + 2))
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let t₀ : ℝ := min (1 / (4 * (h + 1))) (1 / (2 * B))
    have ht₀ : 0 < t₀ := lt_min (by positivity) (by positivity)
    filter_upwards [prod_mem_prod (Ioo_mem_nhds (half_lt_self hh_pos) (lt_add_one h))
      (Ioo_mem_nhdsGT ht₀)] with p ⟨⟨hu_gt, hu_lt⟩, ht_pos, ht_lt⟩
    rw [EReal.coe_le_coe_iff]
    have hprod_pos : 0 < p.2 * p.1 := mul_pos ht_pos (lt_trans (half_pos hh_pos) hu_gt)
    have hprod_lt : p.2 * p.1 < 1 / 2 := by
      have ht1 : p.2 < 1 / (4 * (h + 1)) := ht_lt.trans_le (min_le_left _ _)
      have h1 : p.2 * p.1 < p.2 * (h + 1) := mul_lt_mul_of_pos_left hu_lt ht_pos
      have h2 : p.2 * (h + 1) < (1 / (4 * (h + 1))) * (h + 1) :=
        mul_lt_mul_of_pos_right ht1 (by positivity)
      have h3 : (1 / (4 * (h + 1))) * (h + 1) = 1 / 4 := by field_simp
      linarith
    have hf_ge : (1 / 2 : ℝ) ≤ f (0 + p.2 • p.1) - f 0 := by
      rw [zero_add, smul_eq_mul, hf0, sub_zero]
      exact hgt _ hprod_pos hprod_lt
    have ht2 : p.2 < 1 / (2 * B) := ht_lt.trans_le (min_le_right _ _)
    have hdiv : B ≤ (1 / 2) / p.2 := by
      rw [le_div_iff₀ ht_pos]
      have hmul := mul_lt_mul_of_pos_left ht2 hB
      have hsimp : B * (1 / (2 * B)) = 1 / 2 := by field_simp [hB.ne']
      linarith
    have hquot : (1 / 2) / p.2 ≤ (f (0 + p.2 • p.1) - f 0) / p.2 :=
      div_le_div_of_nonneg_right hf_ge ht_pos.le
    have hB_ge : r + 1 ≤ B := by
      have hmax : 2 * (|r| + 2) ≤ B := le_max_right _ _
      linarith [le_abs_self r, abs_nonneg r]
    linarith

private lemma clarkeDirDeriv_zero_pos_eq_top {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hgt : ∀ x : ℝ, 0 < x → x < 1 / 2 → (1 / 2 : ℝ) ≤ f x) {h : ℝ} (hh : 0 < h) :
    clarkeDirDeriv f 0 h = ⊤ := by
  have h1 : clarkeDirDeriv f 0 1 = ⊤ := by
    rw [clarkeDirDeriv_def]
    refine (EReal.eq_top_iff_forall_lt _).mpr fun r ↦ ?_
    have hseq : Tendsto (fun n : ℕ ↦ ((0 : ℝ), (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
      Tendsto.prodMk tendsto_const_nhds (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [mul_zero] using
            (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
          Filter.Eventually.of_forall fun _ ↦ show (0 : ℝ) < _ by positivity⟩)
    have hcomp := limsup_comp_le_of_tendsto hseq
      (fun p : ℝ × ℝ ↦ (((f (p.1 + p.2 • (1 : ℝ)) - f p.1) / p.2 : ℝ) : EReal))
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one r)) (le_trans ?_ hcomp)
    refine ereal_le_limsup_of_eventually_le ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|r| + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [EReal.coe_le_coe_iff]
    set t : ℝ := (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_lt : t < 1 / 2 := by
      have h1_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      dsimp only [t]; linarith
    have hf_ge : (1 / 2 : ℝ) ≤ f (0 + t • (1 : ℝ)) - f 0 := by
      rw [zero_add, smul_eq_mul, mul_one, hf0, sub_zero]
      exact hgt t ht_pos ht_lt
    have hquot_eq : (1 / 2 : ℝ) / t = 2 * ((n : ℝ) + 1) := by
      dsimp only [t]; have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]; ring
    have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hr_le : r + 1 ≤ 2 * ((n : ℝ) + 1) := by
      linarith [le_abs_self r, Nat.cast_nonneg (α := ℝ) n]
    exact (hr_le.trans_eq hquot_eq.symm).trans (div_le_div_of_nonneg_right hf_ge ht_pos.le)
  have hsmul : h = h • (1 : ℝ) := by simp
  rw [hsmul, clarkeDirDeriv_smul_right_of_pos f 0 1 hh, h1,
    EReal.mul_top_of_pos (EReal.coe_pos.mpr hh)]

/-! ### Unbounded Piecewise Quadratic-Linear Example `ex8Fun` -/

section Ex8Fun

/-- Piecewise real function `ex8Fun x = if x ≤ 0 then x ^ 2 else -x + 1`, having a strict local
minimum and upward jump discontinuity at `0` while decaying linearly to `-∞` as `x → +∞`. -/
noncomputable def ex8Fun (x : ℝ) : ℝ :=
  if x ≤ 0 then x ^ 2 else -x + 1

/-- Definitional unfolding of `ex8Fun`. -/
theorem ex8Fun_def (x : ℝ) : ex8Fun x = if x ≤ 0 then x ^ 2 else -x + 1 := by rfl

/-- Evaluation of `ex8Fun` on `x ≤ 0`. -/
@[simp]
theorem ex8Fun_le_zero {x : ℝ} (hx : x ≤ 0) : ex8Fun x = x ^ 2 := by
  simp [ex8Fun_def, hx]

/-- Evaluation of `ex8Fun` on `0 < x`. -/
@[simp]
theorem ex8Fun_gt_zero {x : ℝ} (hx : 0 < x) : ex8Fun x = -x + 1 := by
  simp [ex8Fun_def, not_le.mpr hx]

/-- Exact formula for the radial epiderivative of `ex8Fun` at `0`:
`radialEpideriv (fun z ↦ (ex8Fun z : EReal)) 0 h = ((if h ≤ 0 then 0 else -h) : EReal)`. -/
theorem radialEpideriv_ex8Fun_zero (h : ℝ) :
    radialEpideriv (fun z ↦ (ex8Fun z : EReal)) 0 h =
      ((if h ≤ 0 then (0 : ℝ) else -h) : EReal) := by
  have heq := radialEpideriv_zero_of_piecewise_sq (f := ex8Fun) (s := -1)
    (fun _ hx ↦ ex8Fun_le_zero hx)
    (fun x hx ↦ by rw [ex8Fun_gt_zero hx]; ring) h
  rw [heq]
  split_ifs
  · rfl
  · rw [← EReal.coe_mul, neg_one_mul, EReal.coe_neg]

/-- `ex8Fun` is radially epidifferentiable at `0`. -/
theorem isRadiallyEpidifferentiableAt_ex8Fun_zero :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex8Fun z : EReal)) 0 := by
  rw [isRadiallyEpidifferentiableAt_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun h ↦ ?_⟩
  rw [radialEpideriv_ex8Fun_zero h]
  split_ifs
  · exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩
  · rw [← EReal.coe_neg]
    exact ⟨EReal.coe_ne_bot (-h), EReal.coe_ne_top (-h)⟩

/-- As `h → +∞`, the radial epiderivative of `ex8Fun` at `0` tends to `⊥` (`-∞`). -/
theorem tendsto_radialEpideriv_ex8Fun_atTop :
    Tendsto (fun h : ℝ ↦ radialEpideriv (fun z ↦ (ex8Fun z : EReal)) 0 h) atTop (𝓝 ⊥) := by
  rw [EReal.tendsto_nhds_bot_iff_real]
  intro y
  filter_upwards [eventually_gt_atTop (max 0 (-y))] with h hh
  have hh_pos : 0 < h := lt_of_le_of_lt (le_max_left _ _) hh
  have hh_gt : -y < h := lt_of_le_of_lt (le_max_right _ _) hh
  rw [radialEpideriv_ex8Fun_zero h]
  split_ifs with hle
  · linarith
  · rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith

/-- The range of `ex8Fun` is unbounded from below on `ℝ`. -/
theorem not_bddBelow_range_ex8Fun : ¬ BddBelow (Set.range ex8Fun) := by
  rintro ⟨m, hm⟩
  let x : ℝ := max 1 (2 - m)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_ge : 2 - m ≤ x := le_max_right _ _
  have hle : m ≤ ex8Fun x := hm ⟨x, rfl⟩
  rw [ex8Fun_gt_zero hx_pos] at hle
  linarith

/-- `ex8Fun` admits no global minimizer on `Set.univ`. -/
theorem not_exists_isMinOn_univ_ex8Fun : ¬ ∃ x : ℝ, IsMinOn ex8Fun Set.univ x := by
  rintro ⟨x₀, hx₀⟩
  rw [isMinOn_univ_iff] at hx₀
  exact not_bddBelow_range_ex8Fun ⟨ex8Fun x₀, by rintro _ ⟨x, rfl⟩; exact hx₀ x⟩

/-- `0` is a local minimizer of `ex8Fun`, since `ex8Fun x ≥ 0 = ex8Fun 0` for all `x < 1`. -/
theorem isLocalMin_ex8Fun_zero : IsLocalMin ex8Fun 0 := by
  filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x (hx : x < 1)
  have h0 : ex8Fun 0 = 0 := by simp
  rw [h0]
  rcases le_or_gt x 0 with hx_le | hx_pos
  · rw [ex8Fun_le_zero hx_le]
    exact sq_nonneg x
  · rw [ex8Fun_gt_zero hx_pos]
    linarith

/-- `0` is not a global minimizer of `ex8Fun` on `Set.univ`. -/
theorem not_isMinOn_univ_ex8Fun_zero : ¬ IsMinOn ex8Fun Set.univ 0 :=
  fun hmin ↦ not_exists_isMinOn_univ_ex8Fun ⟨0, hmin⟩

/-- `0` is not a global minimizer of `radialEpideriv (fun z ↦ (ex8Fun z : EReal)) 0` on
`Set.univ`. -/
theorem not_isMinOn_univ_radialEpideriv_ex8Fun_zero :
    ¬ IsMinOn (radialEpideriv (fun z ↦ (ex8Fun z : EReal)) 0) Set.univ 0 := by
  rw [isMinOn_univ_iff]
  intro hall
  have h1 := hall 1
  have h0_eq : radialEpideriv (fun z ↦ (ex8Fun z : EReal)) 0 0 = ((0 : ℝ) : EReal) := by
    rw [radialEpideriv_ex8Fun_zero 0]; simp
  have h1_eq : radialEpideriv (fun z ↦ (ex8Fun z : EReal)) 0 1 = ((-1 : ℝ) : EReal) := by
    rw [radialEpideriv_ex8Fun_zero 1]; simp
  rw [h0_eq, h1_eq, EReal.coe_le_coe_iff] at h1
  linarith

/-- `(0, 0)` does not belong to `innerWeakSubdiff (fun z ↦ (ex8Fun z : EReal)) 0`, witnessing
failure of the weak-subdifferential global optimality condition at `0`. -/
theorem zero_notMem_innerWeakSubdiff_ex8Fun_zero :
    ((0 : ℝ), (0 : ℝ)) ∉ innerWeakSubdiff (fun z ↦ (ex8Fun z : EReal)) 0 := by
  rw [zero_mem_innerWeakSubdiff_coe_iff_isMinOn]
  exact not_isMinOn_univ_ex8Fun_zero

/-- Rockafellar's lower subderivative of `ex8Fun` at `0`:
`rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 h = if h ≤ 0 then 0 else ⊤`. -/
theorem rockafellarSubderiv_ex8Fun_zero (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 h =
      if h ≤ 0 then 0 else ⊤ := by
  refine rockafellarSubderiv_zero_of_piecewise_sq (by simp)
    (fun x hx ↦ ex8Fun_le_zero hx) (fun x hx_pos hx_lt ↦ ?_) h
  rw [ex8Fun_gt_zero hx_pos]
  linarith

/-- For `0 < h`, Clarke's generalized directional derivative `clarkeDirDeriv ex8Fun 0 h` equals
`⊤`. -/
theorem clarkeDirDeriv_ex8Fun_zero_pos {h : ℝ} (hh : 0 < h) :
    clarkeDirDeriv ex8Fun 0 h = ⊤ := by
  refine clarkeDirDeriv_zero_pos_eq_top (by simp) (fun x hx_pos hx_lt ↦ ?_) hh
  rw [ex8Fun_gt_zero hx_pos]
  linarith

private lemma one_le_clarkeDirDeriv_ex8Fun_zero_neg_one :
    (1 : EReal) ≤ clarkeDirDeriv ex8Fun 0 (-1) := by
  have hseq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Tendsto.prodMk (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [mul_zero] using
            (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
          Filter.Eventually.of_forall fun _ ↦ show (0 : ℝ) < _ by positivity⟩)
  have hcomp := limsup_comp_le_of_tendsto hseq
    (fun p : ℝ × ℝ ↦ (((ex8Fun (p.1 + p.2 • (-1 : ℝ)) - ex8Fun p.1) / p.2 : ℝ) : EReal))
  have heq : (fun n : ℕ ↦ (((ex8Fun (1 / ((n : ℝ) + 1) +
        ((1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) • (-1 : ℝ)) - ex8Fun (1 / ((n : ℝ) + 1))) /
      ((1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) : ℝ) : EReal)) = fun _ ↦ (1 : EReal) := by
    ext n; rw [← EReal.coe_one]; congr 1
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hy_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_pos
    have hsum_pos : 0 < 1 / ((n : ℝ) + 1) + (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) * (-1) := by
      have hsum_eq : 1 / ((n : ℝ) + 1) + (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) * (-1) =
          1 / (2 * ((n : ℝ) + 1)) := by field_simp [hn_pos.ne']; ring
      rw [hsum_eq]; positivity
    rw [smul_eq_mul, ex8Fun_gt_zero hsum_pos, ex8Fun_gt_zero hy_pos]
    field_simp [hn_pos.ne']; ring
  rw [clarkeDirDeriv_def]
  exact (Filter.limsup_const (f := atTop) (1 : EReal)).symm.trans_le (heq ▸ hcomp)

/-- Exact value of `clarkeDirDeriv ex8Fun 0 (-1)` and discrepancy with
`rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 (-1)`: approaching `0` from `y > 0` where
`ex8Fun y = -y + 1` has slope `-1` yields `clarkeDirDeriv ex8Fun 0 (-1) = 1`, whereas
`rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 (-1) = 0`. -/
theorem clarkeDirDeriv_ex8Fun_zero_neg_one :
    clarkeDirDeriv ex8Fun 0 (-1) = (1 : EReal) ∧
      rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 (-1) = (0 : EReal) ∧
      clarkeDirDeriv ex8Fun 0 (-1) ≠
        rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 (-1) := by
  have hrock : rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 (-1) = 0 := by
    rw [rockafellarSubderiv_ex8Fun_zero (-1)]
    norm_num
  have hclarke : clarkeDirDeriv ex8Fun 0 (-1) = (1 : EReal) := by
    refine le_antisymm ?_ one_le_clarkeDirDeriv_ex8Fun_zero_neg_one
    rw [← EReal.le_of_forall_lt_iff_le]
    intro r hr
    have hr1 : 1 < r := by rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at hr; exact hr
    let δ : ℝ := min (1 / 2) ((r - 1) / 3)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    rw [clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
      (Ioo_mem_nhdsGT hδ)] with p ⟨⟨hy_gt, hy_lt⟩, ht_pos, ht_lt⟩
    rw [EReal.coe_le_coe_iff, smul_eq_mul, mul_neg_one, ← sub_eq_add_neg]
    rcases le_or_gt p.1 0 with hy | hy
    · rw [ex8Fun_le_zero (by linarith), ex8Fun_le_zero hy,
        show ((p.1 - p.2) ^ 2 - p.1 ^ 2) / p.2 = p.2 - 2 * p.1 by field_simp [ht_pos.ne']; ring]
      linarith [min_le_right (1 / 2) ((r - 1) / 3)]
    · rcases le_or_gt (p.1 - p.2) 0 with hyt | hyt
      · rw [ex8Fun_le_zero hyt, ex8Fun_gt_zero hy]
        have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
        have hyt_sq : (p.1 - p.2) ^ 2 < 1 := by nlinarith
        have hdiv_le : ((p.1 - p.2) ^ 2 - (-p.1 + 1)) / p.2 ≤ 1 :=
          (div_le_iff₀ ht_pos).mpr (by linarith)
        linarith
      · rw [ex8Fun_gt_zero hyt, ex8Fun_gt_zero hy,
          show (-(p.1 - p.2) + 1 - (-p.1 + 1)) / p.2 = 1 by field_simp [ht_pos.ne']; ring]
        linarith
  refine ⟨hclarke, hrock, ?_⟩
  rw [hclarke, hrock]
  exact one_ne_zero

/-- Complete formula for Clarke's generalized directional derivative of `ex8Fun` at `0`:
`clarkeDirDeriv ex8Fun 0 h = if h ≤ 0 then ((-h : ℝ) : EReal) else ⊤`. -/
theorem clarkeDirDeriv_ex8Fun_zero (h : ℝ) :
    clarkeDirDeriv ex8Fun 0 h = if h ≤ 0 then ((-h : ℝ) : EReal) else ⊤ := by
  split_ifs with hh
  · rcases eq_or_lt_of_le hh with rfl | hh_neg
    · simp [clarkeDirDeriv_zero_right]
    · have hsmul : h = (-h) • (-1 : ℝ) := by simp [smul_eq_mul]
      conv_lhs => rw [hsmul]
      rw [clarkeDirDeriv_smul_right_of_pos ex8Fun 0 (-1) (neg_pos.mpr hh_neg),
        clarkeDirDeriv_ex8Fun_zero_neg_one.1, mul_one]
  · exact clarkeDirDeriv_ex8Fun_zero_pos (not_le.mp hh)

/-- Although `0` is not a global minimizer of `ex8Fun`, `(0 : StrongDual ℝ ℝ)` belongs to
`clarkeSubdiff ex8Fun 0`, so `0` is a Clarke stationary point of `ex8Fun`. -/
theorem zero_mem_clarkeSubdiff_ex8Fun_zero :
    (0 : StrongDual ℝ ℝ) ∈ clarkeSubdiff ex8Fun 0 := by
  rw [mem_clarkeSubdiff_iff]
  intro h
  simp only [FunLike.coe_zero, Pi.zero_apply, EReal.coe_zero, clarkeDirDeriv_ex8Fun_zero h]
  split_ifs with hh
  · exact EReal.coe_nonneg.mpr (by linarith)
  · exact le_top

end Ex8Fun

/-! ### Coercive Piecewise Quadratic-Linear Example `ex9Fun` -/

section Ex9Fun

/-- Piecewise real function `ex9Fun x = if x ≤ 0 then x ^ 2 else x + 1`, attaining its unique
global minimum on `ℝ` at `0` with an upward jump discontinuity at `0`. -/
noncomputable def ex9Fun (x : ℝ) : ℝ :=
  if x ≤ 0 then x ^ 2 else x + 1

/-- Definitional unfolding of `ex9Fun`. -/
theorem ex9Fun_def (x : ℝ) : ex9Fun x = if x ≤ 0 then x ^ 2 else x + 1 := by rfl

/-- Evaluation of `ex9Fun` on `x ≤ 0`. -/
@[simp]
theorem ex9Fun_le_zero {x : ℝ} (hx : x ≤ 0) : ex9Fun x = x ^ 2 := by
  simp [ex9Fun_def, hx]

/-- Evaluation of `ex9Fun` on `0 < x`. -/
@[simp]
theorem ex9Fun_gt_zero {x : ℝ} (hx : 0 < x) : ex9Fun x = x + 1 := by
  simp [ex9Fun_def, not_le.mpr hx]

/-- Exact formula for the radial epiderivative of `ex9Fun` at `0`:
`radialEpideriv (fun z ↦ (ex9Fun z : EReal)) 0 h = ((if h ≤ 0 then 0 else h) : EReal)`. -/
theorem radialEpideriv_ex9Fun_zero (h : ℝ) :
    radialEpideriv (fun z ↦ (ex9Fun z : EReal)) 0 h =
      ((if h ≤ 0 then (0 : ℝ) else h) : EReal) := by
  have heq := radialEpideriv_zero_of_piecewise_sq (f := ex9Fun) (s := 1)
    (fun _ hx ↦ ex9Fun_le_zero hx)
    (fun x hx ↦ by rw [ex9Fun_gt_zero hx]; ring) h
  rw [heq]
  split_ifs
  · rfl
  · rw [← EReal.coe_mul, one_mul]

/-- `ex9Fun` is radially epidifferentiable at `0`. -/
theorem isRadiallyEpidifferentiableAt_ex9Fun_zero :
    IsRadiallyEpidifferentiableAt (fun z ↦ (ex9Fun z : EReal)) 0 := by
  rw [isRadiallyEpidifferentiableAt_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun h ↦ ?_⟩
  rw [radialEpideriv_ex9Fun_zero h]
  split_ifs
  · exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩
  · exact ⟨EReal.coe_ne_bot h, EReal.coe_ne_top h⟩

/-- `0` is a global minimizer of `radialEpideriv (fun z ↦ (ex9Fun z : EReal)) 0` on `Set.univ`. -/
theorem isMinOn_univ_radialEpideriv_ex9Fun_zero :
    IsMinOn (radialEpideriv (fun z ↦ (ex9Fun z : EReal)) 0) Set.univ 0 := by
  rw [isMinOn_univ_iff]
  intro h
  rw [radialEpideriv_zero_right_eq_zero isRadiallyEpidifferentiableAt_ex9Fun_zero,
    radialEpideriv_ex9Fun_zero h]
  split_ifs with hh
  · exact le_rfl
  · exact EReal.coe_nonneg.mpr (not_le.mp hh).le

/-- `0` is a global minimizer of `ex9Fun` on `Set.univ`, deduced from the radial-epiderivative
global optimality characterization. -/
theorem isMinOn_univ_ex9Fun_zero : IsMinOn ex9Fun Set.univ 0 := by
  rw [← forall_nonneg_radialEpideriv_iff_isMinOn]
  have h0 : radialEpideriv (fun z ↦ (ex9Fun z : EReal)) 0 0 = 0 :=
    radialEpideriv_zero_right_eq_zero isRadiallyEpidifferentiableAt_ex9Fun_zero
  refine ⟨fun h ↦ ?_, h0⟩
  simpa only [h0] using isMinOn_univ_iff.mp isMinOn_univ_radialEpideriv_ex9Fun_zero h

/-- `(0, 0)` belongs to `innerWeakSubdiff (fun z ↦ (ex9Fun z : EReal)) 0`, witnessing the weak
subgradient global optimality condition at `0`. -/
theorem zero_mem_innerWeakSubdiff_ex9Fun_zero :
    ((0 : ℝ), (0 : ℝ)) ∈ innerWeakSubdiff (fun z ↦ (ex9Fun z : EReal)) 0 :=
  zero_mem_innerWeakSubdiff_coe_iff_isMinOn.mpr isMinOn_univ_ex9Fun_zero

/-- Rockafellar's lower subderivative of `ex9Fun` at `0`:
`rockafellarSubderiv (fun z ↦ (ex9Fun z : EReal)) 0 h = if h ≤ 0 then 0 else ⊤`. -/
theorem rockafellarSubderiv_ex9Fun_zero (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex9Fun z : EReal)) 0 h =
      if h ≤ 0 then 0 else ⊤ := by
  refine rockafellarSubderiv_zero_of_piecewise_sq (by simp)
    (fun x hx ↦ ex9Fun_le_zero hx) (fun x hx_pos _ ↦ ?_) h
  rw [ex9Fun_gt_zero hx_pos]
  linarith

/-- For `0 < h`, Clarke's generalized directional derivative `clarkeDirDeriv ex9Fun 0 h` equals
`⊤`. -/
theorem clarkeDirDeriv_ex9Fun_zero_pos {h : ℝ} (hh : 0 < h) :
    clarkeDirDeriv ex9Fun 0 h = ⊤ := by
  refine clarkeDirDeriv_zero_pos_eq_top (by simp) (fun x hx_pos _ ↦ ?_) hh
  rw [ex9Fun_gt_zero hx_pos]
  linarith

private lemma clarkeDirDeriv_ex9Fun_zero_neg_one :
    clarkeDirDeriv ex9Fun 0 (-1) = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro r hr
    have hr0 : 0 < r := by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr; exact hr
    let δ : ℝ := min (1 / 2) (r / 3)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    rw [clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
      (Ioo_mem_nhdsGT hδ)] with p ⟨⟨hy_gt, hy_lt⟩, ht_pos, ht_lt⟩
    rw [EReal.coe_le_coe_iff, smul_eq_mul, mul_neg_one, ← sub_eq_add_neg]
    rcases le_or_gt p.1 0 with hy | hy
    · rw [ex9Fun_le_zero (by linarith), ex9Fun_le_zero hy,
        show ((p.1 - p.2) ^ 2 - p.1 ^ 2) / p.2 = p.2 - 2 * p.1 by field_simp [ht_pos.ne']; ring]
      linarith [min_le_right (1 / 2) (r / 3)]
    · rcases le_or_gt (p.1 - p.2) 0 with hyt | hyt
      · rw [ex9Fun_le_zero hyt, ex9Fun_gt_zero hy]
        have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
        have hyt_sq : (p.1 - p.2) ^ 2 < 1 := by nlinarith
        have hdiv_le : ((p.1 - p.2) ^ 2 - (p.1 + 1)) / p.2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le
        linarith
      · rw [ex9Fun_gt_zero hyt, ex9Fun_gt_zero hy,
          show (p.1 - p.2 + 1 - (p.1 + 1)) / p.2 = -1 by field_simp [ht_pos.ne']; ring]
        linarith
  · have hdir : HasDirDerivAt ex9Fun 0 0 (-1) := by
      rw [hasDirDerivAt_iff]
      have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
      rw [zero_add, smul_eq_mul, mul_neg_one, ex9Fun_le_zero (by linarith),
        show ex9Fun 0 = 0 by simp, sub_zero]
      field_simp [ht.ne']
    simpa using hdir.le_clarkeDirDeriv

/-- Complete formula for Clarke's generalized directional derivative of `ex9Fun` at `0`:
`clarkeDirDeriv ex9Fun 0 h = if h ≤ 0 then 0 else ⊤`. -/
theorem clarkeDirDeriv_ex9Fun_zero (h : ℝ) :
    clarkeDirDeriv ex9Fun 0 h = if h ≤ 0 then 0 else ⊤ := by
  split_ifs with hh
  · rcases eq_or_lt_of_le hh with rfl | hh_neg
    · exact clarkeDirDeriv_zero_right ex9Fun 0
    · have hsmul : h = (-h) • (-1 : ℝ) := by simp [smul_eq_mul]
      conv_lhs => rw [hsmul]
      rw [clarkeDirDeriv_smul_right_of_pos ex9Fun 0 (-1) (neg_pos.mpr hh_neg),
        clarkeDirDeriv_ex9Fun_zero_neg_one, mul_zero]
  · exact clarkeDirDeriv_ex9Fun_zero_pos (not_le.mp hh)

/-- For `ex9Fun` at `0`, Clarke's generalized directional derivative coincides with Rockafellar's
lower subderivative in every direction `h : ℝ`. -/
theorem clarkeDirDeriv_ex9Fun_zero_eq_rockafellarSubderiv (h : ℝ) :
    clarkeDirDeriv ex9Fun 0 h = rockafellarSubderiv (fun z ↦ (ex9Fun z : EReal)) 0 h := by
  rw [clarkeDirDeriv_ex9Fun_zero h, rockafellarSubderiv_ex9Fun_zero h]

/-- For every positive direction `0 < h`, both Rockafellar's subderivative and Clarke's generalized
directional derivative of `ex8Fun` and `ex9Fun` at `0` coincide and equal `⊤`, whereas
`radialEpideriv` separates `ex8Fun` (`-h < 0`) from `ex9Fun` (`h > 0`). -/
theorem ex8Fun_ex9Fun_subderiv_clarkeDirDeriv_pos_eq {h : ℝ} (hh : 0 < h) :
    rockafellarSubderiv (fun z ↦ (ex8Fun z : EReal)) 0 h = ⊤ ∧
      rockafellarSubderiv (fun z ↦ (ex9Fun z : EReal)) 0 h = ⊤ ∧
      clarkeDirDeriv ex8Fun 0 h = ⊤ ∧
      clarkeDirDeriv ex9Fun 0 h = ⊤ := by
  refine ⟨?_, ?_, clarkeDirDeriv_ex8Fun_zero_pos hh, clarkeDirDeriv_ex9Fun_zero_pos hh⟩
  · rw [rockafellarSubderiv_ex8Fun_zero h]
    simp [not_le.mpr hh]
  · rw [rockafellarSubderiv_ex9Fun_zero h]
    simp [not_le.mpr hh]

end Ex9Fun

end Papers.arxiv_2209_02118
