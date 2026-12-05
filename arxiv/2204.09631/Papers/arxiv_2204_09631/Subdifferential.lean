module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang and Cosmin G. Petra,
"An optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective",
arXiv:2204.09631 (arXiv:2204.09631v1), https://arxiv.org/abs/2204.09631. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Lower and Upper Subdifferentials, Variational Regularity, and Upper-$C^2$ Functions

Nonsmooth variational analysis foundations of Section 2.2 (together with the introductory
upper-$C^2$ examples and counterexamples of Section 1) of Jingyi Wang and Cosmin G. Petra,
*"An optimization algorithm for nonsmooth nonconvex problems with upper-$C^2$ objective"*
(`arXiv:2204.09631v1`):

1. **Lower regular and lower general subdifferentials**: difference-quotient `liminf`
   characterization of `VariationalAnalysis.innerFrechetSubdiff` on finite-valued functions,
   sequential characterization of `VariationalAnalysis.innerLimitingSubdiff` under continuity or
   local Lipschitz continuity, and lower regularity (`IsLowerRegularAt`).
2. **Upper regular and upper general subdifferentials**: `upperFrechetSubdiff`,
   its difference-quotient `limsup` characterization, `upperLimitingSubdiff`,
   upper regularity (`IsUpperRegularAt`), and upper regularity of continuous
   concave and continuously differentiable functions.
3. **Clarke generalized gradient equivalences**: Hilbert-space agreement of `clarkeGradSet` with
   `clarkeGradSubdiff`, and finite-dimensional coincidence of lower and upper regular and general
   subdifferentials with `clarkeGradSubdiff` under local Lipschitz continuity and regularity.
4. **Parametric lower-$C^k$ and upper-$C^k$ envelopes and quadratic upper-$C^2$ inequalities**:
   `IsParametricLowerCkOn`, `IsParametricUpperCkOn`, `IsGlobalParametricUpperC2On`, weak concavity
   on compact convex sets for parametric upper-$C^2$, concave, and $C^2$ functions, equivalence of
   weak convexity and weak concavity with quadratic Clarke subgradient inequalities on open convex
   sets, prox-regularity and lower or upper regularity of weakly convex or weakly concave locally
   Lipschitz functions, the $C^1$ non-upper-$C^2$ witness `c1NotUpperC2Fn`, and the cusp witness
   `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `Papers.«arxiv-2204.09631».mem_innerFrechetSubdiff_coe_iff_liminf`,
  `Papers.«arxiv-2204.09631».mem_innerLimitingSubdiff_coe_iff`,
  `Papers.«arxiv-2204.09631».mem_innerLimitingSubdiff_coe_iff_of_continuousAt`,
  `Papers.«arxiv-2204.09631».mem_innerLimitingSubdiff_coe_iff_of_isLocallyLipschitzAt`,
  `Papers.«arxiv-2204.09631».IsLowerRegularAt`.
- `Papers.«arxiv-2204.09631».upperFrechetSubdiff`,
  `Papers.«arxiv-2204.09631».mem_upperFrechetSubdiff_iff_limsup_le`,
  `Papers.«arxiv-2204.09631».upperLimitingSubdiff`, `Papers.«arxiv-2204.09631».IsUpperRegularAt`,
  `Papers.«arxiv-2204.09631».isUpperRegularAt_iff_upperLimitingSubdiff_eq`,
  `Papers.«arxiv-2204.09631».isUpperRegularAt_of_concaveOn_continuousAt`,
  `Papers.«arxiv-2204.09631».isUpperRegularAt_of_contDiffAt`.
- `Papers.«arxiv-2204.09631».clarkeGradSet_eq_clarkeGradSubdiff`,
  `Papers.«arxiv-2204.09631».IsLowerRegularAt.innerLimitingSubdiff_eq_clarkeGradSubdiff`,
  `Papers.«arxiv-2204.09631».IsLowerRegularAt.innerFrechetSubdiff_eq_clarkeGradSubdiff`,
  `Papers.«arxiv-2204.09631».IsUpperRegularAt.upperLimitingSubdiff_eq_clarkeGradSubdiff`,
  `Papers.«arxiv-2204.09631».IsUpperRegularAt.upperFrechetSubdiff_eq_clarkeGradSubdiff`.
- `Papers.«arxiv-2204.09631».IsParametricLowerCkOn`,
  `Papers.«arxiv-2204.09631».IsParametricUpperCkOn`,
  `Papers.«arxiv-2204.09631».IsGlobalParametricUpperC2On`,
  `Papers.«arxiv-2204.09631».IsParametricLowerCkOn.isLowerRegularAt`,
  `Papers.«arxiv-2204.09631».IsParametricUpperCkOn.isUpperRegularAt`,
  `Papers.«arxiv-2204.09631».IsGlobalParametricUpperC2On.exists_pos_isWeaklyConcaveOn`,
  `Papers.«arxiv-2204.09631».isWeaklyConcaveOn_of_concaveOn`,
  `Papers.«arxiv-2204.09631».exists_pos_isWeaklyConcaveOn_of_contDiffOn_two`,
  `Papers.«arxiv-2204.09631».isWeaklyConvexOn_iff_clarkeGradSubdiff_le`,
  `Papers.«arxiv-2204.09631».isWeaklyConcaveOn_iff_le_clarkeGradSubdiff`,
  `Papers.«arxiv-2204.09631».isProxRegularAt_of_isWeaklyConvexOn`,
  `Papers.«arxiv-2204.09631».isLowerRegularAt_of_isWeaklyConvexOn`,
  `Papers.«arxiv-2204.09631».isUpperRegularAt_of_isWeaklyConcaveOn`.
- `Papers.«arxiv-2204.09631».c1NotUpperC2Fn`,
  `Papers.«arxiv-2204.09631».contDiff_one_c1NotUpperC2Fn`,
  `Papers.«arxiv-2204.09631».not_isWeaklyConcaveOn_c1NotUpperC2Fn`,
  `Papers.«arxiv-2204.09631».concaveOn_neg_norm_fin1`,
  `Papers.«arxiv-2204.09631».isWeaklyConcave_one_neg_norm_fin1`,
  `Papers.«arxiv-2204.09631».isGlobalParametricUpperC2On_neg_norm_fin1`,
  `Papers.«arxiv-2204.09631».not_differentiableAt_neg_norm_fin1_zero`,
  `Papers.«arxiv-2204.09631».not_isLowerRegularAt_neg_norm_fin1_zero`,
  `Papers.«arxiv-2204.09631».not_isProxRegularAt_neg_norm_fin1_zero`,
  `Papers.«arxiv-2204.09631».not_isParametricLowerCkOn_one_neg_norm_fin1`.

## Source correspondence

Anchored to `arXiv:2204.09631v1`:

- `Sections_journal/Introduction.tex` (lines 78–88):
  - Line 79: `isWeaklyConcaveOn_of_concaveOn`, `exists_pos_isWeaklyConcaveOn_of_concaveOn`,
    `exists_pos_isWeaklyConcaveOn_of_contDiffOn_two`,
    `exists_pos_isWeaklyConcaveOn_of_contDiff_two`, `c1NotUpperC2Fn`,
    `contDiff_one_c1NotUpperC2Fn`, `not_isWeaklyConcaveOn_c1NotUpperC2Fn`.
  - Line 87: `concaveOn_neg_norm_fin1`, `isWeaklyConcave_one_neg_norm_fin1`,
    `isGlobalParametricUpperC2On_neg_norm_fin1`, `not_differentiableAt_neg_norm_fin1_zero`,
    `not_isLowerRegularAt_neg_norm_fin1_zero`, `not_isProxRegularAt_neg_norm_fin1_zero`,
    `not_isParametricLowerCkOn_one_neg_norm_fin1`.
- `Sections_journal/Twostage.tex` (lines 86–240):
  - `\eqref{eqn:subgradient-def}`, lines 92–118: `mem_innerFrechetSubdiff_coe_iff_liminf`,
    `mem_innerLimitingSubdiff_coe_iff`, `mem_innerLimitingSubdiff_coe_iff_of_continuousAt`,
    `mem_innerLimitingSubdiff_coe_iff_of_isLocallyLipschitzAt`, `IsLowerRegularAt`,
    `isLowerRegularAt_def`, `isLowerRegularAt_iff`.
  - `\eqref{def:upp-subgradient}`, lines 129–140: `upperFrechetSubdiff`, `upperFrechetSubdiff_def`,
    `mem_upperFrechetSubdiff_iff`, `mem_upperFrechetSubdiff_iff_limsup_le`, `upperLimitingSubdiff`,
    `upperLimitingSubdiff_def`, `mem_upperLimitingSubdiff_iff`, `IsUpperRegularAt`,
    `isUpperRegularAt_def`, `isUpperRegularAt_iff`, `isUpperRegularAt_iff_upperLimitingSubdiff_eq`,
    `isUpperRegularAt_of_concaveOn_continuousAt`, `isUpperRegularAt_of_contDiffAt`.
  - Lines 141–145 and 228: `clarkeGradSet_eq_clarkeGradSubdiff`,
    `IsLowerRegularAt.innerLimitingSubdiff_eq_clarkeGradSubdiff`,
    `IsLowerRegularAt.innerFrechetSubdiff_eq_clarkeGradSubdiff`,
    `IsUpperRegularAt.upperLimitingSubdiff_eq_clarkeGradSubdiff`,
    `IsUpperRegularAt.upperFrechetSubdiff_eq_clarkeGradSubdiff`.
  - `\eqref{eqn:lowc1-def-0}` and `\eqref{eqn:uppc2-def-1}`, lines 173–206:
    `IsParametricLowerCkOn`, `IsParametricUpperCkOn`, `isParametricUpperCkOn_iff_neg`,
    `IsGlobalParametricUpperC2On`, `IsGlobalParametricUpperC2On.isParametricUpperCkOn`,
    `IsParametricLowerCkOn.isLocallyLipschitzAt`, `IsParametricLowerCkOn.isLowerRegularAt`,
    `IsParametricUpperCkOn.isLocallyLipschitzAt`, `IsParametricUpperCkOn.isUpperRegularAt`,
    `IsGlobalParametricUpperC2On.exists_pos_isWeaklyConcaveOn`.
  - `\eqref{eqn:lowc2-def}` and `\eqref{eqn:uppc2-def}`, lines 217–240:
    `isWeaklyConvexOn_iff_clarkeGradSubdiff_le`, `isWeaklyConcaveOn_iff_le_clarkeGradSubdiff`,
    `isProxRegularAt_of_isWeaklyConvexOn`, `isLowerRegularAt_of_isWeaklyConvexOn`,
    `isUpperRegularAt_of_isWeaklyConcaveOn`.

## Formalization note

In `arXiv:2204.09631v1`, `Sections_journal/Introduction.tex` (line 79) claims that every
continuously differentiable ($C^1$) function is upper-$C^2$ (misquoting Rockafellar–Wets
Proposition 13.34, which requires $C^{1+}$, i.e., locally Lipschitz gradient). The $C^1$ scalar
function `c1NotUpperC2Fn` (`t ↦ max 0 t * Real.sqrt t`, `contDiff_one_c1NotUpperC2Fn`) fails
`IsWeaklyConcaveOn ρ (Set.Ioo (-1) 1)` for every `ρ : ℝ` (`not_isWeaklyConcaveOn_c1NotUpperC2Fn`).
Accordingly, `exists_pos_isWeaklyConcaveOn_of_contDiffOn_two` and
`exists_pos_isWeaklyConcaveOn_of_contDiff_two` assume $C^2$ regularity (`ContDiffOn ℝ 2`,
`ContDiff ℝ 2`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2204_09631

open VariationalAnalysis NonsmoothOptimization

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl
private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h1 := DFunLike.congr_fun hxy (x - y); simp only [innerSL_apply_apply] at h1
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
private lemma hasFDerivAt_mem_frechetSubdiff_coe {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f L x) :
    L ∈ frechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [mem_frechetSubdiff_coe_iff]; intro ε hε; filter_upwards [hf.isLittleO.bound hε] with y hy
  rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]

/-! ### Lower Regular and Lower General Subdifferentials -/
section LowerSubdifferentials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Difference-quotient `liminf` characterization of the lower regular (Fréchet) subdifferential of
a finite-valued function `r : H → ℝ` at `xBar : H`. -/
theorem mem_innerFrechetSubdiff_coe_iff_liminf {r : H → ℝ} {xBar g : H} :
    g ∈ innerFrechetSubdiff (fun x ↦ (r x : EReal)) xBar ↔
      0 ≤ Filter.liminf (fun x ↦ ((r x - r xBar - ⟪g, x - xBar⟫_ℝ) / ‖x - xBar‖ : EReal))
        (𝓝[≠] xBar) := by
  simp_rw [← EReal.coe_sub, ← EReal.coe_div]
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
  set q : H → EReal :=
    fun x ↦ (((r x - r xBar - ⟪g, x - xBar⟫_ℝ) / ‖x - xBar‖ : ℝ) : EReal)
  constructor
  · intro hg
    have hle : ∀ ε > (0 : ℝ), ((-ε : ℝ) : EReal) ≤ Filter.liminf q (𝓝[≠] xBar) := fun ε hε ↦ by
      rw [Filter.liminf_eq]; refine le_sSup ?_
      rw [Set.mem_ofPred_eq, eventually_nhdsWithin_iff]
      filter_upwards [hg ε hε] with x hx hne
      have hpos : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      change ((-ε : ℝ) : EReal) ≤ (((r x - r xBar - ⟪g, x - xBar⟫_ℝ) / ‖x - xBar‖ : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hpos]
      change r xBar + ⟪g, x - xBar⟫_ℝ - ε * ‖x - xBar‖ ≤ r x at hx; linarith
    generalize Filter.liminf q (𝓝[≠] xBar) = z at hle ⊢
    induction z with
    | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 (hle 1 zero_lt_one)))
    | top => exact le_top
    | coe s =>
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.1 (hle ε hε)]
  · intro hlim ε hε
    have hlt : ((-ε : ℝ) : EReal) < Filter.liminf q (𝓝[≠] xBar) :=
      lt_of_lt_of_le (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith) hlim
    rw [Filter.liminf_eq] at hlt; obtain ⟨a, ha_ev, ha_gt⟩ := lt_sSup_iff.1 hlt
    rw [Set.mem_ofPred_eq, eventually_nhdsWithin_iff] at ha_ev
    filter_upwards [ha_ev] with x hx
    change r xBar + ⟪g, x - xBar⟫_ℝ - ε * ‖x - xBar‖ ≤ r x
    by_cases hne : x = xBar
    · subst hne; simp
    · have hq := EReal.coe_lt_coe_iff.1 (ha_gt.trans_le (hx hne))
      rw [lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))] at hq; linarith

/-- Sequential `r`-attentive characterization of `innerLimitingSubdiff` for a finite-valued
function `r : H → ℝ` on a real Hilbert space `H`. -/
theorem mem_innerLimitingSubdiff_coe_iff [CompleteSpace H] {r : H → ℝ} {xBar gBar : H} :
    gBar ∈ innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar ↔
      ∃ xSeq gSeq : ℕ → H, Tendsto xSeq atTop (𝓝 xBar) ∧
        Tendsto (fun ν ↦ r (xSeq ν)) atTop (𝓝 (r xBar)) ∧
        (∀ ν, gSeq ν ∈ innerFrechetSubdiff (fun x ↦ (r x : EReal)) (xSeq ν)) ∧
        Tendsto gSeq atTop (𝓝 gBar) := by
  rw [mem_innerLimitingSubdiff_iff_exists_seq]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    true_and]
  exact ⟨fun ⟨xSeq, gSeq, hmem, hx, hr, hg⟩ ↦ ⟨xSeq, gSeq, hx, hr, hmem, hg⟩,
    fun ⟨xSeq, gSeq, hx, hr, hmem, hg⟩ ↦ ⟨xSeq, gSeq, hmem, hx, hr, hg⟩⟩

/-- Sequential characterization of `innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar` when `r` is
continuous at `xBar`, eliminating explicit `r`-attentive value convergence. -/
theorem mem_innerLimitingSubdiff_coe_iff_of_continuousAt [CompleteSpace H]
    {r : H → ℝ} {xBar gBar : H} (hr : ContinuousAt r xBar) :
    gBar ∈ innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar ↔
      ∃ xSeq gSeq : ℕ → H, Tendsto xSeq atTop (𝓝 xBar) ∧
        (∀ ν, gSeq ν ∈ innerFrechetSubdiff (fun x ↦ (r x : EReal)) (xSeq ν)) ∧
        Tendsto gSeq atTop (𝓝 gBar) := by
  rw [mem_innerLimitingSubdiff_coe_iff]
  exact ⟨fun ⟨xSeq, gSeq, hx, _, hmem, hg⟩ ↦ ⟨xSeq, gSeq, hx, hmem, hg⟩,
    fun ⟨xSeq, gSeq, hx, hmem, hg⟩ ↦ ⟨xSeq, gSeq, hx, hr.tendsto.comp hx, hmem, hg⟩⟩

/-- Sequential characterization of `innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar` when `r` is
locally Lipschitz at `xBar`. -/
theorem mem_innerLimitingSubdiff_coe_iff_of_isLocallyLipschitzAt [CompleteSpace H]
    {r : H → ℝ} {xBar gBar : H} (hr : IsLocallyLipschitzAt r xBar) :
    gBar ∈ innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar ↔
      ∃ xSeq gSeq : ℕ → H, Tendsto xSeq atTop (𝓝 xBar) ∧
        (∀ ν, gSeq ν ∈ innerFrechetSubdiff (fun x ↦ (r x : EReal)) (xSeq ν)) ∧
        Tendsto gSeq atTop (𝓝 gBar) :=
  mem_innerLimitingSubdiff_coe_iff_of_continuousAt hr.continuousAt

/-- Lower subdifferential regularity of `r : H → ℝ` at `xBar : H`: the lower general (limiting)
subdifferential coincides with the lower regular (Fréchet) subdifferential at `xBar`. -/
def IsLowerRegularAt (r : H → ℝ) (xBar : H) : Prop :=
  innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar =
    innerFrechetSubdiff (fun x ↦ (r x : EReal)) xBar
theorem isLowerRegularAt_def (r : H → ℝ) (xBar : H) :
    IsLowerRegularAt r xBar ↔
      innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar =
        innerFrechetSubdiff (fun x ↦ (r x : EReal)) xBar := Iff.rfl
@[simp, grind =] theorem isLowerRegularAt_iff {r : H → ℝ} {xBar : H} :
    IsLowerRegularAt r xBar ↔
      innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar =
        innerFrechetSubdiff (fun x ↦ (r x : EReal)) xBar := Iff.rfl

/-- Under `IsLowerRegularAt r xBar`, `innerLimitingSubdiff` equals `innerFrechetSubdiff`. -/
theorem IsLowerRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff {r : H → ℝ} {xBar : H}
    (h : IsLowerRegularAt r xBar) :
    innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar =
      innerFrechetSubdiff (fun x ↦ (r x : EReal)) xBar := h

/-- Every function `r : H → ℝ` that is prox-regular at `xBar` is lower regular at `xBar`. -/
theorem isLowerRegularAt_of_isProxRegularAt {r : H → ℝ} {xBar : H}
    (h : IsProxRegularAt (fun x ↦ (r x : EReal)) xBar) : IsLowerRegularAt r xBar :=
  h.innerLimitingSubdiff_eq_innerFrechetSubdiff

/-- Every globally convex function `r : H → ℝ` continuous at `xBar` is lower regular at `xBar`. -/
theorem isLowerRegularAt_of_convexOn_continuousAt {r : H → ℝ} {xBar : H}
    (hr : ConvexOn ℝ Set.univ r) (hcont : ContinuousAt r xBar) : IsLowerRegularAt r xBar :=
  isLowerRegularAt_of_isProxRegularAt (isProxRegularAt_of_convexOn_continuousAt hr hcont)

/-- Every function `r : H → ℝ` that is continuously differentiable (`ContDiffAt ℝ 1`) at `xBar` is
lower regular at `xBar`. -/
theorem isLowerRegularAt_of_contDiffAt {r : H → ℝ} {xBar : H} (hr : ContDiffAt ℝ 1 r xBar) :
    IsLowerRegularAt r xBar := by
  have hlim := limitingSubdiff_coe_eq_singleton_of_contDiffAt hr
  have hfre : frechetSubdiff (fun x ↦ (r x : EReal)) xBar = {fderiv ℝ r xBar} :=
    Subset.antisymm (hlim ▸ frechetSubdiff_subset_limitingSubdiff _ xBar)
      (singleton_subset_iff.2
        (hasFDerivAt_mem_frechetSubdiff_coe (hr.differentiableAt one_ne_zero).hasFDerivAt))
  rw [isLowerRegularAt_iff]; ext g
  rw [mem_innerLimitingSubdiff_iff, mem_innerFrechetSubdiff_iff, hlim, hfre]

end LowerSubdifferentials

/-! ### Upper Regular and Upper General Subdifferentials -/
section UpperSubdifferentials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The upper regular (Fréchet) subdifferential `∂̂⁺ r(xBar) = -∂̂(-r)(xBar)` of `r : H → ℝ` at
`xBar : H`. -/
def upperFrechetSubdiff (r : H → ℝ) (xBar : H) : Set H :=
  -innerFrechetSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar
theorem upperFrechetSubdiff_def (r : H → ℝ) (xBar : H) :
    upperFrechetSubdiff r xBar = -innerFrechetSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar := rfl
@[simp, grind =] theorem mem_upperFrechetSubdiff_iff {r : H → ℝ} {xBar g : H} :
    g ∈ upperFrechetSubdiff r xBar ↔
      -g ∈ innerFrechetSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar := Iff.rfl

/-- Difference-quotient `limsup` characterization of `upperFrechetSubdiff`. -/
theorem mem_upperFrechetSubdiff_iff_limsup_le {r : H → ℝ} {xBar g : H} :
    g ∈ upperFrechetSubdiff r xBar ↔
      Filter.limsup (fun x ↦ ((r x - r xBar - ⟪g, x - xBar⟫_ℝ) / ‖x - xBar‖ : EReal))
        (𝓝[≠] xBar) ≤ 0 := by
  simp_rw [← EReal.coe_sub, ← EReal.coe_div]
  rw [mem_upperFrechetSubdiff_iff, mem_innerFrechetSubdiff_coe_iff_liminf]
  simp_rw [← EReal.coe_sub, ← EReal.coe_div]
  set q : H → EReal :=
    fun x ↦ (((r x - r xBar - ⟪g, x - xBar⟫_ℝ) / ‖x - xBar‖ : ℝ) : EReal)
  have hneg :
      (fun x ↦ (((-r x - -r xBar - ⟪-g, x - xBar⟫_ℝ) / ‖x - xBar‖ : ℝ) : EReal)) = -q := by
    ext x; simp only [Pi.neg_apply, q, inner_neg_left, ← EReal.coe_neg]; congr 1; ring
  rw [hneg, EReal.liminf_neg]
  generalize Filter.limsup q (𝓝[≠] xBar) = z; cases z <;> simp

/-- At every point `xBar : H`, `upperFrechetSubdiff r xBar` is norm-closed in `H`. -/
theorem isClosed_upperFrechetSubdiff (r : H → ℝ) (xBar : H) :
    IsClosed (upperFrechetSubdiff r xBar) := (isClosed_innerFrechetSubdiff _ xBar).neg

/-- At every point `xBar : H`, `upperFrechetSubdiff r xBar` is convex. -/
theorem convex_upperFrechetSubdiff (r : H → ℝ) (xBar : H) :
    Convex ℝ (upperFrechetSubdiff r xBar) := (convex_innerFrechetSubdiff _ xBar).neg

/-- The upper general (limiting) subdifferential `∂⁺ r(xBar) = -∂(-r)(xBar)` of `r : H → ℝ` at
`xBar : H`. -/
def upperLimitingSubdiff (r : H → ℝ) (xBar : H) : Set H :=
  -innerLimitingSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar
theorem upperLimitingSubdiff_def (r : H → ℝ) (xBar : H) :
    upperLimitingSubdiff r xBar = -innerLimitingSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar := rfl
@[simp, grind =] theorem mem_upperLimitingSubdiff_iff {r : H → ℝ} {xBar g : H} :
    g ∈ upperLimitingSubdiff r xBar ↔
      -g ∈ innerLimitingSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar := Iff.rfl

/-- Every upper regular subgradient belongs to `upperLimitingSubdiff`. -/
theorem upperFrechetSubdiff_subset_upperLimitingSubdiff (r : H → ℝ) (xBar : H) :
    upperFrechetSubdiff r xBar ⊆ upperLimitingSubdiff r xBar :=
  fun _ hg ↦ mem_upperLimitingSubdiff_iff.2
    (innerFrechetSubdiff_subset_innerLimitingSubdiff _ xBar (mem_upperFrechetSubdiff_iff.1 hg))

/-- At every point `xBar : H`, `upperLimitingSubdiff r xBar` is norm-closed in `H`. -/
theorem isClosed_upperLimitingSubdiff (r : H → ℝ) (xBar : H) :
    IsClosed (upperLimitingSubdiff r xBar) := (isClosed_innerLimitingSubdiff _ xBar).neg

/-- Sequential characterization of `upperLimitingSubdiff r xBar` when `r` is continuous at `xBar`.
-/
theorem mem_upperLimitingSubdiff_iff_of_continuousAt [CompleteSpace H]
    {r : H → ℝ} {xBar gBar : H} (hr : ContinuousAt r xBar) :
    gBar ∈ upperLimitingSubdiff r xBar ↔
      ∃ xSeq gSeq : ℕ → H, Tendsto xSeq atTop (𝓝 xBar) ∧
        (∀ ν, gSeq ν ∈ upperFrechetSubdiff r (xSeq ν)) ∧ Tendsto gSeq atTop (𝓝 gBar) := by
  rw [mem_upperLimitingSubdiff_iff,
    mem_innerLimitingSubdiff_coe_iff_of_continuousAt (r := fun x ↦ -r x) hr.neg]
  exact ⟨fun ⟨xSeq, gSeq, hx, hmem, hg⟩ ↦
      ⟨xSeq, fun ν ↦ -gSeq ν, hx, fun ν ↦ by
        rw [mem_upperFrechetSubdiff_iff, neg_neg]; exact hmem ν, by simpa using hg.neg⟩,
    fun ⟨xSeq, gSeq, hx, hmem, hg⟩ ↦
      ⟨xSeq, fun ν ↦ -gSeq ν, hx, fun ν ↦ mem_upperFrechetSubdiff_iff.1 (hmem ν), hg.neg⟩⟩

/-- Sequential characterization of `upperLimitingSubdiff r xBar` when `r` is locally Lipschitz at
`xBar`. -/
theorem IsLocallyLipschitzAt.mem_upperLimitingSubdiff_iff [CompleteSpace H]
    {r : H → ℝ} {xBar gBar : H} (hr : IsLocallyLipschitzAt r xBar) :
    gBar ∈ upperLimitingSubdiff r xBar ↔
      ∃ xSeq gSeq : ℕ → H, Tendsto xSeq atTop (𝓝 xBar) ∧
        (∀ ν, gSeq ν ∈ upperFrechetSubdiff r (xSeq ν)) ∧ Tendsto gSeq atTop (𝓝 gBar) :=
  mem_upperLimitingSubdiff_iff_of_continuousAt hr.continuousAt

/-- Upper subdifferential regularity of `r : H → ℝ` at `xBar : H`, defined by lower regularity of
`-r` at `xBar`. -/
def IsUpperRegularAt (r : H → ℝ) (xBar : H) : Prop := IsLowerRegularAt (-r) xBar
theorem isUpperRegularAt_def (r : H → ℝ) (xBar : H) :
    IsUpperRegularAt r xBar ↔ IsLowerRegularAt (-r) xBar := Iff.rfl
@[simp, grind =] theorem isUpperRegularAt_iff {r : H → ℝ} {xBar : H} :
    IsUpperRegularAt r xBar ↔ IsLowerRegularAt (-r) xBar := Iff.rfl

/-- `IsUpperRegularAt r xBar` holds if and only if `upperLimitingSubdiff r xBar` equals
`upperFrechetSubdiff r xBar`. -/
theorem isUpperRegularAt_iff_upperLimitingSubdiff_eq {r : H → ℝ} {xBar : H} :
    IsUpperRegularAt r xBar ↔ upperLimitingSubdiff r xBar = upperFrechetSubdiff r xBar := by
  rw [isUpperRegularAt_iff, isLowerRegularAt_iff, upperLimitingSubdiff_def, upperFrechetSubdiff_def,
    neg_inj]; rfl

/-- Under `IsUpperRegularAt r xBar`, `upperLimitingSubdiff r xBar` coincides with
`upperFrechetSubdiff r xBar`. -/
theorem IsUpperRegularAt.upperLimitingSubdiff_eq_upperFrechetSubdiff {r : H → ℝ} {xBar : H}
    (h : IsUpperRegularAt r xBar) :
    upperLimitingSubdiff r xBar = upperFrechetSubdiff r xBar :=
  isUpperRegularAt_iff_upperLimitingSubdiff_eq.1 h

/-- Every globally concave function `r : H → ℝ` continuous at `xBar` is upper regular at `xBar`. -/
theorem isUpperRegularAt_of_concaveOn_continuousAt {r : H → ℝ} {xBar : H}
    (hr : ConcaveOn ℝ Set.univ r) (hcont : ContinuousAt r xBar) : IsUpperRegularAt r xBar :=
  isLowerRegularAt_of_convexOn_continuousAt hr.neg hcont.neg

/-- Every function `r : H → ℝ` that is continuously differentiable (`ContDiffAt ℝ 1`) at `xBar` is
upper regular at `xBar`. -/
theorem isUpperRegularAt_of_contDiffAt {r : H → ℝ} {xBar : H} (hr : ContDiffAt ℝ 1 r xBar) :
    IsUpperRegularAt r xBar := isLowerRegularAt_of_contDiffAt hr.neg

/-- On a real Hilbert space, if `r : H → ℝ` is `C¹` at `xBar`, then `upperFrechetSubdiff r xBar`
collapses to `{∇ r xBar}`. -/
theorem upperFrechetSubdiff_eq_singleton_gradient_of_contDiffAt [CompleteSpace H]
    {r : H → ℝ} {xBar : H} (hr : ContDiffAt ℝ 1 r xBar) :
    upperFrechetSubdiff r xBar = {gradient r xBar} := by
  have hlim : limitingSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar = {-fderiv ℝ r xBar} := by
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hr.neg,
      (hr.differentiableAt one_ne_zero).hasFDerivAt.fun_neg.fderiv]
  have hfre : frechetSubdiff (fun x ↦ ((-r x : ℝ) : EReal)) xBar = {-fderiv ℝ r xBar} :=
    Subset.antisymm (hlim ▸ frechetSubdiff_subset_limitingSubdiff _ xBar)
      (singleton_subset_iff.2
        (hasFDerivAt_mem_frechetSubdiff_coe (hr.differentiableAt one_ne_zero).hasFDerivAt.neg))
  ext g
  rw [mem_upperFrechetSubdiff_iff, mem_innerFrechetSubdiff_iff, hfre, mem_singleton_iff,
    mem_singleton_iff, map_neg, neg_inj,
    ← show innerSL ℝ (gradient r xBar) = fderiv ℝ r xBar by
      rw [← toDual_eq_innerSL, gradient, LinearIsometryEquiv.apply_symm_apply]]
  exact innerSL_injective.eq_iff

/-- On a real Hilbert space, if `r : H → ℝ` is `C¹` at `xBar`, then `upperLimitingSubdiff r xBar`
collapses to `{∇ r xBar}`. -/
theorem upperLimitingSubdiff_eq_singleton_gradient_of_contDiffAt [CompleteSpace H]
    {r : H → ℝ} {xBar : H} (hr : ContDiffAt ℝ 1 r xBar) :
    upperLimitingSubdiff r xBar = {gradient r xBar} := by
  rw [(isUpperRegularAt_of_contDiffAt hr).upperLimitingSubdiff_eq_upperFrechetSubdiff,
    upperFrechetSubdiff_eq_singleton_gradient_of_contDiffAt hr]

end UpperSubdifferentials

/-! ### Clarke Subdifferential Equivalences under Lower and Upper Regularity -/
section ClarkeRegularityEquivalences
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- On a finite-dimensional real inner product space, if `r : H → ℝ` is locally Lipschitz and lower
regular at `xBar`, then `innerLimitingSubdiff` agrees with `clarkeGradSubdiff` at `xBar`. -/
theorem IsLowerRegularAt.innerLimitingSubdiff_eq_clarkeGradSubdiff {r : H → ℝ} {xBar : H}
    (hlip : IsLocallyLipschitzAt r xBar) (hreg : IsLowerRegularAt r xBar) :
    innerLimitingSubdiff (fun x ↦ (r x : EReal)) xBar = clarkeGradSubdiff r xBar := by
  rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip,
    hreg.innerLimitingSubdiff_eq_innerFrechetSubdiff,
    (convex_innerFrechetSubdiff _ xBar).convexHull_eq]

/-- On a finite-dimensional real inner product space, if `r : H → ℝ` is locally Lipschitz and lower
regular at `xBar`, then `innerFrechetSubdiff` agrees with `clarkeGradSubdiff` at `xBar`. -/
theorem IsLowerRegularAt.innerFrechetSubdiff_eq_clarkeGradSubdiff {r : H → ℝ} {xBar : H}
    (hlip : IsLocallyLipschitzAt r xBar) (hreg : IsLowerRegularAt r xBar) :
    innerFrechetSubdiff (fun x ↦ (r x : EReal)) xBar = clarkeGradSubdiff r xBar := by
  rw [← hreg.innerLimitingSubdiff_eq_innerFrechetSubdiff,
    hreg.innerLimitingSubdiff_eq_clarkeGradSubdiff hlip]

/-- On a finite-dimensional real inner product space, if `r : H → ℝ` is locally Lipschitz and upper
regular at `xBar`, then `upperLimitingSubdiff r xBar` agrees with `clarkeGradSubdiff r xBar`. -/
theorem IsUpperRegularAt.upperLimitingSubdiff_eq_clarkeGradSubdiff {r : H → ℝ} {xBar : H}
    (hlip : IsLocallyLipschitzAt r xBar) (hreg : IsUpperRegularAt r xBar) :
    upperLimitingSubdiff r xBar = clarkeGradSubdiff r xBar := by
  have heq := (isUpperRegularAt_iff.1 hreg).innerLimitingSubdiff_eq_clarkeGradSubdiff hlip.neg
  rw [upperLimitingSubdiff_def, show (fun x ↦ ((-r x : ℝ) : EReal)) =
    fun x ↦ (((-r) x : ℝ) : EReal) from rfl, heq, clarkeGradSubdiff_neg, neg_neg]

/-- On a finite-dimensional real inner product space, if `r : H → ℝ` is locally Lipschitz and upper
regular at `xBar`, then `upperFrechetSubdiff r xBar` agrees with `clarkeGradSubdiff r xBar`. -/
theorem IsUpperRegularAt.upperFrechetSubdiff_eq_clarkeGradSubdiff {r : H → ℝ} {xBar : H}
    (hlip : IsLocallyLipschitzAt r xBar) (hreg : IsUpperRegularAt r xBar) :
    upperFrechetSubdiff r xBar = clarkeGradSubdiff r xBar := by
  rw [← hreg.upperLimitingSubdiff_eq_upperFrechetSubdiff,
    hreg.upperLimitingSubdiff_eq_clarkeGradSubdiff hlip]

end ClarkeRegularityEquivalences

/-- On any real Hilbert space `H`, `NonsmoothOptimization.clarkeGradSet` coincides with
`VariationalAnalysis.clarkeGradSubdiff`. -/
theorem clarkeGradSet_eq_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x : H) :
    clarkeGradSet f x = VariationalAnalysis.clarkeGradSubdiff f x := by
  ext g; rw [mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff,
    show InnerProductSpace.toDual ℝ H g = innerSL ℝ g by ext v; rfl]

/-! ### Parametric Lower-$C^k$ and Upper-$C^k$ Classes -/
section ParametricEnvelopes

/-- Local parametric lower-$C^k$ regularity of `r : EuclideanSpace ℝ (Fin n) → ℝ` on
`O : Set (EuclideanSpace ℝ (Fin n))`: every `xBar ∈ O` admits an open neighborhood `V`, a nonempty
compact topological index space `T`, and a family `P : T → EuclideanSpace ℝ (Fin n) → ℝ` such that
`P t` is $C^k$ on `V` for each `t : T`, `iteratedFDeriv ℝ j (P tx.1) tx.2` is jointly continuous on
`(Set.univ : Set T) ×ˢ V` for all `j ≤ k`, and `r x` is the greatest value of `t ↦ P t x` on `T`
for every `x ∈ V`. -/
def IsParametricLowerCkOn {n : ℕ} (k : ℕ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ xBar ∈ O, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ xBar ∈ V ∧
    ∃ (T : Type) (_ : TopologicalSpace T), CompactSpace T ∧ Nonempty T ∧
      ∃ P : T → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ t : T, ContDiffOn ℝ k (P t) V) ∧
        (∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
          iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) ∧
        ∀ x ∈ V, IsGreatest (Set.range fun t : T ↦ P t x) (r x)
theorem isParametricLowerCkOn_def {n : ℕ} (k : ℕ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsParametricLowerCkOn k O r ↔
      ∀ xBar ∈ O, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ xBar ∈ V ∧
        ∃ (T : Type) (_ : TopologicalSpace T), CompactSpace T ∧ Nonempty T ∧
          ∃ P : T → EuclideanSpace ℝ (Fin n) → ℝ,
            (∀ t : T, ContDiffOn ℝ k (P t) V) ∧
            (∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
              iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) ∧
            ∀ x ∈ V, IsGreatest (Set.range fun t : T ↦ P t x) (r x) := Iff.rfl
@[simp, grind =] theorem isParametricLowerCkOn_iff {n k : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsParametricLowerCkOn k O r ↔
      ∀ xBar ∈ O, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ xBar ∈ V ∧
        ∃ (T : Type) (_ : TopologicalSpace T), CompactSpace T ∧ Nonempty T ∧
          ∃ P : T → EuclideanSpace ℝ (Fin n) → ℝ,
            (∀ t : T, ContDiffOn ℝ k (P t) V) ∧
            (∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
              iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) ∧
            ∀ x ∈ V, IsGreatest (Set.range fun t : T ↦ P t x) (r x) := Iff.rfl

/-- Local parametric upper-$C^k$ regularity of `r : EuclideanSpace ℝ (Fin n) → ℝ` on
`O : Set (EuclideanSpace ℝ (Fin n))`, replacing `IsGreatest` in `IsParametricLowerCkOn` by
`IsLeast`. -/
def IsParametricUpperCkOn {n : ℕ} (k : ℕ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ xBar ∈ O, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ xBar ∈ V ∧
    ∃ (T : Type) (_ : TopologicalSpace T), CompactSpace T ∧ Nonempty T ∧
      ∃ P : T → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ t : T, ContDiffOn ℝ k (P t) V) ∧
        (∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
          iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) ∧
        ∀ x ∈ V, IsLeast (Set.range fun t : T ↦ P t x) (r x)
theorem isParametricUpperCkOn_def {n : ℕ} (k : ℕ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsParametricUpperCkOn k O r ↔
      ∀ xBar ∈ O, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ xBar ∈ V ∧
        ∃ (T : Type) (_ : TopologicalSpace T), CompactSpace T ∧ Nonempty T ∧
          ∃ P : T → EuclideanSpace ℝ (Fin n) → ℝ,
            (∀ t : T, ContDiffOn ℝ k (P t) V) ∧
            (∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
              iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) ∧
            ∀ x ∈ V, IsLeast (Set.range fun t : T ↦ P t x) (r x) := Iff.rfl
@[simp, grind =] theorem isParametricUpperCkOn_iff {n k : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsParametricUpperCkOn k O r ↔
      ∀ xBar ∈ O, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ xBar ∈ V ∧
        ∃ (T : Type) (_ : TopologicalSpace T), CompactSpace T ∧ Nonempty T ∧
          ∃ P : T → EuclideanSpace ℝ (Fin n) → ℝ,
            (∀ t : T, ContDiffOn ℝ k (P t) V) ∧
            (∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
              iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) ∧
            ∀ x ∈ V, IsLeast (Set.range fun t : T ↦ P t x) (r x) := Iff.rfl

/-- Duality between local parametric upper-$C^k$ and lower-$C^k$ representations:
`IsParametricUpperCkOn k O r ↔ IsParametricLowerCkOn k O (-r)`. -/
theorem isParametricUpperCkOn_iff_neg {n k : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsParametricUpperCkOn k O r ↔ IsParametricLowerCkOn k O (-r) := by
  have haux : ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (T : Type) [TopologicalSpace T]
      (P : T → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ t : T, ContDiffOn ℝ k (P t) V) →
      (∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
        iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) →
      (∀ t : T, ContDiffOn ℝ k (fun x ↦ -P t x) V) ∧
      ∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
        iteratedFDeriv ℝ j (fun x ↦ -P tx.1 x) tx.2) ((Set.univ : Set T) ×ˢ V) :=
      fun V T _ P hP hjoint ↦ by
    refine ⟨fun t ↦ (hP t).neg, fun j hj ↦ ?_⟩
    have heq : (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
        iteratedFDeriv ℝ j (fun x ↦ -P tx.1 x) tx.2) =
        fun tx ↦ -iteratedFDeriv ℝ j (P tx.1) tx.2 := by
      ext tx m; exact congrArg (· m)
        (iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := j) (f := P tx.1) (x := tx.2))
    exact heq ▸ continuous_neg.comp_continuousOn (hjoint j hj)
  refine ⟨fun h xBar hxBar ↦ ?_, fun h xBar hxBar ↦ ?_⟩
  · obtain ⟨V, hV, hxV, T, _, hT_comp, hT_ne, P, hP, hjoint, hleast⟩ := h xBar hxBar
    obtain ⟨hP', hjoint'⟩ := haux V T P hP hjoint
    refine ⟨V, hV, hxV, T, inferInstance, hT_comp, hT_ne, fun t x ↦ -P t x, hP', hjoint',
      fun x hx ↦ ?_⟩
    obtain ⟨⟨t₀, ht₀_eq⟩, hlb⟩ := hleast x hx
    refine ⟨⟨t₀, by change -P t₀ x = -r x; change P t₀ x = r x at ht₀_eq; linarith⟩, ?_⟩
    rintro _ ⟨t, rfl⟩; exact neg_le_neg (hlb ⟨t, rfl⟩)
  · obtain ⟨V, hV, hxV, T, _, hT_comp, hT_ne, P, hP, hjoint, hgreat⟩ := h xBar hxBar
    obtain ⟨hP', hjoint'⟩ := haux V T P hP hjoint
    refine ⟨V, hV, hxV, T, inferInstance, hT_comp, hT_ne, fun t x ↦ -P t x, hP', hjoint',
      fun x hx ↦ ?_⟩
    obtain ⟨⟨t₀, ht₀_eq⟩, hub⟩ := hgreat x hx
    refine ⟨⟨t₀, by change -P t₀ x = r x; change P t₀ x = -r x at ht₀_eq; linarith⟩, ?_⟩
    rintro _ ⟨t, rfl⟩; have hle := hub ⟨t, rfl⟩; change P t x ≤ -r x at hle; linarith

/-- Global parametric upper-$C^2$ representation on `O : Set (EuclideanSpace ℝ (Fin n))`: there
exist a parameter dimension `p : ℕ`, a nonempty compact set `T ⊆ EuclideanSpace ℝ (Fin p)`, and a
family `P : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ` such that `P t` is $C^2$ on
`O` for each `t ∈ T`, `iteratedFDeriv ℝ j (P tx.1) tx.2` is jointly continuous on `T ×ˢ O` for all
`j ≤ 2`, and `r x = min_{t ∈ T} P t x` (`IsLeast`) for all `x ∈ O`. -/
def IsGlobalParametricUpperC2On {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (p : ℕ) (T : Set (EuclideanSpace ℝ (Fin p)))
    (P : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ),
    T.Nonempty ∧ IsCompact T ∧ (∀ t ∈ T, ContDiffOn ℝ 2 (P t) O) ∧
    (∀ j ≤ 2, ContinuousOn (fun tx : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ j (P tx.1) tx.2) (T ×ˢ O)) ∧
    ∀ x ∈ O, IsLeast ((fun t ↦ P t x) '' T) (r x)
theorem isGlobalParametricUpperC2On_def {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n)))
    (r : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGlobalParametricUpperC2On O r ↔
      ∃ (p : ℕ) (T : Set (EuclideanSpace ℝ (Fin p)))
        (P : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ),
        T.Nonempty ∧ IsCompact T ∧ (∀ t ∈ T, ContDiffOn ℝ 2 (P t) O) ∧
        (∀ j ≤ 2, ContinuousOn (fun tx : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
          iteratedFDeriv ℝ j (P tx.1) tx.2) (T ×ˢ O)) ∧
        ∀ x ∈ O, IsLeast ((fun t ↦ P t x) '' T) (r x) := Iff.rfl
@[simp, grind =] theorem isGlobalParametricUpperC2On_iff {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGlobalParametricUpperC2On O r ↔
      ∃ (p : ℕ) (T : Set (EuclideanSpace ℝ (Fin p)))
        (P : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ),
        T.Nonempty ∧ IsCompact T ∧ (∀ t ∈ T, ContDiffOn ℝ 2 (P t) O) ∧
        (∀ j ≤ 2, ContinuousOn (fun tx : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
          iteratedFDeriv ℝ j (P tx.1) tx.2) (T ×ˢ O)) ∧
        ∀ x ∈ O, IsLeast ((fun t ↦ P t x) '' T) (r x) := Iff.rfl

/-- On an open set `O`, every globally parametric upper-$C^2$ function satisfies
`IsParametricUpperCkOn 2 O r`. -/
theorem IsGlobalParametricUpperC2On.isParametricUpperCkOn {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hO : IsOpen O) (hr : IsGlobalParametricUpperC2On O r) : IsParametricUpperCkOn 2 O r := by
  intro _ hxBar
  obtain ⟨p, T, P, hT_ne, hT_comp, hP, hjoint, hleast⟩ := hr
  let _ : CompactSpace T := isCompact_iff_compactSpace.1 hT_comp
  let _ : Nonempty T := hT_ne.to_subtype
  refine ⟨O, hO, hxBar, T, inferInstance, inferInstance, inferInstance, fun t ↦ P t.1,
    fun t ↦ hP t.1 t.2, fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have hmap : Continuous (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ (tx.1.1, tx.2)) :=
      continuous_subtype_val.prodMap continuous_id
    exact (hjoint j hj).comp hmap.continuousOn fun tx htx ↦ ⟨tx.1.2, htx.2⟩
  · have hrng : Set.range (fun t : T ↦ P t.1 x) = (fun t ↦ P t x) '' T := by ext y; simp
    exact hrng ▸ hleast x hx

/-! ### Local Lipschitzness and Regularity of Parametric Lower-$C^k$ and Upper-$C^k$ Envelopes -/

private lemma continuousOn_eval_of_iteratedFDeriv_zero {n : ℕ} {T : Type} [TopologicalSpace T]
    {V : Set (EuclideanSpace ℝ (Fin n))} {P : T → EuclideanSpace ℝ (Fin n) → ℝ}
    (h0 : ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ 0 (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) :
    ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ P tx.1 tx.2)
      ((Set.univ : Set T) ×ˢ V) := by
  let e := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have heq : (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ P tx.1 tx.2) =
      e ∘ fun tx ↦ iteratedFDeriv ℝ 0 (P tx.1) tx.2 := by
    ext tx; simp [e, iteratedFDeriv_zero_eq_comp]
  exact heq ▸ e.continuous.comp_continuousOn h0

private lemma continuousOn_fderiv_of_iteratedFDeriv_one {n : ℕ} {T : Type} [TopologicalSpace T]
    {V : Set (EuclideanSpace ℝ (Fin n))} {P : T → EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 : ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ 1 (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V)) :
    ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (P tx.1) tx.2)
      ((Set.univ : Set T) ×ˢ V) := by
  let e := continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have heq : (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (P tx.1) tx.2) =
      e ∘ fun tx ↦ iteratedFDeriv ℝ 1 (P tx.1) tx.2 := by
    ext tx v; simp [e, continuousMultilinearCurryFin1_apply]
  exact heq ▸ e.continuous.comp_continuousOn h1

private lemma exists_mem_Ioo_fderiv_line_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y d : E} {b : ℝ} (hb : 0 < b)
    (hdiff : ∀ τ ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ f (y + τ • d)) :
    ∃ θ ∈ Ioo (0 : ℝ) b, (f (y + b • d) - f y) / b = fderiv ℝ f (y + θ • d) d := by
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) b,
      HasDerivAt (fun ξ ↦ f (y + ξ • d)) (fderiv ℝ f (y + τ • d) d) τ := fun τ hτ ↦
    (hdiff τ hτ).hasFDerivAt.comp_hasDerivAt τ
      (by simpa using ((hasDerivAt_id τ).smul_const d).const_add y)
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun ξ ↦ f (y + ξ • d))
    (fun ξ ↦ fderiv ℝ f (y + ξ • d) d) hb
    (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hderiv τ ⟨hτ.1.le, hτ.2.le⟩)
  exact ⟨θ, hθ, by simpa using hslope.symm⟩

private lemma lipschitz_ball_of_parametric_max {n k : ℕ} (hk : 1 ≤ k)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxV : xBar ∈ V)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {P : T → EuclideanSpace ℝ (Fin n) → ℝ} (hP : ∀ t : T, ContDiffOn ℝ k (P t) V)
    (hjoint : ∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V))
    {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmax : ∀ x ∈ V, IsGreatest (Set.range fun t : T ↦ P t x) (r x)) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), Metric.closedBall xBar δ ⊆ V ∧
      ∀ y ∈ Metric.closedBall xBar δ, ∀ z ∈ Metric.closedBall xBar δ,
        |r y - r z| ≤ K * ‖y - z‖ := by
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.1 hV xBar hxV
  let δ : ℝ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀
  have hcb_sub : Metric.closedBall xBar δ ⊆ V := fun z hz ↦
    hball₀ (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self hδ₀)))
  let D := Metric.closedBall xBar δ
  have hfderiv_cont : ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (P tx.1) tx.2‖) ((Set.univ : Set T) ×ˢ D) :=
    continuous_norm.comp_continuousOn
      ((continuousOn_fderiv_of_iteratedFDeriv_one (hjoint 1 hk)).mono (Set.prod_mono_right hcb_sub))
  obtain ⟨tx₀, _, hmax_norm⟩ := (isCompact_univ.prod (isCompact_closedBall xBar δ)).exists_isMaxOn
    (Set.univ_nonempty.prod ⟨xBar, Metric.mem_closedBall_self hδ.le⟩) hfderiv_cont
  have hmax_le : ∀ t : T, ∀ w ∈ D, ‖fderiv ℝ (P t) w‖ ≤ ‖fderiv ℝ (P tx₀.1) tx₀.2‖ :=
    fun t w hw ↦ isMaxOn_iff.1 hmax_norm (t, w) ⟨Set.mem_univ t, hw⟩
  let K : ℝ := max 0 ‖fderiv ℝ (P tx₀.1) tx₀.2‖
  refine ⟨δ, hδ, K, le_max_left 0 _, hcb_sub, fun y hy z hz ↦ ?_⟩
  have hone : ∀ a ∈ D, ∀ b ∈ D, r a - r b ≤ K * ‖a - b‖ := fun a ha b hb ↦ by
    obtain ⟨⟨t, hta⟩, _⟩ := hmax a (hcb_sub ha)
    have htb : P t b ≤ r b := (hmax b (hcb_sub hb)).2 ⟨t, rfl⟩
    have hdiff_on : ∀ w ∈ D, DifferentiableAt ℝ (P t) w := fun w hw ↦
      ((hP t).contDiffAt (hV.mem_nhds (hcb_sub hw))).differentiableAt
        (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk))
    have hmv := (convex_closedBall xBar δ).norm_image_sub_le_of_norm_fderiv_le hdiff_on
      (fun w hw ↦ (hmax_le t w hw).trans (le_max_right 0 _)) hb ha
    rw [Real.norm_eq_abs] at hmv; linarith [(le_abs_self _).trans hmv]
  exact abs_sub_le_iff.2 ⟨hone y hy z hz, norm_sub_rev y z ▸ hone z hz y hy⟩

/-- Any parametric lower-$C^k$ function (`1 ≤ k`) on `O` is locally Lipschitz at every `xBar ∈ O`.
-/
theorem IsParametricLowerCkOn.isLocallyLipschitzAt {n k : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hk : 1 ≤ k)
    (hr : IsParametricLowerCkOn k O r) (hxBar : xBar ∈ O) :
    VariationalAnalysis.IsLocallyLipschitzAt r xBar := by
  obtain ⟨V, hV, hxV, T, _, hT_comp, hT_ne, P, hP, hjoint, hmax⟩ := hr xBar hxBar
  obtain ⟨δ, hδ, K, hK, _, hlip⟩ :=
    lipschitz_ball_of_parametric_max hk hV hxV hP hjoint hmax
  exact ⟨K, hK, Metric.closedBall xBar δ, Metric.closedBall_mem_nhds xBar hδ, hlip⟩

/-- Any parametric upper-$C^k$ function (`1 ≤ k`) on `O` is locally Lipschitz at every `xBar ∈ O`.
-/
theorem IsParametricUpperCkOn.isLocallyLipschitzAt {n k : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hk : 1 ≤ k)
    (hr : IsParametricUpperCkOn k O r) (hxBar : xBar ∈ O) :
    VariationalAnalysis.IsLocallyLipschitzAt r xBar := by
  simpa using ((isParametricUpperCkOn_iff_neg.1 hr).isLocallyLipschitzAt hk hxBar).neg

private lemma mem_closure_convexHull_active_grad_of_mem_innerFrechetSubdiff
    {n k : ℕ} (hk : 1 ≤ k) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {P : T → EuclideanSpace ℝ (Fin n) → ℝ} (hP : ∀ t : T, ContDiffOn ℝ k (P t) V)
    (hjoint : ∀ j ≤ k, ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦
      iteratedFDeriv ℝ j (P tx.1) tx.2) ((Set.univ : Set T) ×ˢ V))
    {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmax : ∀ x ∈ V, IsGreatest (Set.range fun t : T ↦ P t x) (r x))
    {y g : EuclideanSpace ℝ (Fin n)} (hy : y ∈ V)
    (hg : g ∈ VariationalAnalysis.innerFrechetSubdiff (fun x ↦ (r x : EReal)) y) :
    let gradP : T → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun t z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ (P t) z)
    g ∈ closure (convexHull ℝ ((fun t ↦ gradP t y) '' {t : T | P t y = r y})) := by
  intro gradP
  let S : Set (EuclideanSpace ℝ (Fin n)) := (fun t ↦ gradP t y) '' {t : T | P t y = r y}
  by_contra hg_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S).closure isClosed_closure hg_notMem
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  have hL_eq : ∀ z : EuclideanSpace ℝ (Fin n), L z = ⟪z, v⟫_ℝ := fun z ↦ by
    rw [real_inner_comm]; exact ((InnerProductSpace.toDual_symm_apply).symm : L z = ⟪v, z⟫_ℝ)
  obtain ⟨δ_lip, hδ_lip, K_lip, hK_lip, hcb_sub, hlip_r⟩ :=
    lipschitz_ball_of_parametric_max hk hV hy hP hjoint hmax
  have hr_cont : ContinuousAt r y := VariationalAnalysis.IsLocallyLipschitzWithAt.continuousAt
    ⟨hK_lip, Metric.closedBall y δ_lip, Metric.closedBall_mem_nhds y hδ_lip, hlip_r⟩
  let ε : ℝ := (⟪g, v⟫_ℝ - u) / (2 * (‖v‖ + 1))
  have hgap : 0 < ⟪g, v⟫_ℝ - u := by rw [hL_eq] at hu_lt; linarith
  have hε : 0 < ε := div_pos hgap (by positivity)
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hg
  obtain ⟨δ_fre, hδ_fre, hball_fre⟩ := Metric.mem_nhds_iff.1 (hg ε hε)
  let δ₀ : ℝ := min δ_lip (δ_fre / 2); have hδ₀ : 0 < δ₀ := lt_min hδ_lip (half_pos hδ_fre)
  let s : ℕ → ℝ := fun m ↦ δ₀ / (((m : ℝ) + 1) * (‖v‖ + 1))
  have hs_pos : ∀ m, 0 < s m := fun m ↦ div_pos hδ₀ (by positivity)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ₀ / (‖v‖ + 1))
    rw [mul_zero] at h1; exact h1.congr fun m ↦ by dsimp [s]; field_simp
  have hys_norm : ∀ m, s m * ‖v‖ < δ₀ := fun m ↦
    calc s m * ‖v‖ < s m * (‖v‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (hs_pos m)
      _ = δ₀ / ((m : ℝ) + 1) := by dsimp [s]; field_simp
      _ ≤ δ₀ / 1 := div_le_div_of_nonneg_left hδ₀.le zero_lt_one
          (by linarith [Nat.cast_nonneg (α := ℝ) m])
      _ = δ₀ := div_one δ₀
  have hys_V : ∀ m, y + s m • v ∈ V := fun m ↦ hcb_sub (Metric.mem_closedBall.2 (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs_pos m).le]
    exact (hys_norm m).le.trans (min_le_left _ _)))
  choose tm htm_eq using fun m ↦ (hmax (y + s m • v) (hys_V m)).1
  obtain ⟨tStar, _, htStar_cp⟩ :=
    isCompact_univ.exists_clusterPt (f := Filter.map tm atTop)
      (Filter.le_principal_iff.2 Filter.univ_mem)
  let l : Filter ℕ := atTop ⊓ Filter.comap tm (𝓝 tStar)
  have hl_ne : l.NeBot := Filter.forall_mem_nonempty_iff_neBot.1 fun U hU ↦ by
    rcases Filter.mem_inf_iff.1 hU with ⟨A, hA, B, hB, rfl⟩
    rcases Filter.mem_comap.1 hB with ⟨C, hC, hCB⟩
    have hne : (C ∩ tm '' A).Nonempty := htStar_cp.nonempty_of_mem
      (Filter.inter_mem (Filter.mem_inf_of_left hC)
        (Filter.mem_inf_of_right (Filter.image_mem_map hA)))
    rcases hne with ⟨t, htC, m, hmA, rfl⟩
    exact ⟨m, hmA, hCB htC⟩
  have htm_lim : Tendsto tm l (𝓝 tStar) := Filter.tendsto_comap.mono_left inf_le_right
  have hs_l : Tendsto s l (𝓝 0) := hs_lim.mono_left inf_le_left
  have hys_lim : Tendsto (fun m ↦ y + s m • v) l (𝓝 y) := by
    simpa using tendsto_const_nhds.add (hs_l.smul_const v)
  have hP0_cont := continuousOn_eval_of_iteratedFDeriv_zero (hjoint 0 (Nat.zero_le k))
  have htStar_active : P tStar y = r y :=
    tendsto_nhds_unique (((hP0_cont.continuousWithinAt ⟨Set.mem_univ tStar, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htm_lim.prodMk_nhds hys_lim,
        Eventually.of_forall fun m ↦ ⟨Set.mem_univ (tm m), hys_V m⟩⟩)).congr fun m ↦ htm_eq m)
      (hr_cont.tendsto.comp hys_lim)
  have hmvt : ∀ m, ∃ θ ∈ Ioo (0 : ℝ) (s m),
      ⟪g, v⟫_ℝ - ε * ‖v‖ ≤ ⟪gradP (tm m) (y + θ • v), v⟫_ℝ := fun m ↦ by
    have hsm : 0 < s m := hs_pos m
    obtain ⟨θ, hθ, hslope⟩ :=
      exists_mem_Ioo_fderiv_line_eq hsm (f := P (tm m)) (y := y) (d := v)
        fun τ hτ ↦ ((hP (tm m)).contDiffAt (hV.mem_nhds (hcb_sub
          (Metric.mem_closedBall.2 (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
            exact (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg v)).trans
              ((hys_norm m).le.trans (min_le_left _ _))))))).differentiableAt
                (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk))
    have hfre_m : r y + ⟪g, (y + s m • v) - y⟫_ℝ - ε * ‖(y + s m • v) - y‖ ≤
        r (y + s m • v) := hball_fre (Metric.mem_ball.2 (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsm.le]
      exact (hys_norm m).trans ((min_le_right _ _).trans_lt (half_lt_self hδ_fre))))
    have hPy_le : P (tm m) y ≤ r y := (hmax y hy).2 ⟨tm m, rfl⟩
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hsm.le,
      ← htm_eq m] at hfre_m
    have hquot : ⟪g, v⟫_ℝ - ε * ‖v‖ ≤ (P (tm m) (y + s m • v) - P (tm m) y) / s m := by
      rw [le_div_iff₀ hsm]; linarith
    refine ⟨θ, hθ, ?_⟩
    rw [hslope] at hquot; simpa [gradP, InnerProductSpace.toDual_symm_apply] using hquot
  choose θ hθ hineq_m using hmvt
  have hθ_lim : Tendsto θ l (𝓝 0) :=
    squeeze_zero (fun m ↦ (hθ m).1.le) (fun m ↦ (hθ m).2.le) hs_l
  have hyθ_lim : Tendsto (fun m ↦ y + θ m • v) l (𝓝 y) := by
    simpa using tendsto_const_nhds.add (hθ_lim.smul_const v)
  have hyθ_V : ∀ m, y + θ m • v ∈ V := fun m ↦ hcb_sub (Metric.mem_closedBall.2 (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hθ m).1.le]
    exact (mul_le_mul_of_nonneg_right (hθ m).2.le (norm_nonneg v)).trans
      ((hys_norm m).le.trans (min_le_left _ _))))
  have hfderiv_cont := continuousOn_fderiv_of_iteratedFDeriv_one (hjoint 1 hk)
  have hgrad_lim : Tendsto (fun m ↦ ⟪gradP (tm m) (y + θ m • v), v⟫_ℝ) l
      (𝓝 ⟪gradP tStar y, v⟫_ℝ) := by
    have hfd_lim := (hfderiv_cont.continuousWithinAt ⟨Set.mem_univ tStar, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htm_lim.prodMk_nhds hyθ_lim,
        Eventually.of_forall fun m ↦ ⟨Set.mem_univ (tm m), hyθ_V m⟩⟩)
    exact (continuous_id.inner continuous_const).tendsto _ |>.comp
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto _).comp
        hfd_lim)
  have hle_lim : ⟪g, v⟫_ℝ - ε * ‖v‖ ≤ ⟪gradP tStar y, v⟫_ℝ :=
    ge_of_tendsto hgrad_lim (Eventually.of_forall hineq_m)
  have htStar_lt : ⟪gradP tStar y, v⟫_ℝ < u := hL_eq _ ▸
    hL_lt _ (subset_closure (subset_convexHull ℝ S ⟨tStar, htStar_active, rfl⟩))
  have hε_small : ε * ‖v‖ < (⟪g, v⟫_ℝ - u) / 2 := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg v]
  linarith

/-- Every parametric lower-$C^k$ function (`1 ≤ k`) on `O` is lower regular at every `xBar ∈ O`. -/
theorem IsParametricLowerCkOn.isLowerRegularAt {n k : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hk : 1 ≤ k)
    (hr : IsParametricLowerCkOn k O r) (hxBar : xBar ∈ O) :
    IsLowerRegularAt r xBar := by
  rw [isLowerRegularAt_iff]
  refine Subset.antisymm ?_
    (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _)
  intro gBar hgBar
  have hlip_xBar := hr.isLocallyLipschitzAt hk hxBar
  obtain ⟨xSeq, gSeq, hxSeq, hgSeq_mem, hgSeq_lim⟩ :=
    (mem_innerLimitingSubdiff_coe_iff_of_isLocallyLipschitzAt hlip_xBar).1 hgBar
  obtain ⟨V, hV, hxV, T, _, hT_comp, hT_ne, P, hP, hjoint, hmax⟩ := hr xBar hxBar
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.1 hV xBar hxV
  let gradP : T → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ (P t) z)
  have hgrad_cont : ContinuousOn (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ gradP tx.1 tx.2)
      ((Set.univ : Set T) ×ˢ V) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (continuousOn_fderiv_of_iteratedFDeriv_one (hjoint 1 hk))
  have hopen_prod : IsOpen ((Set.univ : Set T) ×ˢ V) := isOpen_univ.prod hV
  have htube_pt : ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ ∃ rt > (0 : ℝ),
      ∀ t' ∈ U, ∀ z ∈ Metric.ball xBar rt, ‖gradP t' z - gradP t xBar‖ < ε / 2 := fun t ↦ by
    have hcont_at : ContinuousAt (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ gradP tx.1 tx.2)
        (t, xBar) := hgrad_cont.continuousAt (hopen_prod.mem_nhds ⟨Set.mem_univ t, hxV⟩)
    have hmem_nhds : (fun tx : T × EuclideanSpace ℝ (Fin n) ↦ gradP tx.1 tx.2) ⁻¹'
        Metric.ball (gradP t xBar) (ε / 2) ∈ 𝓝 (t, xBar) :=
      hcont_at.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
    rw [nhds_prod_eq] at hmem_nhds
    obtain ⟨U₀, hU₀, W₀, hW₀, hsub⟩ := Filter.mem_prod_iff.1 hmem_nhds
    obtain ⟨U, hU_sub, hU_open, htU⟩ := mem_nhds_iff.1 hU₀
    obtain ⟨rt, hrt, hball_rt⟩ := Metric.mem_nhds_iff.1 hW₀
    refine ⟨U, hU_open, htU, rt, hrt, fun t' ht' z hz ↦ ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hsub (Set.mk_mem_prod (hU_sub ht') (hball_rt hz))
  choose Ut hUt_open htUt rt hrt_pos hball_Ut using htube_pt
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover Ut hUt_open fun t _ ↦
    Set.mem_iUnion.2 ⟨t, htUt t⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨t₀⟩ := hT_ne
    obtain ⟨t, hts, _⟩ := Set.mem_iUnion₂.1 (hs_cov (Set.mem_univ t₀))
    exact ⟨t, hts⟩
  let δ_tube : ℝ := (s.image rt).min' (hs_ne.image rt)
  have hδ_tube : 0 < δ_tube := by
    obtain ⟨t₀, _, heq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hs_ne.image rt))
    change 0 < (s.image rt).min' (hs_ne.image rt); rw [← heq]; exact hrt_pos t₀
  let δ₁ : ℝ := min δ₀ δ_tube; have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ_tube
  have hball_V : Metric.ball xBar δ₁ ⊆ V := fun z hz ↦
    hball₀ (Metric.mem_ball.2 ((Metric.mem_ball.1 hz).trans_le (min_le_left _ _)))
  have hgrad_osc : ∀ t : T, ∀ y ∈ Metric.ball xBar δ₁, ∀ z ∈ Metric.ball xBar δ₁,
      ‖gradP t z - gradP t y‖ < ε := fun t y hy z hz ↦ by
    obtain ⟨t₀, ht₀_s, ht_mem⟩ := Set.mem_iUnion₂.1 (hs_cov (Set.mem_univ t))
    have hδ_le : δ₁ ≤ rt t₀ :=
      (min_le_right δ₀ δ_tube).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem rt ht₀_s))
    have hy₀ := Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans_le hδ_le)
    have hz₀ := Metric.mem_ball.2 ((Metric.mem_ball.1 hz).trans_le hδ_le)
    have h1 := hball_Ut t₀ t ht_mem z hz₀
    have h2 := hball_Ut t₀ t ht_mem y hy₀
    rw [← norm_sub_rev] at h2
    calc ‖gradP t z - gradP t y‖
        = ‖(gradP t z - gradP t₀ xBar) + (gradP t₀ xBar - gradP t y)‖ := by abel_nf
      _ ≤ ‖gradP t z - gradP t₀ xBar‖ + ‖gradP t₀ xBar - gradP t y‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  filter_upwards [Metric.ball_mem_nhds xBar hδ₁] with x hx
  have hstep : ∀ y ∈ Metric.ball xBar δ₁,
      ∀ g ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (r z : EReal)) y,
        r y + ⟪g, x - y⟫_ℝ - ε * ‖x - y‖ ≤ r x := fun y hy g hg_y ↦ by
    let Hset : Set (EuclideanSpace ℝ (Fin n)) := {w | r y + ⟪w, x - y⟫_ℝ - ε * ‖x - y‖ ≤ r x}
    have hH_closed : IsClosed Hset := isClosed_le
      ((continuous_const.add (continuous_id.inner continuous_const)).sub continuous_const)
      continuous_const
    have hH_conv : Convex ℝ Hset := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
      simp only [Hset, Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [show r y = (a + b) * r y by rw [hab, one_mul],
        show ε * ‖x - y‖ = (a + b) * (ε * ‖x - y‖) by rw [hab, one_mul],
        show r x = (a + b) * r x by rw [hab, one_mul]]
    have hS_sub : (fun t ↦ gradP t y) '' {t : T | P t y = r y} ⊆ Hset := by
      rintro _ ⟨t, hty, rfl⟩; simp only [Hset, Set.mem_ofPred_eq]
      by_cases hxy : x = y
      · subst hxy; simp
      have hPt_x : P t x ≤ r x := (hmax x (hball_V hx)).2 ⟨t, rfl⟩
      have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, y + τ • (x - y) ∈ Metric.ball xBar δ₁ := fun τ hτ ↦ by
        rw [show y + τ • (x - y) = (1 - τ) • y + τ • x by
          rw [sub_smul, one_smul, smul_sub]; abel]
        exact (convex_ball xBar δ₁) hy hx (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
      obtain ⟨θ, hθ, hslope⟩ := exists_mem_Ioo_fderiv_line_eq zero_lt_one (f := P t) (y := y)
        (d := x - y) fun τ hτ ↦ ((hP t).contDiffAt
          (hV.mem_nhds (hball_V (hseg τ hτ)))).differentiableAt
            (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hk))
      rw [one_smul, add_sub_cancel, div_one] at hslope
      have hosc := hgrad_osc t y hy (y + θ • (x - y)) (hseg θ ⟨hθ.1.le, hθ.2.le⟩)
      have hfd_eq : fderiv ℝ (P t) (y + θ • (x - y)) (x - y) =
          ⟪gradP t (y + θ • (x - y)), x - y⟫_ℝ := by
        simp [gradP, InnerProductSpace.toDual_symm_apply]
      have hdiff_inner : ⟪gradP t y - gradP t (y + θ • (x - y)), x - y⟫_ℝ ≤ ε * ‖x - y‖ := by
        rw [norm_sub_rev] at hosc
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hosc.le (norm_nonneg _))
      have hty' : P t y = r y := hty
      rw [inner_sub_left] at hdiff_inner; linarith [hty', hslope, hfd_eq, hPt_x, hdiff_inner]
    exact closure_minimal (convexHull_min hS_sub hH_conv) hH_closed
      (mem_closure_convexHull_active_grad_of_mem_innerFrechetSubdiff hk hV hP hjoint
        hmax (hball_V hy) hg_y)
  have hev_ν : ∀ᶠ ν in atTop, r (xSeq ν) + ⟪gSeq ν, x - xSeq ν⟫_ℝ - ε * ‖x - xSeq ν‖ ≤ r x := by
    filter_upwards [hxSeq.eventually (Metric.ball_mem_nhds xBar hδ₁)] with ν hν
    exact hstep (xSeq ν) hν (gSeq ν) (hgSeq_mem ν)
  exact le_of_tendsto (((hlip_xBar.continuousAt.tendsto.comp hxSeq).add
    (hgSeq_lim.inner (tendsto_const_nhds.sub hxSeq))).sub
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hxSeq).norm)) hev_ν

/-- Every parametric upper-$C^k$ function (`1 ≤ k`) on `O` is upper regular at every `xBar ∈ O`. -/
theorem IsParametricUpperCkOn.isUpperRegularAt {n k : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hk : 1 ≤ k)
    (hr : IsParametricUpperCkOn k O r) (hxBar : xBar ∈ O) :
    IsUpperRegularAt r xBar :=
  (isParametricUpperCkOn_iff_neg.1 hr).isLowerRegularAt hk hxBar

/-! ### Weak Concavity of Concave, $C^2$, and Parametric Upper-$C^2$ Functions -/

/-- Every concave function on `O` is `ρ`-weakly concave on `O` for every `0 ≤ ρ`. -/
theorem isWeaklyConcaveOn_of_concaveOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρ : ℝ} {O : Set H} {r : H → ℝ}
    (hr : ConcaveOn ℝ O r) (hρ : 0 ≤ ρ) : IsWeaklyConcaveOn ρ O r := hr.neg.isWeaklyConvexOn hρ

/-- Every concave function on `O` satisfies `IsWeaklyConcaveOn ρ O r` for a strictly positive
modulus `ρ > 0`. -/
theorem exists_pos_isWeaklyConcaveOn_of_concaveOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {O : Set H} {r : H → ℝ} (hr : ConcaveOn ℝ O r) :
    ∃ ρ > (0 : ℝ), IsWeaklyConcaveOn ρ O r :=
  ⟨1, zero_lt_one, isWeaklyConcaveOn_of_concaveOn hr zero_le_one⟩

private lemma isWeaklyConvexOn_and_concaveOn_of_norm_iteratedFDeriv_two_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {O D : Set H} (hO : IsOpen O) (hDO : D ⊆ O) (hD_conv : Convex ℝ D)
    {f : H → ℝ} (hf : ContDiffOn ℝ 2 f O) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hbd : ∀ x ∈ D, ‖iteratedFDeriv ℝ 2 f x‖ ≤ ρ) :
    IsWeaklyConvexOn ρ D f ∧ IsWeaklyConcaveOn ρ D f := by
  have hdiff_O : ∀ z ∈ O, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have hfderiv_diff : ∀ z ∈ D, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
    ((hf.contDiffAt (hO.mem_nhds (hDO hz))).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hfderiv_bd : ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ρ := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]; exact hbd z hz
  have hlip_fd : ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ρ * ‖x - y‖ :=
    fun x hx y hy ↦ hD_conv.norm_image_sub_le_of_norm_fderiv_le hfderiv_diff hfderiv_bd hy hx
  have haux : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ConvexOn ℝ D (fun x ↦ s * f x + (ρ / 2) * ‖x‖ ^ 2) := fun s hs ↦ by
    have hs_abs : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨hD_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    let φ : ℝ → ℝ := fun t ↦ s * f (y + t • (x - y)) + (ρ / 2) * ‖y + t • (x - y)‖ ^ 2
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ D := fun t ht ↦ by
      rw [show y + t • (x - y) = t • x + (1 - t) • y by rw [sub_smul, one_smul, smul_sub]; abel]
      exact hD_conv hx hy ht.1 (sub_nonneg.2 ht.2) (by ring)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
        (s * fderiv ℝ f (y + t • (x - y)) (x - y) + ρ * ⟪y + t • (x - y), x - y⟫_ℝ) t :=
      fun t ht ↦ by
        set z := y + t • (x - y)
        have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • (x - y)) (x - y) t := by
          simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
        have h1 := ((hdiff_O z (hDO (hmem t ht))).hasFDerivAt.comp_hasDerivAt t hline).const_mul s
        have h2_fd : HasFDerivAt (fun w : H ↦ (ρ / 2) * ‖w‖ ^ 2) (innerSL ℝ (ρ • z)) z := by
          convert ((hasStrictFDerivAt_norm_sq z).const_mul (ρ / 2)).hasFDerivAt using 1
          ext u; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
          ring
        have h2 : HasDerivAt (fun τ : ℝ ↦ (ρ / 2) * ‖y + τ • (x - y)‖ ^ 2)
            (ρ * ⟪z, x - y⟫_ℝ) t := by
          rw [← real_inner_smul_left]; exact h2_fd.comp_hasDerivAt t hline
        exact h1.fun_add h2
    have hmono : MonotoneOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
      have ht₁' := interior_subset ht₁; have ht₂' := interior_subset ht₂
      rw [(hderiv t₁ ht₁').deriv, (hderiv t₂ ht₂').deriv]
      set z₁ := y + t₁ • (x - y); set z₂ := y + t₂ • (x - y)
      have hz_diff : z₂ - z₁ = (t₂ - t₁) • (x - y) := by simp only [z₁, z₂]; module
      have hfd_diff : |s * fderiv ℝ f z₂ (x - y) - s * fderiv ℝ f z₁ (x - y)| ≤
          ρ * (t₂ - t₁) * ‖x - y‖ ^ 2 := by
        rw [← mul_sub, abs_mul]
        calc |s| * |(fderiv ℝ f z₂ - fderiv ℝ f z₁) (x - y)|
            ≤ 1 * (‖fderiv ℝ f z₂ - fderiv ℝ f z₁‖ * ‖x - y‖) :=
              mul_le_mul hs_abs (by simpa [Real.norm_eq_abs] using
                (fderiv ℝ f z₂ - fderiv ℝ f z₁).le_opNorm (x - y)) (abs_nonneg _) zero_le_one
          _ ≤ (ρ * ‖z₂ - z₁‖) * ‖x - y‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right
                (hlip_fd z₂ (hmem t₂ ht₂') z₁ (hmem t₁ ht₁')) (norm_nonneg _)
          _ = ρ * (t₂ - t₁) * ‖x - y‖ ^ 2 := by
              rw [hz_diff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht₁₂)]; ring
      have hinner_diff : ⟪z₂, x - y⟫_ℝ - ⟪z₁, x - y⟫_ℝ = (t₂ - t₁) * ‖x - y‖ ^ 2 := by
        rw [← inner_sub_left, hz_diff, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [(abs_le.1 hfd_diff).1,
        mul_nonneg hρ (mul_nonneg (sub_nonneg.2 ht₁₂) (sq_nonneg ‖x - y‖))]
    have heval := (hmono.convexOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)).2
        (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) ha hb hab
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at heval
    simpa [φ, show y + a • (x - y) = a • x + b • y by
      rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel] using heval
  exact ⟨by simpa [one_mul] using haux 1 (.inl rfl),
    by simpa [isWeaklyConcaveOn_iff, neg_one_mul] using haux (-1) (.inr rfl)⟩

/-- Every $C^2$ function on an open set `O` satisfies `IsWeaklyConcaveOn ρ D r` for some `ρ > 0`
on any compact convex subset `D ⊆ O`. -/
theorem exists_pos_isWeaklyConcaveOn_of_contDiffOn_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {O D : Set H} {r : H → ℝ} (hO : IsOpen O) (hDO : D ⊆ O)
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (hr : ContDiffOn ℝ 2 r O) :
    ∃ ρ > (0 : ℝ), IsWeaklyConcaveOn ρ D r := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · exact ⟨1, zero_lt_one, convex_empty, by simp⟩
  have hcont_d2 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 2 r x‖) D :=
    continuous_norm.comp_continuousOn
      (((hr.continuousOn_iteratedFDerivWithin le_rfl hO.uniqueDiffOn).congr fun x hx ↦
        (iteratedFDerivWithin_of_isOpen 2 hO hx).symm).mono hDO)
  obtain ⟨x₀, _, hmax⟩ := hD_comp.exists_isMaxOn hD_ne hcont_d2
  have hmax_le : ∀ x ∈ D, ‖iteratedFDeriv ℝ 2 r x‖ ≤ ‖iteratedFDeriv ℝ 2 r x₀‖ :=
    isMaxOn_iff.1 hmax
  let ρ : ℝ := max 1 ‖iteratedFDeriv ℝ 2 r x₀‖
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  exact ⟨ρ, hρ_pos, (isWeaklyConvexOn_and_concaveOn_of_norm_iteratedFDeriv_two_le hO hDO hD_conv
    hr hρ_pos.le fun x hx ↦ (hmax_le x hx).trans (le_max_right 1 _)).2⟩

/-- Every globally $C^2$ function `r : H → ℝ` satisfies `IsWeaklyConcaveOn ρ D r` for some `ρ > 0`
on any compact convex set `D`. -/
theorem exists_pos_isWeaklyConcaveOn_of_contDiff_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {r : H → ℝ} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    (hr : ContDiff ℝ 2 r) : ∃ ρ > (0 : ℝ), IsWeaklyConcaveOn ρ D r :=
  exists_pos_isWeaklyConcaveOn_of_contDiffOn_two isOpen_univ (subset_univ D) hD_comp hD_conv
    hr.contDiffOn

/-- Every globally parametric upper-$C^2$ function on an open set `O ⊆ EuclideanSpace ℝ (Fin n)`
satisfies `IsWeaklyConcaveOn ρ D r` for some `ρ > 0` on every compact convex subset `D ⊆ O`. -/
theorem IsGlobalParametricUpperC2On.exists_pos_isWeaklyConcaveOn {n : ℕ}
    {O D : Set (EuclideanSpace ℝ (Fin n))} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hO : IsOpen O) (hr : IsGlobalParametricUpperC2On O r)
    (hDO : D ⊆ O) (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) :
    ∃ ρ > (0 : ℝ), IsWeaklyConcaveOn ρ D r := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · exact ⟨1, zero_lt_one, convex_empty, by simp⟩
  obtain ⟨p, T, P, hT_ne, hT_comp, hP, hjoint, hleast⟩ := hr
  have hd2_cont : ContinuousOn (fun tx : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) ↦
      ‖iteratedFDeriv ℝ 2 (P tx.1) tx.2‖) (T ×ˢ D) :=
    continuous_norm.comp_continuousOn ((hjoint 2 le_rfl).mono (Set.prod_mono_right hDO))
  obtain ⟨tx₀, _, hmax⟩ := (hT_comp.prod hD_comp).exists_isMaxOn (hT_ne.prod hD_ne) hd2_cont
  have hmax_le : ∀ t ∈ T, ∀ x ∈ D,
      ‖iteratedFDeriv ℝ 2 (P t) x‖ ≤ ‖iteratedFDeriv ℝ 2 (P tx₀.1) tx₀.2‖ :=
    fun t ht x hx ↦ isMaxOn_iff.1 hmax (t, x) ⟨ht, hx⟩
  let ρ : ℝ := max 1 ‖iteratedFDeriv ℝ 2 (P tx₀.1) tx₀.2‖
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have : Nonempty T := hT_ne.to_subtype
  have hiInf : IsWeaklyConcaveOn ρ D (fun x ↦ ⨅ t : T, P t.1 x) :=
    IsWeaklyConcaveOn.iInf hD_conv
      (fun t ↦ (isWeaklyConvexOn_and_concaveOn_of_norm_iteratedFDeriv_two_le hO hDO hD_conv
        (hP t.1 t.2) hρ_pos.le fun x hx ↦ (hmax_le t.1 t.2 x hx).trans (le_max_right 1 _)).2)
      (fun x hx ↦ ⟨r x, forall_mem_range.2 fun t ↦ (hleast x (hDO hx)).2 ⟨t.1, t.2, rfl⟩⟩)
  refine ⟨ρ, hρ_pos, ?_⟩
  rw [isWeaklyConcaveOn_iff] at hiInf ⊢
  refine hiInf.congr fun x hx ↦ ?_
  have heq : (⨅ t : T, P t.1 x) = r x := by
    change sInf (Set.range fun t : T ↦ P t.1 x) = r x
    rw [show Set.range (fun t : T ↦ P t.1 x) = (fun t ↦ P t x) '' T by ext y; simp]
    exact (hleast x (hDO hx)).csInf_eq
  dsimp only; rw [heq]

end ParametricEnvelopes

/-! ### Quadratic Clarke Subgradient Characterizations and Prox-Regularity on Open Convex Sets -/
section QuadraticSubgradientInequalities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On an open convex set `O` in a real Hilbert space, a locally Lipschitz function `r : H → ℝ`
is `ρ`-weakly convex on `O` if and only if every Clarke subgradient satisfies the quadratic lower
inequality `0 ≤ r x - r xBar - ⟪g, x - xBar⟫_ℝ + (ρ / 2) * ‖x - xBar‖ ^ 2` on `O`. -/
theorem isWeaklyConvexOn_iff_clarkeGradSubdiff_le {ρ : ℝ} {O : Set H} {r : H → ℝ}
    (hO_open : IsOpen O) (hO_conv : Convex ℝ O)
    (hlip : ∀ x ∈ O, VariationalAnalysis.IsLocallyLipschitzAt r x) :
    IsWeaklyConvexOn ρ O r ↔
      ∀ xBar ∈ O, ∀ x ∈ O, ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff r xBar,
        0 ≤ r x - r xBar - ⟪g, x - xBar⟫_ℝ + (ρ / 2) * ‖x - xBar‖ ^ 2 := by
  rw [isWeaklyConvexOn_iff,
    show (fun x : H ↦ r x + (ρ / 2) * ‖x‖ ^ 2) = fun x : H ↦ r x - (-ρ / 2) * ‖x‖ ^ 2 by
      ext x; ring,
    ← VariationalAnalysis.isClarkeStronglyConvexOn_iff_convexOn_sub_sq hO_open hO_conv hlip,
    VariationalAnalysis.isClarkeStronglyConvexOn_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On an open convex set `O` in a real Hilbert space, a locally Lipschitz function `r : H → ℝ`
is `ρ`-weakly concave on `O` if and only if every Clarke subgradient satisfies the upper-$C^2$
inequality `r x - r xBar - ⟪g, x - xBar⟫_ℝ ≤ (ρ / 2) * ‖x - xBar‖ ^ 2` on `O`. -/
theorem isWeaklyConcaveOn_iff_le_clarkeGradSubdiff {ρ : ℝ} {O : Set H} {r : H → ℝ}
    (hO_open : IsOpen O) (hO_conv : Convex ℝ O)
    (hlip : ∀ x ∈ O, VariationalAnalysis.IsLocallyLipschitzAt r x) :
    IsWeaklyConcaveOn ρ O r ↔
      ∀ xBar ∈ O, ∀ x ∈ O, ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff r xBar,
        r x - r xBar - ⟪g, x - xBar⟫_ℝ ≤ (ρ / 2) * ‖x - xBar‖ ^ 2 := by
  have hneg_iff : IsWeaklyConcaveOn ρ O r ↔ IsWeaklyConvexOn ρ O (-r) := by
    rw [isWeaklyConcaveOn_iff, isWeaklyConvexOn_iff]; rfl
  rw [hneg_iff,
    isWeaklyConvexOn_iff_clarkeGradSubdiff_le hO_open hO_conv (fun x hx ↦ (hlip x hx).neg)]
  refine forall₂_congr fun xBar _ ↦ forall₂_congr fun x _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · have hng : -g ∈ VariationalAnalysis.clarkeGradSubdiff (-r) xBar := by
      rw [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]; exact hg
    have hineq := h (-g) hng; simp only [Pi.neg_apply, inner_neg_left] at hineq; linarith
  · rw [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg] at hg
    have hineq := h (-g) hg; simp only [inner_neg_left] at hineq
    simp only [Pi.neg_apply]; linarith

/-- Forward upper-$C^2$ subgradient inequality on an open convex set `O`. -/
theorem sub_inner_le_half_sq_of_isWeaklyConcaveOn {ρ : ℝ} {O : Set H} {r : H → ℝ} {xBar x g : H}
    (hO_open : IsOpen O) (hO_conv : Convex ℝ O)
    (hlip : ∀ x ∈ O, VariationalAnalysis.IsLocallyLipschitzAt r x)
    (hr : IsWeaklyConcaveOn ρ O r)
    (hxBar : xBar ∈ O) (hx : x ∈ O) (hg : g ∈ VariationalAnalysis.clarkeGradSubdiff r xBar) :
    r x - r xBar - ⟪g, x - xBar⟫_ℝ ≤ (ρ / 2) * ‖x - xBar‖ ^ 2 :=
  (isWeaklyConcaveOn_iff_le_clarkeGradSubdiff hO_open hO_conv hlip).1 hr xBar hxBar x hx g hg

private lemma innerLimitingSubdiff_coe_subset_clarkeGradSubdiff {f : H → ℝ} {x : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x ⊆
      VariationalAnalysis.clarkeGradSubdiff f x := by
  intro g hg
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_iff] at hg
  obtain ⟨_, _, u, η, hmem, hu, _, hη⟩ := hg
  let d : ℕ → H := fun n ↦ (InnerProductSpace.toDual ℝ H).symm (η n)
  have hd_lim : Tendsto d atTop (𝓝 g) := by
    have h1 := ((InnerProductSpace.toDual ℝ H).symm.continuous.tendsto (innerSL ℝ g)).comp hη
    rwa [show (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ g) = g by
      rw [← show InnerProductSpace.toDual ℝ H g = innerSL ℝ g by ext v; rfl,
        LinearIsometryEquiv.symm_apply_apply]] at h1
  refine VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hf hu hd_lim
    (Eventually.of_forall fun n ↦ ?_)
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, show innerSL ℝ (d n) = η n by
    dsimp [d]
    rw [← show InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm (η n)) =
      innerSL ℝ _ by ext v; rfl, LinearIsometryEquiv.apply_symm_apply]]
  exact VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff f (u n) (hmem n)

/-- On an open convex set `O` in a real Hilbert space, if `r : H → ℝ` is locally Lipschitz on `O`
and `ρ`-weakly convex on `O`, then `(fun x ↦ (r x : EReal))` is prox-regular at every `xBar ∈ O`. -/
theorem isProxRegularAt_of_isWeaklyConvexOn {ρ : ℝ} {O : Set H} {r : H → ℝ} {xBar : H}
    (hO_open : IsOpen O) (hO_conv : Convex ℝ O)
    (hlip : ∀ x ∈ O, VariationalAnalysis.IsLocallyLipschitzAt r x)
    (hwc : IsWeaklyConvexOn ρ O r) (hxBar : xBar ∈ O) :
    VariationalAnalysis.IsProxRegularAt (fun x ↦ (r x : EReal)) xBar := by
  have hineq := (isWeaklyConvexOn_iff_clarkeGradSubdiff_le hO_open hO_conv hlip).1
    (hwc.mono (le_max_left ρ 0))
  have hlsc := (hlip xBar hxBar).isLocallyLowerSemicontinuousAt_coe
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO_open xBar hxBar
  rw [VariationalAnalysis.isProxRegularAt_iff]
  refine ⟨hlsc, fun vBar hvBar ↦ VariationalAnalysis.isProxRegularAtFor_iff.2
    ⟨hlsc, hvBar, δ / 2, half_pos hδ, max ρ 0, le_max_right ρ 0, fun x hx x' hx' _ v hv ↦ ?_⟩⟩
  have hx_O : x ∈ O :=
    hball (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (half_lt_self hδ)))
  have hx'_O : x' ∈ O :=
    hball (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx').trans_lt (half_lt_self hδ)))
  have hq := hineq x hx_O x' hx'_O v
    (innerLimitingSubdiff_coe_subset_clarkeGradSubdiff (hlip x hx_O) hv.1)
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]; linarith

/-- On an open convex set `O` in a real Hilbert space, if `r : H → ℝ` is locally Lipschitz on `O`
and `ρ`-weakly convex on `O`, then `r` is lower regular at every `xBar ∈ O`. -/
theorem isLowerRegularAt_of_isWeaklyConvexOn {ρ : ℝ} {O : Set H} {r : H → ℝ} {xBar : H}
    (hO_open : IsOpen O) (hO_conv : Convex ℝ O)
    (hlip : ∀ x ∈ O, VariationalAnalysis.IsLocallyLipschitzAt r x)
    (hwc : IsWeaklyConvexOn ρ O r) (hxBar : xBar ∈ O) :
    IsLowerRegularAt r xBar :=
  isLowerRegularAt_of_isProxRegularAt
    (isProxRegularAt_of_isWeaklyConvexOn hO_open hO_conv hlip hwc hxBar)

/-- On an open convex set `O` in a real Hilbert space, if `r : H → ℝ` is locally Lipschitz on `O`
and `ρ`-weakly concave on `O`, then `r` is upper regular at every `xBar ∈ O`. -/
theorem isUpperRegularAt_of_isWeaklyConcaveOn {ρ : ℝ} {O : Set H} {r : H → ℝ} {xBar : H}
    (hO_open : IsOpen O) (hO_conv : Convex ℝ O)
    (hlip : ∀ x ∈ O, VariationalAnalysis.IsLocallyLipschitzAt r x)
    (hwcc : IsWeaklyConcaveOn ρ O r) (hxBar : xBar ∈ O) :
    IsUpperRegularAt r xBar :=
  isUpperRegularAt_iff.2
    (isLowerRegularAt_of_isWeaklyConvexOn hO_open hO_conv (fun x hx ↦ (hlip x hx).neg)
      hwcc.neg hxBar)

end QuadraticSubgradientInequalities

/-! ### Concave Upper-$C^2$ Cusp Witness Failing Differentiability and Lower Regularity -/
section NegNormCounterexample

/-- The negative Euclidean norm `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)` is globally concave. -/
theorem concaveOn_neg_norm_fin1 :
    ConcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) := convexOn_univ_norm.neg

/-- The negative Euclidean norm `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)` is globally `1`-weakly
concave (`IsWeaklyConcave 1`). -/
theorem isWeaklyConcave_one_neg_norm_fin1 :
    IsWeaklyConcave 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) := by
  rw [isWeaklyConcave_iff, isWeaklyConvex_iff]
  simpa using (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin 1))).isWeaklyConvexOn zero_le_one

/-- The negative Euclidean norm `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)` admits a global
parametric upper-$C^2$ representation `min_{t ∈ B₁(0)} ⟪t, x⟫_ℝ` on `Set.univ`. -/
theorem isGlobalParametricUpperC2On_neg_norm_fin1 :
    IsGlobalParametricUpperC2On Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) := by
  let T : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ ⇑(innerSL ℝ t)
  let e0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  let e1 := continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
  refine ⟨1, T, P, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
    fun t _ ↦ ((innerSL ℝ t).contDiff (n := 2)).contDiffOn, ?_, ?_⟩
  · intro j hj; interval_cases j
    · exact e0.symm.continuous.comp_continuousOn (continuous_fst.inner continuous_snd).continuousOn
    · have heq : (fun tx : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          iteratedFDeriv ℝ 1 (P tx.1) tx.2) = e1.symm ∘ fun tx ↦ innerSL ℝ tx.1 := by
        ext tx m; rw [iteratedFDeriv_one_apply, Function.comp_apply]; dsimp only [e1, P]
        rw [continuousMultilinearCurryFin1_symm_apply, (innerSL ℝ tx.1).fderiv]
      exact heq ▸ e1.symm.continuous.comp_continuousOn
        ((innerSL ℝ).continuous.comp continuous_fst).continuousOn
    · have heq : (fun tx : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          iteratedFDeriv ℝ 2 (P tx.1) tx.2) = fun _ ↦ 0 := by
        ext tx m; rw [iteratedFDeriv_two_apply]
        have hc : fderiv ℝ (P tx.1) = Function.const _ (innerSL ℝ tx.1) :=
          funext fun _ ↦ (innerSL ℝ tx.1).fderiv
        rw [hc, fderiv_const]; rfl
      exact heq ▸ continuousOn_const
  · intro x _
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    have hx_norm : ‖x‖ = |x 0| := by
      rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    have hx_inner : ⟪e₀, x⟫_ℝ = x 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e₀]
    refine ⟨?_, fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_⟩
    · rcases le_or_gt 0 (x 0) with hx0 | hx0
      · refine ⟨-e₀, Metric.mem_closedBall.2 (by rw [dist_zero_right, norm_neg, he₀_norm]), ?_⟩
        simp [P, hx_inner, hx_norm, abs_of_nonneg hx0]
      · refine ⟨e₀, Metric.mem_closedBall.2 (by rw [dist_zero_right, he₀_norm]), ?_⟩
        simp [P, hx_inner, hx_norm, abs_of_neg hx0]
    · have ht_norm : ‖t‖ ≤ 1 := by simpa [T, Metric.mem_closedBall, dist_zero_right] using ht
      have hcs : -⟪t, x⟫_ℝ ≤ ‖x‖ := by
        rw [← inner_neg_left]
        exact (real_inner_le_norm (-t) x).trans
          (norm_neg t ▸ (mul_le_mul_of_nonneg_right ht_norm (norm_nonneg x)).trans_eq (one_mul _))
      simp only [P, innerSL_apply_apply]; linarith

/-- The upper-$C^2$ function `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)` is not Fréchet
differentiable at `0`. -/
theorem not_differentiableAt_neg_norm_fin1_zero :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0 := by
  intro hdiff
  have hmax : IsLocalMax (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0 :=
    Eventually.of_forall fun x ↦ by simp [norm_nonneg x]
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0 0 :=
    hmax.fderiv_eq_zero ▸ hdiff.hasFDerivAt
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.1 (hfd.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ
  have ht_mem : t • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm,
      mul_one]; exact half_lt_self hδ
  have hineq := hball ht_mem
  simp only [Set.mem_ofPred_eq, norm_zero, neg_zero, sub_zero, zero_apply, norm_smul,
    Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
    abs_of_pos ht_pos] at hineq
  linarith

/-- The upper-$C^2$ function `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)` is not lower regular at `0`.
-/
theorem not_isLowerRegularAt_neg_norm_fin1_zero :
    ¬ IsLowerRegularAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -‖x‖
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hfre_empty : VariationalAnalysis.innerFrechetSubdiff (fun x ↦ (f x : EReal)) 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun g hg ↦ ?_
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hg
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hg (1 / 2) (by norm_num))
    let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ
    have ht1 : t • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm,
        mul_one]; exact half_lt_self hδ
    have ht2 : (-t) • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos ht_pos, he₀_norm, mul_one]; exact half_lt_self hδ
    have h1 := hball ht1; have h2 := hball ht2
    simp only [Set.mem_ofPred_eq, f, norm_zero, neg_zero, zero_add, sub_zero, innerSL_apply_apply,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht_pos, he₀_norm, mul_one] at h1 h2
    linarith
  have hlim_mem : -e₀ ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (f x : EReal)) 0 := by
    rw [mem_innerLimitingSubdiff_coe_iff_of_continuousAt
      continuous_norm.neg.continuousAt]
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun ν ↦ ((1 : ℝ) / ((ν : ℝ) + 1)) • e₀
    have hxSeq : Tendsto xSeq atTop (𝓝 0) := by
      simpa [xSeq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀
    refine ⟨xSeq, fun _ ↦ -e₀, hxSeq, fun ν ↦ ?_, tendsto_const_nhds⟩
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    intro ε hε
    have hx0_eq : (xSeq ν) 0 = (1 : ℝ) / ((ν : ℝ) + 1) := by simp [xSeq, e₀]
    have hx0_pos : 0 < (xSeq ν) 0 := by rw [hx0_eq]; positivity
    filter_upwards [((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto (xSeq ν)).eventually
      (Ioi_mem_nhds hx0_pos)] with y hy
    have hval : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z 0 → f z = ⟪-e₀, z⟫_ℝ := fun z hz ↦ by
      have hzn : ‖z‖ = z 0 := by
        rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, abs_of_pos hz]
      have hzi : ⟪-e₀, z⟫_ℝ = -z 0 := by
        rw [inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e₀]
      simp [f, hzn, hzi]
    rw [hval (xSeq ν) hx0_pos, hval y hy, innerSL_apply_apply, inner_sub_right]
    linarith [mul_nonneg hε.le (norm_nonneg (y - xSeq ν))]
  intro hreg; rw [isLowerRegularAt_iff, hfre_empty] at hreg
  rw [hreg] at hlim_mem; exact hlim_mem

/-- The upper-$C^2$ function `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)` is not prox-regular at `0`.
-/
theorem not_isProxRegularAt_neg_norm_fin1_zero :
    ¬ VariationalAnalysis.IsProxRegularAt
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((-‖x‖ : ℝ) : EReal)) 0 :=
  fun hprox ↦ not_isLowerRegularAt_neg_norm_fin1_zero (isLowerRegularAt_of_isProxRegularAt hprox)

/-- The upper-$C^2$ function `x ↦ -‖x‖` on `EuclideanSpace ℝ (Fin 1)` is not parametric
lower-$C^1$ on `Set.univ`. -/
theorem not_isParametricLowerCkOn_one_neg_norm_fin1 :
    ¬ IsParametricLowerCkOn 1 Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) :=
  fun hlow ↦ not_isLowerRegularAt_neg_norm_fin1_zero (hlow.isLowerRegularAt le_rfl (mem_univ 0))

end NegNormCounterexample

/-! ### $C^1$ Function Failing Upper-$C^2$ Regularity (`Introduction.tex:79`) -/
section C1NotUpperC2Counterexample

/-- Concrete scalar witness `t ↦ max 0 t * Real.sqrt t`, which is globally `C^1` on `ℝ` yet fails
weak concavity (upper-$C^2$) on `Set.Ioo (-1) 1` for every modulus `ρ : ℝ`. -/
noncomputable def c1NotUpperC2Fn (t : ℝ) : ℝ := max 0 t * Real.sqrt t

private lemma hasDerivAt_c1NotUpperC2Fn (t : ℝ) :
    HasDerivAt c1NotUpperC2Fn ((3 / 2 : ℝ) * Real.sqrt (max 0 t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : c1NotUpperC2Fn =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [c1NotUpperC2Fn, max_eq_left hs.le]
    rw [show (3 / 2 : ℝ) * Real.sqrt (max 0 t) = 0 by simp [max_eq_left ht.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show (3 / 2 : ℝ) * Real.sqrt (max 0 (0 : ℝ)) = 0 by simp, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sq_pos_of_pos hc)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [sub_zero, smul_zero, c1NotUpperC2Fn, max_self, zero_mul, Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [max_eq_left hs0, zero_mul, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg s)
    · rw [max_eq_right hs0.le, abs_of_nonneg (mul_nonneg hs0.le (Real.sqrt_nonneg s)),
        abs_of_pos hs0]
      have hsqrt_le : Real.sqrt s ≤ c :=
        (Real.sqrt_le_sqrt (show s ≤ c ^ 2 by rw [abs_of_pos hs0] at hs; exact hs.le)).trans_eq
          (Real.sqrt_sq hc.le)
      nlinarith
  · have hev : c1NotUpperC2Fn =ᶠ[𝓝 t] fun s ↦ s * Real.sqrt s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [c1NotUpperC2Fn, max_eq_right hs.le]
    have hmul : HasDerivAt (fun s ↦ s * Real.sqrt s)
        (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t))) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht.ne')
    have hderiv_eq : 1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t)) =
        (3 / 2 : ℝ) * Real.sqrt (max 0 t) := by
      rw [max_eq_right ht.le]
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      field_simp [(Real.sqrt_pos.2 ht).ne']; linarith [hsq]
    exact (hderiv_eq ▸ hmul).congr_of_eventuallyEq hev

/-- `c1NotUpperC2Fn` is continuously differentiable (`ContDiff ℝ 1`) on all of `ℝ`. -/
theorem contDiff_one_c1NotUpperC2Fn : ContDiff ℝ 1 c1NotUpperC2Fn := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t ↦ (hasDerivAt_c1NotUpperC2Fn t).differentiableAt, ?_⟩
  have hfd : fderiv ℝ c1NotUpperC2Fn =
      fun t ↦ ((3 / 2 : ℝ) * Real.sqrt (max 0 t)) • ContinuousLinearMap.id ℝ ℝ :=
    funext fun t ↦ by
      ext; simp [(hasDerivAt_c1NotUpperC2Fn t).hasFDerivAt.fderiv]
  rw [hfd]
  exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max continuous_id))).smul
    continuous_const

/-- For every `ρ : ℝ`, `c1NotUpperC2Fn` is not `ρ`-weakly concave on `Set.Ioo (-1) 1`. -/
theorem not_isWeaklyConcaveOn_c1NotUpperC2Fn (ρ : ℝ) :
    ¬ IsWeaklyConcaveOn ρ (Set.Ioo (-1 : ℝ) 1) c1NotUpperC2Fn := by
  intro hwc
  rw [isWeaklyConcaveOn_iff] at hwc
  let u : ℝ := 1 / (2 * (max ρ 0 + 2))
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 1 / 2 := by
    dsimp [u]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [le_max_right ρ 0]
  have hconv := hwc.2 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    (show 4 * u ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 by constructor <;> nlinarith)
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  rw [show (3 / 4 : ℝ) • (0 : ℝ) + (1 / 4 : ℝ) • (4 * u ^ 2) = u ^ 2 by
    simp only [smul_eq_mul]; ring] at hconv
  have hv0 : c1NotUpperC2Fn 0 = 0 := by simp [c1NotUpperC2Fn]
  have hv1 : c1NotUpperC2Fn (u ^ 2) = u ^ 3 := by
    simp only [c1NotUpperC2Fn, max_eq_right (sq_nonneg u), Real.sqrt_sq hu_pos.le]; ring
  have hv4 : c1NotUpperC2Fn (4 * u ^ 2) = 8 * u ^ 3 := by
    rw [c1NotUpperC2Fn, max_eq_right (by positivity), show 4 * u ^ 2 = (2 * u) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]; ring
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, hv0, hv1, hv4] at hconv
  have hρu : (3 / 2 : ℝ) * ρ * u ≤ 3 / 4 := by
    have h1 : ρ ≤ max ρ 0 := le_max_left ρ 0
    have h2 : max ρ 0 * u ≤ 1 / 2 := by
      dsimp [u]; rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      linarith [le_max_right ρ 0]
    nlinarith
  have hpow : (3 / 2 : ℝ) * ρ * u ^ 4 ≤ (3 / 4 : ℝ) * u ^ 3 := by
    calc (3 / 2 : ℝ) * ρ * u ^ 4 = ((3 / 2 : ℝ) * ρ * u) * u ^ 3 := by ring
      _ ≤ (3 / 4 : ℝ) * u ^ 3 := mul_le_mul_of_nonneg_right hρu (by positivity)
  linarith [show (0 : ℝ) < u ^ 3 by positivity]

end C1NotUpperC2Counterexample

end Papers.arxiv_2204_09631
