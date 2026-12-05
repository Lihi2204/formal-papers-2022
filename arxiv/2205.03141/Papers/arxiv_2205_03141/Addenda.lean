module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Burdzy, Adam J. Ostaszewski,
   "Freezing in space-time: A functional equation linked with a PDE system", arXiv:2205.03141,
   https://arxiv.org/abs/2205.03141, DOI: https://doi.org/10.1016/j.jmaa.2023.127018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03141.Involution

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Addenda: Asymptotic Slopes at Vertical Asymptotes and Real-Analytic Local Classification

Formalization of Section 6 (*Addenda*) of Burdzy and Ostaszewski, *"Freezing in space-time:
A functional equation linked with a PDE system"* (`arXiv:2205.03141`).

We formalize:
1. The right-asymptote slope theorem: if $F$ solves $F(x + F(x)) = -F(x)$ on $(w, \infty)$,
   is differentiable on $(w, \infty)$, has a vertical asymptote $|F(x)| \to +\infty$ as
   $x \to w^+$, and satisfies $\lim_{x \to w^+} F'(x) = -\infty$, then
   $\lim_{x \to +\infty} F'(x) = -1$.
2. The erratum disproof for the unguarded $+\infty$ variant claimed on line 847: there exists a
   global solution $F$ of $F(x + F(x)) = -F(x)$, differentiable on $(0, \infty)$ with
   $|F(x)| \to +\infty$ and $F'(x) \to +\infty$ as $x \to 0^+$, such that $F'(x)$ does not tend
   to $-1$ as $x \to +\infty$ (indeed $F'(k) \ge 0$ for every $k \in \mathbb{N}$).
3. The sharp repaired $+\infty$ theorem: adding the existence of a finite asymptotic slope
   $\lim_{x \to +\infty} F'(x) = L$ forces $L = -1$, together with concrete rational witnesses
   for both the $-\infty$ and $+\infty$ regimes.
4. The reflected leftmost vertical asymptote theorem at $-\infty$ via `freezingReflect`.
5. The real-analytic local classification at $0$: if $F$ is real analytic at $0$ with $F(0) = 0$
   and solves $F(x + F(x)) = -F(x)$ in a neighborhood of $0$, then either $F'(0) = -2$ or $F$
   vanishes identically in a neighborhood of $0$, together with non-vacuity witnesses for both
   branches.

## Main declarations

- `tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atBot`:
  asymptotic slope $\lim_{x \to +\infty} F'(x) = -1$ from a vertical asymptote at $w^+$ with
  $\lim_{x \to w^+} F'(x) = -\infty$.
- `exists_counterexample_addenda_deriv_atTop`:
  counterexample disproving the unguarded $\lim_{x \to w^+} F'(x) = +\infty$ claim via a
  convergent arctan perturbation of $-1 / x$ on $(0, \infty)$.
- `tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atTop`:
  sharp repaired $+\infty$ theorem assuming existence of a finite limit
  $\lim_{x \to +\infty} F'(x) = L$.
- `witness_addenda_deriv_atBot`, `witness_addenda_deriv_atTop`:
  joint intended-domain non-vacuity witnesses for the $-\infty$ and $+\infty$ theorems.
- `tendsto_deriv_atBot_neg_one_of_tendsto_deriv_atBot`:
  reflected leftmost vertical asymptote theorem giving $\lim_{x \to -\infty} F'(x) = -1$.
- `deriv_zero_eq_neg_two_or_eventuallyEq_zero_of_analyticAt`:
  real-analytic local classification at $0$: either $F'(0) = -2$ or $F = 0$ near $0$.
- `witness_analyticAt_zero_branch`, `witness_analyticAt_neg_two_branch`:
  non-vacuity witnesses for both branches of the real-analytic classification.

## Source correspondence

- `main.tex`:
  - Section 6, Proposition 6.1 (lines 832–843):
    `tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atBot`,
    `witness_addenda_deriv_atBot`.
  - Section 6, line 847 ($+\infty$ remark and erratum repair):
    `exists_counterexample_addenda_deriv_atTop`,
    `tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atTop`,
    `witness_addenda_deriv_atTop`.
  - Section 6, lines 850–851 (reflected leftmost asymptote):
    `tendsto_deriv_atBot_neg_one_of_tendsto_deriv_atBot`.
  - Section 6, Proposition 6.2 (lines 855–903):
    `deriv_zero_eq_neg_two_or_eventuallyEq_zero_of_analyticAt`,
    `witness_analyticAt_zero_branch`,
    `witness_analyticAt_neg_two_branch`.

## Formalization Notes

- Section 6 (`main.tex`, line 847) claims that the conclusion
  $\lim_{x \to +\infty} F'(x) = -1$ is unchanged when $\lim_{x \to w^+} F'(x) = +\infty$. This is
  false because $\varphi(x) = x + F(x)$ is then strictly increasing on $(w, \infty)$ and maps
  $(w, \infty)$ onto $(-\infty, c)$ disjoint from $(w, \infty)$, so the involution identity
  $\varphi(\varphi(x)) = x$ imposes no restriction on $\varphi'$ at $+\infty$. Taking
  $\varphi_0(x) = -1/x + \sum_{n=0}^{\infty} 2^{-n}(\arctan(2^n(x - n)) - \pi/2)$ on $(0, \infty)$
  and extending by $\varphi_0^{-1}$ on $\varphi_0((0, \infty))$ gives a global solution $F$ with
  $|F(x)| \to +\infty$ and $F'(x) \to +\infty$ as $x \to 0^+$, yet $F'(k) \ge 0$ for all
  $k \in \mathbb{N}$ (`exists_counterexample_addenda_deriv_atTop`). Adding the existence of a
  finite limit $\lim_{x \to +\infty} F'(x) = L$ sharply repairs the result to $L = -1$
  (`tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atTop`).
-/

@[expose] public section

namespace Papers.arxiv_2205_03141

open Real

section Helpers

/-- `x ↦ (x ^ 2)⁻¹` tends to `+∞` as `x → 0+`. -/
private theorem tendsto_inv_sq_nhdsGT_zero :
    Filter.Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_pos hx
  exact tendsto_inv_nhdsGT_zero.comp hsq

/-- Extract a small open interval `(w, b)` where a property holding eventually on
`nhdsWithin w (Ioi w)` holds everywhere. -/
private theorem exists_Ioo_of_eventually_nhdsGT {w : ℝ} {p : ℝ → Prop}
    (hp : ∀ᶠ x in nhdsWithin w (Set.Ioi w), p x) :
    ∃ b > w, ∀ x ∈ Set.Ioo w b, p x := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hp
  obtain ⟨δ, hδ, h⟩ := hp
  refine ⟨w + δ / 2, by linarith, fun x hx ↦ h ?_ hx.1⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
  linarith [hx.2]

/-- If `f x → +∞` along a filter, then `|f x| → +∞`. -/
private theorem tendsto_abs_atTop_of_tendsto_atTop {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Filter.Tendsto f l Filter.atTop) :
    Filter.Tendsto (fun x ↦ |f x|) l Filter.atTop :=
  Filter.tendsto_atTop_mono (fun x ↦ le_abs_self (f x)) hf

/-- If `f x → -∞` along a filter, then `|f x| → +∞`. -/
private theorem tendsto_abs_atTop_of_tendsto_atBot {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Filter.Tendsto f l Filter.atBot) :
    Filter.Tendsto (fun x ↦ |f x|) l Filter.atTop :=
  Filter.tendsto_atTop_mono (fun x ↦ neg_le_abs (f x)) (Filter.tendsto_neg_atBot_atTop.comp hf)

/-- `HasDerivAt` for `freezingAssocMap F` on `(w, ∞)`. -/
private theorem hasDerivAt_freezingAssocMap_of_differentiableOn {F : ℝ → ℝ} {w x : ℝ}
    (hDiff : DifferentiableOn ℝ F (Set.Ioi w)) (hx : x ∈ Set.Ioi w) :
    HasDerivAt (freezingAssocMap F) (1 + deriv F x) x := by
  have hFx : DifferentiableAt ℝ F x := (hDiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have h1 : HasDerivAt (fun y : ℝ ↦ y + F y) (1 + deriv F x) x :=
    (hasDerivAt_id x).add hFx.hasDerivAt
  rwa [← freezingAssocMap_def] at h1

end Helpers

section AsymptoticSlopeAtBot

/-- If `F` is differentiable on `(w, ∞)` with `deriv F x → -∞` and `|F x| → +∞` as `x → w+`,
then `F x → +∞` as `x → w+`. -/
private theorem tendsto_atTop_of_tendsto_abs_atTop_and_tendsto_deriv_atBot {F : ℝ → ℝ} {w : ℝ}
    (hDiff : DifferentiableOn ℝ F (Set.Ioi w))
    (hAbs : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin w (Set.Ioi w)) Filter.atTop)
    (hDeriv : Filter.Tendsto (deriv F) (nhdsWithin w (Set.Ioi w)) Filter.atBot) :
    Filter.Tendsto F (nhdsWithin w (Set.Ioi w)) Filter.atTop := by
  obtain ⟨b, hwb, hneg⟩ := exists_Ioo_of_eventually_nhdsGT
    (hDeriv.eventually (Filter.eventually_lt_atBot 0))
  have hanti : AntitoneOn F (Set.Ioc w b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc w b)
      (hDiff.continuousOn.mono fun x hx ↦ hx.1)
      (hDiff.mono fun x hx ↦ (interior_subset hx).1) ?_
    intro x hx
    rw [interior_Ioc] at hx
    exact (hneg x hx).le
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [hAbs.eventually (Filter.eventually_ge_atTop (max M (|F b| + 1))),
    Ioo_mem_nhdsGT hwb] with x hxM hxIoo
  have hFge : F b ≤ F x := hanti ⟨hxIoo.1, hxIoo.2.le⟩ ⟨hwb, le_rfl⟩ hxIoo.2.le
  have hFpos : 0 ≤ F x := by
    by_contra hlt
    have habs_eq : |F x| = -F x := abs_of_neg (lt_of_not_ge hlt)
    have h1 : |F b| + 1 ≤ -F x := (le_max_right M (|F b| + 1)).trans (habs_eq ▸ hxM)
    linarith [neg_le_abs (F b)]
  rw [abs_of_nonneg hFpos] at hxM
  exact (le_max_left M (|F b| + 1)).trans hxM

/-- Under the hypotheses of the right-asymptote theorem, `φ = freezingAssocMap F` is a strictly
decreasing involution on `(w, ∞)` sending `+∞` to `nhdsWithin w (Ioi w)`. -/
private theorem involution_and_tendsto_nhdsGT_of_tendsto_deriv_atBot {F : ℝ → ℝ} {w : ℝ}
    (hSol : SolvesFreezingEqOn F (Set.Ioi w))
    (hDiff : DifferentiableOn ℝ F (Set.Ioi w))
    (hAbs : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin w (Set.Ioi w)) Filter.atTop)
    (hDeriv : Filter.Tendsto (deriv F) (nhdsWithin w (Set.Ioi w)) Filter.atBot) :
    IsInvolutionOn (freezingAssocMap F) (Set.Ioi w) ∧
      StrictAntiOn (freezingAssocMap F) (Set.Ioi w) ∧
      Filter.Tendsto (freezingAssocMap F) Filter.atTop (nhdsWithin w (Set.Ioi w)) := by
  let φ : ℝ → ℝ := freezingAssocMap F
  have hFtop : Filter.Tendsto F (nhdsWithin w (Set.Ioi w)) Filter.atTop :=
    tendsto_atTop_of_tendsto_abs_atTop_and_tendsto_deriv_atBot hDiff hAbs hDeriv
  have hφtop : Filter.Tendsto φ (nhdsWithin w (Set.Ioi w)) Filter.atTop := by
    have hid : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin w (Set.Ioi w)) (nhds w) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [φ, freezingAssocMap_def] using hid.add_atTop hFtop
  have hJOrd : (φ '' Set.Ioi w).OrdConnected :=
    ordConnected_image_freezingAssocMap Set.ordConnected_Ioi hDiff.continuousOn
  have hgt_w : ∀ y ∈ Set.Ioi w, w < φ y := by
    intro y hy
    by_contra hle
    have hφy_le : φ y ≤ w := le_of_not_gt hle
    have hSub : Set.Ioi w ⊆ φ '' Set.Ioi w := by
      intro t ht
      obtain ⟨x, htx, hx_mem⟩ :=
        ((hφtop.eventually (Filter.eventually_gt_atTop t)).and self_mem_nhdsWithin).exists
      exact hJOrd.out ⟨y, hy, rfl⟩ ⟨x, hx_mem, rfl⟩ ⟨hφy_le.trans ht.le, htx.le⟩
    have hJsub : φ '' Set.Ioi w ⊆ Set.Ioi w :=
      (Set.image_mono hSub).trans_eq hSol.image_image_freezingAssocMap
    exact not_lt_of_ge hφy_le (hJsub ⟨y, hy, rfl⟩)
  have hInv : IsInvolutionOn φ (Set.Ioi w) :=
    ⟨fun x hx ↦ hgt_w x hx, fun x hx ↦ hSol.freezingAssocMap_apply_apply hx⟩
  have hAnti : StrictAntiOn φ (Set.Ioi w) := by
    rcases hInv.eq_id_or_strictAntiOn Set.ordConnected_Ioi
        (continuousOn_freezingAssocMap hDiff.continuousOn) with hid | hanti
    · exfalso
      obtain ⟨x, hx_gt, hx_oo⟩ :=
        ((hφtop.eventually (Filter.eventually_gt_atTop (w + 2))).and
          (Ioo_mem_nhdsGT (by linarith : w < w + 1))).exists
      have hfix : φ x = x := hid x hx_oo.1
      linarith [hx_oo.2]
    · exact hanti
  have hTend : Filter.Tendsto φ Filter.atTop (nhdsWithin w (Set.Ioi w)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Filter.eventually_gt_atTop (φ (w + ε / 2)),
        Filter.eventually_gt_atTop w] with x hx1 hx2
      have hw_eps : w + ε / 2 ∈ Set.Ioi w := by
        rw [Set.mem_Ioi]
        linarith
      have hφx_mem : φ x ∈ Set.Ioi w := hInv.apply_mem hx2
      have hφx_lt : φ x < w + ε / 2 := by
        simpa only [hInv.apply_apply hw_eps] using hAnti (hInv.apply_mem hw_eps) hx2 hx1
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hφx_mem)]
      linarith
    · filter_upwards [Filter.eventually_gt_atTop w] with x hx
      exact hInv.apply_mem hx
  exact ⟨hInv, hAnti, hTend⟩

/-- **Asymptotic slope `-1` from a right vertical asymptote with derivative `-∞`**: if $F$ solves
$F(x + F(x)) = -F(x)$ on $(w, \infty)$, is differentiable on $(w, \infty)$, has a vertical
asymptote $|F(x)| \to +\infty$ as $x \to w^+$, and satisfies $\lim_{x \to w^+} F'(x) = -\infty$,
then $\lim_{x \to +\infty} F'(x) = -1$. -/
theorem tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atBot {F : ℝ → ℝ} {w : ℝ}
    (hSol : SolvesFreezingEqOn F (Set.Ioi w))
    (hDiff : DifferentiableOn ℝ F (Set.Ioi w))
    (hAbs : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin w (Set.Ioi w)) Filter.atTop)
    (hDeriv : Filter.Tendsto (deriv F) (nhdsWithin w (Set.Ioi w)) Filter.atBot) :
    Filter.Tendsto (deriv F) Filter.atTop (nhds (-1)) := by
  let φ : ℝ → ℝ := freezingAssocMap F
  obtain ⟨hInv, _, hφTend⟩ :=
    involution_and_tendsto_nhdsGT_of_tendsto_deriv_atBot hSol hDiff hAbs hDeriv
  have hHasDerivφ : ∀ x ∈ Set.Ioi w, HasDerivAt φ (1 + deriv F x) x :=
    fun x hx ↦ hasDerivAt_freezingAssocMap_of_differentiableOn hDiff hx
  have hprod : ∀ x ∈ Set.Ioi w, deriv φ (φ x) * deriv φ x = 1 := by
    intro x hx
    have hφx : φ x ∈ Set.Ioi w := hInv.apply_mem hx
    have h1 := hHasDerivφ (φ x) hφx
    have h2 := hHasDerivφ x hx
    rw [← h1.deriv] at h1
    rw [← h2.deriv] at h2
    have hcomp : HasDerivAt (φ ∘ φ) (deriv φ (φ x) * deriv φ x) x := h1.comp x h2
    have hid : HasDerivAt (φ ∘ φ) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact hInv.apply_apply hy
    exact hcomp.unique hid
  have hderivφ_atBot : Filter.Tendsto (deriv φ) (nhdsWithin w (Set.Ioi w)) Filter.atBot := by
    refine (Filter.Tendsto.add_atBot (tendsto_const_nhds (x := (1 : ℝ))) hDeriv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hHasDerivφ x hx).deriv.symm
  have hderivφ_zero : Filter.Tendsto (deriv φ) Filter.atTop (nhds 0) := by
    refine (tendsto_inv_atBot_zero.comp (hderivφ_atBot.comp hφTend)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop w] with x hx
    exact (eq_inv_of_mul_eq_one_right (hprod x hx)).symm
  have hF_tend : Filter.Tendsto (fun x ↦ deriv φ x - 1) Filter.atTop (nhds (-1)) := by
    simpa using hderivφ_zero.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine hF_tend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop w] with x hx
  linarith [(hHasDerivφ x hx).deriv]

/-- Concrete intended-domain non-vacuity witness for
`tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atBot`: $F(x) = -x + 1/x$ on $(0, \infty)$
(with $F(0) = 0$) solves $F(x + F(x)) = -F(x)$ on $(0, \infty)$, is differentiable on $(0, \infty)$,
satisfies $|F(x)| \to +\infty$ and $F'(x) \to -\infty$ as $x \to 0^+$, and has
$\lim_{x \to +\infty} F'(x) = -1$. -/
theorem witness_addenda_deriv_atBot :
    let F : ℝ → ℝ := fun x ↦ if x = 0 then 0 else -(x - 1 / x)
    SolvesFreezingEqOn F (Set.Ioi 0) ∧
      DifferentiableOn ℝ F (Set.Ioi 0) ∧
      Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot ∧
      Filter.Tendsto (deriv F) Filter.atTop (nhds (-1)) := by
  intro F
  have hFeq : ∀ x ∈ Set.Ioi (0 : ℝ), F x = x⁻¹ - x := fun x hx ↦ by
    simp only [F, ne_of_gt hx, ↓reduceIte, one_div]; ring
  have hSol : SolvesFreezingEqOn F (Set.Ioi 0) := fun x hx ↦ by
    have hFx := hFeq x hx
    have hsum : x + F x = x⁻¹ := by linarith
    rw [hsum, hFeq x⁻¹ (inv_pos.mpr hx), inv_inv]
    linarith
  have hHasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (-(x ^ 2)⁻¹ - 1) x := fun x hx ↦
    ((hasDerivAt_inv (ne_of_gt hx)).sub (hasDerivAt_id x)).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using hFeq y hy
  have hDiff : DifferentiableOn ℝ F (Set.Ioi 0) :=
    fun x hx ↦ (hHasDeriv x hx).differentiableAt.differentiableWithinAt
  have hAbs : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hid : Filter.Tendsto (fun x : ℝ ↦ -x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_abs_atTop_of_tendsto_atTop <|
      (Filter.Tendsto.atTop_add tendsto_inv_nhdsGT_zero hid).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hFeq x hx, sub_eq_add_neg]
  have hDeriv : Filter.Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    refine (Filter.Tendsto.atBot_add
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_inv_sq_nhdsGT_zero)
      (tendsto_const_nhds (x := (-1 : ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change -(x ^ 2)⁻¹ + (-1 : ℝ) = deriv F x
    rw [(hHasDeriv x hx).deriv, sub_eq_add_neg]
  exact ⟨hSol, hDiff, hAbs, hDeriv,
    tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atBot hSol hDiff hAbs hDeriv⟩

end AsymptoticSlopeAtBot

section AsymptoticSlopeAtTopErratum

/-- Individual summand $g_n(x) = 2^{-n} (\arctan(2^n (x - n)) - \pi / 2)$ in the counterexample
perturbation series. -/
private noncomputable def arctanBumpTerm (n : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * (Real.arctan ((2 : ℝ) ^ n * (x - (n : ℝ))) - Real.pi / 2)

/-- Derivative of `arctanBumpTerm n` at `x`: `1 / (1 + (2^n * (x - n))^2)`. -/
private noncomputable def arctanBumpTermDeriv (n : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + ((2 : ℝ) ^ n * (x - (n : ℝ))) ^ 2)

/-- Explicit derivative of `arctanBumpTerm n`. -/
private theorem hasDerivAt_arctanBumpTerm (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanBumpTerm n) (arctanBumpTermDeriv n x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ n * (y - (n : ℝ))) ((2 : ℝ) ^ n) x := by
    simpa using ((hasDerivAt_id x).sub_const (n : ℝ)).const_mul ((2 : ℝ) ^ n)
  have h2 := (((Real.hasDerivAt_arctan _).comp x h1).sub_const (Real.pi / 2)).const_mul
    ((2 : ℝ)⁻¹ ^ n)
  refine h2.congr_deriv ?_
  have hmul : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  dsimp only [arctanBumpTermDeriv]
  calc (2 : ℝ)⁻¹ ^ n * (1 / (1 + ((2 : ℝ) ^ n * (x - (n : ℝ))) ^ 2) * (2 : ℝ) ^ n)
      = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * (1 / (1 + ((2 : ℝ) ^ n * (x - (n : ℝ))) ^ 2)) := by ring
    _ = 1 / (1 + ((2 : ℝ) ^ n * (x - (n : ℝ))) ^ 2) := by rw [hmul, one_mul]

/-- Pointwise summability of `arctanBumpTerm · x` for every `x : ℝ`. -/
private theorem summable_arctanBumpTerm (x : ℝ) :
    Summable (fun n : ℕ ↦ arctanBumpTerm n x) := by
  have hgeom : Summable (fun n : ℕ ↦ Real.pi * (2 : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left Real.pi
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  have habs_diff : |Real.arctan ((2 : ℝ) ^ n * (x - (n : ℝ))) - Real.pi / 2| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((2 : ℝ) ^ n * (x - (n : ℝ)))],
      by linarith [Real.arctan_lt_pi_div_two ((2 : ℝ) ^ n * (x - (n : ℝ))), Real.pi_pos]⟩
  rw [Real.norm_eq_abs]
  dsimp only [arctanBumpTerm]
  rw [abs_mul, abs_of_nonneg hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right habs_diff hpos

/-- Locally uniform derivative bound on `(-∞, R)` for `arctanBumpTermDeriv`. -/
private theorem norm_arctanBumpTermDeriv_le (R : ℝ) (n : ℕ) (x : ℝ) (hx : x < R) :
    ‖arctanBumpTermDeriv n x‖ ≤ if (n : ℝ) ≤ R + 1 then 1 else (4 : ℝ)⁻¹ ^ n := by
  have hden_pos : 0 < 1 + ((2 : ℝ) ^ n * (x - (n : ℝ))) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by dsimp only [arctanBumpTermDeriv]; positivity)]
  split_ifs with hn
  · dsimp only [arctanBumpTermDeriv]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg ((2 : ℝ) ^ n * (x - (n : ℝ)))]) hden_pos.le
  · push Not at hn
    have hpow_ge : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * ((n : ℝ) - x) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ n * (x - (n : ℝ))) ^ 2 := by
      rw [show ((2 : ℝ) ^ n * (x - (n : ℝ))) ^ 2 = ((2 : ℝ) ^ n * ((n : ℝ) - x)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hpow_ge 2
    have hfour : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    dsimp only [arctanBumpTermDeriv]
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by linarith)

/-- Summability of the local majorant `fun n ↦ if (n : ℝ) ≤ R + 1 then 1 else 4⁻¹ ^ n`. -/
private theorem summable_arctanBumpMajorant (R : ℝ) :
    Summable (fun n : ℕ ↦ if (n : ℝ) ≤ R + 1 then (1 : ℝ) else (4 : ℝ)⁻¹ ^ n) := by
  refine (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
      Summable (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ n)).congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  obtain ⟨N, hN⟩ := exists_nat_gt (R + 1)
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  by_contra hge
  have hlt : R + 1 < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (not_lt.mp hge))
  exact hn (by simp [not_le.mpr hlt])

/-- The perturbation series $S(x) = \sum_{n=0}^\infty 2^{-n}(\arctan(2^n(x - n)) - \pi / 2)$. -/
private noncomputable def arctanBumpSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, arctanBumpTerm n x

/-- The perturbation series is negative everywhere. -/
private theorem arctanBumpSeries_neg (x : ℝ) : arctanBumpSeries x < 0 := by
  have hle : ∀ n : ℕ, arctanBumpTerm n x ≤ 0 := fun n ↦
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (Real.arctan_lt_pi_div_two _).le)
  have h0 : arctanBumpTerm 0 x < 0 := by
    dsimp only [arctanBumpTerm]
    simpa using sub_neg.mpr (Real.arctan_lt_pi_div_two x)
  simpa [arctanBumpSeries] using
    (summable_arctanBumpTerm x).tsum_lt_tsum (i := 0) hle h0 summable_zero

/-- The perturbation series is differentiable on `ℝ` with derivative equal to the termwise sum. -/
private theorem hasDerivAt_arctanBumpSeries (x : ℝ) :
    HasDerivAt arctanBumpSeries (∑' n : ℕ, arctanBumpTermDeriv n x) x :=
  hasDerivAt_tsum_of_isPreconnected (t := Set.Iio (x + 1)) (summable_arctanBumpMajorant (x + 1))
    isOpen_Iio isPreconnected_Iio
    (fun n y _ ↦ hasDerivAt_arctanBumpTerm n y)
    (fun n y hy ↦ norm_arctanBumpTermDeriv_le (x + 1) n y hy)
    (show x ∈ Set.Iio (x + 1) by simp) (summable_arctanBumpTerm x)
    (show x ∈ Set.Iio (x + 1) by simp)

/-- Nonnegativity of `deriv arctanBumpSeries x` everywhere, and `1 ≤ deriv arctanBumpSeries k`
for every `k : ℕ`. -/
private theorem deriv_arctanBumpSeries_bounds :
    (∀ x : ℝ, 0 ≤ deriv arctanBumpSeries x) ∧
      (∀ k : ℕ, 1 ≤ deriv arctanBumpSeries (k : ℝ)) := by
  refine ⟨fun x ↦ ?_, fun k ↦ ?_⟩
  · rw [(hasDerivAt_arctanBumpSeries x).deriv]
    exact tsum_nonneg fun n ↦ by dsimp only [arctanBumpTermDeriv]; positivity
  · rw [(hasDerivAt_arctanBumpSeries (k : ℝ)).deriv]
    have hsum : Summable (fun n : ℕ ↦ arctanBumpTermDeriv n (k : ℝ)) :=
      Summable.of_norm_bounded (summable_arctanBumpMajorant ((k : ℝ) + 1))
        fun n ↦ norm_arctanBumpTermDeriv_le ((k : ℝ) + 1) n (k : ℝ) (by simp)
    have hle := hsum.le_tsum k fun n _ ↦ by dsimp only [arctanBumpTermDeriv]; positivity
    have hk : arctanBumpTermDeriv k (k : ℝ) = 1 := by simp [arctanBumpTermDeriv]
    linarith

/-- **Counterexample to the unguarded `lim_{x → w+} F'(x) = +∞` slope claim**: there exists a
global solution $F$ of $F(x + F(x)) = -F(x)$ on $\mathbb{R}$, differentiable on $(0, \infty)$,
with $|F(x)| \to +\infty$ and $F'(x) \to +\infty$ as $x \to 0^+$, such that $F'(x)$ does not tend
to $-1$ as $x \to +\infty$ (specifically, $F'(k) \ge 0$ for all $k \in \mathbb{N}$). -/
theorem exists_counterexample_addenda_deriv_atTop :
    ∃ F : ℝ → ℝ,
      IsFreezingEq F ∧
        DifferentiableOn ℝ F (Set.Ioi 0) ∧
        Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
        Filter.Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
        ¬ Filter.Tendsto (deriv F) Filter.atTop (nhds (-1)) := by
  classical
  let φ₀ : ℝ → ℝ := fun x ↦ -1 / x + arctanBumpSeries x
  have hHasDerivφ₀ : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ₀ ((x ^ 2)⁻¹ + deriv arctanBumpSeries x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -1 / y) ((x ^ 2)⁻¹) x := by
      have hinv : HasDerivAt (fun y : ℝ ↦ -y⁻¹) (-(-(x ^ 2)⁻¹)) x :=
        (hasDerivAt_inv (ne_of_gt hx)).neg
      refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv
        (neg_neg _)
      rw [neg_div, one_div]
    exact h1.add (hasDerivAt_arctanBumpSeries x).differentiableAt.hasDerivAt
  have hMonoφ₀ : StrictMonoOn φ₀ (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (hHasDerivφ₀ x hx).differentiableAt.continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hHasDerivφ₀ x hx).deriv]
    have hpos1 : 0 < (x ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hx)
    linarith [deriv_arctanBumpSeries_bounds.1 x]
  have hDisj : Disjoint (Set.Ioi (0 : ℝ)) (φ₀ '' Set.Ioi 0) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hlt : φ₀ y < 0 := by
      dsimp only [φ₀]
      linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hy, arctanBumpSeries_neg y]
    exact not_lt_of_gt hx hlt
  let J : Set ℝ := φ₀ '' Set.Ioi 0
  let φ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Ioi (0 : ℝ) then φ₀ x
    else if x ∈ J then Function.invFunOn φ₀ (Set.Ioi 0) x
    else x
  have hInvφ : IsInvolutionOn φ Set.univ := by
    refine ⟨Set.mapsTo_univ _ _, fun x _ ↦ ?_⟩
    by_cases hxI : x ∈ Set.Ioi (0 : ℝ)
    · have hφxJ : φ₀ x ∈ J := ⟨x, hxI, rfl⟩
      have hφx_notI : φ₀ x ∉ Set.Ioi (0 : ℝ) := Set.disjoint_right.mp hDisj hφxJ
      dsimp only [φ]
      rw [ite_eq_left hxI, ite_eq_right hφx_notI, ite_eq_left hφxJ]
      exact hMonoφ₀.injOn.leftInvOn_invFunOn hxI
    · by_cases hxJ : x ∈ J
      · obtain ⟨hyI, hy_eq⟩ := Function.invFunOn_pos (hxJ : ∃ y ∈ Set.Ioi (0 : ℝ), φ₀ y = x)
        dsimp only [φ]
        rw [ite_eq_right hxI, ite_eq_left hxJ, ite_eq_left hyI]
        exact hy_eq
      · dsimp only [φ]
        rw [ite_eq_right hxI, ite_eq_right hxJ, ite_eq_right hxI, ite_eq_right hxJ]
  let F : ℝ → ℝ := freezingOfInvolution φ
  have hEqF : IsFreezingEq F := by
    rw [isFreezingEq_iff_isFreezingEqOn_univ, isFreezingEqOn_freezingOfInvolution_iff]
    exact hInvφ
  have hF_on_Ioi : ∀ x ∈ Set.Ioi (0 : ℝ), F x = φ₀ x - x := fun x hx ↦ by
    change φ x - x = φ₀ x - x
    dsimp only [φ]
    rw [ite_eq_left hx]
  have hHasDerivF : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F ((x ^ 2)⁻¹ + deriv arctanBumpSeries x - 1) x := fun x hx ↦
    ((hHasDerivφ₀ x hx).sub (hasDerivAt_id x)).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using hF_on_Ioi y hy
  have hDiffF : DifferentiableOn ℝ F (Set.Ioi 0) :=
    fun x hx ↦ (hHasDerivF x hx).differentiableAt.differentiableWithinAt
  have hAbsF : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hneg_inv : Filter.Tendsto (fun x : ℝ ↦ -1 / x)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero).congr fun x ↦ by
        change -x⁻¹ = -1 / x; rw [neg_div, one_div]
    have hS_tend : Filter.Tendsto (fun x : ℝ ↦ arctanBumpSeries x - x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (arctanBumpSeries 0 - 0)) :=
      ((hasDerivAt_arctanBumpSeries 0).continuousAt.sub continuousAt_id).tendsto.mono_left
        nhdsWithin_le_nhds
    refine tendsto_abs_atTop_of_tendsto_atBot <|
      (Filter.Tendsto.atBot_add hneg_inv hS_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hF_on_Ioi x hx]; dsimp only [φ₀]; ring
  have hDerivF_top : Filter.Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hinv_top : Filter.Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹ - 1)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simpa [sub_eq_add_neg] using
        Filter.Tendsto.atTop_add tendsto_inv_sq_nhdsGT_zero (tendsto_const_nhds (x := (-1 : ℝ)))
    refine Filter.tendsto_atTop_mono' _ ?_ hinv_top
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hHasDerivF x hx).deriv]
    linarith [deriv_arctanBumpSeries_bounds.1 x]
  have hNotTend : ¬ Filter.Tendsto (deriv F) Filter.atTop (nhds (-1)) := by
    intro hT
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hT.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
    have hk_pos : (k : ℝ) ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_lt (le_max_right M 0) hk
    have hdk_lt : deriv F (k : ℝ) < 0 := hM (k : ℝ) ((le_max_left M 0).trans hk.le)
    rw [(hHasDerivF (k : ℝ) hk_pos).deriv] at hdk_lt
    have h1 : 0 ≤ ((k : ℝ) ^ 2)⁻¹ := by positivity
    linarith [deriv_arctanBumpSeries_bounds.2 k]
  exact ⟨F, hEqF, hDiffF, hAbsF, hDerivF_top, hNotTend⟩

/-- **Sharp repaired `+∞` right-asymptote slope theorem**: if $F$ solves $F(x + F(x)) = -F(x)$ on
$(w, \infty)$, is differentiable on $(w, \infty)$, has a vertical asymptote $|F(x)| \to +\infty$
and $\lim_{x \to w^+} F'(x) = +\infty$, and possesses a finite asymptotic slope
$\lim_{x \to +\infty} F'(x) = L$, then $\lim_{x \to +\infty} F'(x) = -1$. -/
theorem tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atTop {F : ℝ → ℝ} {w : ℝ}
    (hSol : SolvesFreezingEqOn F (Set.Ioi w))
    (hDiff : DifferentiableOn ℝ F (Set.Ioi w))
    (hAbs : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin w (Set.Ioi w)) Filter.atTop)
    (hDeriv : Filter.Tendsto (deriv F) (nhdsWithin w (Set.Ioi w)) Filter.atTop)
    (hLim : ∃ L : ℝ, Filter.Tendsto (deriv F) Filter.atTop (nhds L)) :
    Filter.Tendsto (deriv F) Filter.atTop (nhds (-1)) := by
  let φ : ℝ → ℝ := freezingAssocMap F
  obtain ⟨L, hL⟩ := hLim
  suffices hL_eq : L = -1 by rwa [hL_eq] at hL
  obtain ⟨b, hwb, hpos⟩ := exists_Ioo_of_eventually_nhdsGT
    (hDeriv.eventually (Filter.eventually_gt_atTop 0))
  have hmono_loc : MonotoneOn F (Set.Ioc w b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc w b)
      (hDiff.continuousOn.mono fun x hx ↦ hx.1)
      (hDiff.mono fun x hx ↦ (interior_subset hx).1) ?_
    intro x hx
    rw [interior_Ioc] at hx
    exact (hpos x hx).le
  have hFbot : Filter.Tendsto F (nhdsWithin w (Set.Ioi w)) Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro M
    filter_upwards [hAbs.eventually (Filter.eventually_ge_atTop (max (-M) (|F b| + 1))),
      Ioo_mem_nhdsGT hwb] with x hxM hxIoo
    have hFle : F x ≤ F b := hmono_loc ⟨hxIoo.1, hxIoo.2.le⟩ ⟨hwb, le_rfl⟩ hxIoo.2.le
    have hFneg : F x ≤ 0 := by
      by_contra hgt
      have h1 : |F b| + 1 ≤ F x :=
        (le_max_right (-M) (|F b| + 1)).trans (abs_of_pos (lt_of_not_ge hgt) ▸ hxM)
      linarith [le_abs_self (F b)]
    rw [abs_of_nonpos hFneg] at hxM
    have hle : -M ≤ -F x := (le_max_left (-M) (|F b| + 1)).trans hxM
    linarith
  have hφbot : Filter.Tendsto φ (nhdsWithin w (Set.Ioi w)) Filter.atBot := by
    have hid : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin w (Set.Ioi w)) (nhds w) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [φ, freezingAssocMap_def] using hid.add_atBot hFbot
  have hφ_mono : StrictMonoOn φ (Set.Ioi w) := by
    rcases hSol.strictMonoOn_or_strictAntiOn_freezingAssocMap Set.ordConnected_Ioi
        hDiff.continuousOn with hm | ha
    · exact hm
    · exfalso
      have hx1 : w + 1 ∈ Set.Ioi w := Set.mem_Ioi.mpr (by linarith)
      obtain ⟨x, hxlt, hxoo⟩ :=
        ((hφbot.eventually (Filter.eventually_lt_atBot (φ (w + 1)))).and
          (Ioo_mem_nhdsGT (by linarith : w < w + 1))).exists
      exact lt_asymm hxlt (ha hxoo.1 hx1 hxoo.2)
  have hφ_le_w : ∀ x ∈ Set.Ioi w, φ x ≤ w := by
    intro x hx
    by_contra hgt
    have hInter : (Set.Ioi w ∩ φ '' Set.Ioi w).Nonempty := ⟨φ x, lt_of_not_ge hgt, x, hx, rfl⟩
    obtain ⟨_, _, hZero | hAnti⟩ :=
      hSol.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty
        Set.ordConnected_Ioi hDiff.continuousOn hInter
    · obtain ⟨y, hy_lt, hy_mem⟩ :=
        ((hFbot.eventually (Filter.eventually_lt_atBot (-1))).and self_mem_nhdsWithin).exists
      linarith [hZero y (Or.inl hy_mem)]
    · have hw1 : w + 1 ∈ Set.Ioi w := Set.mem_Ioi.mpr (by linarith)
      have hw2 : w + 2 ∈ Set.Ioi w := Set.mem_Ioi.mpr (by linarith)
      exact lt_asymm (hφ_mono hw1 hw2 (by linarith))
        (hAnti (Or.inl hw1) (Or.inl hw2) (by linarith))
  have hHasDerivφ : ∀ x ∈ Set.Ioi w, HasDerivAt φ (1 + deriv F x) x :=
    fun x hx ↦ hasDerivAt_freezingAssocMap_of_differentiableOn hDiff hx
  have hderivφ_tend : Filter.Tendsto (deriv φ) Filter.atTop (nhds (1 + L)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).add hL).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop w] with x hx
    exact (hHasDerivφ x hx).deriv.symm
  have h1L_nonneg : 0 ≤ 1 + L := by
    refine ge_of_tendsto hderivφ_tend ?_
    filter_upwards [Filter.eventually_gt_atTop w] with x hx
    have hslope : Filter.Tendsto (fun t ↦ t⁻¹ * (φ (x + t) - φ x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv φ x)) := by
      rw [(hHasDerivφ x hx).deriv]
      simpa [smul_eq_mul] using (hHasDerivφ x hx).tendsto_slope_zero_right
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hxt : x + t ∈ Set.Ioi w :=
      Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp ht])
    have hlt : φ x < φ (x + t) := hφ_mono hx hxt (by linarith [Set.mem_Ioi.mp ht])
    exact mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp ht).le) (sub_nonneg.mpr hlt.le)
  have h1L_nonpos : 1 + L ≤ 0 := by
    by_contra hgt
    have hpos_L : 0 < 1 + L := lt_of_not_ge hgt
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hderivφ_tend.eventually (Ioi_mem_nhds (by linarith : (1 + L) / 2 < 1 + L)))
    let a : ℝ := max M (w + 1)
    have ha_gt : w < a := lt_of_lt_of_le (by linarith) (le_max_right M (w + 1))
    let c : ℝ := (1 + L) / 2
    have hc_pos : 0 < c := by positivity
    let x : ℝ := a + (w - φ a + 1) / c
    have hax : a < x := by
      have hnum : 0 < (w - φ a + 1) / c :=
        div_pos (by linarith [hφ_le_w a ha_gt]) hc_pos
      linarith
    have hDiffφ_Icc : DifferentiableOn ℝ φ (Set.Ioo a x) :=
      fun t ht ↦ (hHasDerivφ t (ha_gt.trans ht.1)).differentiableAt.differentiableWithinAt
    have hContφ_Icc : ContinuousOn φ (Set.Icc a x) :=
      (continuousOn_freezingAssocMap hDiff.continuousOn).mono fun t ht ↦ ha_gt.trans_le ht.1
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope φ hax hContφ_Icc hDiffφ_Icc
    have hderiv_gt : c < (φ x - φ a) / (x - a) :=
      hξ_eq ▸ hM ξ ((le_max_left M (w + 1)).trans hξ_mem.1.le)
    have hφx_gt : φ a + c * (x - a) < φ x := by
      have hmul := (lt_div_iff₀ (sub_pos.mpr hax)).mp hderiv_gt
      linarith
    have hcx : c * (x - a) = w - φ a + 1 := by
      have hsub : x - a = (w - φ a + 1) / c := by dsimp only [x]; ring
      rw [hsub, mul_div_cancel₀ _ hc_pos.ne']
    linarith [hφ_le_w x (ha_gt.trans hax)]
  linarith

/-- Concrete intended-domain non-vacuity witness for
`tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atTop`: $F(x) = -x - 1/x$ on $(0, \infty)$
(extended by $F(0) = 0$) solves $F(x + F(x)) = -F(x)$ on $(0, \infty)$, is differentiable on
$(0, \infty)$, satisfies $|F(x)| \to +\infty$ and $F'(x) \to +\infty$ as $x \to 0^+$, and has
$\lim_{x \to +\infty} F'(x) = -1$. -/
theorem witness_addenda_deriv_atTop :
    let F : ℝ → ℝ := fun x ↦ if x = 0 then 0 else -(x + 1 / x)
    SolvesFreezingEqOn F (Set.Ioi 0) ∧
      DifferentiableOn ℝ F (Set.Ioi 0) ∧
      Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (deriv F) Filter.atTop (nhds (-1)) := by
  intro F
  have hFeq : ∀ x : ℝ, x ≠ 0 → F x = -(x + x⁻¹) := fun x hx ↦ by
    simp only [F, hx, ↓reduceIte, one_div]
  have hSol : SolvesFreezingEqOn F (Set.Ioi 0) := fun x hx ↦ by
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hFx := hFeq x hx_ne
    have hsum : x + F x = -x⁻¹ := by linarith
    rw [hsum, hFeq (-x⁻¹) (neg_ne_zero.mpr (inv_ne_zero hx_ne)), inv_neg, inv_inv]
    linarith
  have hHasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((x ^ 2)⁻¹ - 1) x := fun x hx ↦
    ((((hasDerivAt_id x).add (hasDerivAt_inv (ne_of_gt hx))).neg).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using hFeq y (ne_of_gt hy)).congr_deriv
      (by ring)
  have hDiff : DifferentiableOn ℝ F (Set.Ioi 0) :=
    fun x hx ↦ (hHasDeriv x hx).differentiableAt.differentiableWithinAt
  have hAbs : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hid : Filter.Tendsto (fun x : ℝ ↦ -x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_abs_atTop_of_tendsto_atBot <|
      (Filter.Tendsto.atBot_add
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero) hid).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change -x⁻¹ + (-x) = F x
    rw [hFeq x (ne_of_gt hx)]
    ring
  have hDeriv : Filter.Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    refine (Filter.Tendsto.atTop_add tendsto_inv_sq_nhdsGT_zero
      (tendsto_const_nhds (x := (-1 : ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hHasDeriv x hx).deriv, sub_eq_add_neg]
  have hLim : Filter.Tendsto (deriv F) Filter.atTop (nhds (-1)) := by
    have hinv0 : Filter.Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹ - 1) Filter.atTop (nhds (-1)) := by
      simpa using (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    refine hinv0.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    exact (hHasDeriv x hx).deriv.symm
  exact ⟨hSol, hDiff, hAbs, hDeriv,
    tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atTop hSol hDiff hAbs hDeriv ⟨-1, hLim⟩⟩

end AsymptoticSlopeAtTopErratum

section ReflectedLeftAsymptote

/-- **Asymptotic slope `-1` at `-∞` from a leftmost vertical asymptote**: if $F$ solves
$F(x + F(x)) = -F(x)$ on $(-\infty, w)$, is differentiable on $(-\infty, w)$, has a vertical
asymptote $|F(x)| \to +\infty$ as $x \to w^-$, and satisfies $\lim_{x \to w^-} F'(x) = -\infty$,
then $\lim_{x \to -\infty} F'(x) = -1$. -/
theorem tendsto_deriv_atBot_neg_one_of_tendsto_deriv_atBot {F : ℝ → ℝ} {w : ℝ}
    (hSol : SolvesFreezingEqOn F (Set.Iio w))
    (hDiff : DifferentiableOn ℝ F (Set.Iio w))
    (hAbs : Filter.Tendsto (fun x ↦ |F x|) (nhdsWithin w (Set.Iio w)) Filter.atTop)
    (hDeriv : Filter.Tendsto (deriv F) (nhdsWithin w (Set.Iio w)) Filter.atBot) :
    Filter.Tendsto (deriv F) Filter.atBot (nhds (-1)) := by
  let G : ℝ → ℝ := freezingReflect F
  have hSet : {y : ℝ | -y ∈ Set.Iio w} = Set.Ioi (-w) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ioi]
    exact neg_lt
  have hSolG : SolvesFreezingEqOn G (Set.Ioi (-w)) := by
    rw [← hSet]
    exact hSol.freezingReflect
  have hHasDerivG : ∀ x ∈ Set.Ioi (-w), HasDerivAt G (deriv F (-x)) x := fun x hx ↦ by
    have hneg_mem : -x ∈ Set.Iio w := neg_lt.mpr hx
    have hF_diff : DifferentiableAt ℝ F (-x) :=
      (hDiff (-x) hneg_mem).differentiableAt (isOpen_Iio.mem_nhds hneg_mem)
    have h1 : HasDerivAt (fun y : ℝ ↦ -F (-y)) (-(deriv F (-x) * (-1))) x :=
      (hF_diff.hasDerivAt.comp x (hasDerivAt_neg x)).neg
    rw [show (fun y : ℝ ↦ -F (-y)) = G from rfl] at h1
    exact h1.congr_deriv (by ring)
  have hDiffG : DifferentiableOn ℝ G (Set.Ioi (-w)) :=
    fun x hx ↦ (hHasDerivG x hx).differentiableAt.differentiableWithinAt
  have hneg_tend : Filter.Tendsto (fun x : ℝ ↦ -x)
      (nhdsWithin (-w) (Set.Ioi (-w))) (nhdsWithin w (Set.Iio w)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Filter.Tendsto (fun x : ℝ ↦ -x) (nhds (-w)) (nhds (-(-w))) :=
        continuous_neg.continuousAt.tendsto
      rw [neg_neg] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact neg_lt.mpr hx
  have hAbsG : Filter.Tendsto (fun x ↦ |G x|)
      (nhdsWithin (-w) (Set.Ioi (-w))) Filter.atTop :=
    (hAbs.comp hneg_tend).congr fun x ↦ by simp [G]
  have hDerivG : Filter.Tendsto (deriv G)
      (nhdsWithin (-w) (Set.Ioi (-w))) Filter.atBot := by
    refine (hDeriv.comp hneg_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hHasDerivG x hx).deriv.symm
  have hG_atTop : Filter.Tendsto (deriv G) Filter.atTop (nhds (-1)) :=
    tendsto_deriv_atTop_neg_one_of_tendsto_deriv_atBot hSolG hDiffG hAbsG hDerivG
  refine (hG_atTop.comp Filter.tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [Filter.eventually_lt_atBot w] with x hx
  change deriv G (-x) = deriv F x
  rw [(hHasDerivG (-x) (neg_lt_neg hx)).deriv, neg_neg]

end ReflectedLeftAsymptote

section RealAnalyticClassification

/-- **Real-analytic local classification at `0`**: if $F \colon \mathbb{R} \to \mathbb{R}$ is real
analytic at $0$, satisfies $F(0) = 0$, and solves $F(x + F(x)) = -F(x)$ on a neighborhood of $0$,
then either $F'(0) = -2$ or $F$ vanishes identically in a neighborhood of $0$. -/
theorem deriv_zero_eq_neg_two_or_eventuallyEq_zero_of_analyticAt {F : ℝ → ℝ}
    (hAna : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hEq : ∀ᶠ x in nhds 0, F (x + F x) = -F x) :
    deriv F 0 = -2 ∨ F =ᶠ[nhds 0] 0 := by
  by_cases htop : analyticOrderAt F 0 = ⊤
  · exact Or.inr (analyticOrderAt_eq_top.mp htop)
  · left
    obtain ⟨g, hgAna, hg0, hFg⟩ := hAna.analyticOrderAt_ne_top.mp htop
    generalize hn_eq : analyticOrderNatAt F 0 = n at hFg
    have hn_pos : 0 < n := by
      have hcast : (n : ℕ∞) ≠ 0 := by
        rw [← hn_eq, Nat.cast_analyticOrderNatAt htop]
        exact hAna.analyticOrderAt_ne_zero.mpr hF0
      exact Nat.pos_of_ne_zero (by exact_mod_cast hcast)
    have hFg' : ∀ᶠ x in nhds (0 : ℝ), F x = x ^ n * g x := by
      filter_upwards [hFg] with x hx
      simpa [sub_zero, smul_eq_mul] using hx
    have hφ0 : (0 : ℝ) + F 0 = 0 := by simp [hF0]
    have hφ_cont : ContinuousAt (fun x : ℝ ↦ x + F x) 0 :=
      continuousAt_id.add hAna.continuousAt
    have hφ_tend : Filter.Tendsto (fun x : ℝ ↦ x + F x) (nhds 0) (nhds 0) := by
      simpa [hφ0] using hφ_cont.tendsto
    have hFactor : ∀ᶠ x in nhds (0 : ℝ),
        x ^ n * ((1 + x ^ (n - 1) * g x) ^ n * g (x + F x) + g x) = 0 := by
      filter_upwards [hEq, hFg', hφ_tend.eventually hFg'] with x hxEq hxF hxComp
      have hx_add : x + F x = x * (1 + x ^ (n - 1) * g x) := by
        rw [hxF]
        have hpow : x ^ n = x * x ^ (n - 1) := by
          cases n with
          | zero => omega
          | succ m => simp [pow_succ']
        rw [hpow]; ring
      have hzero : (x + F x) ^ n * g (x + F x) + x ^ n * g x = 0 := by linarith
      rw [hx_add, mul_pow] at hzero
      have hzero' : x ^ n * (1 + x ^ (n - 1) * g x) ^ n * g (x + F x) + x ^ n * g x = 0 := by
        rwa [← hx_add] at hzero
      linarith
    have hMain : ∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ,
        (1 + x ^ (n - 1) * g x) ^ n * g (x + F x) + g x = 0 := by
      filter_upwards [hFactor.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
      exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero n hx0)
    have hContLHS : ContinuousAt
        (fun x : ℝ ↦ (1 + x ^ (n - 1) * g x) ^ n * g (x + F x) + g x) 0 := by
      have hg_comp : ContinuousAt (fun x : ℝ ↦ g (x + F x)) 0 :=
        ContinuousAt.comp (f := fun x : ℝ ↦ x + F x) (g := g)
          (by rw [hφ0]; exact hgAna.continuousAt) hφ_cont
      exact (((continuousAt_const.add
        ((continuousAt_id.pow (n - 1)).mul hgAna.continuousAt)).pow n).mul hg_comp).add
        hgAna.continuousAt
    have hLimLHS : Filter.Tendsto
        (fun x : ℝ ↦ (1 + x ^ (n - 1) * g x) ^ n * g (x + F x) + g x)
        (nhdsWithin 0 {0}ᶜ) (nhds ((1 + (0 : ℝ) ^ (n - 1) * g 0) ^ n * g (0 + F 0) + g 0)) :=
      hContLHS.tendsto.mono_left nhdsWithin_le_nhds
    have hLimZero : Filter.Tendsto
        (fun x : ℝ ↦ (1 + x ^ (n - 1) * g x) ^ n * g (x + F x) + g x)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_const_nhds.congr' (hMain.mono fun _ h ↦ h.symm)
    have hneBot : (nhdsWithin (0 : ℝ) ({0}ᶜ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      exact ⟨ε / 2, by simp [ne_of_gt (half_pos hε)], by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]; linarith⟩
    have hEq0 : (1 + (0 : ℝ) ^ (n - 1) * g 0) ^ n * g (0 + F 0) + g 0 = 0 :=
      tendsto_nhds_unique hLimLHS hLimZero
    rw [hφ0] at hEq0
    by_cases hn1 : n = 1
    · rw [hn1] at hEq0 hFg'
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at hEq0
      have hg0_eq : g 0 = -2 := by
        have hfac : g 0 * (g 0 + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h2
        · exact (hg0 h0).elim
        · linarith
      have hHasDeriv : HasDerivAt F (g 0) 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x * g x) (1 * g 0 + 0 * deriv g 0) 0 :=
          (hasDerivAt_id 0).mul hgAna.differentiableAt.hasDerivAt
        refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq ?_
        filter_upwards [hFg'] with x hx
        simpa using hx
      rw [hHasDeriv.deriv, hg0_eq]
    · have hnm1 : n - 1 ≠ 0 := by omega
      rw [zero_pow hnm1, zero_mul, add_zero, one_pow, one_mul] at hEq0
      exact (hg0 (by linarith)).elim

/-- Non-vacuity witness for the vanishing branch of
`deriv_zero_eq_neg_two_or_eventuallyEq_zero_of_analyticAt`: $F \equiv 0$. -/
theorem witness_analyticAt_zero_branch :
    AnalyticAt ℝ (0 : ℝ → ℝ) 0 ∧ (0 : ℝ → ℝ) 0 = 0 ∧
      (∀ᶠ x in nhds (0 : ℝ), (0 : ℝ → ℝ) (x + (0 : ℝ → ℝ) x) = -(0 : ℝ → ℝ) x) ∧
      (0 : ℝ → ℝ) =ᶠ[nhds 0] 0 :=
  ⟨analyticAt_const, rfl, Filter.Eventually.of_forall fun _ ↦ by simp, Filter.EventuallyEq.rfl⟩

/-- Non-vacuity witness for the $F'(0) = -2$ branch of
`deriv_zero_eq_neg_two_or_eventuallyEq_zero_of_analyticAt`: the rational involution solution
$G(x) = -(x^2 + 2x) / (x + 1)$ (associated with $\varphi(x) = -x / (x + 1)$) is real analytic at
$0$, vanishes at $0$, solves $G(x + G(x)) = -G(x)$ near $0$, and has $G'(0) = -2$. -/
theorem witness_analyticAt_neg_two_branch :
    let G : ℝ → ℝ := fun x ↦ -(x ^ 2 + 2 * x) / (x + 1)
    AnalyticAt ℝ G 0 ∧ G 0 = 0 ∧
      (∀ᶠ x in nhds (0 : ℝ), G (x + G x) = -G x) ∧
      deriv G 0 = -2 := by
  intro G
  have hAna : AnalyticAt ℝ G 0 :=
    (((analyticAt_id.pow 2).add (analyticAt_const.mul analyticAt_id)).neg).div
      (analyticAt_id.add analyticAt_const) (by norm_num)
  have hEq : ∀ᶠ x in nhds (0 : ℝ), G (x + G x) = -G x := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
    have harg : x + G x = -x / (x + 1) := by dsimp only [G]; field_simp [hx1]; ring
    have harg1 : -x / (x + 1) + 1 = 1 / (x + 1) := by field_simp [hx1]; ring
    rw [harg]
    dsimp only [G]
    rw [harg1]
    field_simp [hx1]
    ring
  have hHasDeriv : HasDerivAt G (-2) 0 := by
    have hnum : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 + 2 * x)) (-2) 0 :=
      (((hasDerivAt_pow 2 0).add ((hasDerivAt_id 0).const_mul 2)).neg).congr_deriv (by norm_num)
    exact (hnum.div ((hasDerivAt_id 0).add_const 1) (by norm_num)).congr_deriv (by norm_num)
  exact ⟨hAna, by norm_num [G], hEq, hHasDeriv.deriv⟩

end RealAnalyticClassification

end Papers.arxiv_2205_03141
