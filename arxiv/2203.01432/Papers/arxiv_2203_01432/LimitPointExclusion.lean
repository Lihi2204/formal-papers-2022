module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan, James A. Yorke,
   "Extinction of multiple populations and a team of Die-out Lyapunov functions",
   arXiv:2203.01432, https://arxiv.org/abs/2203.01432, DOI: https://doi.org/10.1137/22m1500253.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovLimit.FirstOrder
public import PaperLib.Analysis.ODE.LyapunovLimit.SecondOrder
public import Papers.arxiv_2203_01432.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# First- and Second-Order Lyapunov Limit-Point Exclusion

This module formalizes the limit-point exclusion propositions of Section 3 (`prop1`) and
Section 7 (`prop V double dot`) of Naghmeh Akhavan and James A. Yorke, *"Extinction of multiple
populations and a team of Die-out Lyapunov functions"* (`arXiv:2203.01432`,
*SIAM J. Appl. Dyn. Syst.* 2023), together with the one-dimensional oscillatory sine example
from Section 7:

- **First-order exclusion (`prop1`)**: if `F` is `C¹` on an open set `U ⊆ ℝ^d` and `V : ℝ^d → ℝ`
  is differentiable on `U` with `V̇(X) < 0` on `U` (without assuming `U` invariant or `V` bounded
  below or nonnegative), then no forward trajectory `X` staying in `U` for `t ≥ 0` has an
  `ω`-limit point in `U`; when `U = posOrthant d` (`d ≥ 1`) and `X` is bounded above by `β`,
  `min_i X_i(t) → 0` as `t → ∞`. The symmetric `V̇ > 0` case and direct `IsDieOutLyapunov` form
  are also provided.
- **Second-order exclusion (`prop V double dot`)**: if `U ⊆ ℝ^d` is open and simply connected,
  `F` is `C¹` on `U`, and `V` is `C²` on `U` with `V̇(X) ≠ 0 ∨ V̈(X) ≠ 0` for all `X ∈ U`, then
  no forward trajectory `X` in `U` has an `ω`-limit point in `U`, and for bounded trajectories in
  `posOrthant d` (`d ≥ 1`) one again obtains `min_i X_i(t) → 0` as `t → ∞`.
- **Oscillatory scalar example**: for `x' = f(x)` with `f : ℝ → ℝ` of class `C¹` nowhere zero,
  `V(x) = sin x` satisfies `V̇(x) = f(x) cos x` and `V̈(x) = (-f(x) sin x + f'(x) cos x) f(x)`,
  so `V̇(x) = 0` implies `V̈(x) = -sin(x) (f(x))² ≠ 0`, and every global trajectory has no limit
  points in `ℝ` and diverges monotonically to `+∞` (if `f > 0`) or `-∞` (if `f < 0`).

## Main declarations

- `Papers.arxiv_2203_01432.prop_firstOrder_no_limitPoint`
- `Papers.arxiv_2203_01432.prop_firstOrder_posOrthant_min_tendsto_zero`
- `Papers.arxiv_2203_01432.prop_firstOrder_dieOutLyapunov`
- `Papers.arxiv_2203_01432.prop_firstOrder_no_limitPoint_gt_zero`
- `Papers.arxiv_2203_01432.prop_firstOrder_posOrthant_min_tendsto_zero_gt_zero`
- `Papers.arxiv_2203_01432.prop_secondOrder_no_limitPoint`
- `Papers.arxiv_2203_01432.prop_secondOrder_posOrthant_min_tendsto_zero`
- `Papers.arxiv_2203_01432.example_oneDim_sin_secondLieDeriv_of_first_eq_zero`
- `Papers.arxiv_2203_01432.example_oneDim_sin_no_limitPoint`
- `Papers.arxiv_2203_01432.example_oneDim_sin_tendsto_atTop_or_atBot`

## Source correspondence

`main.tex` (`arXiv:2203.01432`):
- `prop1` (Section 3, `(B₁)` and `(B₂)`): `prop_firstOrder_no_limitPoint`,
  `prop_firstOrder_posOrthant_min_tendsto_zero`, `prop_firstOrder_dieOutLyapunov`,
  `prop_firstOrder_no_limitPoint_gt_zero`, `prop_firstOrder_posOrthant_min_tendsto_zero_gt_zero`.
- `prop V double dot` (Section 7, `(B'₁)` and `(B'₂)`): `prop_secondOrder_no_limitPoint`,
  `prop_secondOrder_posOrthant_min_tendsto_zero`.
- Section 7 one-dimensional `V(x) = sin x` example:
  `example_oneDim_sin_secondLieDeriv_of_first_eq_zero`,
  `example_oneDim_sin_no_limitPoint`, `example_oneDim_sin_tendsto_atTop_or_atBot`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2203_01432

/-! ### Section 3: First-Order Strict Lyapunov Limit-Point Exclusion -/

section FirstOrderExclusion

/-- First-order Lyapunov exclusion of interior `ω`-limit points (part `(B₁)`): if `F` is `C¹` on
an open set `U ⊆ ℝ^d`, `X` is a forward trajectory of `X' = F(X)` staying in `U` for all `t ≥ 0`,
and `V : ℝ^d → ℝ` is differentiable on `U` with `V̇(Y) < 0` on `U`, then `X` has no `ω`-limit point
in `U` as `t → ∞`. -/
theorem prop_firstOrder_no_limitPoint {d : ℕ} {U : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {X : ℝ → Fin d → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hX : ODE.IsForwardTrajectoryOn F U 0 X)
    (hV : DifferentiableOn ℝ V U) (hneg : ∀ Y ∈ U, ODE.orbitalDeriv V F Y < 0) :
    ∀ xStar ∈ U, ¬ MapClusterPt xStar atTop X :=
  fun _ hx ↦ ODE.not_mapClusterPt_atTop_of_orbitalDeriv_lt_zero hU hF hV hneg hX hx

/-- First-order Lyapunov exclusion on the open positive orthant (part `(B₂)`): if `d ≥ 1`, `F` is
`C¹` on `posOrthant d`, `V` is differentiable on `posOrthant d` with `V̇(Y) < 0` on `posOrthant d`,
and `X` is a forward trajectory of `X' = F(X)` in `posOrthant d` bounded above coordinatewise by
`β` for all `t ≥ 0`, then `min_i X_i(t) → 0` as `t → ∞`. -/
theorem prop_firstOrder_posOrthant_min_tendsto_zero {d : ℕ} [NeZero d]
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hF : ContDiffOn ℝ 1 F (posOrthant d))
    (hX : ODE.IsForwardTrajectoryOn F (posOrthant d) 0 X)
    (hV : DifferentiableOn ℝ V (posOrthant d))
    (hneg : ∀ Y ∈ posOrthant d, ODE.orbitalDeriv V F Y < 0)
    (hbdd : ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β) :
    Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (X t)) atTop (𝓝 0) := by
  rw [posOrthant_def] at hF hX hV hneg
  exact ODE.tendsto_inf_atTop_zero_of_orbitalDeriv_lt_zero hF hV hneg hX hbdd

/-- Direct packaging of first-order exclusion using the `IsDieOutLyapunov` predicate on
`posOrthant d`: any bounded forward trajectory in `posOrthant d` of a `C¹` vector field admitting
a die-out Lyapunov function has no `ω`-limit points in `posOrthant d` and satisfies
`min_i X_i(t) → 0` as `t → ∞`. -/
theorem prop_firstOrder_dieOutLyapunov {d : ℕ} [NeZero d]
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hF : ContDiffOn ℝ 1 F (posOrthant d))
    (hV : IsDieOutLyapunov F V)
    (hX : ODE.IsForwardTrajectoryOn F (posOrthant d) 0 X)
    (hbdd : ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β) :
    (∀ xStar ∈ posOrthant d, ¬ MapClusterPt xStar atTop X) ∧
      Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (X t)) atTop (𝓝 0) := by
  rw [isDieOutLyapunov_iff] at hV
  exact ⟨prop_firstOrder_no_limitPoint (isOpen_posOrthant d) hF hX hV.1 hV.2,
    prop_firstOrder_posOrthant_min_tendsto_zero hF hX hV.1 hV.2 hbdd⟩

/-- Symmetric first-order exclusion for strictly increasing Lyapunov observables (`V̇(Y) > 0` on
`U`). -/
theorem prop_firstOrder_no_limitPoint_gt_zero {d : ℕ} {U : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {X : ℝ → Fin d → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hX : ODE.IsForwardTrajectoryOn F U 0 X)
    (hV : DifferentiableOn ℝ V U) (hpos : ∀ Y ∈ U, 0 < ODE.orbitalDeriv V F Y) :
    ∀ xStar ∈ U, ¬ MapClusterPt xStar atTop X :=
  fun _ hx ↦ ODE.not_mapClusterPt_atTop_of_orbitalDeriv_gt_zero hU hF hV hpos hX hx

/-- Symmetric first-order positive-orthant minimum decay when `V̇(Y) > 0` on `posOrthant d`. -/
theorem prop_firstOrder_posOrthant_min_tendsto_zero_gt_zero {d : ℕ} [NeZero d]
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hF : ContDiffOn ℝ 1 F (posOrthant d))
    (hX : ODE.IsForwardTrajectoryOn F (posOrthant d) 0 X)
    (hV : DifferentiableOn ℝ V (posOrthant d))
    (hpos : ∀ Y ∈ posOrthant d, 0 < ODE.orbitalDeriv V F Y)
    (hbdd : ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β) :
    Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (X t)) atTop (𝓝 0) := by
  rw [posOrthant_def] at hF hX hV hpos
  exact ODE.tendsto_inf_atTop_zero_of_orbitalDeriv_gt_zero hF hV hpos hX hbdd

end FirstOrderExclusion

/-! ### Section 7: Second-Order Lyapunov Limit-Point Exclusion and Oscillatory Example -/

section SecondOrderExclusion

/-- Second-order Lyapunov exclusion of interior `ω`-limit points (part `(B'₁)`): if `U ⊆ ℝ^d` is
open and simply connected, `F` is `C¹` on `U`, `X` is a forward trajectory of `X' = F(X)` staying
in `U` for all `t ≥ 0`, and `V : ℝ^d → ℝ` is `C²` on `U` such that at every `Y ∈ U` either
`V̇(Y) ≠ 0` or `V̈(Y) ≠ 0`, then `X` has no `ω`-limit point in `U` as `t → ∞`. -/
theorem prop_secondOrder_no_limitPoint {d : ℕ} {U : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {X : ℝ → Fin d → ℝ}
    (hU : IsOpen U) [SimplyConnectedSpace U]
    (hF : ContDiffOn ℝ 1 F U)
    (hX : ODE.IsForwardTrajectoryOn F U 0 X)
    (hV : ContDiffOn ℝ 2 V U)
    (hnd : ∀ Y ∈ U, ODE.orbitalDeriv V F Y ≠ 0 ∨ ODE.secondOrbitalDeriv V F Y ≠ 0) :
    ∀ xStar ∈ U, ¬ MapClusterPt xStar atTop X :=
  fun _ hx ↦
    ODE.not_mapClusterPt_atTop_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero hU hF hV hnd hX hx

/-- Second-order Lyapunov exclusion on the open positive orthant (part `(B'₂)`): if `d ≥ 1`, `F` is
`C¹` on `posOrthant d`, `V` is `C²` on `posOrthant d` with `V̇(Y) ≠ 0 ∨ V̈(Y) ≠ 0` on
`posOrthant d`, and `X` is a forward trajectory of `X' = F(X)` in `posOrthant d` bounded above
coordinatewise by `β` for all `t ≥ 0`, then `min_i X_i(t) → 0` as `t → ∞`. -/
theorem prop_secondOrder_posOrthant_min_tendsto_zero {d : ℕ} [NeZero d]
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {X : ℝ → Fin d → ℝ} {β : ℝ}
    (hF : ContDiffOn ℝ 1 F (posOrthant d))
    (hX : ODE.IsForwardTrajectoryOn F (posOrthant d) 0 X)
    (hV : ContDiffOn ℝ 2 V (posOrthant d))
    (hnd : ∀ Y ∈ posOrthant d, ODE.orbitalDeriv V F Y ≠ 0 ∨ ODE.secondOrbitalDeriv V F Y ≠ 0)
    (hbdd : ∀ t ≥ 0, ∀ i : Fin d, X t i ≤ β) :
    Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (X t)) atTop (𝓝 0) := by
  rw [posOrthant_def] at hF hX hV hnd
  exact ODE.tendsto_inf_atTop_zero_of_orbitalDeriv_or_secondOrbitalDeriv_ne_zero hF hV hnd hX hbdd

/-- Oscillatory scalar observable `V(x) = sin x` along a nowhere-zero `C¹` vector field `f` on
`ℝ`: explicit first and second Lie derivatives, and the identity
`V̈(x) = -sin(x) * (f(x))² ≠ 0` whenever `V̇(x) = 0`. -/
theorem example_oneDim_sin_secondLieDeriv_of_first_eq_zero {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf : ∀ x : ℝ, f x ≠ 0) (x : ℝ) :
    ODE.orbitalDeriv Real.sin f x = f x * Real.cos x ∧
      ODE.secondOrbitalDeriv Real.sin f x =
        (-f x * Real.sin x + deriv f x * Real.cos x) * f x ∧
      (ODE.orbitalDeriv Real.sin f x = 0 →
        ODE.secondOrbitalDeriv Real.sin f x = -Real.sin x * (f x) ^ 2 ∧
          ODE.secondOrbitalDeriv Real.sin f x ≠ 0) := by
  have hdiff : DifferentiableAt ℝ f x := (hf_c1.differentiable one_ne_zero) x
  have h1 : ODE.orbitalDeriv Real.sin f x = f x * Real.cos x := ODE.orbitalDeriv_sin f x
  have h2 : ODE.secondOrbitalDeriv Real.sin f x =
      (-f x * Real.sin x + deriv f x * Real.cos x) * f x :=
    ODE.secondOrbitalDeriv_sin hdiff
  refine ⟨h1, h2, fun h0 ↦ ?_⟩
  rw [h1] at h0
  have hcos : Real.cos x = 0 := (mul_eq_zero.mp h0).resolve_left (hf x)
  have hsin_ne : Real.sin x ≠ 0 := by
    intro hsin
    have hsq := Real.sin_sq_add_cos_sq x
    rw [hsin, hcos] at hsq
    norm_num at hsq
  have hval : ODE.secondOrbitalDeriv Real.sin f x = -Real.sin x * (f x) ^ 2 := by
    rw [h2, hcos]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact mul_ne_zero (neg_ne_zero.mpr hsin_ne) (pow_ne_zero 2 (hf x))

/-- For a nowhere-zero `C¹` vector field `f : ℝ → ℝ`, no forward trajectory `X` of `x' = f(x)`
has an `ω`-limit point in `ℝ` (proved via `V(x) = sin x` and second-order exclusion). -/
theorem example_oneDim_sin_no_limitPoint {f : ℝ → ℝ} {X : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf : ∀ x : ℝ, f x ≠ 0)
    (hX : ODE.IsForwardTrajectoryOn f Set.univ 0 X) (xStar : ℝ) :
    ¬ MapClusterPt xStar atTop X :=
  ODE.not_mapClusterPt_sin_of_ne_zero hf_c1 hf hX xStar

/-- Because `X` has no `ω`-limit points in `ℝ` and `f` has constant strict sign on the connected
line `ℝ`, every forward trajectory of `x' = f(x)` diverges either to `+∞` (when `f > 0`) or to
`-∞` (when `f < 0`). -/
theorem example_oneDim_sin_tendsto_atTop_or_atBot {f : ℝ → ℝ} {X : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf : ∀ x : ℝ, f x ≠ 0)
    (hX : ODE.IsForwardTrajectoryOn f Set.univ 0 X) :
    Tendsto X atTop atTop ∨ Tendsto X atTop atBot := by
  have hno : ∀ xStar : ℝ, ¬ MapClusterPt xStar atTop X :=
    example_oneDim_sin_no_limitPoint hf_c1 hf hX
  have hf_cont : Continuous f := hf_c1.continuous
  have hsign : (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
    rcases lt_or_gt_of_ne (hf 0) with hneg | hpos
    · right
      intro x
      by_contra hge
      have hge' : 0 ≤ f x := le_of_not_gt hge
      have h0mem : (0 : ℝ) ∈ Set.Icc (f 0) (f x) := ⟨hneg.le, hge'⟩
      have hconn : IsPreconnected (Set.univ : Set ℝ) := isPreconnected_univ
      obtain ⟨y, -, hy⟩ := hconn.intermediate_value (Set.mem_univ 0) (Set.mem_univ x)
        hf_cont.continuousOn h0mem
      exact hf y hy
    · left
      intro x
      by_contra hle
      have hle' : f x ≤ 0 := le_of_not_gt hle
      have h0mem : (0 : ℝ) ∈ Set.Icc (f x) (f 0) := ⟨hle', hpos.le⟩
      have hconn : IsPreconnected (Set.univ : Set ℝ) := isPreconnected_univ
      obtain ⟨y, -, hy⟩ := hconn.intermediate_value (Set.mem_univ x) (Set.mem_univ 0)
        hf_cont.continuousOn h0mem
      exact hf y hy
  rcases hsign with hpos | hneg
  · left
    have hmono : MonotoneOn X (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hX.continuousOn
        (fun t ht ↦ (hX.hasDerivWithinAt (interior_subset ht)).mono interior_subset)
        (fun t _ ↦ (hpos (X t)).le)
    rw [tendsto_atTop_atTop]
    intro M
    by_contra hall
    push Not at hall
    have hbdd : ∀ t ≥ 0, X t ∈ Icc (X 0) M := by
      intro t ht
      refine ⟨hmono le_rfl ht ht, ?_⟩
      obtain ⟨s, hts, hsM⟩ := hall t
      exact (hmono ht (ht.trans hts) hts).trans hsM.le
    have hev : ∀ᶠ t in atTop, X t ∈ Icc (X 0) M := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hbdd t ht
    obtain ⟨xStar, -, hxcl⟩ := isCompact_Icc.exists_mapClusterPt (tendsto_principal.mpr hev)
    exact hno xStar hxcl
  · right
    have hanti : AntitoneOn X (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hX.continuousOn
        (fun t ht ↦ (hX.hasDerivWithinAt (interior_subset ht)).mono interior_subset)
        (fun t _ ↦ (hneg (X t)).le)
    rw [tendsto_atTop_atBot]
    intro M
    by_contra hall
    push Not at hall
    have hbdd : ∀ t ≥ 0, X t ∈ Icc M (X 0) := by
      intro t ht
      refine ⟨?_, hanti le_rfl ht ht⟩
      obtain ⟨s, hts, hsM⟩ := hall t
      exact hsM.le.trans (hanti ht (ht.trans hts) hts)
    have hev : ∀ᶠ t in atTop, X t ∈ Icc M (X 0) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hbdd t ht
    obtain ⟨xStar, -, hxcl⟩ := isCompact_Icc.exists_mapClusterPt (tendsto_principal.mpr hev)
    exact hno xStar hxcl

end SecondOrderExclusion

end Papers.arxiv_2203_01432
