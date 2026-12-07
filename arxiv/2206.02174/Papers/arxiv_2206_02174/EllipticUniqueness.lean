module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PDE.MovingPlanesPositivePart.AxisymLift
public import Papers.arxiv_2206_02174.EllipticUniqueness.Bootstrap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Half-Plane $BUC^{2,\alpha}$ Bootstrap and Positive Semilinear PDE Uniqueness

Elliptic regularity bootstrap on the upper half-plane $\Pi = \{x \in \mathbb{R}^2 \mid 0 < x_2\}$
and uniqueness of positive solutions to $-\Delta \psi + \psi = \lambda (\psi - W x_2)_+$ on $\Pi$
(Section 4 / `\label{sect3}`, Lemma `4.4` / `\label{lm3.4}` of Shanfa Lai, Guolin Qin, and Weicheng
Zhan, `main.tex`, `arXiv:2206.02174v2`), proved under standard Lean
axioms:

1. **Half-plane $BUC^{2,\alpha}(\overline{\Pi})$ regularity and $C_b^{2,\alpha}$ bootstrap**
   (`EllipticUniqueness.Bootstrap`, re-exported): `IsHalfPlaneBUC2Holder`,
   `isHalfPlaneBUC2Holder_of_ckHolderSpace`, `exists_ckHolderSpace_eq_besselPotentialHalfPlane`,
   `exists_ckHolderSpace_eq_lambStreamFun`, and `isHalfPlaneBUC2Holder_lambStreamFun`.
2. **Boundary-quotient decay and 4D axisymmetric lift** (`axisymQuotient4`,
   `memHolder_axisymQuotient4_of_buc2`, `tendsto_div_second_cocompact`,
   `tendsto_axisymQuotient4_cocompact`): Landau–Kolmogorov boundary-quotient decay
   $\psi(x) / x_2 \to 0$ as $\|x\| \to \infty$ in $\Pi$ and global $\alpha$-Hölder / cocompact
   decay regularity of the extended 4D axisymmetric lift $\varphi(y) = \psi(y_4, |y'|) / |y'|$.
3. **Lemma 4.4 (`lemma_4_4_positive_pde_uniqueness`)**: every positive
   $BUC^{2,\alpha}(\overline{\Pi})$ solution of $-\Delta \psi + \psi = \lambda (\psi - W x_2)_+$
   on $\Pi$ ($W > 0$, $\lambda > 1$) vanishing on $\partial \Pi$ and decaying at infinity is a
   horizontal translate $\psi(x) = \Psi_L(x + c e_1)$ of the explicit QGSW Lamb dipole stream
   function, verified jointly non-vacuous by `lambStreamFun_satisfies_lemma_4_4`.

## Main declarations

* `Papers.«arxiv-2206.02174».IsHalfPlaneBUC2Holder`,
  `Papers.«arxiv-2206.02174».isHalfPlaneBUC2Holder_iff`,
  `Papers.«arxiv-2206.02174».isHalfPlaneBUC2Holder_of_ckHolderSpace`,
  `Papers.«arxiv-2206.02174».exists_ckHolderSpace_eq_besselPotentialHalfPlane`,
  `Papers.«arxiv-2206.02174».isHalfPlaneBUC2Holder_lambStreamFun` (re-exported from
  `EllipticUniqueness.Bootstrap`).
* `Papers.«arxiv-2206.02174».axisymQuotient4`,
  `Papers.«arxiv-2206.02174».axisymQuotient4_eq_intervalIntegral`,
  `Papers.«arxiv-2206.02174».memHolder_axisymQuotient4_of_buc2`,
  `Papers.«arxiv-2206.02174».tendsto_div_second_cocompact`,
  `Papers.«arxiv-2206.02174».tendsto_axisymQuotient4_cocompact`:
  extended 4D axisymmetric quotient regularity and boundary-quotient decay at infinity.
* `Papers.«arxiv-2206.02174».lemma_4_4_positive_pde_uniqueness`,
  `Papers.«arxiv-2206.02174».lambStreamFun_satisfies_lemma_4_4`:
  Lemma `4.4` (`\label{lm3.4}`) positive semilinear PDE uniqueness up to horizontal translation
  and intended-domain non-vacuity check.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 4 / `\label{sect3}`):
  - Line 886 and Lemma `4.3` (`\label{lm3.3}`, lines 887–912):
    `IsHalfPlaneBUC2Holder`, `exists_ckHolderSpace_eq_besselPotentialHalfPlane`,
    `tendsto_div_second_cocompact`.
  - Equation `(4.4)` (`\label{3.6}`) and Lemma `4.4` (`\label{lm3.4}`, lines 914–1024):
    `axisymQuotient4`, `memHolder_axisymQuotient4_of_buc2`, `tendsto_axisymQuotient4_cocompact`,
    `lemma_4_4_positive_pde_uniqueness`, `lambStreamFun_satisfies_lemma_4_4`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set
open scoped ENNReal Laplacian NNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### 1. Extended 4D axisymmetric quotient regularity and boundary-quotient decay -/

/-- Extended 4D axisymmetric quotient lift `φ(y) = ψ(y₃, r(y)) / r(y)` for `r(y) > 0`, extended
continuously to the symmetry axis `{y | axisymRadius4 y = 0}` by the vertical boundary derivative
`∂₂ ψ(y₃, 0)`. -/
def axisymQuotient4 (ψ : E2 → ℝ) (y : E4) : ℝ :=
  if axisymRadius4 y = 0 then
    fderivWithin ℝ ψ (closure upperHalfPlane) !₂[y 3, 0] !₂[0, 1]
  else
    axisymLift4 ψ y

/-- Defining formula for `axisymQuotient4`. -/
theorem axisymQuotient4_def (ψ : E2 → ℝ) (y : E4) :
    axisymQuotient4 ψ y =
      if axisymRadius4 y = 0 then
        fderivWithin ℝ ψ (closure upperHalfPlane) !₂[y 3, 0] !₂[0, 1]
      else
        axisymLift4 ψ y := by rfl

private lemma norm_vertUnit : ‖(!₂[0, 1] : E2)‖ = 1 := by
  have hsq : ‖(!₂[0, 1] : E2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (0 : ℝ) ^ 2 + 1 ^ 2 = 1
    norm_num
  nlinarith [norm_nonneg (!₂[0, 1] : E2)]

private lemma continuous_vertSlice (x₁ r : ℝ) :
    Continuous (fun s : ℝ ↦ (!₂[x₁, s * r] : E2)) := by
  have heq : (fun s : ℝ ↦ (!₂[x₁, s * r] : E2)) =
      fun s : ℝ ↦ !₂[x₁, 0] + (s * r) • (!₂[0, 1] : E2) :=
    funext fun s ↦ by ext i; fin_cases i <;> simp
  rw [heq]
  exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)

private lemma mapsTo_vertSlice (x₁ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    MapsTo (fun s : ℝ ↦ (!₂[x₁, s * r] : E2)) (Icc 0 1) (closure upperHalfPlane) :=
  fun _ hs ↦ mem_closure_upperHalfPlane_iff.mpr (mul_nonneg hs.1 hr)

private lemma buc2_vert_deriv_bounds {α : ℝ≥0} {ψ : E2 → ℝ} (hψ : IsHalfPlaneBUC2Holder α ψ) :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0,
      let d₂ : E2 → ℝ := fun x ↦ fderivWithin ℝ ψ (closure upperHalfPlane) x !₂[0, 1]
      ContinuousOn d₂ (closure upperHalfPlane) ∧
      (∀ x ∈ closure upperHalfPlane, |d₂ x| ≤ M₁) ∧
      (∀ x ∈ closure upperHalfPlane, ∀ y ∈ closure upperHalfPlane,
        |d₂ x - d₂ y| ≤ M₂ * ‖x - y‖) := by
  rw [isHalfPlaneBUC2Holder_iff] at hψ
  obtain ⟨hcd2, -, -, -, hk⟩ := hψ
  obtain ⟨-, ⟨M₁, hM₁_nn, hM₁⟩, -⟩ := hk 1 (by norm_num)
  obtain ⟨-, ⟨M₂, hM₂_nn, hM₂⟩, -⟩ := hk 2 le_rfl
  set S : Set E2 := closure upperHalfPlane
  have hcd1_fd : ContDiffOn ℝ 1 (fderivWithin ℝ ψ S) S :=
    ((contDiffOn_succ_iff_fderivWithin uniqueDiffOn_closure_upperHalfPlane).mp
      (show ContDiffOn ℝ (1 + 1) ψ S from hcd2)).2.2
  let ev : (E2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (!₂[0, 1] : E2)
  let d₂ : E2 → ℝ := fun x ↦ fderivWithin ℝ ψ S x !₂[0, 1]
  have hd₂_cd1 : ContDiffOn ℝ 1 d₂ S := ev.contDiff.comp_contDiffOn hcd1_fd
  have hd₂_bdd : ∀ x ∈ S, |d₂ x| ≤ M₁ := fun x hx ↦ by
    have h1 : fderivWithin ℝ ψ S x (!₂[0, 1] : E2) =
        iteratedFDerivWithin ℝ 1 ψ S x ![(!₂[0, 1] : E2)] := by
      rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_closure_upperHalfPlane x hx)]
      rfl
    dsimp only [d₂]
    rw [h1, ← Real.norm_eq_abs]
    calc ‖iteratedFDerivWithin ℝ 1 ψ S x ![(!₂[0, 1] : E2)]‖
        ≤ ‖iteratedFDerivWithin ℝ 1 ψ S x‖ * ∏ i : Fin 1, ‖![(!₂[0, 1] : E2)] i‖ :=
          (iteratedFDerivWithin ℝ 1 ψ S x).le_opNorm _
      _ = ‖iteratedFDerivWithin ℝ 1 ψ S x‖ := by simp [norm_vertUnit]
      _ ≤ M₁ := hM₁ x hx
  have hd₂_fderiv_le : ∀ x ∈ S, ‖fderivWithin ℝ d₂ S x‖ ≤ M₂ := fun x hx ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hM₂_nn fun v ↦ ?_
    have hfd_diff : DifferentiableWithinAt ℝ (fderivWithin ℝ ψ S) S x :=
      hcd1_fd.differentiableOn one_ne_zero x hx
    have hcomp : fderivWithin ℝ d₂ S x v =
        fderivWithin ℝ (fderivWithin ℝ ψ S) S x v (!₂[0, 1] : E2) := by
      have h := (ev.hasFDerivAt.comp_hasFDerivWithinAt x hfd_diff.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_closure_upperHalfPlane x hx)
      exact congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) h
    have h2 : fderivWithin ℝ (fderivWithin ℝ ψ S) S x v (!₂[0, 1] : E2) =
        iteratedFDerivWithin ℝ 2 ψ S x ![v, (!₂[0, 1] : E2)] := by
      rw [iteratedFDerivWithin_two_apply _ uniqueDiffOn_closure_upperHalfPlane hx]
      rfl
    rw [hcomp, h2]
    calc ‖iteratedFDerivWithin ℝ 2 ψ S x ![v, (!₂[0, 1] : E2)]‖
        ≤ ‖iteratedFDerivWithin ℝ 2 ψ S x‖ * ∏ i : Fin 2, ‖![v, (!₂[0, 1] : E2)] i‖ :=
          (iteratedFDerivWithin ℝ 2 ψ S x).le_opNorm _
      _ = ‖iteratedFDerivWithin ℝ 2 ψ S x‖ * ‖v‖ := by
          rw [Fin.prod_univ_two]
          simp [norm_vertUnit]
      _ ≤ M₂ * ‖v‖ := mul_le_mul_of_nonneg_right (hM₂ x hx) (norm_nonneg v)
  refine ⟨M₁, hM₁_nn, M₂, hM₂_nn, hd₂_cd1.continuousOn, hd₂_bdd, fun x hx y hy ↦ ?_⟩
  have h := convex_upperHalfPlane.closure.norm_image_sub_le_of_norm_fderivWithin_le
    (fun z hz ↦ hd₂_cd1.differentiableOn one_ne_zero z hz) hd₂_fderiv_le hy hx
  simpa only [Real.norm_eq_abs] using h

private lemma integral_vert_deriv_eq_div {α : ℝ≥0} {ψ : E2 → ℝ}
    (hψ : IsHalfPlaneBUC2Holder α ψ) (hbdry : ∀ x : E2, x 1 = 0 → ψ x = 0)
    (x₁ : ℝ) {r : ℝ} (hr : 0 < r) :
    ψ !₂[x₁, r] / r =
      ∫ s in (0 : ℝ)..1, fderivWithin ℝ ψ (closure upperHalfPlane) !₂[x₁, s * r] !₂[0, 1] := by
  set S : Set E2 := closure upperHalfPlane
  have hcd2 : ContDiffOn ℝ 2 ψ S := (isHalfPlaneBUC2Holder_iff.mp hψ).1
  let γ : ℝ → E2 := fun s ↦ !₂[x₁, s * r]
  have hγ_mem : MapsTo γ (Icc 0 1) S := mapsTo_vertSlice x₁ hr.le
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (r • (!₂[0, 1] : E2)) s := fun s ↦ by
    have heq : γ = fun t : ℝ ↦ !₂[x₁, 0] + (t * r) • (!₂[0, 1] : E2) :=
      funext fun t ↦ by ext i; fin_cases i <;> simp [γ]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * r) r s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const r
    exact (h1.smul_const (!₂[0, 1] : E2)).const_add !₂[x₁, 0]
  have hcomp_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (ψ ∘ γ) (r * fderivWithin ℝ ψ S !₂[x₁, s * r] !₂[0, 1]) s := by
    intro s hs
    have hpos : γ s ∈ upperHalfPlane :=
      mem_upperHalfPlane_iff.mpr (mul_pos hs.1 hr)
    have hnhds : S ∈ 𝓝 (γ s) :=
      Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hpos) subset_closure
    have hf : HasFDerivAt ψ (fderivWithin ℝ ψ S (γ s)) (γ s) :=
      (hcd2.differentiableOn (by norm_num) (γ s)
        (subset_closure hpos)).hasFDerivWithinAt.hasFDerivAt hnhds
    exact (hf.comp_hasDerivAt s (hγ_deriv s)).congr_deriv (by rw [map_smul, smul_eq_mul])
  obtain ⟨_, _, _, _, hd₂_cont, _, _⟩ := buc2_vert_deriv_bounds hψ
  have hint_cont : ContinuousOn (fun s : ℝ ↦ fderivWithin ℝ ψ S !₂[x₁, s * r] !₂[0, 1])
      (Icc 0 1) :=
    hd₂_cont.comp (continuous_vertSlice x₁ r).continuousOn hγ_mem
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hcd2.continuousOn.comp (continuous_vertSlice x₁ r).continuousOn hγ_mem)
    hcomp_deriv ((hint_cont.intervalIntegrable_of_Icc zero_le_one).const_mul r)
  dsimp only [Function.comp_apply, γ] at hftc
  simp only [zero_mul, one_mul] at hftc
  rw [hbdry !₂[x₁, 0] rfl, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact (div_eq_iff hr.ne').mpr (by linarith)

/-- Integral formula for `axisymQuotient4`: for $\psi \in BUC^{2,\alpha}(\overline{\Pi})$ vanishing
on $\{x_2 = 0\}$,
$$\varphi(y) = \int_0^1 (\partial_2 \psi)(y_4, s \, r(y)) \, ds \quad \forall y \in \mathbb{R}^4.$$
-/
theorem axisymQuotient4_eq_intervalIntegral {α : ℝ≥0} {ψ : E2 → ℝ}
    (hψ : IsHalfPlaneBUC2Holder α ψ) (hbdry : ∀ x : E2, x 1 = 0 → ψ x = 0) (y : E4) :
    axisymQuotient4 ψ y =
      ∫ s in (0 : ℝ)..1,
        fderivWithin ℝ ψ (closure upperHalfPlane) !₂[y 3, s * axisymRadius4 y] !₂[0, 1] := by
  rw [axisymQuotient4_def]
  split_ifs with hr0
  · simp [hr0]
  · rw [axisymLift4_apply]
    exact integral_vert_deriv_eq_div hψ hbdry (y 3)
      (lt_of_le_of_ne (axisymRadius4_nonneg y) (Ne.symm hr0))

private lemma sq_sub_axisymRadius4_le (y y' : E4) :
    (axisymRadius4 y - axisymRadius4 y') ^ 2 ≤
      (y 0 - y' 0) ^ 2 + (y 1 - y' 1) ^ 2 + (y 2 - y' 2) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin 3) := !₂[y 0, y 1, y 2]
  let v : EuclideanSpace ℝ (Fin 3) := !₂[y' 0, y' 1, y' 2]
  have hu : ‖u‖ = axisymRadius4 y := (sq_eq_sq₀ (norm_nonneg u) (axisymRadius4_nonneg y)).mp <| by
    rw [axisymRadius4_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl
  have hv : ‖v‖ = axisymRadius4 y' := (sq_eq_sq₀ (norm_nonneg v) (axisymRadius4_nonneg y')).mp <| by
    rw [axisymRadius4_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl
  have hsq := sq_le_sq.mpr
    ((abs_norm_sub_norm_le u v).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  rw [hu, hv, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  exact hsq

/-- For $\psi \in BUC^{2,\alpha}(\overline{\Pi})$ ($\alpha \le 1$) vanishing on $\{x_2 = 0\}$,
`axisymQuotient4 ψ` is globally bounded and globally $\alpha$-Hölder on $\mathbb{R}^4$. -/
theorem memHolder_axisymQuotient4_of_buc2 {α : ℝ≥0} (hα1 : α ≤ 1) {ψ : E2 → ℝ}
    (hψ : IsHalfPlaneBUC2Holder α ψ) (hbdry : ∀ x : E2, x 1 = 0 → ψ x = 0) :
    (∃ M ≥ 0, ∀ y : E4, |axisymQuotient4 ψ y| ≤ M) ∧
      MemHolder α (axisymQuotient4 ψ) := by
  obtain ⟨M₁, hM₁_nn, M₂, hM₂_nn, hd₂_cont, hd₂_bdd, hd₂_lip⟩ := buc2_vert_deriv_bounds hψ
  let d₂ : E2 → ℝ := fun x ↦ fderivWithin ℝ ψ (closure upperHalfPlane) x !₂[0, 1]
  have hbdd : ∀ y : E4, |axisymQuotient4 ψ y| ≤ M₁ := fun y ↦ by
    rw [axisymQuotient4_eq_intervalIntegral hψ hbdry y, ← Real.norm_eq_abs]
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ‖d₂ !₂[y 3, s * axisymRadius4 y]‖ ≤ M₁ := fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact hd₂_bdd _ (mem_closure_upperHalfPlane_iff.mpr
        (mul_nonneg hs.1.le (axisymRadius4_nonneg y)))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁)
      (fun s hs ↦ hpt s (by rwa [uIoc_of_le zero_le_one] at hs))).trans_eq (by norm_num)
  have hlip : ∀ y y' : E4, |axisymQuotient4 ψ y - axisymQuotient4 ψ y'| ≤ M₂ * dist y y' := by
    intro y y'
    have hint_y : IntervalIntegrable (fun s : ℝ ↦ d₂ !₂[y 3, s * axisymRadius4 y]) volume 0 1 :=
      (hd₂_cont.comp (continuous_vertSlice (y 3) (axisymRadius4 y)).continuousOn
        (mapsTo_vertSlice (y 3) (axisymRadius4_nonneg y))).intervalIntegrable_of_Icc zero_le_one
    have hint_y' : IntervalIntegrable
        (fun s : ℝ ↦ d₂ !₂[y' 3, s * axisymRadius4 y']) volume 0 1 :=
      (hd₂_cont.comp (continuous_vertSlice (y' 3) (axisymRadius4 y')).continuousOn
        (mapsTo_vertSlice (y' 3) (axisymRadius4_nonneg y'))).intervalIntegrable_of_Icc zero_le_one
    rw [axisymQuotient4_eq_intervalIntegral hψ hbdry y,
      axisymQuotient4_eq_intervalIntegral hψ hbdry y',
      ← intervalIntegral.integral_sub hint_y hint_y', ← Real.norm_eq_abs, dist_eq_norm]
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1,
        ‖d₂ !₂[y 3, s * axisymRadius4 y] - d₂ !₂[y' 3, s * axisymRadius4 y']‖ ≤
          M₂ * ‖y - y'‖ := fun s hs ↦ by
      rw [Real.norm_eq_abs]
      have h1 := hd₂_lip !₂[y 3, s * axisymRadius4 y]
        (mem_closure_upperHalfPlane_iff.mpr (mul_nonneg hs.1.le (axisymRadius4_nonneg y)))
        !₂[y' 3, s * axisymRadius4 y']
        (mem_closure_upperHalfPlane_iff.mpr (mul_nonneg hs.1.le (axisymRadius4_nonneg y')))
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM₂_nn)
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [PiLp.sub_apply]
      have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have hrad := sq_sub_axisymRadius4_le y y'
      change (y 3 - y' 3) ^ 2 + (s * axisymRadius4 y - s * axisymRadius4 y') ^ 2 ≤
        (y 0 - y' 0) ^ 2 + (y 1 - y' 1) ^ 2 + (y 2 - y' 2) ^ 2 + (y 3 - y' 3) ^ 2
      have hmul : (s * axisymRadius4 y - s * axisymRadius4 y') ^ 2 ≤
          (axisymRadius4 y - axisymRadius4 y') ^ 2 := by
        rw [show s * axisymRadius4 y - s * axisymRadius4 y' =
          s * (axisymRadius4 y - axisymRadius4 y') by ring, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hs_sq
      linarith
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂ * ‖y - y'‖)
      (fun s hs ↦ hpt s (by rwa [uIoc_of_le zero_le_one] at hs))).trans_eq (by norm_num)
  exact ⟨⟨M₁, hM₁_nn, hbdd⟩,
    (holderWith_of_bdd_lipschitz hM₁_nn hM₂_nn hbdd hlip hα1).memHolder⟩

private lemma tendsto_quotientIntegral_cocompact {α : ℝ≥0} {ψ : E2 → ℝ}
    (hψ : IsHalfPlaneBUC2Holder α ψ) (hbdry : ∀ x : E2, x 1 = 0 → ψ x = 0)
    (hdecay : Tendsto ψ (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) (𝓝 0)) :
    Tendsto
      (fun x : E2 ↦ ∫ s in (0 : ℝ)..1,
        fderivWithin ℝ ψ (closure upperHalfPlane) !₂[x 0, s * x 1] !₂[0, 1])
      (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) (𝓝 0) := by
  obtain ⟨_, _, M₂, hM₂_nn, hd₂_cont, _, hd₂_lip⟩ := buc2_vert_deriv_bounds hψ
  let d₂ : E2 → ℝ := fun x ↦ fderivWithin ℝ ψ (closure upperHalfPlane) x !₂[0, 1]
  have hquot_sub : ∀ (x₁ : ℝ) {h : ℝ}, 0 < h →
      |ψ !₂[x₁, h] / h - d₂ !₂[x₁, 0]| ≤ M₂ * h := fun x₁ {h} hh ↦ by
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ d₂ !₂[x₁, s * h]) volume 0 1 :=
      (hd₂_cont.comp (continuous_vertSlice x₁ h).continuousOn
        (mapsTo_vertSlice x₁ hh.le)).intervalIntegrable_of_Icc zero_le_one
    rw [integral_vert_deriv_eq_div hψ hbdry x₁ hh]
    have hconst : d₂ !₂[x₁, 0] = ∫ _s in (0 : ℝ)..1, d₂ !₂[x₁, 0] := by simp
    conv_lhs => rw [hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    rw [← Real.norm_eq_abs]
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ‖d₂ !₂[x₁, s * h] - d₂ !₂[x₁, 0]‖ ≤ M₂ * h := fun s hs ↦ by
      rw [Real.norm_eq_abs]
      have hl := hd₂_lip !₂[x₁, s * h]
        (mem_closure_upperHalfPlane_iff.mpr (mul_nonneg hs.1.le hh.le))
        !₂[x₁, 0] (mem_closure_upperHalfPlane_iff.mpr le_rfl)
      have hn : ‖(!₂[x₁, s * h] : E2) - !₂[x₁, 0]‖ ≤ h := by
        refine le_of_sq_le_sq ?_ hh.le
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply]
        change (x₁ - x₁) ^ 2 + (s * h - 0) ^ 2 ≤ h ^ 2
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        nlinarith [sq_nonneg h]
      exact hl.trans (mul_le_mul_of_nonneg_left hn hM₂_nn)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂ * h)
      (fun s hs ↦ hpt s (by rwa [uIoc_of_le zero_le_one] at hs))).trans_eq (by norm_num)
  have hdecay_norm : ∀ δ > 0, ∃ R > 0, ∀ x ∈ closure upperHalfPlane, R ≤ ‖x‖ → |ψ x| < δ := by
    intro δ hδ
    have hev := (Metric.tendsto_nhds.mp hdecay δ hδ)
    rw [eventually_inf_principal] at hev
    obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hev
    obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : E2)
    refine ⟨max R₀ 0 + 1, by positivity, fun x hx hRx ↦ ?_⟩
    have hxK : x ∈ Kᶜ := fun hm ↦ by
      have hb := mem_closedBall_zero_iff.mp (hR₀ hm)
      linarith [le_max_left R₀ 0]
    simpa only [Real.dist_eq, sub_zero] using hK_sub hxK hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  set h₀ : ℝ := ε / (4 * (M₂ + 1))
  have hh₀_pos : 0 < h₀ := by dsimp [h₀]; positivity
  have hM₂_h₀ : M₂ * h₀ < ε / 4 := by
    dsimp [h₀]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hdecay_norm (h₀ * (ε / 4)) (by positivity)
  set δ : ℝ := ε / (2 * (M₂ + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hM₂_δ : M₂ * δ < ε / 2 := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hdecay_norm (δ * ε) (by positivity)
  set R : ℝ := R₀ + R₁ + δ + 1
  have hcocomp : {x : E2 | R ≤ ‖x‖} ∈ cocompact E2 :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)
  rw [eventually_inf_principal]
  filter_upwards [hcocomp] with x hRx hxS
  have hx1_nn : 0 ≤ x 1 := mem_closure_upperHalfPlane_iff.mp hxS
  rw [Real.dist_eq, sub_zero]
  rcases le_or_gt δ (x 1) with hr_ge | hr_lt
  · have hr_pos : 0 < x 1 := hδ_pos.trans_le hr_ge
    have hx_eq : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    rw [← integral_vert_deriv_eq_div hψ hbdry (x 0) hr_pos, hx_eq, abs_div, abs_of_pos hr_pos]
    have hψx : |ψ x| < δ * ε := hR₁ x hxS (by dsimp [R] at hRx; linarith)
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hδ_pos hr_ge).trans_lt
      ((div_lt_iff₀' hδ_pos).mpr hψx)
  · have hx0_ge : R₀ ≤ |x 0| := by
      have htri : ‖x‖ ≤ |x 0| + |x 1| := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change x 0 ^ 2 + x 1 ^ 2 ≤ (|x 0| + |x 1|) ^ 2
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]
      rw [abs_of_nonneg hx1_nn] at htri
      dsimp [R] at hRx
      linarith
    have hd₂_0 : |d₂ !₂[x 0, 0]| < ε / 2 := by
      have hnorm_xh : R₀ ≤ ‖(!₂[x 0, h₀] : E2)‖ := by
        refine hx0_ge.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        change x 0 ^ 2 ≤ x 0 ^ 2 + h₀ ^ 2
        nlinarith [sq_nonneg h₀]
      have hψ_xh : |ψ !₂[x 0, h₀]| < h₀ * (ε / 4) :=
        hR₀ !₂[x 0, h₀] (mem_closure_upperHalfPlane_iff.mpr hh₀_pos.le) hnorm_xh
      have hdiv_lt : |ψ !₂[x 0, h₀] / h₀| < ε / 4 := by
        rw [abs_div, abs_of_pos hh₀_pos]
        exact (div_lt_iff₀' hh₀_pos).mpr hψ_xh
      have hsub := hquot_sub (x 0) hh₀_pos
      have htri : |d₂ !₂[x 0, 0]| ≤ |ψ !₂[x 0, h₀] / h₀| +
          |ψ !₂[x 0, h₀] / h₀ - d₂ !₂[x 0, 0]| := by
        have h1 := abs_add_le (d₂ !₂[x 0, 0] - ψ !₂[x 0, h₀] / h₀) (ψ !₂[x 0, h₀] / h₀)
        rw [sub_add_cancel, abs_sub_comm] at h1
        linarith
      linarith
    have hint : IntervalIntegrable (fun s : ℝ ↦ d₂ !₂[x 0, s * x 1]) volume 0 1 :=
      (hd₂_cont.comp (continuous_vertSlice (x 0) (x 1)).continuousOn
        (mapsTo_vertSlice (x 0) hx1_nn)).intervalIntegrable_of_Icc zero_le_one
    have hsplit : (∫ s in (0 : ℝ)..1, d₂ !₂[x 0, s * x 1]) =
        d₂ !₂[x 0, 0] + ∫ s in (0 : ℝ)..1, (d₂ !₂[x 0, s * x 1] - d₂ !₂[x 0, 0]) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
      simp
    have hrem : |∫ s in (0 : ℝ)..1, (d₂ !₂[x 0, s * x 1] - d₂ !₂[x 0, 0])| ≤ M₂ * δ := by
      rw [← Real.norm_eq_abs]
      have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ‖d₂ !₂[x 0, s * x 1] - d₂ !₂[x 0, 0]‖ ≤ M₂ * δ := by
        intro s hs
        rw [Real.norm_eq_abs]
        have hl := hd₂_lip !₂[x 0, s * x 1]
          (mem_closure_upperHalfPlane_iff.mpr (mul_nonneg hs.1.le hx1_nn))
          !₂[x 0, 0] (mem_closure_upperHalfPlane_iff.mpr le_rfl)
        have hn : ‖(!₂[x 0, s * x 1] : E2) - !₂[x 0, 0]‖ ≤ δ := by
          refine le_of_sq_le_sq ?_ hδ_pos.le
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply]
          change (x 0 - x 0) ^ 2 + (s * x 1 - 0) ^ 2 ≤ δ ^ 2
          have hsx : s * x 1 ≤ δ := by nlinarith [hs.1, hs.2]
          have hsx_nn : 0 ≤ s * x 1 := mul_nonneg hs.1.le hx1_nn
          nlinarith
        exact hl.trans (mul_le_mul_of_nonneg_left hn hM₂_nn)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂ * δ)
        (fun s hs ↦ hpt s (by rwa [uIoc_of_le zero_le_one] at hs))).trans_eq (by norm_num)
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith)

/-- Landau–Kolmogorov boundary-quotient decay: if $\psi \in BUC^{2,\alpha}(\overline{\Pi})$
vanishes on $\{x_2 = 0\}$ and tends to $0$ as $\|x\| \to \infty$ in $\overline{\Pi}$, then
$\psi(x) / x_2 \to 0$ as $\|x\| \to \infty$ in $\Pi$. -/
theorem tendsto_div_second_cocompact {α : ℝ≥0} {ψ : E2 → ℝ}
    (hψ : IsHalfPlaneBUC2Holder α ψ)
    (hbdry : ∀ x : E2, x 1 = 0 → ψ x = 0)
    (hdecay : Tendsto ψ (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) (𝓝 0)) :
    Tendsto (fun x : E2 ↦ ψ x / x 1) (cocompact E2 ⊓ 𝓟 upperHalfPlane) (𝓝 0) := by
  have hle : cocompact E2 ⊓ 𝓟 upperHalfPlane ≤ cocompact E2 ⊓ 𝓟 (closure upperHalfPlane) :=
    inf_le_inf_left _ (principal_mono.mpr subset_closure)
  refine ((tendsto_quotientIntegral_cocompact hψ hbdry hdecay).mono_left hle).congr' ?_
  rw [EventuallyEq, eventually_inf_principal]
  refine Eventually.of_forall fun x hx ↦ ?_
  have hx_eq : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  rw [← integral_vert_deriv_eq_div hψ hbdry (x 0) (mem_upperHalfPlane_iff.mp hx), hx_eq]

/-- Cocompact decay of `axisymQuotient4` on $\mathbb{R}^4$: if
$\psi \in BUC^{2,\alpha}(\overline{\Pi})$ vanishes on $\{x_2 = 0\}$ and tends to $0$ at infinity in
$\overline{\Pi}$, then `axisymQuotient4 ψ` tends to $0$ along `cocompact ℝ⁴`. -/
theorem tendsto_axisymQuotient4_cocompact {α : ℝ≥0} {ψ : E2 → ℝ}
    (hψ : IsHalfPlaneBUC2Holder α ψ)
    (hbdry : ∀ x : E2, x 1 = 0 → ψ x = 0)
    (hdecay : Tendsto ψ (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) (𝓝 0)) :
    Tendsto (axisymQuotient4 ψ) (cocompact E4) (𝓝 0) := by
  have hmap : Tendsto axisymCoords4 (cocompact E4)
      (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (Eventually.of_forall fun y ↦ ?_)⟩
    · rw [hasBasis_cocompact.tendsto_right_iff]
      intro K hK_comp
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : E2)
      filter_upwards [tendsto_norm_cocompact_atTop.eventually
        (eventually_gt_atTop (max R 0))] with y hy hm
      have hle := mem_closedBall_zero_iff.mp (hR hm)
      have hnorm : ‖axisymCoords4 y‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_four, axisymCoords4_apply_zero, axisymCoords4_apply_one, axisymRadius4_sq]
        ring
      linarith [le_max_left R 0]
    · rw [mem_closure_upperHalfPlane_iff, axisymCoords4_apply_one]; exact axisymRadius4_nonneg y
  refine ((tendsto_quotientIntegral_cocompact hψ hbdry hdecay).comp hmap).congr fun y ↦ ?_
  simp only [Function.comp_apply, axisymCoords4_apply_zero, axisymCoords4_apply_one]
  exact (axisymQuotient4_eq_intervalIntegral hψ hbdry y).symm

/-! ### 2. Lemma 4.4: uniqueness of positive half-plane PDE solutions -/

private lemma contDiffAt_axisymRadius4_of_pos {y : E4} (hy : 0 < axisymRadius4 y) :
    ContDiffAt ℝ 2 axisymRadius4 y := by
  let p3 : E4 →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ !₂[z 0, z 1, z 2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> rfl }
  have hnorm_p3 : ∀ z : E4, ‖p3 z‖ = axisymRadius4 z := fun z ↦
    (sq_eq_sq₀ (norm_nonneg _) (axisymRadius4_nonneg z)).mp <| by
      rw [axisymRadius4_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl
  have hp3_ne : p3 y ≠ 0 := by rw [← norm_pos_iff, hnorm_p3]; exact hy
  rw [show axisymRadius4 = fun z : E4 ↦ ‖p3 z‖ from funext fun z ↦ (hnorm_p3 z).symm]
  exact (contDiffAt_norm ℝ hp3_ne).comp y p3.contDiff.contDiffAt

/-- Uniqueness of positive half-plane semilinear screened-Poisson solutions up to horizontal
translation: let $0 < \alpha < 1$, $W > 0$, $\lambda > 1$, and let
$\psi \in BUC^{2,\alpha}(\overline{\Pi})$ be a positive solution of
$$-\Delta \psi + \psi = \lambda (\psi - W x_2)_+ \quad \text{in } \Pi, \qquad
  \psi = 0 \quad \text{on } \partial \Pi, \qquad
  \psi(x) \to 0 \quad \text{as } |x| \to \infty \text{ in } \overline{\Pi}.$$
Then $\psi(x) = \Psi_L(x + c e_1)$ on $\overline{\Pi}$ for some horizontal shift
$c \in \mathbb{R}$. -/
theorem lemma_4_4_positive_pde_uniqueness {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) {ψ : E2 → ℝ}
    (hψ_reg : IsHalfPlaneBUC2Holder α ψ)
    (hψ_pos : ∀ x ∈ upperHalfPlane, 0 < ψ x)
    (hψ_pde : ∀ x ∈ upperHalfPlane, -(Δ ψ x) + ψ x = lam * max (ψ x - W * x 1) 0)
    (hψ_bdry : ∀ x : E2, x 1 = 0 → ψ x = 0)
    (hψ_decay : Tendsto ψ (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) (𝓝 0)) :
    ∃ c : ℝ, ∀ x ∈ closure upperHalfPlane, ψ x = horizTranslate c (lambStreamFun lam W) x := by
  let φ : E4 → ℝ := axisymQuotient4 ψ
  obtain ⟨⟨M_φ, _, hφ_bdd⟩, hφ_holder⟩ :=
    memHolder_axisymQuotient4_of_buc2 hα1.le hψ_reg hψ_bdry
  have hφ_decay : Tendsto φ (cocompact E4) (𝓝 0) :=
    tendsto_axisymQuotient4_cocompact hψ_reg hψ_bdry hψ_decay
  have hφ_nonneg : ∀ y : E4, 0 ≤ φ y := fun y ↦ by
    dsimp only [φ]; rw [axisymQuotient4_eq_intervalIntegral hψ_reg hψ_bdry y]
    obtain ⟨_, _, M₂, _, hd₂_cont, _, hd₂_lip⟩ := buc2_vert_deriv_bounds hψ_reg
    rcases eq_or_lt_of_le (axisymRadius4_nonneg y) with hr0 | hr_pos
    · simp only [← hr0, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
      by_contra! hneg
      set d₀ : ℝ := fderivWithin ℝ ψ (closure upperHalfPlane) !₂[y 3, 0] !₂[0, 1]
      set h : ℝ := -d₀ / (2 * (M₂ + 1))
      have hh_pos : 0 < h := div_pos (neg_pos.mpr hneg) (by positivity)
      have hψ_h_pos : 0 < ψ !₂[y 3, h] / h :=
        div_pos (hψ_pos !₂[y 3, h] (mem_upperHalfPlane_iff.mpr hh_pos)) hh_pos
      rw [integral_vert_deriv_eq_div hψ_reg hψ_bdry (y 3) hh_pos] at hψ_h_pos
      have hint : IntervalIntegrable
          (fun s : ℝ ↦ fderivWithin ℝ ψ (closure upperHalfPlane) !₂[y 3, s * h] !₂[0, 1])
          volume 0 1 :=
        (hd₂_cont.comp (continuous_vertSlice (y 3) h).continuousOn
          (mapsTo_vertSlice (y 3) hh_pos.le)).intervalIntegrable_of_Icc zero_le_one
      have hle : (∫ s in (0 : ℝ)..1,
            fderivWithin ℝ ψ (closure upperHalfPlane) !₂[y 3, s * h] !₂[0, 1]) ≤
          ∫ _s in (0 : ℝ)..1, (d₀ + M₂ * h) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
          fun s hs ↦ ?_
        have hl := hd₂_lip !₂[y 3, s * h]
          (mem_closure_upperHalfPlane_iff.mpr (mul_nonneg hs.1 hh_pos.le))
          !₂[y 3, 0] (mem_closure_upperHalfPlane_iff.mpr le_rfl)
        have hn : ‖(!₂[y 3, s * h] : E2) - !₂[y 3, 0]‖ ≤ h := by
          refine le_of_sq_le_sq ?_ hh_pos.le
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply]
          change (y 3 - y 3) ^ 2 + (s * h - 0) ^ 2 ≤ h ^ 2
          have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
          nlinarith [sq_nonneg h]
        have hl' : |fderivWithin ℝ ψ (closure upperHalfPlane) !₂[y 3, s * h] !₂[0, 1] - d₀| ≤
            M₂ * h := hl.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        linarith [(abs_le.mp hl').2]
      simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hle
      have hMh : M₂ * h < -d₀ / 2 := by
        dsimp only [h]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [neg_pos.mpr hneg]
      linarith
    · rw [← integral_vert_deriv_eq_div hψ_reg hψ_bdry (y 3) hr_pos]
      exact (div_pos (hψ_pos !₂[y 3, axisymRadius4 y]
        (mem_upperHalfPlane_iff.mpr hr_pos)) hr_pos).le
  have hφ_nontriv : ∃ y : E4, 0 < φ y := by
    refine ⟨!₂[(1 : ℝ), 0, 0, 0], ?_⟩
    have hr1 : axisymRadius4 !₂[(1 : ℝ), 0, 0, 0] = 1 := by
      rw [axisymRadius4_def]; change Real.sqrt (1 ^ 2 + 0 ^ 2 + 0 ^ 2) = 1; norm_num
    dsimp only [φ]
    rw [axisymQuotient4_def, hr1, ite_eq_right_iff.mpr one_ne_zero.elim, axisymLift4_apply,
      hr1, div_one]
    exact hψ_pos !₂[0, 1] (mem_upperHalfPlane_iff.mpr zero_lt_one)
  have hφ_even : ∀ (i : Fin 3) (y : E4),
      φ (y - (2 * y i.castSucc) • EuclideanSpace.single i.castSucc 1) = φ y := fun i y ↦ by
    set y' := y - (2 * y i.castSucc) • EuclideanSpace.single i.castSucc (1 : ℝ)
    have hy3 : y' 3 = y 3 := by fin_cases i <;> simp [y', EuclideanSpace.single]
    have hrad : axisymRadius4 y' = axisymRadius4 y := by
      rw [axisymRadius4_def, axisymRadius4_def]; congr 1
      fin_cases i <;> simp [y', EuclideanSpace.single] <;> ring
    dsimp only [φ]
    rw [axisymQuotient4_def, axisymQuotient4_def, axisymLift4_apply, axisymLift4_apply, hy3, hrad]
  have hcd2_ψ : ContDiffOn ℝ 2 ψ (closure upperHalfPlane) := (isHalfPlaneBUC2Holder_iff.mp hψ_reg).1
  have hφ_c2 : ∀ y : E4, 0 < axisymRadius4 y → ContDiffAt ℝ 2 φ y := fun y hy ↦ by
    have hev : φ =ᶠ[𝓝 y] axisymLift4 ψ := by
      filter_upwards [isOpen_axisymRadius4_pos.mem_nhds hy] with z hz
      dsimp only [φ]; rw [axisymQuotient4_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz.ne']
    have hψ_at : ContDiffAt ℝ 2 ψ (axisymCoords4 y) :=
      (hcd2_ψ.mono subset_closure).contDiffAt
        (isOpen_upperHalfPlane.mem_nhds (mem_upperHalfPlane_iff.mpr hy))
    have hcoord_c2 : ContDiffAt ℝ 2 axisymCoords4 y := by
      rw [show axisymCoords4 = fun z : E4 ↦
          (EuclideanSpace.proj (3 : Fin 4) z) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (axisymRadius4 z) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from
        funext fun z ↦ by ext j; fin_cases j <;> simp [EuclideanSpace.single]]
      exact (((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contDiffAt).smul
        contDiffAt_const).add ((contDiffAt_axisymRadius4_of_pos hy).smul contDiffAt_const)
    exact ((hψ_at.comp y hcoord_c2).div
      (contDiffAt_axisymRadius4_of_pos hy) hy.ne').congr_of_eventuallyEq hev
  have hφ_pde : ∀ y : E4, 0 < axisymRadius4 y →
      -(Δ φ y) + φ y = lam * max (φ y - W) 0 := fun y hy ↦ by
    have hev : φ =ᶠ[𝓝 y] axisymLift4 ψ := by
      filter_upwards [isOpen_axisymRadius4_pos.mem_nhds hy] with z hz
      dsimp only [φ]; rw [axisymQuotient4_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz.ne']
    have hψ_at : ContDiffAt ℝ 2 ψ (axisymCoords4 y) :=
      (hcd2_ψ.mono subset_closure).contDiffAt
        (isOpen_upperHalfPlane.mem_nhds (mem_upperHalfPlane_iff.mpr hy))
    have hΔ : Δ φ y = Δ ψ (axisymCoords4 y) / axisymRadius4 y := by
      rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_axisymLift4 hy hψ_at]
    have hp := hψ_pde (axisymCoords4 y) (mem_upperHalfPlane_iff.mpr hy)
    rw [axisymCoords4_apply_one] at hp
    have hmax : max (ψ (axisymCoords4 y) - W * axisymRadius4 y) 0 / axisymRadius4 y =
        max (ψ (axisymCoords4 y) / axisymRadius4 y - W) 0 := by
      rw [div_eq_inv_mul, mul_max_of_nonneg _ _ (inv_nonneg.mpr hy.le), mul_zero]
      congr 1; field_simp [hy.ne']
    rw [hΔ, show φ y = ψ (axisymCoords4 y) / axisymRadius4 y from hev.eq_of_nhds, ← hmax]
    have hdiv := congrArg (fun t : ℝ ↦ t / axisymRadius4 y) hp
    dsimp only at hdiv; rwa [add_div, neg_div, mul_div_assoc] at hdiv
  obtain ⟨-, -, -, c₀, w_rad, a, hφ_rad, hw_c2, -, -, -, -,
      ⟨ha_pos, hwa, hw_in, hw_out⟩, hw_ode⟩ :=
    exists_shift_axisym_radial_of_lift4 hα hα1 (by linarith) hW
      hφ_nonneg hφ_nontriv ⟨M_φ, hφ_bdd⟩ hφ_holder hφ_decay hφ_even hφ_c2 hφ_pde
  let η : ℝ → ℝ := fun r ↦ r * (w_rad r - W)
  have hη_c2 : ContDiff ℝ 2 η := contDiff_id.mul (hw_c2.sub contDiff_const)
  have hw_d1 : ∀ r : ℝ, HasDerivAt w_rad (deriv w_rad r) r := fun r ↦
    (hw_c2.differentiable (by norm_num) r).hasDerivAt
  have hw_d2 : ∀ r : ℝ, HasDerivAt (deriv w_rad) (deriv (deriv w_rad) r) r := fun r ↦
    (((hw_c2.contDiffAt).derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt
  have hη_d1 : ∀ r : ℝ, HasDerivAt η (w_rad r - W + r * deriv w_rad r) r := fun r ↦
    ((hasDerivAt_id' r).mul ((hw_d1 r).sub_const W)).congr_deriv (by ring)
  have hη_d2 : ∀ r : ℝ, HasDerivAt (deriv η)
      (2 * deriv w_rad r + r * deriv (deriv w_rad) r) r := fun r ↦ by
    rw [show deriv η = fun s ↦ w_rad s - W + s * deriv w_rad s from funext fun s ↦ (hη_d1 s).deriv]
    exact (((hw_d1 r).sub_const W).add ((hasDerivAt_id' r).mul (hw_d2 r))).congr_deriv (by ring)
  have h_in : ∀ r ∈ Ioo 0 a, r ^ 2 * deriv (deriv η) r + r * deriv η r +
      ((lam - 1) * r ^ 2 - 1) * η r - W * r ^ 3 = 0 ∧ 0 < η r := fun r hr ↦ by
    have hgt : W < w_rad r := hw_in r ⟨hr.1.le, hr.2⟩
    refine ⟨?_, mul_pos hr.1 (sub_pos.mpr hgt)⟩
    rw [(hη_d2 r).deriv, (hη_d1 r).deriv]
    have hode := hw_ode r hr.1; rw [max_eq_left (sub_pos.mpr hgt).le] at hode
    have h1 : -r * deriv (deriv w_rad) r - 3 * deriv w_rad r + r * w_rad r =
        r * (lam * (w_rad r - W)) := by
      have hm := congrArg (r * ·) hode
      field_simp [hr.1.ne'] at hm; linarith
    dsimp only [η]; linear_combination -r ^ 2 * h1
  have h_out : ∀ r ∈ Ioi a, r ^ 2 * deriv (deriv η) r + r * deriv η r -
      (r ^ 2 + 1) * η r - W * r ^ 3 = 0 := fun r (hr : a < r) ↦ by
    have hr0 : 0 < r := ha_pos.trans hr
    rw [(hη_d2 r).deriv, (hη_d1 r).deriv]
    have hode := hw_ode r hr0; rw [max_eq_right (sub_neg.mpr (hw_out r hr)).le, mul_zero] at hode
    have h1 : -r * deriv (deriv w_rad) r - 3 * deriv w_rad r + r * w_rad r = 0 := by
      have hm := congrArg (r * ·) hode
      field_simp [hr0.ne'] at hm; linarith
    dsimp only [η]; linear_combination -r ^ 2 * h1
  have htend0 : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    simpa only [η, zero_mul] using
      (hη_c2.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hbdd0 : ∃ C, ∀ᶠ r in 𝓝[>] 0, |r * deriv η r| ≤ C := by
    have hcont : Continuous (fun r : ℝ ↦ |r * deriv η r|) :=
      (continuous_id.mul (funext (fun s ↦ (hη_d1 s).deriv) ▸
        ((hw_c2.continuous.sub continuous_const).add (continuous_id.mul
          (funext (fun s ↦ (hw_d1 s).deriv) ▸
            (hw_c2.of_le one_le_two).continuous_deriv le_rfl))))).abs
    refine ⟨1, ?_⟩
    filter_upwards [(hcont.continuousAt.eventually (Iio_mem_nhds (by simp : |(0 : ℝ) * _| < 1)))
      |>.filter_mono nhdsWithin_le_nhds] with r hr using hr.le
  have htend_inf : Tendsto (fun r ↦ η r + W * r) atTop (𝓝 0) := by
    have hmap : Tendsto (fun r : ℝ ↦ (!₂[c₀, r] : E2)) atTop
        (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) := by
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
      · rw [hasBasis_cocompact.tendsto_right_iff]; intro K hK_comp
        obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : E2)
        filter_upwards [eventually_gt_atTop (max R 0)] with r hr hm
        have hle := mem_closedBall_zero_iff.mp (hR hm)
        have hnorm : r ≤ ‖(!₂[c₀, r] : E2)‖ := by
          have hr_nn : 0 ≤ r := (le_max_right R 0).trans hr.le
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          change r ^ 2 ≤ c₀ ^ 2 + r ^ 2; nlinarith [sq_nonneg c₀]
        linarith [le_max_left R 0]
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        exact mem_closure_upperHalfPlane_iff.mpr hr
    refine (hψ_decay.comp hmap).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    let yr : E4 := !₂[r, 0, 0, c₀]
    have hyr_rad : axisymRadius4 yr = r := by
      rw [axisymRadius4_def]; change Real.sqrt (r ^ 2 + 0 ^ 2 + 0 ^ 2) = r
      simp [Real.sqrt_sq hr.le]
    have hyr_norm : ‖yr - !₂[(0 : ℝ), 0, 0, c₀]‖ = r :=
      (sq_eq_sq₀ (norm_nonneg _) hr.le).mp <| by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp only [yr, PiLp.sub_apply]
        change (r - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 + (c₀ - c₀) ^ 2 = r ^ 2; ring
    have hφ_yr : φ yr = ψ !₂[c₀, r] / r := by
      dsimp only [φ]
      rw [axisymQuotient4_def, hyr_rad, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hr.ne',
        axisymLift4_apply, hyr_rad]; rfl
    have hrad_yr := hφ_rad yr; rw [hyr_norm, hφ_yr] at hrad_yr
    simp only [Function.comp_apply, η]; linarith [(div_eq_iff hr.ne').mp hrad_yr]
  obtain ⟨_, hprofile⟩ := radial_ode_uniqueness_lambDipole hlam hW ha_pos
    (hη_c2.of_le one_le_two).contDiffOn hη_c2.contDiffOn hη_c2.contDiffOn
    h_in (by simp [η, hwa]) h_out htend0 hbdd0 htend_inf
  refine ⟨-c₀, fun x hx ↦ ?_⟩
  rcases (mem_closure_upperHalfPlane_iff.mp hx).eq_or_lt with hx0 | hx_pos
  · rw [hψ_bdry x hx0.symm, horizTranslate_apply,
      lambStreamFun_boundary_eq_zero lam W (by simp [← hx0])]
  · let y : E4 := !₂[x 1, 0, 0, x 0]
    have hy_rad : axisymRadius4 y = x 1 := by
      rw [axisymRadius4_def]; change Real.sqrt (x 1 ^ 2 + 0 ^ 2 + 0 ^ 2) = x 1
      simp [Real.sqrt_sq hx_pos.le]
    let z : E2 := x + (-c₀) • horizUnit
    have hz1 : z 1 = x 1 := by simp [z]
    have hz_ne : z ≠ 0 := fun hz0 ↦ by rw [hz0] at hz1; simp [← hz1] at hx_pos
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hy_norm : ‖y - !₂[(0 : ℝ), 0, 0, c₀]‖ = ‖z‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [y, z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          horizUnit_apply_zero, horizUnit_apply_one]
        change (x 1 - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 + (x 0 - c₀) ^ 2 =
          (x 0 + -c₀ * 1) ^ 2 + (x 1 + -c₀ * 0) ^ 2; ring
    have hφ_y : φ y = ψ x / x 1 := by
      dsimp only [φ]
      rw [axisymQuotient4_def, hy_rad, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx_pos.ne',
        axisymLift4_apply, hy_rad, show (!₂[y 3, x 1] : E2) = x by ext i; fin_cases i <;> rfl]
    have hrad_y := hφ_rad y; rw [hy_norm, hφ_y] at hrad_y
    have hψ_eq : ψ x = x 1 * w_rad ‖z‖ := ((div_eq_iff hx_pos.ne').mp hrad_y).trans (mul_comm _ _)
    have hprof_z : ‖z‖ * w_rad ‖z‖ = lambRadialProfile lam W ‖z‖ := by
      have hp := hprofile ‖z‖ hz_pos; dsimp only [η] at hp; linarith
    rw [horizTranslate_apply, show x + -c₀ • horizUnit = z from rfl, lambStreamFun_def,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz_ne, ← hprof_z, hz1, hψ_eq]
    field_simp [hz_pos.ne']

/-- Joint intended-domain non-vacuity check for `lemma_4_4_positive_pde_uniqueness`: for `1 < lam`,
`0 < W`, and `0 < α < 1`, `lambStreamFun lam W` satisfies all five hypotheses of
`lemma_4_4_positive_pde_uniqueness`. -/
theorem lambStreamFun_satisfies_lemma_4_4 {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    IsHalfPlaneBUC2Holder α (lambStreamFun lam W) ∧
    (∀ x ∈ upperHalfPlane, 0 < lambStreamFun lam W x) ∧
    (∀ x ∈ upperHalfPlane,
      -(Δ (lambStreamFun lam W) x) + lambStreamFun lam W x =
        lam * max (lambStreamFun lam W x - W * x 1) 0) ∧
    (∀ x : E2, x 1 = 0 → lambStreamFun lam W x = 0) ∧
    Tendsto (lambStreamFun lam W) (cocompact E2 ⊓ 𝓟 (closure upperHalfPlane)) (𝓝 0) :=
  ⟨isHalfPlaneBUC2Holder_lambStreamFun hlam hW hα hα1,
   fun _ hx ↦ lambStreamFun_pos_of_pos hlam hW (mem_upperHalfPlane_iff.mp hx),
   fun x hx ↦ (neg_laplacian_add_lambStreamFun_eq_lambVorticity hlam hW
     (mem_upperHalfPlane_iff.mp hx)).trans (lambVorticity_def lam W x),
   fun _ hx ↦ lambStreamFun_boundary_eq_zero lam W hx,
   (tendsto_lambStreamFun_cocompact hlam hW).mono_left inf_le_left⟩

end Papers.arxiv_2206_02174

end
