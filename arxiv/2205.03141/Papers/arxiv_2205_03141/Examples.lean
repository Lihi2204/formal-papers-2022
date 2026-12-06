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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_03141.Involution

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples of Solutions to the Freezing Functional Equation

Formalization of Section 3 of Burdzy and Ostaszewski, *"Freezing in space-time:
A functional equation linked with a PDE system"* (`arXiv:2205.03141`), covering open-interval
extensions, real-analytic Zampieri solutions, disjoint patching, affine classification, piecewise-
constant solutions, hyperbolic solutions, and quadratic rational solutions to
$$F(x + F(x)) = -F(x),$$
with formal disproofs and sharp repairs of all three Section 3 errata.

## Main declarations

- `openIntervalInvolutionExt`, `openIntervalInvolutionExt_def`,
  `openIntervalInvolutionExt_apply_of_mem`, `openIntervalInvolutionExt_apply_of_notMem`,
  `isFreezingEqOn_openIntervalInvolutionExt_of_strictMonoOn`,
  `isFreezingEqOn_openIntervalInvolutionExt_of_strictAntiOn`,
  `exists_counterexample_example_3_1_without_continuousOn`:
  open-interval involution extensions, continuous solutions on $(x_1, x_2) \cup (y_1, y_2)$ and
  $(x_1, x_2) \cup (y_2, y_1)$, and disproof without continuity on $[x_1, x_2]$.
- `exists_counterexample_example_m29_1_without_deriv_bound`,
  `isFreezingEqOn_and_analyticAt_zampieri_Ioo`,
  `exists_nonAffine_analytic_isFreezingEqOn_Ioo`:
  disproof of the unguarded $|\psi(x)| < 1$ claim in Example 3.2, repaired real-analytic
  Zampieri solutions on $(-d, d)$ and $(a, b)$, and an explicit non-affine analytic family.
- `freezingPatch`, `freezingPatch_eq_of_mem`,
  `freezingPatch_eq_zero_of_notMem_sUnion`, `isFreezingEqOn_freezingPatch`,
  `isFreezingEq_freezingPatch`, `exists_patched_analytic_isFreezingEq_unit_intervals`:
  patching solutions on pairwise-disjoint families and a global integer-interval witness.
- `eq_zero_or_slope_eq_neg_two_of_isFreezingEqOn_affine`, `isFreezingEq_affine_iff`,
  `freezingOfInvolution_neg_eq`, `freezingShift_freezingOfInvolution_neg_eq`,
  `isFreezingEq_neg_two_mul_add`:
  affine classification on nontrivial domains and $\mathbb{R}$, plus the involution derivation.
- `piecewiseConstFreezing`, `piecewiseConstFreezing_def`,
  `piecewiseConstFreezing_apply`, `piecewiseConstFreezing_eq_of_mem_Ioc`,
  `isFreezingEq_piecewiseConstFreezing`,
  `isFreezingEq_freezingShift_piecewiseConstFreezing`,
  `isFreezingEq_freezingScale_piecewiseConstFreezing`:
  the alternating step solution $F(x) = (-1)^{\lceil x \rceil - 1}$ and its shift/scale variants.
- `hyperbolicFreezing`, `hyperbolicFreezing_def`, `hyperbolicFreezing_zero`,
  `hyperbolicFreezing_apply_ne_zero`, `freezingAssocMap_hyperbolicFreezing_apply_ne_zero`,
  `isFreezingEq_hyperbolicFreezing`, `not_isFreezingEq_hyperbolicFreezing_zero`,
  `hyperbolicFreezing_pos_properties`, `hyperbolicFreezing_neg_properties`:
  the hyperbolic family $F(x) = -(x + c / x)$, its intervals, and scaling reductions.
- `quadraticFreezing`, `quadraticFreezing_def`,
  `quadraticFreezing_apply_eq_zero`, `quadraticFreezing_apply_ne_zero`,
  `isFreezingEq_quadraticFreezing`, `quadraticFreezing_zero_eq_freezingShift`,
  `not_quadraticFreezing_pos_discriminant_eq_add_inv`,
  `not_quadraticFreezing_neg_discriminant_eq_sub_inv`,
  `quadraticFreezing_eq_of_discriminant_pos`,
  `quadraticFreezing_eq_of_discriminant_neg`:
  the quadratic rational family, degenerate affine case, errata disproofs, and repaired identities.

## Source correspondence

- `main.tex` (Section 3, lines 295–393):
  - Example 3.1 (lines 297–304): `openIntervalInvolutionExt`,
    `isFreezingEqOn_openIntervalInvolutionExt_of_strictMonoOn`,
    `isFreezingEqOn_openIntervalInvolutionExt_of_strictAntiOn`,
    `exists_counterexample_example_3_1_without_continuousOn`.
  - Example 3.2 (lines 308–319): `exists_counterexample_example_m29_1_without_deriv_bound`,
    `isFreezingEqOn_and_analyticAt_zampieri_Ioo`,
    `exists_nonAffine_analytic_isFreezingEqOn_Ioo`.
  - Example 3.3 (lines 322–325): `freezingPatch`, `isFreezingEqOn_freezingPatch`,
    `isFreezingEq_freezingPatch`, `exists_patched_analytic_isFreezingEq_unit_intervals`.
  - Example 3.4 (lines 331–338): `eq_zero_or_slope_eq_neg_two_of_isFreezingEqOn_affine`,
    `isFreezingEq_affine_iff`, `freezingOfInvolution_neg_eq`,
    `freezingShift_freezingOfInvolution_neg_eq`, `isFreezingEq_neg_two_mul_add`.
  - Example 3.5 (lines 340–347): `piecewiseConstFreezing`,
    `piecewiseConstFreezing_eq_of_mem_Ioc`, `isFreezingEq_piecewiseConstFreezing`,
    `isFreezingEq_freezingShift_piecewiseConstFreezing`,
    `isFreezingEq_freezingScale_piecewiseConstFreezing`.
  - Example 3.6 (lines 349–373): `hyperbolicFreezing`, `isFreezingEq_hyperbolicFreezing`,
    `hyperbolicFreezing_pos_properties`, `hyperbolicFreezing_neg_properties`.
  - Example 3.7 (lines 376–392): `quadraticFreezing`,
    `isFreezingEq_quadraticFreezing`, `quadraticFreezing_zero_eq_freezingShift`,
    `not_quadraticFreezing_pos_discriminant_eq_add_inv`,
    `not_quadraticFreezing_neg_discriminant_eq_sub_inv`,
    `quadraticFreezing_eq_of_discriminant_pos`,
    `quadraticFreezing_eq_of_discriminant_neg`.

## Formalization Notes

1. **Example 3.1 (lines 297–304)**: constructs the inverse extension on $(y_1, y_2) = (\varphi(x_1),
   \varphi(x_2))$ from strict monotonicity of $\varphi$ on $(x_1, x_2)$ without assuming
   continuity on $[x_1, x_2]$. Witness $x_1 = 0$, $x_2 = 1$, $\varphi(x) = x + 2$ ($x \le 0$) and
   $\varphi(x) = x + 4$ ($x > 0$) refutes $(y_1, y_2) \subseteq \varphi((x_1, x_2))$ and
   solvability of the extended map
   (`exists_counterexample_example_3_1_without_continuousOn`); adding
   `ContinuousOn φ (Set.Icc x₁ x₂)` repairs both monotone and antitone cases
   (`isFreezingEqOn_openIntervalInvolutionExt_of_strictMonoOn`,
   `isFreezingEqOn_openIntervalInvolutionExt_of_strictAntiOn`).
2. **Example 3.2 (line 311)**: writes $|\psi(x)| < 1$ on $(-d, d)$ instead of $|\psi'(x)| < 1$.
   Witness $d = 1 / 4$, $\psi(x) = \frac{1}{2}(1 - 16 x^2)$ refutes injectivity of $u + \psi(u)$
   (`exists_counterexample_example_m29_1_without_deriv_bound`); restoring $|\psi'(x)| < 1$
   repairs analyticity and solvability (`isFreezingEqOn_and_analyticAt_zampieri_Ioo`).
3. **Example 3.7 (lines 386–390)**: swaps the hyperbolic base signs for $\Delta > 0$ and
   $\Delta < 0$. Witnesses $(1, 0, -1)$ and $(1, 0, 1)$ refute the stated formulas
   (`not_quadraticFreezing_pos_discriminant_eq_add_inv`,
   `not_quadraticFreezing_neg_discriminant_eq_sub_inv`), repaired by pairing $\Delta > 0$ with
   `hyperbolicFreezing (-1)` (`quadraticFreezing_eq_of_discriminant_pos`) and $\Delta < 0$
   with `hyperbolicFreezing 1` (`quadraticFreezing_eq_of_discriminant_neg`).
-/

public section

namespace Papers.arxiv_2205_03141

open Real

section OpenIntervalExtension

/-- Extension of $\varphi \colon \mathbb{R} \to \mathbb{R}$ from $(x_1, x_2)$ by its set-theoretic
inverse `Function.invFunOn φ (Set.Ioo x₁ x₂)` outside $(x_1, x_2)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def openIntervalInvolutionExt (x₁ x₂ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo x₁ x₂ then φ x else Function.invFunOn φ (Set.Ioo x₁ x₂) x

/-- Definitional unfolding of `openIntervalInvolutionExt`. -/
theorem openIntervalInvolutionExt_def (x₁ x₂ : ℝ) (φ : ℝ → ℝ) :
    openIntervalInvolutionExt x₁ x₂ φ =
      fun x ↦ if x ∈ Set.Ioo x₁ x₂ then φ x else Function.invFunOn φ (Set.Ioo x₁ x₂) x :=
  rfl

/-- Evaluation of `openIntervalInvolutionExt` on $(x_1, x_2)$. -/
theorem openIntervalInvolutionExt_apply_of_mem {x₁ x₂ : ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo x₁ x₂) :
    openIntervalInvolutionExt x₁ x₂ φ x = φ x := by
  simp only [openIntervalInvolutionExt, hx, ↓reduceIte]

/-- Evaluation of `openIntervalInvolutionExt` outside $(x_1, x_2)$. -/
theorem openIntervalInvolutionExt_apply_of_notMem {x₁ x₂ : ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ Set.Ioo x₁ x₂) :
    openIntervalInvolutionExt x₁ x₂ φ x = Function.invFunOn φ (Set.Ioo x₁ x₂) x := by
  simp only [openIntervalInvolutionExt, hx, ↓reduceIte]

private theorem image_Ioo_of_continuousOn_strictAntiOn {x₁ x₂ : ℝ} {φ : ℝ → ℝ} (hx : x₁ ≤ x₂)
    (hCont : ContinuousOn φ (Set.Icc x₁ x₂)) (hAnti : StrictAntiOn φ (Set.Icc x₁ x₂)) :
    φ '' Set.Ioo x₁ x₂ = Set.Ioo (φ x₂) (φ x₁) := by
  have hMonoNeg : StrictMonoOn (fun t ↦ -φ t) (Set.Icc x₁ x₂) :=
    fun _ hu _ hv huv ↦ neg_lt_neg (hAnti hu hv huv)
  have himg := hCont.neg.image_Ioo_of_strictMonoOn hx hMonoNeg
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hmem : -φ t ∈ Set.Ioo (-φ x₁) (-φ x₂) := himg ▸ ⟨t, ht, rfl⟩
    exact ⟨neg_lt_neg_iff.mp hmem.2, neg_lt_neg_iff.mp hmem.1⟩
  · intro hy
    rcases (himg.symm ▸ ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ :
      -y ∈ (fun t ↦ -φ t) '' Set.Ioo x₁ x₂) with ⟨t, ht, hty⟩
    exact ⟨t, ht, neg_inj.mp hty⟩

private theorem isFreezingEqOn_openIntervalInvolutionExt_aux {x₁ x₂ y₁ y₂ : ℝ} {φ : ℝ → ℝ}
    (hCont : ContinuousOn φ (Set.Ioo x₁ x₂))
    (hMono : StrictMonoOn φ (Set.Ioo x₁ x₂) ∨ StrictAntiOn φ (Set.Ioo x₁ x₂))
    (hImg : φ '' Set.Ioo x₁ x₂ = Set.Ioo y₁ y₂)
    (hExtJ : ∀ y ∈ Set.Ioo y₁ y₂,
      openIntervalInvolutionExt x₁ x₂ φ y = Function.invFunOn φ (Set.Ioo x₁ x₂) y) :
    IsInvolutionOn (openIntervalInvolutionExt x₁ x₂ φ) (Set.Ioo x₁ x₂ ∪ Set.Ioo y₁ y₂) ∧
      ContinuousOn (freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ))
        (Set.Ioo x₁ x₂ ∪ Set.Ioo y₁ y₂) ∧
      IsFreezingEqOn (freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ))
        (Set.Ioo x₁ x₂ ∪ Set.Ioo y₁ y₂) := by
  set I : Set ℝ := Set.Ioo x₁ x₂
  set J : Set ℝ := Set.Ioo y₁ y₂
  set φExt := openIntervalInvolutionExt x₁ x₂ φ
  have hInjI : Set.InjOn φ I := hMono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have hExtI : ∀ x ∈ I, φExt x = φ x := fun _ hxI ↦ openIntervalInvolutionExt_apply_of_mem hxI
  have hIJ : Set.MapsTo φExt I J := fun x hxI ↦ by
    rw [hExtI x hxI, ← hImg]; exact ⟨x, hxI, rfl⟩
  have hJI : Set.MapsTo φExt J I := fun y hyJ ↦ by
    rw [hExtJ y hyJ]; exact Function.invFunOn_mem (show y ∈ φ '' I from hImg.symm ▸ hyJ)
  have hInv : IsInvolutionOn φExt (I ∪ J) := by
    rw [isInvolutionOn_iff]
    refine ⟨fun x hxU ↦ hxU.elim (fun hxI ↦ Or.inr (hIJ hxI)) (fun hxJ ↦ Or.inl (hJI hxJ)), ?_⟩
    rintro x (hxI | hxJ)
    · rw [hExtJ (φExt x) (hIJ hxI), hExtI x hxI]; exact hInjI.leftInvOn_invFunOn hxI
    · rw [hExtI (φExt x) (hJI hxJ), hExtJ x hxJ]
      exact Function.invFunOn_eq (show x ∈ φ '' I from hImg.symm ▸ hxJ)
  have hMonoI : StrictMonoOn φExt I ∨ StrictAntiOn φExt I := hMono.imp
    (fun hm u hu v hv huv ↦ by rw [hExtI u hu, hExtI v hv]; exact hm hu hv huv)
    (fun ha u hu v hv huv ↦ by rw [hExtI u hu, hExtI v hv]; exact ha hu hv huv)
  have hSep : (I ∩ J).Nonempty ∨ (Disjoint (closure I) J ∧ Disjoint I (closure J)) := by
    by_cases hInter : (I ∩ J).Nonempty
    · exact Or.inl hInter
    · have hDisj : Disjoint I J :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hInter)
      exact Or.inr ⟨hDisj.closure_left isOpen_Ioo, hDisj.closure_right isOpen_Ioo⟩
  obtain ⟨hContF, hSolF⟩ :=
    continuousOn_union_freezingOfInvolution_and_isFreezingEqOn Set.ordConnected_Ioo
      Set.ordConnected_Ioo hIJ hJI (hCont.congr hExtI) hMonoI hInv hSep
  exact ⟨hInv, hContF, hSolF⟩

/-- Strictly increasing open-interval involution extension: if $x_1 < x_2$, $\varphi$ is continuous
and strictly increasing on $[x_1, x_2]$, and $(x_1, x_2)$ is disjoint from
$(\varphi(x_1), \varphi(x_2))$, then extending $\varphi$ by its inverse outside $(x_1, x_2)$ gives
an involution on $(x_1, x_2) \cup (\varphi(x_1), \varphi(x_2))$, and
$F(x) = \varphi_{\mathrm{ext}}(x) - x$ is continuous and satisfies `IsFreezingEqOn` on
$(x_1, x_2) \cup (\varphi(x_1), \varphi(x_2))$. -/
theorem isFreezingEqOn_openIntervalInvolutionExt_of_strictMonoOn {x₁ x₂ : ℝ} {φ : ℝ → ℝ}
    (hx : x₁ < x₂) (hCont : ContinuousOn φ (Set.Icc x₁ x₂))
    (hMono : StrictMonoOn φ (Set.Icc x₁ x₂))
    (hDisj : Disjoint (Set.Ioo x₁ x₂) (Set.Ioo (φ x₁) (φ x₂))) :
    IsInvolutionOn (openIntervalInvolutionExt x₁ x₂ φ)
        (Set.Ioo x₁ x₂ ∪ Set.Ioo (φ x₁) (φ x₂)) ∧
      ContinuousOn (freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ))
        (Set.Ioo x₁ x₂ ∪ Set.Ioo (φ x₁) (φ x₂)) ∧
      IsFreezingEqOn (freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ))
        (Set.Ioo x₁ x₂ ∪ Set.Ioo (φ x₁) (φ x₂)) :=
  isFreezingEqOn_openIntervalInvolutionExt_aux (hCont.mono Set.Ioo_subset_Icc_self)
    (Or.inl (hMono.mono Set.Ioo_subset_Icc_self))
    (hCont.image_Ioo_of_strictMonoOn hx.le hMono)
    fun _ hyJ ↦ openIntervalInvolutionExt_apply_of_notMem (Set.disjoint_right.mp hDisj hyJ)

/-- Strictly decreasing open-interval involution extension: if $x_1 < x_2$, $\varphi$ is continuous
and strictly decreasing on $[x_1, x_2]$, and $\varphi$ agrees with its inverse on the overlap
$(x_1, x_2) \cap (\varphi(x_2), \varphi(x_1))$, then extending $\varphi$ by its inverse outside
$(x_1, x_2)$ gives an involution on $(x_1, x_2) \cup (\varphi(x_2), \varphi(x_1))$, and
$F(x) = \varphi_{\mathrm{ext}}(x) - x$ is continuous and satisfies `IsFreezingEqOn` on
$(x_1, x_2) \cup (\varphi(x_2), \varphi(x_1))$. -/
theorem isFreezingEqOn_openIntervalInvolutionExt_of_strictAntiOn {x₁ x₂ : ℝ} {φ : ℝ → ℝ}
    (hx : x₁ < x₂) (hCont : ContinuousOn φ (Set.Icc x₁ x₂))
    (hAnti : StrictAntiOn φ (Set.Icc x₁ x₂))
    (hAgree : ∀ y ∈ Set.Ioo x₁ x₂ ∩ Set.Ioo (φ x₂) (φ x₁),
      φ y = Function.invFunOn φ (Set.Ioo x₁ x₂) y) :
    IsInvolutionOn (openIntervalInvolutionExt x₁ x₂ φ)
        (Set.Ioo x₁ x₂ ∪ Set.Ioo (φ x₂) (φ x₁)) ∧
      ContinuousOn (freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ))
        (Set.Ioo x₁ x₂ ∪ Set.Ioo (φ x₂) (φ x₁)) ∧
      IsFreezingEqOn (freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ))
        (Set.Ioo x₁ x₂ ∪ Set.Ioo (φ x₂) (φ x₁)) := by
  refine isFreezingEqOn_openIntervalInvolutionExt_aux (hCont.mono Set.Ioo_subset_Icc_self)
    (Or.inr (hAnti.mono Set.Ioo_subset_Icc_self))
    (image_Ioo_of_continuousOn_strictAntiOn hx.le hCont hAnti) fun y hyJ ↦ ?_
  by_cases hyI : y ∈ Set.Ioo x₁ x₂
  · rw [openIntervalInvolutionExt_apply_of_mem hyI]; exact hAgree y ⟨hyI, hyJ⟩
  · exact openIntervalInvolutionExt_apply_of_notMem hyI

/-- Disproof of the open-interval inverse extension without continuity on $[x_1, x_2]$: for
$x_1 = 0 < 1 = x_2$ and $\varphi(x) = x + 2$ ($x \le 0$), $\varphi(x) = x + 4$ ($x > 0$), $\varphi$
is continuous on $(x_1, x_2)$, strictly increasing on $[x_1, x_2]$, and $(x_1, x_2)$ is disjoint
from $(\varphi(x_1), \varphi(x_2)) = (2, 5)$, yet $(\varphi(x_1), \varphi(x_2))$ is not contained
in $\varphi((x_1, x_2))$ ($3 \in (2, 5)$ has no preimage in $(0, 1)$) and
`freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ)` fails `IsFreezingEqOn` on
$(x_1, x_2) \cup (\varphi(x_1), \varphi(x_2))$. -/
theorem exists_counterexample_example_3_1_without_continuousOn :
    ∃ (x₁ x₂ : ℝ) (φ : ℝ → ℝ),
      x₁ < x₂ ∧
        ContinuousOn φ (Set.Ioo x₁ x₂) ∧
        StrictMonoOn φ (Set.Icc x₁ x₂) ∧
        Disjoint (Set.Ioo x₁ x₂) (Set.Ioo (φ x₁) (φ x₂)) ∧
        ¬ (Set.Ioo (φ x₁) (φ x₂) ⊆ φ '' Set.Ioo x₁ x₂) ∧
        ¬ IsFreezingEqOn (freezingOfInvolution (openIntervalInvolutionExt x₁ x₂ φ))
            (Set.Ioo x₁ x₂ ∪ Set.Ioo (φ x₁) (φ x₂)) := by
  let φ : ℝ → ℝ := fun x ↦ if x ≤ 0 then x + 2 else x + 4
  have hφ0 : φ 0 = 2 := by norm_num [φ]
  have hφ1 : φ 1 = 5 := by norm_num [φ]
  have hφ_gt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, φ x = x + 4 := fun x hx ↦ by
    simp only [φ, not_le.mpr hx.1, ↓reduceIte]
  refine ⟨0, 1, φ, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_id.add continuousOn_const).congr fun x hx ↦ hφ_gt x hx
  · intro u hu v hv huv
    have hv_pos : ¬ v ≤ 0 := not_le.mpr (lt_of_le_of_lt hu.1 huv)
    by_cases hu0 : u ≤ 0
    · simp only [φ, hu0, hv_pos, ↓reduceIte]; linarith [hu.1, hv.1]
    · simp only [φ, hu0, hv_pos, ↓reduceIte]; linarith
  · rw [hφ0, hφ1, Set.disjoint_left]
    intro x hx1 hx2; linarith [hx1.2, hx2.1]
  · rw [hφ0, hφ1]
    intro hsub
    rcases hsub (⟨by norm_num, by norm_num⟩ : (3 : ℝ) ∈ Set.Ioo 2 5) with ⟨t, ht, ht3⟩
    linarith [ht.1, hφ_gt t ht, ht3]
  · rw [hφ0, hφ1, isFreezingEqOn_freezingOfInvolution_iff]
    intro hInv
    have hnot_pre : ∀ b : ℝ, b ≤ 4 → ¬ ∃ a ∈ Set.Ioo (0 : ℝ) 1, φ a = b := by
      rintro b hb ⟨a, ha, rfl⟩
      linarith [ha.1, hφ_gt a ha]
    have hEqExt : openIntervalInvolutionExt 0 1 φ (5 / 2) = openIntervalInvolutionExt 0 1 φ 3 := by
      rw [openIntervalInvolutionExt_apply_of_notMem (fun hbI ↦ by linarith [hbI.2]),
        openIntervalInvolutionExt_apply_of_notMem (fun hbI ↦ by linarith [hbI.2]),
        Function.invFunOn_neg (hnot_pre (5 / 2) (by norm_num)),
        Function.invFunOn_neg (hnot_pre 3 (by norm_num))]
    have h52 : (5 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 5 := Or.inr ⟨by norm_num, by norm_num⟩
    have h3 : (3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 5 := Or.inr ⟨by norm_num, by norm_num⟩
    have heq : (5 / 2 : ℝ) = 3 := hInv.injOn h52 h3 hEqExt
    norm_num at heq

end OpenIntervalExtension

section AnalyticZampieriExamples

/-- Disproof of the unguarded value-bound hypothesis $|\psi(x)| < 1$ for rotated-graph involutions:
for $d = 1 / 4$ and $\psi(x) = \frac{1}{2}(1 - 16 x^2)$, $\psi$ is real-analytic on $\mathbb{R}$,
even on $[-d, d]$, satisfies $\psi(d) = 0$ and $|\psi(x)| < 1$ on $(-d, d)$, yet
$u \mapsto u + \psi(u)$ is not injective on $(-d, d)$ (taking value $1 / 2$ at $0$ and $1 / 8$). -/
theorem exists_counterexample_example_m29_1_without_deriv_bound :
    ∃ (d : ℝ) (ψ : ℝ → ℝ),
      0 < d ∧
        (∀ x : ℝ, AnalyticAt ℝ ψ x) ∧
        (∀ x ∈ Set.Icc (-d) d, ψ (-x) = ψ x) ∧
        ψ d = 0 ∧
        (∀ x ∈ Set.Ioo (-d) d, |ψ x| < 1) ∧
        ¬ Set.InjOn (fun u ↦ u + ψ u) (Set.Ioo (-d) d) := by
  let d : ℝ := 1 / 4
  let ψ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - 16 * x ^ 2)
  refine ⟨d, ψ, by norm_num [d], fun _ ↦
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))),
    fun _ _ ↦ by simp [ψ], by norm_num [d, ψ], fun x hx ↦ ?_, fun hinj ↦ ?_⟩
  · rw [abs_lt]
    have hsq_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    have hsq_lt : x ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      simpa only [sq_abs] using sq_lt_sq' (by linarith [hx.1]) hx.2
    dsimp only [ψ]; constructor <;> nlinarith
  · have h08 := hinj (by norm_num [d] : (0 : ℝ) ∈ Set.Ioo (-d) d)
      (by norm_num [d] : (1 / 8 : ℝ) ∈ Set.Ioo (-d) d) (by norm_num [ψ])
    norm_num at h08

/-- Real-analytic rotated-graph solutions on an arbitrary finite open interval $(a, b)$: for
$a < b$, $d = (b - a) / 2$, and an even profile $\psi$ continuous on $[-d, d]$, real-analytic on
$(-d, d)$, vanishing at $d$, and satisfying $|\psi'(x)| < 1$ on $(-d, d)$, the reconstructed
solution $F = \mathrm{freezingOfInvolution}(\mathrm{zampieriInvolution}(d, \psi))$ is a
real-analytic domain-invariant solution of $F(x + F(x)) = -F(x)$ on $(-d, d)$, and its shift
$F_1(x) = F(-d - a + x)$ is a real-analytic domain-invariant solution on $(a, b)$. -/
theorem isFreezingEqOn_and_analyticAt_zampieri_Ioo {a b : ℝ} {ψ : ℝ → ℝ} (hab : a < b)
    (hCont : ContinuousOn ψ (Set.Icc (-((b - a) / 2)) ((b - a) / 2)))
    (hEven : ∀ x ∈ Set.Icc (-((b - a) / 2)) ((b - a) / 2), ψ (-x) = ψ x)
    (hEnd : ψ ((b - a) / 2) = 0)
    (hAna : ∀ x ∈ Set.Ioo (-((b - a) / 2)) ((b - a) / 2), AnalyticAt ℝ ψ x)
    (hDeriv : ∀ x ∈ Set.Ioo (-((b - a) / 2)) ((b - a) / 2), |deriv ψ x| < 1) :
    let d := (b - a) / 2
    let F := freezingOfInvolution (zampieriInvolution d ψ)
    let F₁ := freezingShift (-d - a) F
    IsFreezingEqOn F (Set.Ioo (-d) d) ∧
      (∀ x ∈ Set.Ioo (-d) d, AnalyticAt ℝ F x) ∧
      IsFreezingEqOn F₁ (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, AnalyticAt ℝ F₁ x) := by
  intro d F F₁
  have hd : 0 < d := by dsimp only [d]; linarith
  have hDiff : DifferentiableOn ℝ ψ (Set.Ioo (-d) d) :=
    fun x hx ↦ (hAna x hx).differentiableAt.differentiableWithinAt
  have hMono := strictMonoOn_id_add_of_abs_deriv_lt_one hCont hDiff hDeriv
  obtain ⟨_, hAnti, hInvCc, _, _⟩ :=
    isInvolutionOn_zampieriInvolution_of_abs_deriv_lt_one hd hCont hDiff hEven hDeriv
  have hCc_eq : Set.Icc (-d + ψ d) (d + ψ d) = Set.Icc (-d) d := by rw [hEnd, add_zero, add_zero]
  rw [hCc_eq] at hAnti hInvCc
  have hφ_d : zampieriInvolution d ψ d = -d := by
    have h := zampieriInvolution_apply_add hMono (⟨by linarith, le_rfl⟩ : d ∈ Set.Icc (-d) d)
    rwa [hEnd, add_zero, add_zero] at h
  have hφ_nd : zampieriInvolution d ψ (-d) = d := by
    have hψ_nd : ψ (-d) = 0 := by rw [hEven d ⟨by linarith, le_rfl⟩, hEnd]
    have h := zampieriInvolution_apply_add hMono (⟨le_rfl, by linarith⟩ : -d ∈ Set.Icc (-d) d)
    rwa [hψ_nd, add_zero, add_zero, neg_neg] at h
  have hInvOo : IsInvolutionOn (zampieriInvolution d ψ) (Set.Ioo (-d) d) := by
    rw [isInvolutionOn_iff]
    refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ hInvCc.apply_apply (Set.Ioo_subset_Icc_self hx)⟩
    · calc -d = zampieriInvolution d ψ d := hφ_d.symm
        _ < zampieriInvolution d ψ x :=
          hAnti (Set.Ioo_subset_Icc_self hx) ⟨by linarith, le_rfl⟩ hx.2
    · calc zampieriInvolution d ψ x < zampieriInvolution d ψ (-d) :=
            hAnti ⟨le_rfl, by linarith⟩ (Set.Ioo_subset_Icc_self hx) hx.1
        _ = d := hφ_nd
  have hSolF : IsFreezingEqOn F (Set.Ioo (-d) d) :=
    isFreezingEqOn_freezingOfInvolution_iff.mpr hInvOo
  have hAnaF : ∀ x ∈ Set.Ioo (-d) d, AnalyticAt ℝ F x := fun x hx ↦ by
    have hx' : x ∈ Set.Ioo (-d + ψ d) (d + ψ d) := by rw [hEnd, add_zero, add_zero]; exact hx
    have hφAna := analyticAt_zampieriInvolution hd hEven hCont hAna hDeriv hx'
    rw [show F = fun t ↦ zampieriInvolution d ψ t - t from freezingOfInvolution_def _]
    exact hφAna.sub analyticAt_id
  have hShiftSet : {y : ℝ | y + (-d - a) ∈ Set.Ioo (-d) d} = Set.Ioo a b := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]; dsimp only [d]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨hSolF, hAnaF, hShiftSet ▸ hSolF.freezingShift (-d - a), fun x hx ↦ ?_⟩
  have hx' : -d - a + x ∈ Set.Ioo (-d) d := by
    dsimp only [d]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simpa only [F₁, freezingShift_def, Function.comp_def] using
    (hAnaF _ hx').comp (analyticAt_const.add analyticAt_id)

/-- Explicit family of non-affine real-analytic solutions on any finite open interval $(a, b)$: for
$a < b$, $d = (b - a) / 2$, and any $c > 0$ with $c (b - a) < 1$, taking
$\psi(x) = c (d^2 - x^2)$ yields a real-analytic domain-invariant solution of
$F(x + F(x)) = -F(x)$ on $(a, b)$ that does not agree with any affine function on $(a, b)$. -/
theorem exists_nonAffine_analytic_isFreezingEqOn_Ioo {a b c : ℝ} (hab : a < b)
    (hc : 0 < c) (hcb : c * (b - a) < 1) :
    let d := (b - a) / 2
    let ψ : ℝ → ℝ := fun x ↦ c * (d ^ 2 - x ^ 2)
    let F₁ := freezingShift (-d - a) (freezingOfInvolution (zampieriInvolution d ψ))
    IsFreezingEqOn F₁ (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, AnalyticAt ℝ F₁ x) ∧
      ¬ ∃ m k : ℝ, ∀ x ∈ Set.Ioo a b, F₁ x = m * x + k := by
  intro d ψ F₁
  have hd : 0 < d := by dsimp only [d]; linarith
  have hCont : ContinuousOn ψ (Set.Icc (-d) d) := by fun_prop
  have hEven : ∀ x ∈ Set.Icc (-d) d, ψ (-x) = ψ x := fun x _ ↦ by simp [ψ]
  have hEnd : ψ d = 0 := by simp [ψ]
  have hAna : ∀ x ∈ Set.Ioo (-d) d, AnalyticAt ℝ ψ x := fun x _ ↦
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))
  have hDeriv : ∀ x ∈ Set.Ioo (-d) d, |deriv ψ x| < 1 := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ d ^ 2 - t ^ 2) (0 - (2 : ℕ) * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (d ^ 2)).sub (hasDerivAt_pow 2 x)
    have hdψ : HasDerivAt ψ (-(2 * c * x)) x := by
      simpa [ψ] using (h1.const_mul c).congr_deriv (by ring)
    rw [hdψ.deriv, abs_lt]
    have hcd : 2 * c * d < 1 := by dsimp only [d]; linarith
    constructor <;> nlinarith [hx.1, hx.2]
  obtain ⟨_, _, hSolF₁, hAnaF₁⟩ :=
    isFreezingEqOn_and_analyticAt_zampieri_Ioo hab hCont hEven hEnd hAna hDeriv
  refine ⟨hSolF₁, hAnaF₁, ?_⟩
  rintro ⟨m, k, hAff⟩
  have hMono := strictMonoOn_id_add_of_abs_deriv_lt_one hCont
    (fun x hx ↦ (hAna x hx).differentiableAt.differentiableWithinAt) hDeriv
  have hEval : ∀ u ∈ Set.Ioo (-d) d,
      u + ψ u + (a + d) ∈ Set.Ioo a b ∧ F₁ (u + ψ u + (a + d)) = -2 * u := by
    intro u hu
    have hu_mem : u ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hu
    have hψ_nd : ψ (-d) = 0 := by rw [hEven d ⟨by linarith, le_rfl⟩, hEnd]
    have hlow : -d < u + ψ u := by
      simpa only [hψ_nd, add_zero] using hMono ⟨le_rfl, by linarith⟩ hu_mem hu.1
    have hhigh : u + ψ u < d := by
      simpa only [hEnd, add_zero] using hMono hu_mem ⟨by linarith, le_rfl⟩ hu.2
    refine ⟨⟨by linarith, by dsimp only [d] at hhigh ⊢; linarith⟩, ?_⟩
    dsimp only [F₁]
    rw [freezingShift_apply, show -d - a + (u + ψ u + (a + d)) = u + ψ u by ring,
      freezingOfInvolution_apply, zampieriInvolution_apply_add hMono hu_mem]
    ring
  obtain ⟨hx0, hF0⟩ := hEval 0 ⟨by linarith, hd⟩
  obtain ⟨hxP, hFP⟩ := hEval (d / 2) ⟨by linarith, by linarith⟩
  obtain ⟨hxN, hFN⟩ := hEval (-(d / 2)) ⟨by linarith, by linarith⟩
  have hEq0 : m * (0 + ψ 0 + (a + d)) + k = 0 := by linarith [hAff _ hx0, hF0]
  have hEqP : m * (d / 2 + ψ (d / 2) + (a + d)) + k = -d := by linarith [hAff _ hxP, hFP]
  have hEqN : m * (-(d / 2) + ψ (-(d / 2)) + (a + d)) + k = d := by linarith [hAff _ hxN, hFN]
  have hsum : m * (-(1 / 2) * c * d ^ 2) = 0 := by
    have hcomb : m * ((d / 2 + ψ (d / 2) + (a + d)) + (-(d / 2) + ψ (-(d / 2)) + (a + d)) -
        2 * (0 + ψ 0 + (a + d))) = 0 := by linarith
    rwa [show (d / 2 + ψ (d / 2) + (a + d)) + (-(d / 2) + ψ (-(d / 2)) + (a + d)) -
        2 * (0 + ψ 0 + (a + d)) = -(1 / 2) * c * d ^ 2 by dsimp only [ψ]; ring] at hcomb
  have hm0 : m = 0 := (mul_eq_zero.mp hsum).resolve_right (by have := sq_pos_of_pos hd; nlinarith)
  rw [hm0, zero_mul, zero_add] at hEq0 hEqP; linarith

end AnalyticZampieriExamples

section PatchingExamples

/-- Function obtained by patching a family of local functions `F_piece B` over a family
`𝒜 : Set (Set ℝ)` of domains, defaulting to `0` outside `⋃₀ 𝒜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def freezingPatch (𝒜 : Set (Set ℝ)) (F_piece : Set ℝ → ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ B ∈ 𝒜, x ∈ B then F_piece h.choose x else 0

/-- On a pairwise-disjoint family `𝒜`, `freezingPatch` agrees with `F_piece B` on every
member `B ∈ 𝒜`. -/
theorem freezingPatch_eq_of_mem {𝒜 : Set (Set ℝ)} {F_piece : Set ℝ → ℝ → ℝ}
    (hDisj : 𝒜.PairwiseDisjoint id) {B : Set ℝ} (hB : B ∈ 𝒜) {x : ℝ} (hx : x ∈ B) :
    freezingPatch 𝒜 F_piece x = F_piece B x := by
  classical
  have hex : ∃ B' ∈ 𝒜, x ∈ B' := ⟨B, hB, hx⟩
  change (if h : ∃ B' ∈ 𝒜, x ∈ B' then F_piece h.choose x else 0) = F_piece B x
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have heq : hex.choose = B := by
    by_contra hne; exact Set.disjoint_left.mp (hDisj hex.choose_spec.1 hB hne) hex.choose_spec.2 hx
  rw [heq]

/-- Outside `⋃₀ 𝒜`, `freezingPatch` vanishes identically. -/
theorem freezingPatch_eq_zero_of_notMem_sUnion {𝒜 : Set (Set ℝ)} {F_piece : Set ℝ → ℝ → ℝ}
    {x : ℝ} (hx : x ∉ ⋃₀ 𝒜) : freezingPatch 𝒜 F_piece x = 0 := by
  classical
  have hnot : ¬ ∃ B ∈ 𝒜, x ∈ B := by simpa only [Set.mem_sUnion] using hx
  change (if h : ∃ B ∈ 𝒜, x ∈ B then F_piece h.choose x else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- Patching domain-invariant solutions across a pairwise-disjoint family: if `𝒜` is
pairwise-disjoint with union `A` and each `F_piece B` satisfies `IsFreezingEqOn (F_piece B) B`,
then `freezingPatch 𝒜 F_piece` satisfies `IsFreezingEqOn` on `A`. -/
theorem isFreezingEqOn_freezingPatch {𝒜 : Set (Set ℝ)} {A : Set ℝ} {F_piece : Set ℝ → ℝ → ℝ}
    (hDisj : 𝒜.PairwiseDisjoint id) (hUnion : ⋃₀ 𝒜 = A)
    (hPieces : ∀ B ∈ 𝒜, IsFreezingEqOn (F_piece B) B) :
    IsFreezingEqOn (freezingPatch 𝒜 F_piece) A := by
  rw [isFreezingEqOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hUnion, Set.mem_sUnion] at hx ⊢
    obtain ⟨B, hB, hxB⟩ := hx
    refine ⟨B, hB, ?_⟩
    rw [freezingAssocMap_apply, freezingPatch_eq_of_mem hDisj hB hxB]
    exact (hPieces B hB).mapsTo hxB
  · rw [← hUnion, Set.mem_sUnion] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    have hyB : x + F_piece B x ∈ B := (hPieces B hB).mapsTo hxB
    rw [freezingPatch_eq_of_mem hDisj hB hxB, freezingPatch_eq_of_mem hDisj hB hyB]
    exact (hPieces B hB).solvesFreezingEqOn x hxB

/-- Global patching across a pairwise-disjoint partition of $\mathbb{R}$: if `𝒜` is
pairwise-disjoint with `⋃₀ 𝒜 = Set.univ` and each `F_piece B` satisfies `IsFreezingEqOn` on `B`,
then `freezingPatch 𝒜 F_piece` solves $F(x + F(x)) = -F(x)$ globally on $\mathbb{R}$. -/
theorem isFreezingEq_freezingPatch {𝒜 : Set (Set ℝ)} {F_piece : Set ℝ → ℝ → ℝ}
    (hDisj : 𝒜.PairwiseDisjoint id) (hUnion : ⋃₀ 𝒜 = Set.univ)
    (hPieces : ∀ B ∈ 𝒜, IsFreezingEqOn (F_piece B) B) :
    IsFreezingEq (freezingPatch 𝒜 F_piece) :=
  isFreezingEq_iff_isFreezingEqOn_univ.mpr (isFreezingEqOn_freezingPatch hDisj hUnion hPieces)

/-- Concrete global patching corollary across $\mathbb{R}$: patching non-affine real-analytic
solutions on the pairwise-disjoint open unit intervals $(n, n + 1)$ with the zero solution on the
integer singletons $\{n\}$ ($n \in \mathbb{Z}$) yields a global solution $F$ on $\mathbb{R}$ that
vanishes at every integer and is real-analytic and non-affine on every open unit interval
$(n, n + 1)$. -/
theorem exists_patched_analytic_isFreezingEq_unit_intervals :
    ∃ F : ℝ → ℝ,
      IsFreezingEq F ∧
        (∀ n : ℤ, F n = 0) ∧
        (∀ n : ℤ, ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), AnalyticAt ℝ F x) ∧
        (∀ n : ℤ, ¬ ∃ m k : ℝ, ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), F x = m * x + k) := by
  classical
  let 𝒜 : Set (Set ℝ) :=
    (Set.range fun n : ℤ ↦ Set.Ioo (n : ℝ) (n + 1)) ∪ (Set.range fun n : ℤ ↦ ({(n : ℝ)} : Set ℝ))
  let ψ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 - u ^ 2)
  let F_open : ℤ → ℝ → ℝ := fun n ↦
    freezingShift (-(1 / 2 : ℝ) - (n : ℝ)) (freezingOfInvolution (zampieriInvolution (1 / 2) ψ))
  let F_piece : Set ℝ → ℝ → ℝ := fun B ↦
    if h : ∃ n : ℤ, B = Set.Ioo (n : ℝ) (n + 1) then F_open h.choose else 0
  have hIoo_inj : Function.Injective (fun n : ℤ ↦ Set.Ioo (n : ℝ) (n + 1)) := by
    intro m n hmn; dsimp only at hmn
    have hm : (m : ℝ) + 1 / 2 ∈ Set.Ioo (n : ℝ) (n + 1) := hmn ▸ ⟨by linarith, by linarith⟩
    have h1 : n < m + 1 := by exact_mod_cast (by linarith [hm.1] : (n : ℝ) < (m : ℝ) + 1)
    have h2 : m < n + 1 := by exact_mod_cast (by linarith [hm.2] : (m : ℝ) < (n : ℝ) + 1)
    omega
  have hDisj : 𝒜.PairwiseDisjoint id := by
    rintro B₁ (⟨m, rfl⟩ | ⟨m, rfl⟩) B₂ (⟨n, rfl⟩ | ⟨n, rfl⟩) hne
    · have hmn : m ≠ n := fun h ↦ hne (by subst h; rfl)
      change Disjoint (Set.Ioo (m : ℝ) (m + 1)) (Set.Ioo (n : ℝ) (n + 1))
      rw [Set.disjoint_left]; intro x hx1 hx2
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · linarith [hx1.2, hx2.1, (by exact_mod_cast Int.add_one_le_of_lt hlt : (m : ℝ) + 1 ≤ n)]
      · linarith [hx1.1, hx2.2, (by exact_mod_cast Int.add_one_le_of_lt hgt : (n : ℝ) + 1 ≤ m)]
    · change Disjoint (Set.Ioo (m : ℝ) (m + 1)) {(n : ℝ)}
      rw [Set.disjoint_right]; rintro x rfl hx
      have : m < n := by exact_mod_cast hx.1
      have : n < m + 1 := by exact_mod_cast hx.2
      omega
    · change Disjoint {(m : ℝ)} (Set.Ioo (n : ℝ) (n + 1))
      rw [Set.disjoint_left]; rintro x rfl hx
      have : n < m := by exact_mod_cast hx.1
      have : m < n + 1 := by exact_mod_cast hx.2
      omega
    · have hmn : m ≠ n := fun h ↦ hne (by subst h; rfl)
      change Disjoint ({(m : ℝ)} : Set ℝ) {(n : ℝ)}
      rw [Set.disjoint_singleton]; exact_mod_cast hmn
  have hUnion : ⋃₀ 𝒜 = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    rw [Set.mem_sUnion]
    rcases eq_or_lt_of_le (Int.floor_le x) with heq | hlt
    · exact ⟨{(⌊x⌋ : ℝ)}, Or.inr ⟨⌊x⌋, rfl⟩, heq.symm⟩
    · exact ⟨Set.Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1), Or.inl ⟨⌊x⌋, rfl⟩, ⟨hlt, Int.lt_floor_add_one x⟩⟩
  have hOpenProp : ∀ n : ℤ,
      IsFreezingEqOn (F_open n) (Set.Ioo (n : ℝ) (n + 1)) ∧
        (∀ x ∈ Set.Ioo (n : ℝ) (n + 1), AnalyticAt ℝ (F_open n) x) ∧
        ¬ ∃ m k : ℝ, ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), F_open n x = m * x + k := by
    intro n
    have hmain := exists_nonAffine_analytic_isFreezingEqOn_Ioo (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (c := 1 / 2) (by linarith) (by norm_num) (by norm_num)
    simpa only [F_open, ψ, show (((n : ℝ) + 1) - (n : ℝ)) / 2 = (1 / 2 : ℝ) by ring] using hmain
  have hPieceOpen : ∀ n : ℤ, F_piece (Set.Ioo (n : ℝ) (n + 1)) = F_open n := fun n ↦ by
    have hex : ∃ m : ℤ, Set.Ioo (n : ℝ) (n + 1) = Set.Ioo (m : ℝ) (m + 1) := ⟨n, rfl⟩
    dsimp only [F_piece]; rw [dite_eq_left_of_eq_true (eq_true hex), hIoo_inj hex.choose_spec.symm]
  have hPieceSing : ∀ n : ℤ, F_piece {(n : ℝ)} = 0 := fun n ↦ by
    have hnot : ¬ ∃ m : ℤ, ({(n : ℝ)} : Set ℝ) = Set.Ioo (m : ℝ) (m + 1) := by
      rintro ⟨m, hm⟩
      have h1 : (m : ℝ) + 1 / 4 = n := by simpa using (hm ▸ ⟨by linarith, by linarith⟩ :
        (m : ℝ) + 1 / 4 ∈ ({(n : ℝ)} : Set ℝ))
      have h2 : (m : ℝ) + 3 / 4 = n := by simpa using (hm ▸ ⟨by linarith, by linarith⟩ :
        (m : ℝ) + 3 / 4 ∈ ({(n : ℝ)} : Set ℝ))
      linarith
    dsimp only [F_piece]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hPieces : ∀ B ∈ 𝒜, IsFreezingEqOn (F_piece B) B := by
    rintro B (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · rw [hPieceOpen n]; exact (hOpenProp n).1
    · rw [hPieceSing n, isFreezingEqOn_iff]
      exact ⟨fun x hx ↦ by simpa [Set.mem_singleton_iff] using hx, fun _ _ ↦ by simp⟩
  refine ⟨freezingPatch 𝒜 F_piece, isFreezingEq_freezingPatch hDisj hUnion hPieces,
    fun n ↦ by
      rw [freezingPatch_eq_of_mem hDisj (Or.inr ⟨n, rfl⟩) (Set.mem_singleton (n : ℝ)),
        hPieceSing n]; rfl,
    fun n x hx ↦ ((hOpenProp n).2.1 x hx).congr <| by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [freezingPatch_eq_of_mem hDisj (Or.inl ⟨n, rfl⟩) hy, hPieceOpen n],
    fun n ⟨m, k, hAff⟩ ↦ (hOpenProp n).2.2 ⟨m, k, fun x hx ↦ by
      have hEq := freezingPatch_eq_of_mem (F_piece := F_piece) hDisj (Or.inl ⟨n, rfl⟩) hx
      rw [← hPieceOpen n, ← hEq]; exact hAff x hx⟩⟩

end PatchingExamples

section AffineExamples

/-- Classification of affine domain-invariant solutions on any nontrivial domain: if $S \subseteq
\mathbb{R}$ contains at least two distinct points and $F(x) = m x + b$ satisfies
`IsFreezingEqOn F S`, then either $m = 0 \land b = 0$ or $m = -2$. -/
theorem eq_zero_or_slope_eq_neg_two_of_isFreezingEqOn_affine {m b : ℝ} {S : Set ℝ}
    (hS : S.Nontrivial) (hF : IsFreezingEqOn (fun x ↦ m * x + b) S) :
    (m = 0 ∧ b = 0) ∨ m = -2 := by
  by_cases hm : m = -2
  · exact Or.inr hm
  · left
    obtain ⟨x, hx, y, hy, hxy⟩ := hS
    have hx_eq : (m + 2) * (m * x + b) = 0 := by linarith [hF.solvesFreezingEqOn x hx]
    have hy_eq : (m + 2) * (m * y + b) = 0 := by linarith [hF.solvesFreezingEqOn y hy]
    have hm2 : m + 2 ≠ 0 := fun h ↦ hm (by linarith)
    have h1 : m * x + b = 0 := (mul_eq_zero.mp hx_eq).resolve_left hm2
    have h2 : m * y + b = 0 := (mul_eq_zero.mp hy_eq).resolve_left hm2
    have hm0 : m = 0 := (mul_eq_zero.mp (by linarith : m * (x - y) = 0)).resolve_right
      (sub_ne_zero.mpr hxy)
    subst hm0
    exact ⟨rfl, by linarith⟩

/-- Complete classification of global affine solutions: $F(x) = m x + b$ satisfies
$F(x + F(x)) = -F(x)$ for all $x \in \mathbb{R}$ if and only if $(m = 0 \land b = 0)$ or
$m = -2$. -/
theorem isFreezingEq_affine_iff (m b : ℝ) :
    IsFreezingEq (fun x ↦ m * x + b) ↔ (m = 0 ∧ b = 0) ∨ m = -2 := by
  refine ⟨fun h ↦ eq_zero_or_slope_eq_neg_two_of_isFreezingEqOn_affine
    ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, zero_ne_one⟩
    (isFreezingEq_iff_isFreezingEqOn_univ.mp h), ?_⟩
  rintro (⟨rfl, rfl⟩ | rfl) x <;> ring

/-- Reconstructing a freezing-equation solution from the reflection involution $\varphi(x) = -x$
yields $F(x) = -2 x$. -/
theorem freezingOfInvolution_neg_eq :
    freezingOfInvolution (fun x : ℝ ↦ -x) = fun x ↦ -2 * x := by
  ext x; rw [freezingOfInvolution_apply]; ring

/-- Shifting $F(x) = -2 x$ (reconstructed from $\varphi(x) = -x$) by $a \in \mathbb{R}$ yields
$F_a^+(x) = -2 (x + a)$. -/
theorem freezingShift_freezingOfInvolution_neg_eq (a : ℝ) :
    freezingShift a (freezingOfInvolution (fun x : ℝ ↦ -x)) = fun x ↦ -2 * (x + a) := by
  ext x; rw [freezingShift_apply, freezingOfInvolution_neg_eq]; ring

/-- Every affine function $F(x) = -2 (x + a)$ solves $F(x + F(x)) = -F(x)$ globally on
$\mathbb{R}$, obtained by reconstructing $x \mapsto -2 x$ from the involution $x \mapsto -x$ and
applying a shift by $a$. -/
theorem isFreezingEq_neg_two_mul_add (a : ℝ) :
    IsFreezingEq (fun x ↦ -2 * (x + a)) := by
  have hInv : IsInvolutionOn (fun x : ℝ ↦ -x) Set.univ := by
    simpa only [zero_sub] using isInvolutionOn_const_sub 0
  have hBase : IsFreezingEq (freezingOfInvolution (fun x : ℝ ↦ -x)) :=
    isFreezingEq_iff_isFreezingEqOn_univ.mpr (isFreezingEqOn_freezingOfInvolution_iff.mpr hInv)
  rw [← freezingShift_freezingOfInvolution_neg_eq a]
  exact hBase.freezingShift a

end AffineExamples

section PiecewiseConstExample

/-- Alternating piecewise-constant function $F(x) = (-1)^{\lceil x \rceil - 1}$ taking the value
$(-1)^k$ on each half-open unit interval $(k, k + 1]$ ($k \in \mathbb{Z}$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def piecewiseConstFreezing (x : ℝ) : ℝ := (-1 : ℝ) ^ (⌈x⌉ - 1)

/-- Definitional unfolding of `piecewiseConstFreezing`. -/
theorem piecewiseConstFreezing_def : piecewiseConstFreezing = fun x ↦ (-1 : ℝ) ^ (⌈x⌉ - 1) := rfl

/-- Pointwise evaluation of `piecewiseConstFreezing`. -/
@[simp, grind =]
theorem piecewiseConstFreezing_apply (x : ℝ) : piecewiseConstFreezing x = (-1 : ℝ) ^ (⌈x⌉ - 1) :=
  rfl

/-- On each half-open unit interval $(k, k + 1]$ ($k \in \mathbb{Z}$),
`piecewiseConstFreezing` takes the constant value $(-1)^k$. -/
theorem piecewiseConstFreezing_eq_of_mem_Ioc {k : ℤ} {x : ℝ} (hx : x ∈ Set.Ioc (k : ℝ) (k + 1)) :
    piecewiseConstFreezing x = (-1 : ℝ) ^ k := by
  have hceil : ⌈x⌉ = k + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
  rw [piecewiseConstFreezing_apply, hceil]; simp

/-- The piecewise-constant function $F(x) = (-1)^{\lceil x \rceil - 1}$ solves
$F(x + F(x)) = -F(x)$ globally on $\mathbb{R}$. -/
theorem isFreezingEq_piecewiseConstFreezing : IsFreezingEq piecewiseConstFreezing := by
  rw [isFreezingEq_iff]; intro x; simp only [piecewiseConstFreezing_apply]
  rcases Int.even_or_odd (⌈x⌉ - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hpow : (-1 : ℝ) ^ (⌈x⌉ - 1) = 1 := by rw [hr, ← two_mul, zpow_mul]; norm_num
    have hceil : ⌈x + 1⌉ - 1 = (⌈x⌉ - 1) + 1 := by rw [Int.ceil_add_one]; ring
    rw [hpow, hceil, zpow_add₀ (by norm_num), hpow]; norm_num
  · have hpow : (-1 : ℝ) ^ (⌈x⌉ - 1) = -1 := by
      rw [hr, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    have hceil : ⌈x + (-1 : ℝ)⌉ - 1 = (⌈x⌉ - 1) - 1 := by
      rw [show x + (-1 : ℝ) = x - 1 by ring, Int.ceil_sub_one]
    rw [hpow, hceil, zpow_sub₀ (by norm_num), hpow]; norm_num

/-- Every translate `freezingShift a piecewiseConstFreezing` ($a \in \mathbb{R}$) is a global
solution of $F(x + F(x)) = -F(x)$ on $\mathbb{R}$. -/
theorem isFreezingEq_freezingShift_piecewiseConstFreezing (a : ℝ) :
    IsFreezingEq (freezingShift a piecewiseConstFreezing) :=
  isFreezingEq_piecewiseConstFreezing.freezingShift a

/-- Every nonzero rescaling `freezingScale a piecewiseConstFreezing` ($a \neq 0$) is a global
solution of $F(x + F(x)) = -F(x)$ on $\mathbb{R}$. -/
theorem isFreezingEq_freezingScale_piecewiseConstFreezing {a : ℝ} (ha : a ≠ 0) :
    IsFreezingEq (freezingScale a piecewiseConstFreezing) :=
  isFreezingEq_piecewiseConstFreezing.freezingScale ha

end PiecewiseConstExample

section HyperbolicExample

/-- Hyperbolic family $F_c(x) = -(x + c / x)$ for $x \neq 0$, with $F_c(0) = 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hyperbolicFreezing (c x : ℝ) : ℝ := if x = 0 then 0 else -(x + c / x)

/-- Definitional unfolding of `hyperbolicFreezing`. -/
theorem hyperbolicFreezing_def (c : ℝ) :
    hyperbolicFreezing c = fun x ↦ if x = 0 then 0 else -(x + c / x) := rfl

/-- Evaluation of `hyperbolicFreezing` at $0$. -/
@[simp, grind =]
theorem hyperbolicFreezing_zero (c : ℝ) : hyperbolicFreezing c 0 = 0 := by
  simp only [hyperbolicFreezing, ↓reduceIte]

/-- Evaluation of `hyperbolicFreezing` at nonzero points. -/
theorem hyperbolicFreezing_apply_ne_zero (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    hyperbolicFreezing c x = -(x + c / x) := by
  simp only [hyperbolicFreezing, hx, ↓reduceIte]

/-- Associated map of `hyperbolicFreezing c` at nonzero points: $\varphi_c(x) = -c / x$. -/
theorem freezingAssocMap_hyperbolicFreezing_apply_ne_zero (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    freezingAssocMap (hyperbolicFreezing c) x = -(c / x) := by
  rw [freezingAssocMap_apply, hyperbolicFreezing_apply_ne_zero c hx]; ring

private theorem continuousOn_hyperbolicFreezing_of_zero_notMem (c : ℝ) {S : Set ℝ}
    (h0 : (0 : ℝ) ∉ S) : ContinuousOn (hyperbolicFreezing c) S := by
  have hne : ∀ x ∈ S, x ≠ 0 := fun x hx h ↦ h0 (h ▸ hx)
  exact ((continuousOn_id.add (continuousOn_const.div continuousOn_id hne)).neg).congr
    fun x hx ↦ hyperbolicFreezing_apply_ne_zero c (hne x hx)

private theorem hyperbolicFreezing_eq_freezingScale {c ε a : ℝ} (ha : a ≠ 0)
    (hsq : ε * (a⁻¹ * a⁻¹) = c) :
    hyperbolicFreezing c = freezingScale a (hyperbolicFreezing ε) := by
  ext x; by_cases hx : x = 0
  · subst hx; simp [freezingScale_apply]
  · rw [hyperbolicFreezing_apply_ne_zero c hx, freezingScale_apply,
      hyperbolicFreezing_apply_ne_zero ε (mul_ne_zero ha hx), ← hsq]
    field_simp

/-- For every nonzero constant $c \neq 0$, `hyperbolicFreezing c` is a global solution of
$F(x + F(x)) = -F(x)$ on $\mathbb{R}$. -/
theorem isFreezingEq_hyperbolicFreezing {c : ℝ} (hc : c ≠ 0) :
    IsFreezingEq (hyperbolicFreezing c) := by
  rw [isFreezingEq_iff]; intro x; by_cases hx : x = 0
  · subst hx; simp
  · have harg : x + hyperbolicFreezing c x = -(c / x) := by
      rw [hyperbolicFreezing_apply_ne_zero c hx]; ring
    rw [harg, hyperbolicFreezing_apply_ne_zero c (neg_ne_zero.mpr (div_ne_zero hc hx)),
      hyperbolicFreezing_apply_ne_zero c hx]
    field_simp; ring

/-- Sharpness of $c \neq 0$: for $c = 0$, `hyperbolicFreezing 0` fails to solve
$F(x + F(x)) = -F(x)$ at $x = 1$. -/
theorem not_isFreezingEq_hyperbolicFreezing_zero : ¬ IsFreezingEq (hyperbolicFreezing 0) := by
  intro h; have h1 := h 1; rw [hyperbolicFreezing_apply_ne_zero 0 one_ne_zero] at h1; norm_num at h1

/-- Positive-parameter properties of the hyperbolic family: for $c > 0$, `hyperbolicFreezing c` is
continuous and solves $F(x + F(x)) = -F(x)$ on $(0, \infty)$, its associated map sends
$(0, \infty)$ onto $(-\infty, 0)$, $(0, \infty)$ is globally maximal as a freezing continuity
interval, and `hyperbolicFreezing c` equals `freezingScale (c ^ (-(1 / 2))) (hyperbolicFreezing 1)`.
-/
theorem hyperbolicFreezing_pos_properties {c : ℝ} (hc : 0 < c) :
    ContinuousOn (hyperbolicFreezing c) (Set.Ioi 0) ∧
      SolvesFreezingEqOn (hyperbolicFreezing c) (Set.Ioi 0) ∧
      freezingAssocMap (hyperbolicFreezing c) '' Set.Ioi 0 = Set.Iio 0 ∧
      IsMaximalFreezingInterval (hyperbolicFreezing c) Set.univ (Set.Ioi 0) ∧
      hyperbolicFreezing c = freezingScale (c ^ (-(1 / 2 : ℝ))) (hyperbolicFreezing 1) := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hContIoi : ContinuousOn (hyperbolicFreezing c) (Set.Ioi 0) :=
    continuousOn_hyperbolicFreezing_of_zero_notMem c (by simp)
  have hSolIoi := (isFreezingEq_hyperbolicFreezing hc_ne).solvesFreezingEqOn (Set.Ioi 0)
  have hImg : freezingAssocMap (hyperbolicFreezing c) '' Set.Ioi 0 = Set.Iio 0 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    refine ⟨?_, fun hy ↦ ⟨-(c / y), neg_pos.mpr (div_neg_of_pos_of_neg hc hy), ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [freezingAssocMap_hyperbolicFreezing_apply_ne_zero c (ne_of_gt hx)]
      exact neg_lt_zero.mpr (div_pos hc hx)
    · rw [freezingAssocMap_hyperbolicFreezing_apply_ne_zero c
        (neg_ne_zero.mpr (div_ne_zero hc_ne (ne_of_lt hy)))]
      field_simp
  have hMax : IsMaximalFreezingInterval (hyperbolicFreezing c) Set.univ (Set.Ioi 0) := by
    refine ⟨Set.subset_univ _, Set.ordConnected_Ioi, hContIoi, hSolIoi,
      fun I' _ hI'Ord hI'Cont _ hSub ↦ Set.Subset.antisymm (fun y hy ↦ ?_) hSub⟩
    by_contra hy0
    have h0I' : (0 : ℝ) ∈ I' := hI'Ord.out hy (hSub zero_lt_one) ⟨le_of_not_gt hy0, zero_le_one⟩
    obtain ⟨δ, hδ, hspec⟩ :=
      Metric.continuousWithinAt_iff.mp ((hI'Cont 0 h0I').mono hSub) 1 zero_lt_one
    let t : ℝ := min (δ / 2) (c / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hc)
    have hdist_F := hspec ht_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    rw [hyperbolicFreezing_zero, Real.dist_eq, sub_zero,
      hyperbolicFreezing_apply_ne_zero c (ne_of_gt ht_pos), abs_neg] at hdist_F
    have hdiv_ge : 2 ≤ c / t :=
      (le_div_iff₀ ht_pos).mpr (by linarith [min_le_right (δ / 2) (c / 2)])
    rw [abs_of_pos (by linarith : 0 < t + c / t)] at hdist_F
    linarith
  have hScale :
      hyperbolicFreezing c = freezingScale (c ^ (-(1 / 2 : ℝ))) (hyperbolicFreezing 1) := by
    refine hyperbolicFreezing_eq_freezingScale (Real.rpow_pos_of_pos hc _).ne' ?_
    rw [one_mul, Real.rpow_neg hc.le, inv_inv, ← Real.rpow_add hc]; norm_num
  exact ⟨hContIoi, hSolIoi, hImg, hMax, hScale⟩

/-- Negative-parameter properties of the hyperbolic family: for $c < 0$, `hyperbolicFreezing c` is
continuous and domain-invariant on $(0, \infty)$ and on $(-\infty, 0)$, its associated map pairs
$(0, \sqrt{-c}]$ with $[\sqrt{-c}, \infty)$ and $(-\infty, -\sqrt{-c}]$ with $[-\sqrt{-c}, 0)$,
and `hyperbolicFreezing c` equals `freezingScale (|c| ^ (-(1 / 2))) (hyperbolicFreezing (-1))`. -/
theorem hyperbolicFreezing_neg_properties {c : ℝ} (hc : c < 0) :
    ContinuousOn (hyperbolicFreezing c) (Set.Ioi 0) ∧
      ContinuousOn (hyperbolicFreezing c) (Set.Iio 0) ∧
      IsFreezingEqOn (hyperbolicFreezing c) (Set.Ioi 0) ∧
      IsFreezingEqOn (hyperbolicFreezing c) (Set.Iio 0) ∧
      freezingAssocMap (hyperbolicFreezing c) '' Set.Ioc 0 (√(-c)) = Set.Ici (√(-c)) ∧
      freezingAssocMap (hyperbolicFreezing c) '' Set.Iic (-√(-c)) = Set.Ico (-√(-c)) 0 ∧
      hyperbolicFreezing c = freezingScale (|c| ^ (-(1 / 2 : ℝ))) (hyperbolicFreezing (-1)) := by
  have hc_ne : c ≠ 0 := hc.ne
  have hnc_pos : 0 < -c := neg_pos.mpr hc
  have hsq_pos : 0 < √(-c) := Real.sqrt_pos.mpr hnc_pos
  have hsq_mul : √(-c) * √(-c) = -c := Real.mul_self_sqrt hnc_pos.le
  have hContIoi : ContinuousOn (hyperbolicFreezing c) (Set.Ioi 0) :=
    continuousOn_hyperbolicFreezing_of_zero_notMem c (by simp)
  have hContIio : ContinuousOn (hyperbolicFreezing c) (Set.Iio 0) :=
    continuousOn_hyperbolicFreezing_of_zero_notMem c (by simp)
  have hSolGlobal := isFreezingEq_hyperbolicFreezing hc_ne
  have hSolIoi : IsFreezingEqOn (hyperbolicFreezing c) (Set.Ioi 0) :=
    ⟨fun x hx ↦ by
      rw [Set.mem_Ioi, freezingAssocMap_hyperbolicFreezing_apply_ne_zero c (ne_of_gt hx)]
      exact neg_pos.mpr (div_neg_of_neg_of_pos hc hx),
      hSolGlobal.solvesFreezingEqOn (Set.Ioi 0)⟩
  have hSolIio : IsFreezingEqOn (hyperbolicFreezing c) (Set.Iio 0) :=
    ⟨fun x hx ↦ by
      rw [Set.mem_Iio, freezingAssocMap_hyperbolicFreezing_apply_ne_zero c (ne_of_lt hx)]
      exact neg_lt_zero.mpr (div_pos_of_neg_of_neg hc hx),
      hSolGlobal.solvesFreezingEqOn (Set.Iio 0)⟩
  have hImgPos :
      freezingAssocMap (hyperbolicFreezing c) '' Set.Ioc 0 (√(-c)) = Set.Ici (√(-c)) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioc, Set.mem_Ici]
    constructor
    · rintro ⟨x, ⟨hx0, hxle⟩, rfl⟩
      rw [freezingAssocMap_hyperbolicFreezing_apply_ne_zero c (ne_of_gt hx0), ← neg_div]
      exact (le_div_iff₀ hx0).mpr (by nlinarith)
    · intro hy
      have hy0 : 0 < y := hsq_pos.trans_le hy
      refine ⟨-(c / y), ⟨neg_pos.mpr (div_neg_of_neg_of_pos hc hy0), ?_⟩, ?_⟩
      · rw [← neg_div]; exact (div_le_iff₀ hy0).mpr (by nlinarith)
      · rw [freezingAssocMap_hyperbolicFreezing_apply_ne_zero c
          (neg_ne_zero.mpr (div_ne_zero hc_ne (ne_of_gt hy0)))]
        field_simp
  have hImgNeg :
      freezingAssocMap (hyperbolicFreezing c) '' Set.Iic (-√(-c)) = Set.Ico (-√(-c)) 0 := by
    ext y; simp only [Set.mem_image, Set.mem_Iic, Set.mem_Ico]
    constructor
    · rintro ⟨x, hxle, rfl⟩
      have hx0 : x < 0 := hxle.trans_lt (neg_lt_zero.mpr hsq_pos)
      rw [freezingAssocMap_hyperbolicFreezing_apply_ne_zero c (ne_of_lt hx0)]
      refine ⟨?_, neg_lt_zero.mpr (div_pos_of_neg_of_neg hc hx0)⟩
      have hle_div : (-c) / (-x) ≤ √(-c) := (div_le_iff₀ (neg_pos.mpr hx0)).mpr (by nlinarith)
      have heq : -(c / x) = -((-c) / (-x)) := by field_simp
      linarith
    · rintro ⟨hyle, hy0⟩
      refine ⟨-(c / y), ?_, ?_⟩
      · have hge_div : √(-c) ≤ (-c) / (-y) := (le_div_iff₀ (neg_pos.mpr hy0)).mpr (by nlinarith)
        have heq : -(c / y) = -((-c) / (-y)) := by field_simp
        linarith
      · rw [freezingAssocMap_hyperbolicFreezing_apply_ne_zero c
          (neg_ne_zero.mpr (div_ne_zero hc_ne (ne_of_lt hy0)))]
        field_simp
  have hScale :
      hyperbolicFreezing c = freezingScale (|c| ^ (-(1 / 2 : ℝ))) (hyperbolicFreezing (-1)) := by
    have habs_pos : 0 < |c| := abs_pos.mpr hc_ne
    refine hyperbolicFreezing_eq_freezingScale (Real.rpow_pos_of_pos habs_pos _).ne' ?_
    rw [Real.rpow_neg habs_pos.le, inv_inv, neg_one_mul, ← Real.rpow_add habs_pos]
    norm_num [abs_of_neg hc]
  exact ⟨hContIoi, hContIio, hSolIoi, hSolIio, hImgPos, hImgNeg, hScale⟩

end HyperbolicExample

section QuadraticRationalExample

/-- Quadratic rational family $G(x) = -2(a x^2 + b x + c) / (2 a x + b)$ when $2 a x + b \neq 0$,
and $G(x) = 0$ when $2 a x + b = 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadraticFreezing (a b c x : ℝ) : ℝ :=
  if 2 * a * x + b = 0 then 0 else -(2 * (a * x ^ 2 + b * x + c)) / (2 * a * x + b)

/-- Definitional unfolding of `quadraticFreezing`. -/
theorem quadraticFreezing_def (a b c : ℝ) :
    quadraticFreezing a b c = fun x ↦
      if 2 * a * x + b = 0 then 0 else -(2 * (a * x ^ 2 + b * x + c)) / (2 * a * x + b) := rfl

/-- Evaluation of `quadraticFreezing` at the pole locus $2 a x + b = 0$. -/
theorem quadraticFreezing_apply_eq_zero {a b c x : ℝ} (hx : 2 * a * x + b = 0) :
    quadraticFreezing a b c x = 0 := by simp only [quadraticFreezing, hx, ↓reduceIte]

/-- Evaluation of `quadraticFreezing` away from the pole locus $2 a x + b = 0$. -/
theorem quadraticFreezing_apply_ne_zero {a b c x : ℝ} (hx : 2 * a * x + b ≠ 0) :
    quadraticFreezing a b c x = -(2 * (a * x ^ 2 + b * x + c)) / (2 * a * x + b) := by
  simp only [quadraticFreezing, hx, ↓reduceIte]

/-- Whenever the discriminant $\Delta = b^2 - 4ac$ is nonzero, `quadraticFreezing a b c` is a
global solution of $G(x + G(x)) = -G(x)$ on $\mathbb{R}$. -/
theorem isFreezingEq_quadraticFreezing {a b c : ℝ} (hΔ : b ^ 2 - 4 * a * c ≠ 0) :
    IsFreezingEq (quadraticFreezing a b c) := by
  rw [isFreezingEq_iff]; intro x; by_cases hx : 2 * a * x + b = 0
  · rw [quadraticFreezing_apply_eq_zero hx, add_zero, quadraticFreezing_apply_eq_zero hx, neg_zero]
  · have hGx := quadraticFreezing_apply_ne_zero (c := c) hx
    have hden_eq :
        2 * a * (x + quadraticFreezing a b c x) + b = (b ^ 2 - 4 * a * c) / (2 * a * x + b) := by
      rw [hGx]; field_simp; ring
    have hnum_eq :
        -(2 * (a * (x + quadraticFreezing a b c x) ^ 2 + b * (x + quadraticFreezing a b c x) + c)) =
          (2 * (a * x ^ 2 + b * x + c)) * (b ^ 2 - 4 * a * c) / (2 * a * x + b) ^ 2 := by
      rw [hGx]; field_simp; ring
    rw [quadraticFreezing_apply_ne_zero (hden_eq ▸ div_ne_zero hΔ hx), hnum_eq, hden_eq, hGx]
    have hΔ' : b ^ 2 - a * c * 4 ≠ 0 := by convert hΔ using 1; ring
    field_simp

/-- Degenerate linear case $a = 0$, $b \neq 0$: `quadraticFreezing 0 b c` agrees with the
shifted affine solution `freezingShift (c / b) (fun x ↦ -2 * x)`. -/
theorem quadraticFreezing_zero_eq_freezingShift {b c : ℝ} (hb : b ≠ 0) :
    quadraticFreezing 0 b c = freezingShift (c / b) (fun x ↦ -2 * x) := by
  ext x
  have hden : 2 * (0 : ℝ) * x + b ≠ 0 := by simpa using hb
  rw [quadraticFreezing_apply_ne_zero hden, freezingShift_apply]; field_simp; ring

/-- Disproof of the source's positive-discriminant sign pairing: for $a = 1$, $b = 0$, $c = -1$
(with $\Delta = 4 > 0$, $b / (2a) = 0$, and $|4a^2 / \Delta|^{1/2} = 1$),
`quadraticFreezing 1 0 (-1) 1 = 0`, while `freezingShift 0 (freezingScale 1 (hyperbolicFreezing 1))
1 = -2`. -/
theorem not_quadraticFreezing_pos_discriminant_eq_add_inv :
    quadraticFreezing 1 0 (-1) 1 ≠
      freezingShift 0 (freezingScale 1 (hyperbolicFreezing 1)) 1 := by
  rw [quadraticFreezing_apply_ne_zero (by norm_num), freezingShift_apply, freezingScale_apply]
  simp only [zero_add, one_mul]; rw [hyperbolicFreezing_apply_ne_zero 1 one_ne_zero]; norm_num

/-- Disproof of the source's negative-discriminant sign pairing: for $a = 1$, $b = 0$, $c = 1$
(with $\Delta = -4 < 0$, $b / (2a) = 0$, and $|4a^2 / \Delta|^{1/2} = 1$),
`quadraticFreezing 1 0 1 1 = -2`, while `freezingShift 0 (freezingScale 1
(hyperbolicFreezing (-1))) 1 = 0`. -/
theorem not_quadraticFreezing_neg_discriminant_eq_sub_inv :
    quadraticFreezing 1 0 1 1 ≠
      freezingShift 0 (freezingScale 1 (hyperbolicFreezing (-1))) 1 := by
  rw [quadraticFreezing_apply_ne_zero (by norm_num), freezingShift_apply, freezingScale_apply]
  simp only [zero_add, one_mul]; rw [hyperbolicFreezing_apply_ne_zero (-1) one_ne_zero]; norm_num

private theorem quadraticFreezing_eq_freezingShift_freezingScale {a b c d ε : ℝ}
    (ha : a ≠ 0) (hd : d ≠ 0) (hsign : ε * (d ^ 2)⁻¹ = -(b ^ 2 - 4 * a * c) / (4 * a ^ 2)) :
    quadraticFreezing a b c =
      freezingShift (b / (2 * a)) (freezingScale d (hyperbolicFreezing ε)) := by
  ext x
  let s := b / (2 * a) + x
  have h2as : 2 * a * s = 2 * a * x + b := by dsimp only [s]; field_simp; ring
  by_cases hs : s = 0
  · rw [quadraticFreezing_apply_eq_zero (by rw [← h2as, hs, mul_zero]), freezingShift_apply,
      freezingScale_apply]
    change (0 : ℝ) = d⁻¹ * hyperbolicFreezing ε (d * s)
    rw [hs, mul_zero, hyperbolicFreezing_zero, mul_zero]
  · have hden : 2 * a * x + b ≠ 0 := by
      rw [← h2as]; exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hs
    rw [quadraticFreezing_apply_ne_zero hden, freezingShift_apply, freezingScale_apply]
    change -(2 * (a * x ^ 2 + b * x + c)) / (2 * a * x + b) = d⁻¹ * hyperbolicFreezing ε (d * s)
    rw [hyperbolicFreezing_apply_ne_zero ε (mul_ne_zero hd hs), ← h2as,
      show x = s - b / (2 * a) by dsimp only [s]; ring,
      show d⁻¹ * -(d * s + ε / (d * s)) = -(s + ε * (d ^ 2)⁻¹ / s) by field_simp, hsign]
    field_simp; ring

/-- Repaired positive-discriminant reduction: when $a \neq 0$ and $\Delta = b^2 - 4ac > 0$,
`quadraticFreezing a b c` equals `freezingShift (b / (2 * a)) (freezingScale
(√(4 * a ^ 2 / Δ)) (hyperbolicFreezing (-1)))`. -/
theorem quadraticFreezing_eq_of_discriminant_pos {a b c : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < b ^ 2 - 4 * a * c) :
    quadraticFreezing a b c =
      freezingShift (b / (2 * a))
        (freezingScale (√(4 * a ^ 2 / (b ^ 2 - 4 * a * c))) (hyperbolicFreezing (-1))) := by
  have h4a2 : 0 < 4 * a ^ 2 := by positivity
  refine quadraticFreezing_eq_freezingShift_freezingScale ha
    (Real.sqrt_pos.mpr (div_pos h4a2 hΔ)).ne' ?_
  rw [Real.sq_sqrt (div_pos h4a2 hΔ).le]; have hΔ_ne : b ^ 2 - 4 * a * c ≠ 0 := hΔ.ne'; field_simp

/-- Repaired negative-discriminant reduction: when $a \neq 0$ and $\Delta = b^2 - 4ac < 0$,
`quadraticFreezing a b c` equals `freezingShift (b / (2 * a)) (freezingScale
(√(4 * a ^ 2 / |Δ|)) (hyperbolicFreezing 1))`. -/
theorem quadraticFreezing_eq_of_discriminant_neg {a b c : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 - 4 * a * c < 0) :
    quadraticFreezing a b c =
      freezingShift (b / (2 * a))
        (freezingScale (√(4 * a ^ 2 / |b ^ 2 - 4 * a * c|)) (hyperbolicFreezing 1)) := by
  have h4a2 : 0 < 4 * a ^ 2 := by positivity
  have habs_pos : 0 < |b ^ 2 - 4 * a * c| := abs_pos.mpr hΔ.ne
  refine quadraticFreezing_eq_freezingShift_freezingScale ha
    (Real.sqrt_pos.mpr (div_pos h4a2 habs_pos)).ne' ?_
  rw [Real.sq_sqrt (div_pos h4a2 habs_pos).le, abs_of_neg hΔ]
  have hΔ_ne : b ^ 2 - 4 * a * c ≠ 0 := hΔ.ne; field_simp

end QuadraticRationalExample

end Papers.arxiv_2205_03141
