module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11013.GeneralHeavenly
import Mathlib.Tactic.FieldSimp
import Papers.arxiv_2212_11013.HeavenlyPoly0
import Papers.arxiv_2212_11013.HeavenlyPoly1
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lax Integrability for the Deformed General Heavenly Equation

This module formalizes Lie-bracket and bundle-level Lax integrability (`IsLaxSolutionOn`) for
the deformed general heavenly equation, its constant-parameter general heavenly specialization,
and its Panasyuk–Szereszewski Nijenhuis specialization (allowing singular Nijenhuis points
$\mu_i'(x^i) = 0$), together with a smooth global non-vacuity and bundle-integrability witness
with genuine singular Nijenhuis origins from Wojciech Kryński, *Deformations of dispersionless Lax
systems* (`arXiv:2212.11013v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.lieBracket_deformedHeavenlyLaxPair_mem_span`: pointwise
  Lie-bracket involutivity `[L̃_0(u), L̃_1(u)](x, λ) ∈ span {L̃_0(u)(x, λ), L̃_1(u)(x, λ)}` for
  $C^3$ solutions of the deformed general heavenly equation on the regular locus.
* `Papers.arxiv_2212_11013.isLaxSolutionOn_deformedHeavenly`: bundle-level Lax integrability
  (`IsLaxSolutionOn`) for `deformedHeavenlyLaxOperator Λ`.
* `Papers.arxiv_2212_11013.isLaxSolutionOn_generalHeavenly`: constant-parameter general
  heavenly specialization of `isLaxSolutionOn_deformedHeavenly`.
* `Papers.arxiv_2212_11013.isLaxSolutionOn_panasyukSzereszewski`: Panasyuk–Szereszewski
  Nijenhuis specialization admitting singular points $\mu_i'(x^i) = 0$.
* `Papers.arxiv_2212_11013.exists_smooth_deformedHeavenly_singular_nijenhuis`: smooth global
  solution `(Λ, u)` with singular Nijenhuis derivatives at the origin, verifying non-vacuity and
  `IsLaxSolutionOn` on the open box `|x^i| < 1 / 2`, `|λ| < 1 / 2`.

## Source correspondence

* `deformations.tex`, lines 304–353 (Section 3.3, integrability
  of the general heavenly equation `\eqref{eq_heavenly}` and its deformed Lax pair
  `(\tilde L_0, \tilde L_1)`, together with the Panasyuk–Szereszewski Nijenhuis specialization
  admitting $\partial_{x^i}\lambda_i(x^i) = 0$).

## Formalization notes

None in the Lax integrability results of this module; see `GeneralHeavenly.lean` and
`Papers/arxiv_2212_11013/README.md` (`## Formalization Notes`) for the spectral eigenfunction
evaluation note on `\eqref{eq_eigen2}`.
-/

public section

namespace Papers.arxiv_2212_11013

open Filter Set
open scoped ContDiff Manifold Topology

/-! ### Lax integrability of the deformed general heavenly equation and specializations -/

section DeformedHeavenlyIntegrability

/-- Pointwise Lie-bracket integrability for the deformed general heavenly equation: if `u` is `C^3`
on an open set `U`, each `Λ i` is `C^1`, `IsDeformedHeavenlySolutionOn Λ U u` holds, and at
`(x, lam)` with `x ∈ U` the non-degeneracy conditions `u_{01} ≠ 0`, `l_0 ≠ l_1`, `lam ≠ l_2`, and
`lam ≠ l_3` hold, then `[L̃_0(u), L̃_1(u)](x, lam)` lies in
`span {L̃_0(u)(x, lam), L̃_1(u)(x, lam)}`. -/
theorem lieBracket_deformedHeavenlyLaxPair_mem_span {Λ : Fin 4 → ℝ → ℝ → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 3 u U)
    (hΛ : ∀ i : Fin 4, ContDiff ℝ 1 (Function.uncurry (Λ i)))
    (hsol : IsDeformedHeavenlySolutionOn Λ U u)
    {x : Fin 4 → ℝ} (hx : x ∈ U) {lam : ℝ}
    (hu01 : coordDeriv2 0 1 u x ≠ 0)
    (hl01 : Λ 0 (x 0) (coordDeriv 0 u x) ≠ Λ 1 (x 1) (coordDeriv 1 u x))
    (hlam2 : lam ≠ Λ 2 (x 2) (coordDeriv 2 u x))
    (hlam3 : lam ≠ Λ 3 (x 3) (coordDeriv 3 u x)) :
    VectorField.lieBracket ℝ (deformedHeavenlyLaxPair Λ u 0)
        (deformedHeavenlyLaxPair Λ u 1) (x, lam) ∈
      Submodule.span ℝ (Set.range fun a ↦ deformedHeavenlyLaxPair Λ u a (x, lam)) := by
  have hux3 : ContDiffAt ℝ 3 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hux2 : ContDiffAt ℝ 2 u x := hux3.of_le (by norm_num)
  have hΛd : ∀ i : Fin 4, DifferentiableAt ℝ (Function.uncurry (Λ i)) (x i, coordDeriv i u x) :=
    fun i ↦ (hΛ i).contDiffAt.differentiableAt one_ne_zero
  let lf : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i y ↦ Λ i (y i) (coordDeriv i u y)
  have hlf : ∀ i : Fin 4, DifferentiableAt ℝ (lf i) x :=
    fun i ↦ differentiableAt_spectralEval i (hΛd i) hux2
  have hd2 : ∀ i j : Fin 4, DifferentiableAt ℝ (coordDeriv2 i j u) x :=
    fun i j ↦ differentiableAt_coordDeriv2 i j hux3
  let pl : Fin 4 → ℝ := fun i ↦ fderiv ℝ (Function.uncurry (Λ i)) (x i, coordDeriv i u x) (0, 1)
  have hdl_ne : ∀ {k i : Fin 4}, k ≠ i → coordDeriv k (lf i) x = pl i * coordDeriv2 i k u x :=
    fun hk ↦ coordDeriv_spectralEval_of_ne hk (hΛd _) hux2
  have hH0 : deformedHeavenlyResidual Λ u x = 0 :=
    (isDeformedHeavenlySolutionOn_iff Λ U u).mp hsol x hx
  have hevH : deformedHeavenlyResidual Λ u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU.mem_nhds hx, fun y hy ↦ (isDeformedHeavenlySolutionOn_iff Λ U u).mp hsol y hy⟩
  have hdH : ∀ k : Fin 4, coordDeriv k (deformedHeavenlyResidual Λ u) x = 0 :=
    fun k ↦ by rw [coordDeriv_congr_nhds k hevH, coordDeriv_const]
  have hdH_exp : ∀ k : Fin 4, coordDeriv k (deformedHeavenlyResidual Λ u) x =
      coordDeriv k (fun y ↦ (lf 0 y - lf 1 y) * (lf 2 y - lf 3 y) *
          coordDeriv2 0 1 u y * coordDeriv2 2 3 u y) x +
        coordDeriv k (fun y ↦ (lf 1 y - lf 2 y) * (lf 0 y - lf 3 y) *
          coordDeriv2 1 2 u y * coordDeriv2 0 3 u y) x +
        coordDeriv k (fun y ↦ (lf 2 y - lf 0 y) * (lf 1 y - lf 3 y) *
          coordDeriv2 2 0 u y * coordDeriv2 1 3 u y) x := by
    intro k
    have htd : ∀ a b c d p q r s : Fin 4, DifferentiableAt ℝ (fun y ↦
        (lf a y - lf b y) * (lf c y - lf d y) * coordDeriv2 p q u y * coordDeriv2 r s u y) x :=
      fun a b c d p q r s ↦
        ((((hlf a).fun_sub (hlf b)).fun_mul ((hlf c).fun_sub (hlf d))).fun_mul (hd2 p q)).fun_mul
          (hd2 r s)
    rw [deformedHeavenlyResidual_def,
      coordDeriv_add k ((htd 0 1 2 3 0 1 2 3).fun_add (htd 1 2 0 3 1 2 0 3)) (htd 2 0 1 3 2 0 1 3),
      coordDeriv_add k (htd 0 1 2 3 0 1 2 3) (htd 1 2 0 3 1 2 0 3)]
  let F₀ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun y μ ↦
    (((μ - lf 0 y) * (lf 1 y - lf 2 y) * coordDeriv2 1 2 u y) • stdBasisVec 0 +
      ((μ - lf 1 y) * (lf 2 y - lf 0 y) * coordDeriv2 0 2 u y) • stdBasisVec 1 +
      ((μ - lf 2 y) * (lf 0 y - lf 1 y) * coordDeriv2 0 1 u y) • stdBasisVec 2)
  let F₁ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun y μ ↦
    (((μ - lf 0 y) * (lf 1 y - lf 3 y) * coordDeriv2 1 3 u y) • stdBasisVec 0 +
      ((μ - lf 1 y) * (lf 3 y - lf 0 y) * coordDeriv2 0 3 u y) • stdBasisVec 1 +
      ((μ - lf 3 y) * (lf 0 y - lf 1 y) * coordDeriv2 0 1 u y) • stdBasisVec 3)
  have hF₀_eq : deformedHeavenlyLaxPair Λ u 0 = fun b ↦ (F₀ b.1 b.2, (0 : ℝ)) := by
    ext ⟨y, μ⟩ : 1
    exact deformedHeavenlyLaxPair_zero_apply Λ u y μ
  have hF₁_eq : deformedHeavenlyLaxPair Λ u 1 = fun b ↦ (F₁ b.1 b.2, (0 : ℝ)) := by
    ext ⟨y, μ⟩ : 1
    exact deformedHeavenlyLaxPair_one_apply Λ u y μ
  have hdL0 : DifferentiableAt ℝ (fun b ↦ (F₀ b.1 b.2, (0 : ℝ))) (x, lam) := by
    simpa only [← hF₀_eq] using differentiableAt_deformedHeavenlyLaxPair hux3 hΛd 0 lam
  have hdL1 : DifferentiableAt ℝ (fun b ↦ (F₁ b.1 b.2, (0 : ℝ))) (x, lam) := by
    simpa only [← hF₁_eq] using differentiableAt_deformedHeavenlyLaxPair hux3 hΛd 1 lam
  let B := VectorField.lieBracket ℝ (deformedHeavenlyLaxPair Λ u 0)
    (deformedHeavenlyLaxPair Λ u 1) (x, lam)
  have hB_eq : B = (fun m : Fin 4 ↦ ∑ k : Fin 4,
      (F₀ x lam k * coordDeriv k (fun y ↦ F₁ y lam m) x -
        F₁ x lam k * coordDeriv k (fun y ↦ F₀ y lam m) x), 0) := by
    dsimp only [B]; rw [hF₀_eq, hF₁_eq, lieBracket_spatial hdL0 hdL1]
  have hF₀0 : (fun y ↦ F₀ y lam 0) =
      fun y ↦ (lam - lf 0 y) * (lf 1 y - lf 2 y) * coordDeriv2 1 2 u y := by
    ext y; simp [F₀, stdBasisVec_def]
  have hF₀1 : (fun y ↦ F₀ y lam 1) =
      fun y ↦ (lam - lf 1 y) * (lf 2 y - lf 0 y) * coordDeriv2 0 2 u y := by
    ext y; simp [F₀, stdBasisVec_def]
  have hF₀2 : (fun y ↦ F₀ y lam 2) =
      fun y ↦ (lam - lf 2 y) * (lf 0 y - lf 1 y) * coordDeriv2 0 1 u y := by
    ext y; simp [F₀, stdBasisVec_def]
  have hF₀3 : (fun y ↦ F₀ y lam 3) = fun _ ↦ 0 := by ext y; simp [F₀, stdBasisVec_def]
  have hF₁0 : (fun y ↦ F₁ y lam 0) =
      fun y ↦ (lam - lf 0 y) * (lf 1 y - lf 3 y) * coordDeriv2 1 3 u y := by
    ext y; simp [F₁, stdBasisVec_def]
  have hF₁1 : (fun y ↦ F₁ y lam 1) =
      fun y ↦ (lam - lf 1 y) * (lf 3 y - lf 0 y) * coordDeriv2 0 3 u y := by
    ext y; simp [F₁, stdBasisVec_def]
  have hF₁2 : (fun y ↦ F₁ y lam 2) = fun _ ↦ 0 := by ext y; simp [F₁, stdBasisVec_def]
  have hF₁3 : (fun y ↦ F₁ y lam 3) =
      fun y ↦ (lam - lf 3 y) * (lf 0 y - lf 1 y) * coordDeriv2 0 1 u y := by
    ext y; simp [F₁, stdBasisVec_def]
  have hs2 : ∀ i j : Fin 4, coordDeriv2 j i u x = coordDeriv2 i j u x :=
    fun i j ↦ coordDeriv2_comm j i hux2 le_rfl
  have hs3_12 := fun i j k ↦ coordDeriv_coordDeriv2_swap12 i j k hux3
  have hs3_23 := fun i j k ↦ coordDeriv_coordDeriv2_swap23 i j k hux3
  have h3_102 : coordDeriv 0 (coordDeriv2 1 2 u) x = coordDeriv 2 (coordDeriv2 0 1 u) x := by
    rw [hs3_12 1 2 0, hs3_23 2 1 0, hs3_12 2 0 1, hs3_23 0 2 1]
  have h3_103 : coordDeriv 0 (coordDeriv2 1 3 u) x = coordDeriv 3 (coordDeriv2 0 1 u) x := by
    rw [hs3_12 1 3 0, hs3_23 3 1 0, hs3_12 3 0 1, hs3_23 0 3 1]
  have h3_012 : coordDeriv 1 (coordDeriv2 0 2 u) x = coordDeriv 2 (coordDeriv2 0 1 u) x :=
    hs3_23 0 2 1
  have h3_013 : coordDeriv 1 (coordDeriv2 0 3 u) x = coordDeriv 3 (coordDeriv2 0 1 u) x :=
    hs3_23 0 3 1
  have h3_023 : coordDeriv 2 (coordDeriv2 0 3 u) x = coordDeriv 3 (coordDeriv2 0 2 u) x :=
    hs3_23 0 3 2
  have h3_123 : coordDeriv 2 (coordDeriv2 1 3 u) x = coordDeriv 3 (coordDeriv2 1 2 u) x :=
    hs3_23 1 3 2
  have h3_201 : coordDeriv 1 (coordDeriv2 2 0 u) x = coordDeriv 2 (coordDeriv2 0 1 u) x := by
    rw [hs3_12 2 0 1, hs3_23 0 2 1]
  have h3_230 : coordDeriv 0 (coordDeriv2 2 3 u) x = coordDeriv 3 (coordDeriv2 0 2 u) x := by
    rw [hs3_23 2 3 0, hs3_12 2 0 3]
  have h3_231 : coordDeriv 1 (coordDeriv2 2 3 u) x = coordDeriv 3 (coordDeriv2 1 2 u) x := by
    rw [hs3_23 2 3 1, hs3_12 2 1 3]
  let c₂ : ℝ := (lam - lf 2 x) * (lf 0 x - lf 1 x) * coordDeriv2 0 1 u x
  let c₃ : ℝ := (lam - lf 3 x) * (lf 0 x - lf 1 x) * coordDeriv2 0 1 u x
  let W : ℝ := (lam - lf 2 x) * (lam - lf 3 x) * (lf 0 x - lf 1 x) * coordDeriv2 0 1 u x
  have hc₂_ne : c₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hlam2) (sub_ne_zero.mpr hl01)) hu01
  have hc₃_ne : c₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hlam3) (sub_ne_zero.mpr hl01)) hu01
  have hW_ne : W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hlam2) (sub_ne_zero.mpr hlam3))
      (sub_ne_zero.mpr hl01)) hu01
  have hdF0_0 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₀ y lam 0) x =
      (-coordDeriv k (lf 0) x) * (lf 1 x - lf 2 x) * coordDeriv2 1 2 u x +
        (lam - lf 0 x) * (coordDeriv k (lf 1) x - coordDeriv k (lf 2) x) *
          coordDeriv2 1 2 u x +
        (lam - lf 0 x) * (lf 1 x - lf 2 x) * coordDeriv k (coordDeriv2 1 2 u) x := fun k ↦ by
    rw [hF₀0]; exact coordDeriv_laxTerm k lam (hlf 0) (hlf 1) (hlf 2) (hd2 1 2)
  have hdF0_1 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₀ y lam 1) x =
      (-coordDeriv k (lf 1) x) * (lf 2 x - lf 0 x) * coordDeriv2 0 2 u x +
        (lam - lf 1 x) * (coordDeriv k (lf 2) x - coordDeriv k (lf 0) x) *
          coordDeriv2 0 2 u x +
        (lam - lf 1 x) * (lf 2 x - lf 0 x) * coordDeriv k (coordDeriv2 0 2 u) x := fun k ↦ by
    rw [hF₀1]; exact coordDeriv_laxTerm k lam (hlf 1) (hlf 2) (hlf 0) (hd2 0 2)
  have hdF0_2 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₀ y lam 2) x =
      (-coordDeriv k (lf 2) x) * (lf 0 x - lf 1 x) * coordDeriv2 0 1 u x +
        (lam - lf 2 x) * (coordDeriv k (lf 0) x - coordDeriv k (lf 1) x) *
          coordDeriv2 0 1 u x +
        (lam - lf 2 x) * (lf 0 x - lf 1 x) * coordDeriv k (coordDeriv2 0 1 u) x := fun k ↦ by
    rw [hF₀2]; exact coordDeriv_laxTerm k lam (hlf 2) (hlf 0) (hlf 1) (hd2 0 1)
  have hdF0_3 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₀ y lam 3) x = 0 := fun k ↦ by
    rw [hF₀3, coordDeriv_const]
  have hdF1_0 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₁ y lam 0) x =
      (-coordDeriv k (lf 0) x) * (lf 1 x - lf 3 x) * coordDeriv2 1 3 u x +
        (lam - lf 0 x) * (coordDeriv k (lf 1) x - coordDeriv k (lf 3) x) *
          coordDeriv2 1 3 u x +
        (lam - lf 0 x) * (lf 1 x - lf 3 x) * coordDeriv k (coordDeriv2 1 3 u) x := fun k ↦ by
    rw [hF₁0]; exact coordDeriv_laxTerm k lam (hlf 0) (hlf 1) (hlf 3) (hd2 1 3)
  have hdF1_1 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₁ y lam 1) x =
      (-coordDeriv k (lf 1) x) * (lf 3 x - lf 0 x) * coordDeriv2 0 3 u x +
        (lam - lf 1 x) * (coordDeriv k (lf 3) x - coordDeriv k (lf 0) x) *
          coordDeriv2 0 3 u x +
        (lam - lf 1 x) * (lf 3 x - lf 0 x) * coordDeriv k (coordDeriv2 0 3 u) x := fun k ↦ by
    rw [hF₁1]; exact coordDeriv_laxTerm k lam (hlf 1) (hlf 3) (hlf 0) (hd2 0 3)
  have hdF1_2 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₁ y lam 2) x = 0 := fun k ↦ by
    rw [hF₁2, coordDeriv_const]
  have hdF1_3 : ∀ k : Fin 4, coordDeriv k (fun y ↦ F₁ y lam 3) x =
      (-coordDeriv k (lf 3) x) * (lf 0 x - lf 1 x) * coordDeriv2 0 1 u x +
        (lam - lf 3 x) * (coordDeriv k (lf 0) x - coordDeriv k (lf 1) x) *
          coordDeriv2 0 1 u x +
        (lam - lf 3 x) * (lf 0 x - lf 1 x) * coordDeriv k (coordDeriv2 0 1 u) x := fun k ↦ by
    rw [hF₁3]; exact coordDeriv_laxTerm k lam (hlf 3) (hlf 0) (hlf 1) (hd2 0 1)
  have hF0_0 : F₀ x lam 0 = (lam - lf 0 x) * (lf 1 x - lf 2 x) * coordDeriv2 1 2 u x :=
    congrFun hF₀0 x
  have hF0_1 : F₀ x lam 1 = (lam - lf 1 x) * (lf 2 x - lf 0 x) * coordDeriv2 0 2 u x :=
    congrFun hF₀1 x
  have hF0_2 : F₀ x lam 2 = (lam - lf 2 x) * (lf 0 x - lf 1 x) * coordDeriv2 0 1 u x :=
    congrFun hF₀2 x
  have hF0_3 : F₀ x lam 3 = 0 := congrFun hF₀3 x
  have hF1_0 : F₁ x lam 0 = (lam - lf 0 x) * (lf 1 x - lf 3 x) * coordDeriv2 1 3 u x :=
    congrFun hF₁0 x
  have hF1_1 : F₁ x lam 1 = (lam - lf 1 x) * (lf 3 x - lf 0 x) * coordDeriv2 0 3 u x :=
    congrFun hF₁1 x
  have hF1_2 : F₁ x lam 2 = 0 := congrFun hF₁2 x
  have hF1_3 : F₁ x lam 3 = (lam - lf 3 x) * (lf 0 x - lf 1 x) * coordDeriv2 0 1 u x :=
    congrFun hF₁3 x
  have hdl01 : coordDeriv 1 (lf 0) x = pl 0 * coordDeriv2 0 1 u x :=
    hdl_ne (by decide : (1 : Fin 4) ≠ 0)
  have hdl02 : coordDeriv 2 (lf 0) x = pl 0 * coordDeriv2 0 2 u x :=
    hdl_ne (by decide : (2 : Fin 4) ≠ 0)
  have hdl03 : coordDeriv 3 (lf 0) x = pl 0 * coordDeriv2 0 3 u x :=
    hdl_ne (by decide : (3 : Fin 4) ≠ 0)
  have hdl10 : coordDeriv 0 (lf 1) x = pl 1 * coordDeriv2 0 1 u x := by
    rw [hdl_ne (by decide : (0 : Fin 4) ≠ 1), hs2 0 1]
  have hdl12 : coordDeriv 2 (lf 1) x = pl 1 * coordDeriv2 1 2 u x :=
    hdl_ne (by decide : (2 : Fin 4) ≠ 1)
  have hdl13 : coordDeriv 3 (lf 1) x = pl 1 * coordDeriv2 1 3 u x :=
    hdl_ne (by decide : (3 : Fin 4) ≠ 1)
  have hdl20 : coordDeriv 0 (lf 2) x = pl 2 * coordDeriv2 0 2 u x := by
    rw [hdl_ne (by decide : (0 : Fin 4) ≠ 2), hs2 0 2]
  have hdl21 : coordDeriv 1 (lf 2) x = pl 2 * coordDeriv2 1 2 u x := by
    rw [hdl_ne (by decide : (1 : Fin 4) ≠ 2), hs2 1 2]
  have hdl23 : coordDeriv 3 (lf 2) x = pl 2 * coordDeriv2 2 3 u x :=
    hdl_ne (by decide : (3 : Fin 4) ≠ 2)
  have hdl30 : coordDeriv 0 (lf 3) x = pl 3 * coordDeriv2 0 3 u x := by
    rw [hdl_ne (by decide : (0 : Fin 4) ≠ 3), hs2 0 3]
  have hdl31 : coordDeriv 1 (lf 3) x = pl 3 * coordDeriv2 1 3 u x := by
    rw [hdl_ne (by decide : (1 : Fin 4) ≠ 3), hs2 1 3]
  have hdl32 : coordDeriv 2 (lf 3) x = pl 3 * coordDeriv2 2 3 u x := by
    rw [hdl_ne (by decide : (2 : Fin 4) ≠ 3), hs2 2 3]
  have hs20 : coordDeriv2 2 0 u x = coordDeriv2 0 2 u x := hs2 0 2
  set l0 : ℝ := lf 0 x
  set l1 : ℝ := lf 1 x
  set l2 : ℝ := lf 2 x
  set l3 : ℝ := lf 3 x
  set u01 : ℝ := coordDeriv2 0 1 u x
  set u02 : ℝ := coordDeriv2 0 2 u x
  set u03 : ℝ := coordDeriv2 0 3 u x
  set u12 : ℝ := coordDeriv2 1 2 u x
  set u13 : ℝ := coordDeriv2 1 3 u x
  set u23 : ℝ := coordDeriv2 2 3 u x
  set d0 : ℝ := coordDeriv 0 (lf 0) x
  set d1 : ℝ := coordDeriv 1 (lf 1) x
  set q0 : ℝ := pl 0
  set q1 : ℝ := pl 1
  set q2 : ℝ := pl 2
  set q3 : ℝ := pl 3
  have hH_val : deformedHeavenlyResidual Λ u x =
      (l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
        (l2 - l0) * (l1 - l3) * u02 * u13 := by
    rw [deformedHeavenlyResidual_apply, hs20]
  have hdH1_val : coordDeriv 1 (deformedHeavenlyResidual Λ u) x =
      ((q0 * u01 - d1) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
        (l0 - l1) * (l2 - l3) * coordDeriv 1 (coordDeriv2 0 1 u) x * u23 +
        (l0 - l1) * (l2 - l3) * u01 * coordDeriv 3 (coordDeriv2 1 2 u) x) +
      ((d1 - q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
        (l1 - l2) * (l0 - l3) * coordDeriv 1 (coordDeriv2 1 2 u) x * u03 +
        (l1 - l2) * (l0 - l3) * u12 * coordDeriv 3 (coordDeriv2 0 1 u) x) +
      ((q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 +
        (l2 - l0) * (d1 - q3 * u13) * u02 * u13 +
        (l2 - l0) * (l1 - l3) * coordDeriv 2 (coordDeriv2 0 1 u) x * u13 +
        (l2 - l0) * (l1 - l3) * u02 * coordDeriv 1 (coordDeriv2 1 3 u) x) := by
    rw [hdH_exp 1,
      coordDeriv_resTerm 1 (hlf 0) (hlf 1) (hlf 2) (hlf 3) (hd2 0 1) (hd2 2 3),
      coordDeriv_resTerm 1 (hlf 1) (hlf 2) (hlf 0) (hlf 3) (hd2 1 2) (hd2 0 3),
      coordDeriv_resTerm 1 (hlf 2) (hlf 0) (hlf 1) (hlf 3) (hd2 2 0) (hd2 1 3),
      hdl01, hdl21, hdl31, h3_231, h3_013, hs20, h3_201]
  have hdH0_val : coordDeriv 0 (deformedHeavenlyResidual Λ u) x =
      ((d0 - q1 * u01) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u02 - q3 * u03) * u01 * u23 +
        (l0 - l1) * (l2 - l3) * coordDeriv 0 (coordDeriv2 0 1 u) x * u23 +
        (l0 - l1) * (l2 - l3) * u01 * coordDeriv 3 (coordDeriv2 0 2 u) x) +
      ((q1 * u01 - q2 * u02) * (l0 - l3) * u12 * u03 +
        (l1 - l2) * (d0 - q3 * u03) * u12 * u03 +
        (l1 - l2) * (l0 - l3) * coordDeriv 2 (coordDeriv2 0 1 u) x * u03 +
        (l1 - l2) * (l0 - l3) * u12 * coordDeriv 0 (coordDeriv2 0 3 u) x) +
      ((q2 * u02 - d0) * (l1 - l3) * u02 * u13 + (l2 - l0) * (q1 * u01 - q3 * u03) * u02 * u13 +
        (l2 - l0) * (l1 - l3) * coordDeriv 0 (coordDeriv2 0 2 u) x * u13 +
        (l2 - l0) * (l1 - l3) * u02 * coordDeriv 3 (coordDeriv2 0 1 u) x) := by
    rw [hdH_exp 0,
      coordDeriv_resTerm 0 (hlf 0) (hlf 1) (hlf 2) (hlf 3) (hd2 0 1) (hd2 2 3),
      coordDeriv_resTerm 0 (hlf 1) (hlf 2) (hlf 0) (hlf 3) (hd2 1 2) (hd2 0 3),
      coordDeriv_resTerm 0 (hlf 2) (hlf 0) (hlf 1) (hlf 3) (hd2 2 0) (hd2 1 3),
      hdl10, hdl20, hdl30, h3_230, h3_102, h3_103, hs20, hs3_12 2 0 0]
  have hB0_val : B.1 0 =
      ((lam - l0) * (l1 - l2) * u12 *
          ((-d0) * (l1 - l3) * u13 + (lam - l0) * (q1 * u01 - q3 * u03) * u13 +
            (lam - l0) * (l1 - l3) * coordDeriv 3 (coordDeriv2 0 1 u) x) -
        (lam - l0) * (l1 - l3) * u13 *
          ((-d0) * (l1 - l2) * u12 + (lam - l0) * (q1 * u01 - q2 * u02) * u12 +
            (lam - l0) * (l1 - l2) * coordDeriv 2 (coordDeriv2 0 1 u) x)) +
      ((lam - l1) * (l2 - l0) * u02 *
          ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (d1 - q3 * u13) * u13 +
            (lam - l0) * (l1 - l3) * coordDeriv 1 (coordDeriv2 1 3 u) x) -
        (lam - l1) * (l3 - l0) * u03 *
          ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (d1 - q2 * u12) * u12 +
            (lam - l0) * (l1 - l2) * coordDeriv 1 (coordDeriv2 1 2 u) x)) +
      (lam - l2) * (l0 - l1) * u01 *
        ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13 +
          (lam - l0) * (l1 - l3) * coordDeriv 3 (coordDeriv2 1 2 u) x) -
      (lam - l3) * (l0 - l1) * u01 *
        ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12 +
          (lam - l0) * (l1 - l2) * coordDeriv 3 (coordDeriv2 1 2 u) x) := by
    rw [hB_eq]; dsimp only; rw [Fin.sum_univ_four]
    simp only [hF0_0, hF0_1, hF0_2, hF0_3, hF1_0, hF1_1, hF1_2, hF1_3,
      hdF0_0, hdF1_0, hdl10, hdl20, hdl30, hdl01, hdl21, hdl31, hdl02, hdl12, hdl32,
      hdl03, hdl13, hdl23, h3_102, h3_103, h3_123]
    ring
  have hB1_val : B.1 1 =
      ((lam - l0) * (l1 - l2) * u12 *
          ((-q1 * u01) * (l3 - l0) * u03 + (lam - l1) * (q3 * u03 - d0) * u03 +
            (lam - l1) * (l3 - l0) * coordDeriv 0 (coordDeriv2 0 3 u) x) -
        (lam - l0) * (l1 - l3) * u13 *
          ((-q1 * u01) * (l2 - l0) * u02 + (lam - l1) * (q2 * u02 - d0) * u02 +
            (lam - l1) * (l2 - l0) * coordDeriv 0 (coordDeriv2 0 2 u) x)) +
      ((lam - l1) * (l2 - l0) * u02 *
          ((-d1) * (l3 - l0) * u03 + (lam - l1) * (q3 * u13 - q0 * u01) * u03 +
            (lam - l1) * (l3 - l0) * coordDeriv 3 (coordDeriv2 0 1 u) x) -
        (lam - l1) * (l3 - l0) * u03 *
          ((-d1) * (l2 - l0) * u02 + (lam - l1) * (q2 * u12 - q0 * u01) * u02 +
            (lam - l1) * (l2 - l0) * coordDeriv 2 (coordDeriv2 0 1 u) x)) +
      (lam - l2) * (l0 - l1) * u01 *
        ((-q1 * u12) * (l3 - l0) * u03 + (lam - l1) * (q3 * u23 - q0 * u02) * u03 +
          (lam - l1) * (l3 - l0) * coordDeriv 3 (coordDeriv2 0 2 u) x) -
      (lam - l3) * (l0 - l1) * u01 *
        ((-q1 * u13) * (l2 - l0) * u02 + (lam - l1) * (q2 * u23 - q0 * u03) * u02 +
          (lam - l1) * (l2 - l0) * coordDeriv 3 (coordDeriv2 0 2 u) x) := by
    rw [hB_eq]; dsimp only; rw [Fin.sum_univ_four]
    simp only [hF0_0, hF0_1, hF0_2, hF0_3, hF1_0, hF1_1, hF1_2, hF1_3,
      hdF0_1, hdF1_1, hdl10, hdl20, hdl30, hdl01, hdl21, hdl31, hdl02, hdl12, hdl32,
      hdl03, hdl13, hdl23, h3_012, h3_013, h3_023]
    ring
  have hB2_val : B.1 2 =
      -((lam - l0) * (l1 - l3) * u13) *
          ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (d0 - q1 * u01) * u01 +
            (lam - l2) * (l0 - l1) * coordDeriv 0 (coordDeriv2 0 1 u) x) -
        (lam - l1) * (l3 - l0) * u03 *
          ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01 - d1) * u01 +
            (lam - l2) * (l0 - l1) * coordDeriv 1 (coordDeriv2 0 1 u) x) -
        (lam - l3) * (l0 - l1) * u01 *
          ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01 +
            (lam - l2) * (l0 - l1) * coordDeriv 3 (coordDeriv2 0 1 u) x) := by
    rw [hB_eq]; dsimp only; rw [Fin.sum_univ_four]
    simp only [hF0_0, hF0_1, hF0_2, hF0_3, hF1_0, hF1_1, hF1_2, hF1_3,
      hdF0_2, hdF1_2, hdl10, hdl20, hdl01, hdl21, hdl03, hdl13, hdl23]
    ring
  have hB3_val : B.1 3 =
      (lam - l0) * (l1 - l2) * u12 *
          ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (d0 - q1 * u01) * u01 +
            (lam - l3) * (l0 - l1) * coordDeriv 0 (coordDeriv2 0 1 u) x) +
        (lam - l1) * (l2 - l0) * u02 *
          ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01 - d1) * u01 +
            (lam - l3) * (l0 - l1) * coordDeriv 1 (coordDeriv2 0 1 u) x) +
        (lam - l2) * (l0 - l1) * u01 *
          ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01 +
            (lam - l3) * (l0 - l1) * coordDeriv 2 (coordDeriv2 0 1 u) x) := by
    rw [hB_eq]; dsimp only; rw [Fin.sum_univ_four]
    simp only [hF0_0, hF0_1, hF0_2, hF0_3, hF1_0, hF1_1, hF1_2, hF1_3,
      hdF0_3, hdF1_3, hdl10, hdl30, hdl01, hdl31, hdl02, hdl12, hdl32]
    ring
  have hE0 : W * B.1 0 - (lam - lf 3 x) * B.1 2 * F₀ x lam 0 -
      (lam - lf 2 x) * B.1 3 * F₁ x lam 0 = 0 := by
    have hpoly := deformedHeavenly_bracket_poly0 lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23
      d0 d1 q0 q1 q2 q3
      (coordDeriv 0 (coordDeriv2 0 1 u) x) (coordDeriv 2 (coordDeriv2 0 1 u) x)
      (coordDeriv 3 (coordDeriv2 0 1 u) x) (coordDeriv 3 (coordDeriv2 1 2 u) x)
      (coordDeriv 1 (coordDeriv2 1 2 u) x) (coordDeriv 1 (coordDeriv2 1 3 u) x)
      (coordDeriv 1 (coordDeriv2 0 1 u) x)
    have hRHS : (lam - l0) * (lam - l1) *
        (W * coordDeriv 1 (deformedHeavenlyResidual Λ u) x -
          ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
            (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
            (lam - l2) * (lam - l3) * (q0 * u01 - d1) * u01 +
            (lam - l2) * (lam - l3) * (l0 - l1) * coordDeriv 1 (coordDeriv2 0 1 u) x) *
          deformedHeavenlyResidual Λ u x) = 0 := by rw [hdH 1, hH0]; ring
    rw [← hRHS, hB0_val, hB2_val, hB3_val, hdH1_val, hH_val, hF0_0, hF1_0]
    exact hpoly
  have hE1 : W * B.1 1 - (lam - lf 3 x) * B.1 2 * F₀ x lam 1 -
      (lam - lf 2 x) * B.1 3 * F₁ x lam 1 = 0 := by
    have hpoly := deformedHeavenly_bracket_poly1 lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23
      d0 d1 q0 q1 q2 q3
      (coordDeriv 1 (coordDeriv2 0 1 u) x) (coordDeriv 0 (coordDeriv2 0 1 u) x)
      (coordDeriv 0 (coordDeriv2 0 2 u) x) (coordDeriv 0 (coordDeriv2 0 3 u) x)
      (coordDeriv 2 (coordDeriv2 0 1 u) x) (coordDeriv 3 (coordDeriv2 0 1 u) x)
      (coordDeriv 3 (coordDeriv2 0 2 u) x)
    have hRHS : -((lam - l0) * (lam - l1) *
        (W * coordDeriv 0 (deformedHeavenlyResidual Λ u) x -
          ((-q2 * u02) * (lam - l3) * (l0 - l1) * u01 +
            (lam - l2) * (-q3 * u03) * (l0 - l1) * u01 +
            (lam - l2) * (lam - l3) * (d0 - q1 * u01) * u01 +
            (lam - l2) * (lam - l3) * (l0 - l1) * coordDeriv 0 (coordDeriv2 0 1 u) x) *
          deformedHeavenlyResidual Λ u x)) = 0 := by rw [hdH 0, hH0]; ring
    rw [← hRHS, hB1_val, hB2_val, hB3_val, hdH0_val, hH_val, hF0_1, hF1_1]
    exact hpoly
  have hr : (Set.range fun a : Fin 2 ↦ deformedHeavenlyLaxPair Λ u a (x, lam)) =
      {deformedHeavenlyLaxPair Λ u 0 (x, lam), deformedHeavenlyLaxPair Λ u 1 (x, lam)} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
      Fin.isValue]
    tauto
  rw [hr, Submodule.mem_span_pair]
  refine ⟨B.1 2 / c₂, B.1 3 / c₃, ?_⟩
  change (B.1 2 / c₂) • deformedHeavenlyLaxPair Λ u 0 (x, lam) +
      (B.1 3 / c₃) • deformedHeavenlyLaxPair Λ u 1 (x, lam) = B
  rw [hF₀_eq, hF₁_eq]
  have hW_c₂ : W = (lam - lf 3 x) * c₂ := by dsimp [W, c₂]; ring
  have hW_c₃ : W = (lam - lf 2 x) * c₃ := by dsimp [W, c₃]; ring
  have hdiv2 : ∀ v : ℝ, W * (B.1 2 / c₂ * v) = (lam - lf 3 x) * B.1 2 * v := fun v ↦ by
    rw [hW_c₂]; field_simp [hc₂_ne]
  have hdiv3 : ∀ v : ℝ, W * (B.1 3 / c₃ * v) = (lam - lf 2 x) * B.1 3 * v := fun v ↦ by
    rw [hW_c₃]; field_simp [hc₃_ne]
  ext m
  · fin_cases m
    · dsimp only
      change B.1 2 / c₂ * F₀ x lam 0 + B.1 3 / c₃ * F₁ x lam 0 = B.1 0
      apply mul_left_cancel₀ hW_ne; rw [mul_add, hdiv2, hdiv3]; linarith [hE0]
    · dsimp only
      change B.1 2 / c₂ * F₀ x lam 1 + B.1 3 / c₃ * F₁ x lam 1 = B.1 1
      apply mul_left_cancel₀ hW_ne; rw [mul_add, hdiv2, hdiv3]; linarith [hE1]
    · dsimp only
      change B.1 2 / c₂ * F₀ x lam 2 + B.1 3 / c₃ * F₁ x lam 2 = B.1 2
      have h20 : F₀ x lam 2 = c₂ := by simp [F₀, c₂, stdBasisVec_def]
      have h21 : F₁ x lam 2 = 0 := by simp [F₁, stdBasisVec_def]
      rw [h20, h21, mul_zero, add_zero, div_mul_cancel₀ _ hc₂_ne]
    · dsimp only
      change B.1 2 / c₂ * F₀ x lam 3 + B.1 3 / c₃ * F₁ x lam 3 = B.1 3
      have h30 : F₀ x lam 3 = 0 := by simp [F₀, stdBasisVec_def]
      have h31 : F₁ x lam 3 = c₃ := by simp [F₁, c₃, stdBasisVec_def]
      rw [h30, h31, mul_zero, zero_add, div_mul_cancel₀ _ hc₃_ne]
  · change B.1 2 / c₂ * (0 : ℝ) + B.1 3 / c₃ * (0 : ℝ) = B.2
    rw [hB_eq]; ring

/-- Bundle-level involutivity (`IsLaxSolutionOn`) of `deformedHeavenlyLaxOperator Λ` for any
`C^3` solution `u` of the deformed general heavenly equation on any open regular subset `S`
projecting into `U` where `u_{01} ≠ 0`, `l_0 ≠ l_1`, `lam ≠ l_2`, and `lam ≠ l_3`. -/
theorem isLaxSolutionOn_deformedHeavenly {Λ : Fin 4 → ℝ → ℝ → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 3 u U)
    (hΛ : ∀ i : Fin 4, ContDiff ℝ 1 (Function.uncurry (Λ i)))
    (hsol : IsDeformedHeavenlySolutionOn Λ U u)
    {S : Set ((Fin 4 → ℝ) × ℝ)} (hS : IsOpen S) (hSU : ∀ b ∈ S, b.1 ∈ U)
    (hreg : ∀ b ∈ S,
      coordDeriv2 0 1 u b.1 ≠ 0 ∧
        Λ 0 (b.1 0) (coordDeriv 0 u b.1) ≠ Λ 1 (b.1 1) (coordDeriv 1 u b.1) ∧
        b.2 ≠ Λ 2 (b.1 2) (coordDeriv 2 u b.1) ∧
        b.2 ≠ Λ 3 (b.1 3) (coordDeriv 3 u b.1)) :
    IsLaxSolutionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (deformedHeavenlyLaxOperator Λ) u S := by
  rw [isLaxSolutionOn_def]
  have hdist : laxDistribution 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (deformedHeavenlyLaxOperator Λ) u =
      fun b ↦ Submodule.span ℝ (Set.range fun a ↦
        (deformedHeavenlyLaxPair Λ u a b : TangentSpace 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) b)) := by
    ext b v
    rw [laxDistribution_def]
    have hrange :
        (fun a ↦ deformedHeavenlyLaxOperator Λ a (pullbackBundleSection Prod.fst u) b) =
          fun a ↦ deformedHeavenlyLaxPair Λ u a b :=
      funext fun a ↦ deformedHeavenlyLaxOperator_pullbackBundleSection Λ a u b
    rw [hrange]
    rfl
  rw [hdist]
  have hL_diff : ∀ a : Fin 2, DifferentiableOn ℝ (deformedHeavenlyLaxPair Λ u a) S :=
    fun a b hb ↦ (differentiableAt_deformedHeavenlyLaxPair
      (hu.contDiffAt (hU.mem_nhds (hSU b hb)))
      (fun i ↦ (hΛ i).contDiffAt.differentiableAt one_ne_zero) a b.2).differentiableWithinAt
  let proj_c : Fin 2 → (Fin 4 → ℝ) × ℝ →L[ℝ] ℝ := fun a ↦
    (ContinuousLinearMap.proj (if a = 0 then (2 : Fin 4) else 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)
  refine involutiveOn_of_two_frame_coords hS hL_diff
    (fun ⟨x, lam⟩ hb ↦ ?_)
    (c₀ := fun b ↦ (deformedHeavenlyLaxPair Λ u 0 b).1 2)
    (c₁ := fun b ↦ (deformedHeavenlyLaxPair Λ u 1 b).1 3)
    ((proj_c 0).differentiable.comp_differentiableOn (hL_diff 0))
    ((proj_c 1).differentiable.comp_differentiableOn (hL_diff 1))
    (fun ⟨x, lam⟩ hb ↦ ?_) (fun ⟨x, lam⟩ hb ↦ ?_)
    (fun _ _ ↦ rfl) (fun ⟨_, _⟩ _ ↦ by simp [stdBasisVec_def])
    (fun ⟨_, _⟩ _ ↦ by simp [stdBasisVec_def]) (fun _ _ ↦ rfl)
  · obtain ⟨h1, h2, h4, h5⟩ := hreg (x, lam) hb
    exact lieBracket_deformedHeavenlyLaxPair_mem_span hU hu hΛ hsol (hSU (x, lam) hb) h1 h2 h4 h5
  · obtain ⟨h1, h2, h4, _⟩ := hreg (x, lam) hb
    rw [deformedHeavenlyLaxPair_zero_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      stdBasisVec_apply_ne (by decide : (2 : Fin 4) ≠ 0),
      stdBasisVec_apply_ne (by decide : (2 : Fin 4) ≠ 1),
      stdBasisVec_apply_self, mul_zero, zero_add, mul_one]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h4) (sub_ne_zero.mpr h2)) h1
  · obtain ⟨h1, h2, _, h5⟩ := hreg (x, lam) hb
    rw [deformedHeavenlyLaxPair_one_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      stdBasisVec_apply_ne (by decide : (3 : Fin 4) ≠ 0),
      stdBasisVec_apply_ne (by decide : (3 : Fin 4) ≠ 1),
      stdBasisVec_apply_self, mul_zero, zero_add, mul_one]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h5) (sub_ne_zero.mpr h2)) h1

/-- Constant-parameter general heavenly specialization of `isLaxSolutionOn_deformedHeavenly`:
every `C^3` solution `u` of `IsGeneralHeavenlySolutionOn lamConst U u` defines an involutive
Lax distribution on any open subset `S` projecting into `U` where `u_{01} ≠ 0`,
`lamConst 0 ≠ lamConst 1`, `lam ≠ lamConst 2`, and `lam ≠ lamConst 3`. -/
theorem isLaxSolutionOn_generalHeavenly {lamConst : Fin 4 → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 3 u U)
    (hsol : IsGeneralHeavenlySolutionOn lamConst U u)
    {S : Set ((Fin 4 → ℝ) × ℝ)} (hS : IsOpen S) (hSU : ∀ b ∈ S, b.1 ∈ U)
    (hreg : ∀ b ∈ S,
      coordDeriv2 0 1 u b.1 ≠ 0 ∧
        lamConst 0 ≠ lamConst 1 ∧
        b.2 ≠ lamConst 2 ∧
        b.2 ≠ lamConst 3) :
    IsLaxSolutionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (deformedHeavenlyLaxOperator (fun i _ _ ↦ lamConst i)) u S :=
  isLaxSolutionOn_deformedHeavenly hU hu (fun _ ↦ contDiff_const)
    ((isGeneralHeavenlySolutionOn_def lamConst U u).mp hsol) hS hSU hreg

/-- Panasyuk–Szereszewski Nijenhuis specialization of `isLaxSolutionOn_deformedHeavenly`:
if each `μ i` is `C^1` (allowing singular Nijenhuis points `μ_i'(x^i) = 0`) and `u` is a `C^3`
solution of `IsPanasyukSzereszewskiSolutionOn μ U u`, then `deformedHeavenlyLaxOperator` with
`Λ_i(x^i, u_i) = μ_i(x^i)` defines an involutive distribution on every open regular subset `S`
projecting into `U` where `u_{01} ≠ 0`, `μ 0 (x 0) ≠ μ 1 (x 1)`, `lam ≠ μ 2 (x 2)`, and
`lam ≠ μ 3 (x 3)`. -/
theorem isLaxSolutionOn_panasyukSzereszewski {μ : Fin 4 → ℝ → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 3 u U)
    (hμ : ∀ i : Fin 4, ContDiff ℝ 1 (μ i))
    (hsol : IsPanasyukSzereszewskiSolutionOn μ U u)
    {S : Set ((Fin 4 → ℝ) × ℝ)} (hS : IsOpen S) (hSU : ∀ b ∈ S, b.1 ∈ U)
    (hreg : ∀ b ∈ S,
      coordDeriv2 0 1 u b.1 ≠ 0 ∧
        μ 0 (b.1 0) ≠ μ 1 (b.1 1) ∧
        b.2 ≠ μ 2 (b.1 2) ∧
        b.2 ≠ μ 3 (b.1 3)) :
    IsLaxSolutionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (deformedHeavenlyLaxOperator (fun i t _ ↦ μ i t)) u S :=
  isLaxSolutionOn_deformedHeavenly (Λ := fun i t _ ↦ μ i t) hU hu
    (fun i ↦ show ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ μ i p.1) from (hμ i).comp contDiff_fst)
    ((isPanasyukSzereszewskiSolutionOn_def μ U u).mp hsol) hS hSU hreg

/-- Smooth global non-vacuity and bundle-integrability witness `(Λ, u)` on `ℝ^4` for the deformed
general heavenly equation where `u_{01} = 1 ≠ 0` everywhere, every `Λ i` depends non-trivially on
both `x^i` and `u_i`, all four partial derivatives `∂_{x^i} (Λ i)(x^i, u_i)` vanish at the
singular Nijenhuis origin `x = 0`, all non-degeneracy hypotheses hold at `(0, 0)`, and
`deformedHeavenlyLaxOperator Λ` is involutive on the open neighborhood
`{b | (∀ i, |b.1 i| < 1 / 2) ∧ |b.2| < 1 / 2}`. -/
theorem exists_smooth_deformedHeavenly_singular_nijenhuis :
    ∃ (Λ : Fin 4 → ℝ → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ),
      ContDiff ℝ ∞ u ∧
        (∀ i : Fin 4, ContDiff ℝ ∞ (Function.uncurry (Λ i))) ∧
        IsDeformedHeavenlySolutionOn Λ Set.univ u ∧
        (∀ x : Fin 4 → ℝ, coordDeriv2 0 1 u x ≠ 0) ∧
        (∀ i : Fin 4, ∃ t₁ t₂ p : ℝ, Λ i t₁ p ≠ Λ i t₂ p) ∧
        (∀ i : Fin 4, ∃ t p₁ p₂ : ℝ, Λ i t p₁ ≠ Λ i t p₂) ∧
        (∀ i : Fin 4, fderiv ℝ (fun t : ℝ ↦ Λ i t (coordDeriv i u 0)) 0 1 = 0) ∧
        Λ 0 0 (coordDeriv 0 u 0) ≠ Λ 1 0 (coordDeriv 1 u 0) ∧
        Λ 2 0 (coordDeriv 2 u 0) ≠ Λ 3 0 (coordDeriv 3 u 0) ∧
        (0 : ℝ) ≠ Λ 2 0 (coordDeriv 2 u 0) ∧
        (0 : ℝ) ≠ Λ 3 0 (coordDeriv 3 u 0) ∧
        IsLaxSolutionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (deformedHeavenlyLaxOperator Λ) u
          {b : (Fin 4 → ℝ) × ℝ | (∀ i : Fin 4, |b.1 i| < 1 / 2) ∧ |b.2| < 1 / 2} := by
  let Λ : Fin 4 → ℝ → ℝ → ℝ :=
    ![fun t p ↦ -1 - t ^ 2 - p ^ 2, fun t p ↦ 1 + t ^ 2 + p ^ 2,
      fun t p ↦ -2 - t ^ 2 - p ^ 2, fun t p ↦ 2 + t ^ 2 + p ^ 2]
  let u : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 * x 1 + x 0 * x 2 + x 1 * x 2
  have hu : ContDiff ℝ ∞ u := by dsimp [u]; fun_prop
  have hΛ : ∀ i : Fin 4, ContDiff ℝ ∞ (Function.uncurry (Λ i)) := fun i ↦ by
    fin_cases i <;> { dsimp [Λ, Function.uncurry]; fun_prop }
  have hd : ∀ i : Fin 4, Differentiable ℝ (fun x : Fin 4 → ℝ ↦ x i) := fun i ↦
    (coordProj i).differentiable
  have hdu : ∀ k : Fin 4, coordDeriv k u =
      fun x ↦ stdBasisVec k 0 * x 1 + x 0 * stdBasisVec k 1 +
        (stdBasisVec k 0 * x 2 + x 0 * stdBasisVec k 2) +
        (stdBasisVec k 1 * x 2 + x 1 * stdBasisVec k 2) := fun k ↦ by
    ext x
    have h01 := (hd 0 x).fun_mul (hd 1 x)
    have h02 := (hd 0 x).fun_mul (hd 2 x)
    have h12 := (hd 1 x).fun_mul (hd 2 x)
    rw [coordDeriv_add k (h01.fun_add h02) h12, coordDeriv_add k h01 h02,
      coordDeriv_mul k (hd 0 x) (hd 1 x), coordDeriv_mul k (hd 0 x) (hd 2 x),
      coordDeriv_mul k (hd 1 x) (hd 2 x)]
    simp only [coordDeriv_id_apply]
  have hu0 : coordDeriv 0 u = fun x ↦ x 1 + x 2 := by ext x; simp [hdu 0, stdBasisVec_def]
  have hu1 : coordDeriv 1 u = fun x ↦ x 0 + x 2 := by ext x; simp [hdu 1, stdBasisVec_def]
  have hu2 : coordDeriv 2 u = fun x ↦ x 0 + x 1 := by ext x; simp [hdu 2, stdBasisVec_def]
  have hu3 : coordDeriv 3 u = fun _ ↦ 0 := by ext x; simp [hdu 3, stdBasisVec_def]
  have hu2_val : ∀ (k i j : Fin 4) (x : Fin 4 → ℝ),
      coordDeriv k (fun y : Fin 4 → ℝ ↦ y i + y j) x = stdBasisVec k i + stdBasisVec k j :=
    fun k i j x ↦ by rw [coordDeriv_add k (hd i x) (hd j x), coordDeriv_id_apply,
      coordDeriv_id_apply]
  have hu01 : ∀ x, coordDeriv2 0 1 u x = 1 := fun x ↦ by
    rw [coordDeriv2_def, hu0, hu2_val]; simp [stdBasisVec_def]
  have hu03 : ∀ x, coordDeriv2 0 3 u x = 0 := fun x ↦ by
    rw [coordDeriv2_def, hu0, hu2_val]; simp [stdBasisVec_def]
  have hu13 : ∀ x, coordDeriv2 1 3 u x = 0 := fun x ↦ by
    rw [coordDeriv2_def, hu1, hu2_val]; simp [stdBasisVec_def]
  have hu23 : ∀ x, coordDeriv2 2 3 u x = 0 := fun x ↦ by
    rw [coordDeriv2_def, hu2, hu2_val]; simp [stdBasisVec_def]
  have hsol : IsDeformedHeavenlySolutionOn Λ Set.univ u := by
    rw [isDeformedHeavenlySolutionOn_iff]
    intro x _
    rw [deformedHeavenlyResidual_apply, hu23 x, hu03 x, hu13 x]
    ring
  have hf_sq : fderiv ℝ (fun t : ℝ ↦ t ^ 2) 0 = 0 := by
    have hmul : HasFDerivAt (fun t : ℝ ↦ t * t)
        ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).fun_mul (hasFDerivAt_id (0 : ℝ))
    have hmul' : HasFDerivAt (fun t : ℝ ↦ t ^ 2)
        ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      simpa only [sq] using hmul
    rw [hmul'.fderiv]; simp
  let S : Set ((Fin 4 → ℝ) × ℝ) :=
    {b : (Fin 4 → ℝ) × ℝ | (∀ i : Fin 4, |b.1 i| < 1 / 2) ∧ |b.2| < 1 / 2}
  have hS : IsOpen S := by
    have hS_eq : S = (⋂ i : Fin 4, {b : (Fin 4 → ℝ) × ℝ | |b.1 i| < 1 / 2}) ∩
        {b : (Fin 4 → ℝ) × ℝ | |b.2| < 1 / 2} := by
      ext b; simp [S]
    rw [hS_eq]
    exact (isOpen_iInter_of_finite fun i : Fin 4 ↦
      isOpen_lt (continuous_abs.comp ((continuous_apply i).comp continuous_fst))
        continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hS_lax : IsLaxSolutionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (deformedHeavenlyLaxOperator Λ) u S := by
    refine isLaxSolutionOn_deformedHeavenly isOpen_univ (hu.contDiffOn.of_le (by simp))
      (fun i ↦ (hΛ i).of_le (by simp)) hsol hS (fun _ _ ↦ Set.mem_univ _) fun b hb ↦ ?_
    have hb2 : -(1 / 2 : ℝ) < b.2 ∧ b.2 < 1 / 2 := abs_lt.mp hb.2
    refine ⟨by rw [hu01 b.1]; exact one_ne_zero, ?_, ?_, ?_⟩
    · simp only [Λ, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h
      nlinarith [sq_nonneg (b.1 0), sq_nonneg (coordDeriv 0 u b.1),
        sq_nonneg (b.1 1), sq_nonneg (coordDeriv 1 u b.1)]
    · simp only [Λ, Matrix.cons_val]
      intro h
      nlinarith [sq_nonneg (b.1 2), sq_nonneg (coordDeriv 2 u b.1), hb2.1]
    · simp only [Λ, Matrix.cons_val]
      intro h
      nlinarith [sq_nonneg (b.1 3), sq_nonneg (coordDeriv 3 u b.1), hb2.2]
  have h0 : coordDeriv 0 u 0 = 0 := by simp [hu0]
  have h1 : coordDeriv 1 u 0 = 0 := by simp [hu1]
  have h2 : coordDeriv 2 u 0 = 0 := by simp [hu2]
  have h3 : coordDeriv 3 u 0 = 0 := by simp [hu3]
  refine ⟨Λ, u, hu, hΛ, hsol, fun x ↦ by rw [hu01 x]; exact one_ne_zero, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, hS_lax⟩
  · intro i; refine ⟨0, 1, 0, ?_⟩; fin_cases i <;> norm_num [Λ]
  · intro i; refine ⟨0, 0, 1, ?_⟩; fin_cases i <;> norm_num [Λ]
  · intro i
    fin_cases i
    · dsimp only [Fin.zero_eta, Λ, Matrix.cons_val_zero]
      rw [fderiv_sub_const, fderiv_const_sub, hf_sq, neg_zero, zero_apply]
    · dsimp only [Fin.mk_one, Λ, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [fderiv_add_const, fderiv_const_add, hf_sq, zero_apply]
    · dsimp only [Fin.reduceFinMk, Λ, Matrix.cons_val]
      rw [fderiv_sub_const, fderiv_const_sub, hf_sq, neg_zero, zero_apply]
    · dsimp only [Fin.reduceFinMk, Λ, Matrix.cons_val]
      rw [fderiv_add_const, fderiv_const_add, hf_sq, zero_apply]
  all_goals
    simp only [h0, h1, h2, h3, Λ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

end DeformedHeavenlyIntegrability

end Papers.arxiv_2212_11013
