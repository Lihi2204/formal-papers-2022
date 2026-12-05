module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Yamabe Solitons on Conformal
   Almost Contact Complex Riemannian Manifolds with Vertical Torse-Forming Vector Field",
   arXiv:2212.10982 (v1), https://arxiv.org/abs/2212.10982, DOI:
   https://doi.org/10.3390/axioms12010044. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10982.AccRConformal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Transformed Fundamental Tensor `F̄` and Lee Forms Under accR Transformations

Koszul-formula derivation of the transformed fundamental `(0, 3)`-tensor `F̄` under a contact
conformal (accR) transformation `(u, v, w)` and proof of the three Lee-form transformation laws
`θ̄ = θ + 2n α`, `θ̄^* = θ^* + 2n β`, and `ω̄ = ω + dw ∘ φ` (`\label{ttbartt}` of Manev,
`arXiv:2212.10982v1`).

## Main declarations

- `accRTransform_tensorF`: general formula for `2 F̄(X, Y, Z)` under `(u, v, w)`.
- `accRTransform_leeFormOmega`: `ω̄(Z) = ω(Z) + dw(φ Z)`.
- `accRTransform_leeFormTheta`: `θ̄(Z) = θ(Z) + 2n α(Z)`.
- `accRTransform_leeFormThetaStar`: `θ̄^*(Z) = θ^*(Z) + 2n β(Z)`.

## Source correspondence

- `main.tex` (`arXiv:2212.10982v1`, Section 2.2):
  - `\label{ff}` (Koszul derivation of `F̄`): `accRTransform_tensorF`.
  - `\label{ttbartt}`: `accRTransform_leeFormTheta`, `accRTransform_leeFormThetaStar`,
    `accRTransform_leeFormOmega`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2212_10982

open TauCeti.Manifold

section KoszulAndLeeForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_comp_hasDerivAt {g : ℝ → ℝ} {g' : ℝ} {f : M → ℝ} {x : M}
    (hg : HasDerivAt g g' (f x)) (hf : MDifferentiableAt I 𝓘(ℝ) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ g (f y)) x X = g' * mvfderiv I f x X := by
  have hcomp := congrArg (fun L ↦ L X) (TauCeti.mvfderiv_scalar_comp hf hg.differentiableAt)
  simp only [Function.comp_def, hg.deriv] at hcomp
  exact hcomp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma koszulBilinear_add_metric
    (F₁ F₂ : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    {A B C : Π y : M, TangentSpace I y} {x : M}
    (h1BC : MDiffAt (fun y ↦ F₁ y (B y) (C y)) x) (h2BC : MDiffAt (fun y ↦ F₂ y (B y) (C y)) x)
    (h1CA : MDiffAt (fun y ↦ F₁ y (C y) (A y)) x) (h2CA : MDiffAt (fun y ↦ F₂ y (C y) (A y)) x)
    (h1AB : MDiffAt (fun y ↦ F₁ y (A y) (B y)) x) (h2AB : MDiffAt (fun y ↦ F₂ y (A y) (B y)) x) :
    TauCeti.Manifold.koszulBilinear I (fun y ↦ F₁ y + F₂ y) A B C x =
      TauCeti.Manifold.koszulBilinear I F₁ A B C x +
        TauCeti.Manifold.koszulBilinear I F₂ A B C x := by
  simp only [TauCeti.Manifold.koszulBilinear_apply, add_apply,
    mvfderiv_fun_add h1BC h2BC, mvfderiv_fun_add h1CA h2CA, mvfderiv_fun_add h1AB h2AB]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma koszulBilinear_smul_metric (f : M → ℝ)
    (B : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hf : MDiffAt f x) (hB : MDiffAt (fun y ↦ B y (Y y) (Z y)) x)
    (hBCA : MDiffAt (fun y ↦ B y (Z y) (X y)) x) (hABC : MDiffAt (fun y ↦ B y (X y) (Y y)) x) :
    TauCeti.Manifold.koszulBilinear I (fun y ↦ f y • B y) X Y Z x =
      f x * TauCeti.Manifold.koszulBilinear I B X Y Z x +
        mvfderiv I f x (X x) * B x (Y x) (Z x) +
        mvfderiv I f x (Y x) * B x (Z x) (X x) -
        mvfderiv I f x (Z x) * B x (X x) (Y x) := by
  simp only [TauCeti.Manifold.koszulBilinear_apply, smul_apply, smul_eq_mul,
    mvfderiv_fun_mul hf hB, mvfderiv_fun_mul hf hBCA, mvfderiv_fun_mul hf hABC, add_apply]
  ring

private def phiMetricCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (S.metric x).comp (S.φCLM x)

private lemma phiMetricCLM_apply (x : M) (X Y : TangentSpace I x) :
    phiMetricCLM S x X Y = S.metric x X (S.φ x Y) := by
  change S.metric x (S.φ x X) Y = _; exact S.metric_φ_apply x X Y

private lemma koszulBilinear_metric_diff {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    TauCeti.Manifold.koszulBilinear I S.metric X (fun y ↦ S.φ y (Y y)) Z x -
      TauCeti.Manifold.koszulBilinear I S.metric X Y (fun y ↦ S.φ y (Z y)) x =
      2 * S.tensorF x (X x) (Y x) (Z x) := by
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hφZ : MDiffAt (T% fun y ↦ S.φ y (Z y)) x := S.mdifferentiableAt_φ_apply hZ
  have hk1 := S.metric.two_apply_leviCivitaConnection_eq_koszul hX hφY hZ
  have hk2 := S.metric.two_apply_leviCivitaConnection_eq_koszul hX hY hφZ
  rw [← S.cov_def, ContMDiffNondegenerateMetric.koszul_apply,
    ← TauCeti.Manifold.koszulBilinear_apply] at hk1 hk2
  rw [← hk1, ← hk2, ← S.metric_φ_apply x (S.cov Y x (X x)) (Z x), S.tensorF_apply hY (X x) (Z x),
    map_sub, sub_apply]
  ring

private lemma koszulBilinear_phiMetric_apply {A B C : Π y : M, TangentSpace I y} {x : M}
    (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x) :
    TauCeti.Manifold.koszulBilinear I (phiMetricCLM S) A B C x =
      2 * S.metric x (S.cov B x (A x)) (S.φ x (C x)) +
        S.tensorF x (A x) (B x) (C x) + S.tensorF x (B x) (A x) (C x) -
        S.tensorF x (C x) (A x) (B x) := by
  have hφA : MDiffAt (T% fun y ↦ S.φ y (A y)) x := S.mdifferentiableAt_φ_apply hA
  have hφB : MDiffAt (T% fun y ↦ S.φ y (B y)) x := S.mdifferentiableAt_φ_apply hB
  have hφC : MDiffAt (T% fun y ↦ S.φ y (C y)) x := S.mdifferentiableAt_φ_apply hC
  have heq (U V : Π y : M, TangentSpace I y) :
      (fun y ↦ phiMetricCLM S y (U y) (V y)) = fun y ↦ S.metric y (U y) (S.φ y (V y)) :=
    funext fun y ↦ phiMetricCLM_apply S y (U y) (V y)
  have ht : ∀ {U V : Π y : M, TangentSpace I y} {y : M},
      MDiffAt (T% U) y → MDiffAt (T% V) y →
        S.cov V y (U y) - S.cov U y (V y) = mlieBracket I U V y :=
    (torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion
  have hAB : mlieBracket I A B x = S.cov B x (A x) - S.cov A x (B x) := (ht hA hB).symm
  have hAC : mlieBracket I A C x = S.cov C x (A x) - S.cov A x (C x) := (ht hA hC).symm
  have hBC : mlieBracket I B C x = S.cov C x (B x) - S.cov B x (C x) := (ht hB hC).symm
  rw [TauCeti.Manifold.koszulBilinear_apply, heq, heq, heq,
    S.isMetricCompatible.mvfderiv_eq hB hφC (A x),
    S.isMetricCompatible.mvfderiv_eq hC hφA (B x),
    S.isMetricCompatible.mvfderiv_eq hA hφB (C x),
    phiMetricCLM_apply, phiMetricCLM_apply, phiMetricCLM_apply, hAB, hAC, hBC]
  have hFA : S.metric x (B x) (S.cov (fun y ↦ S.φ y (C y)) x (A x)) =
      S.tensorF x (A x) (B x) (C x) + S.metric x (B x) (S.φ x (S.cov C x (A x))) := by
    rw [S.tensorF_comm_right, S.tensorF_apply hC (A x) (B x),
      S.metric.apply_comm x (B x) (S.cov (fun y ↦ S.φ y (C y)) x (A x)),
      S.metric.apply_comm x (B x) (S.φ x (S.cov C x (A x))), map_sub, sub_apply]
    ring
  have hFB : S.metric x (C x) (S.cov (fun y ↦ S.φ y (A y)) x (B x)) =
      S.tensorF x (B x) (A x) (C x) + S.metric x (C x) (S.φ x (S.cov A x (B x))) := by
    rw [S.tensorF_apply hA (B x) (C x),
      S.metric.apply_comm x (C x) (S.cov (fun y ↦ S.φ y (A y)) x (B x)),
      S.metric.apply_comm x (C x) (S.φ x (S.cov A x (B x))), map_sub, sub_apply]
    ring
  have hFC : S.metric x (A x) (S.cov (fun y ↦ S.φ y (B y)) x (C x)) =
      S.tensorF x (C x) (A x) (B x) + S.metric x (A x) (S.φ x (S.cov B x (C x))) := by
    rw [S.tensorF_comm_right x (C x) (A x) (B x), S.tensorF_apply hB (C x) (A x),
      S.metric.apply_comm x (A x) (S.cov (fun y ↦ S.φ y (B y)) x (C x)),
      S.metric.apply_comm x (A x) (S.φ x (S.cov B x (C x))), map_sub, sub_apply]
    ring
  rw [hFA, hFB, hFC,
    S.metric.apply_comm x (B x) (S.φ x (S.cov C x (A x))),
    S.metric.apply_comm x (C x) (S.φ x (S.cov A x (B x))),
    S.metric.apply_comm x (A x) (S.φ x (S.cov B x (C x)))]
  simp only [map_sub, sub_apply, S.metric_φ_apply]
  ring

private lemma koszulBilinear_phiMetric_diff {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    TauCeti.Manifold.koszulBilinear I (phiMetricCLM S) X (fun y ↦ S.φ y (Y y)) Z x -
      TauCeti.Manifold.koszulBilinear I (phiMetricCLM S) X Y (fun y ↦ S.φ y (Z y)) x =
      S.tensorF x (S.φ x (Y x)) (Z x) (X x) - S.tensorF x (Y x) (S.φ x (Z x)) (X x) +
        S.tensorF x (X x) (S.φ x (Y x)) (Z x) + S.tensorF x (S.φ x (Z x)) (Y x) (X x) -
        S.tensorF x (Z x) (S.φ x (Y x)) (X x) + S.tensorF x (X x) (Y x) (S.φ x (Z x)) := by
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hφZ : MDiffAt (T% fun y ↦ S.φ y (Z y)) x := S.mdifferentiableAt_φ_apply hZ
  rw [koszulBilinear_phiMetric_apply S hX hφY hZ, koszulBilinear_phiMetric_apply S hX hY hφZ]
  have hcov : S.metric x (S.cov (fun y ↦ S.φ y (Y y)) x (X x)) (S.φ x (Z x)) -
      S.metric x (S.cov Y x (X x)) (S.φ x (S.φ x (Z x))) =
      S.tensorF x (X x) (Y x) (S.φ x (Z x)) := by
    rw [S.tensorF_apply hY (X x) (S.φ x (Z x)), map_sub, sub_apply,
      S.metric_φ_apply x (S.cov Y x (X x)) (S.φ x (Z x))]
  rw [S.tensorF_comm_right x (S.φ x (Y x)) (X x) (Z x),
    S.tensorF_comm_right x (Z x) (X x) (S.φ x (Y x)),
    S.tensorF_comm_right x (Y x) (X x) (S.φ x (Z x)),
    S.tensorF_comm_right x (S.φ x (Z x)) (X x) (Y x)]
  linear_combination 2 * hcov

private lemma koszulBilinear_etaTensor_diff {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    TauCeti.Manifold.koszulBilinear I S.etaTensor X (fun y ↦ S.φ y (Y y)) Z x -
      TauCeti.Manifold.koszulBilinear I S.etaTensor X Y (fun y ↦ S.φ y (Z y)) x =
      (S.tensorF x (X x) (Y x) (S.ξ x) + S.tensorF x (S.φ x (Y x)) (S.φ x (X x)) (S.ξ x)) *
          S.η x (Z x) +
        (S.tensorF x (X x) (Z x) (S.ξ x) + S.tensorF x (S.φ x (Z x)) (S.φ x (X x)) (S.ξ x)) *
          S.η x (Y x) +
        (S.tensorF x (Y x) (Z x) (S.ξ x) + S.tensorF x (S.φ x (Z x)) (S.φ x (Y x)) (S.ξ x) +
          S.tensorF x (Z x) (Y x) (S.ξ x) + S.tensorF x (S.φ x (Y x)) (S.φ x (Z x)) (S.ξ x)) *
          S.η x (X x) := by
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hφZ : MDiffAt (T% fun y ↦ S.φ y (Z y)) x := S.mdifferentiableAt_φ_apply hZ
  have hpair (U V : Π y : M, TangentSpace I y) :
      (fun y ↦ S.etaTensor y (U y) (V y)) = fun y ↦ S.η y (U y) * S.η y (V y) :=
    funext fun y ↦ S.etaTensor_apply y (U y) (V y)
  have hd (U V : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x)
      (W : TangentSpace I x) :
      mvfderiv I (fun y ↦ S.etaTensor y (U y) (V y)) x W =
        (S.tensorF x W (S.φ x (U x)) (S.ξ x) + S.η x (S.cov U x W)) * S.η x (V x) +
          S.η x (U x) * (S.tensorF x W (S.φ x (V x)) (S.ξ x) + S.η x (S.cov V x W)) := by
    rw [hpair, mvfderiv_fun_mul (S.mdifferentiableAt_η_apply hU) (S.mdifferentiableAt_η_apply hV),
      add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, eq_add_of_sub_eq (S.covDerivEta_eq_tensorF hU W),
      eq_add_of_sub_eq (S.covDerivEta_eq_tensorF hV W)]
    ring
  have ht : ∀ {U V : Π y : M, TangentSpace I y} {y : M},
      MDiffAt (T% U) y → MDiffAt (T% V) y →
        S.cov V y (U y) - S.cov U y (V y) = mlieBracket I U V y :=
    (torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion
  have hφφ (a b : TangentSpace I x) :
      S.tensorF x a (S.φ x (S.φ x b)) (S.ξ x) = -S.tensorF x a b (S.ξ x) := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul]
    change -(S.tensorF x a b (S.ξ x)) + S.η x b * S.tensorF x a (S.ξ x) (S.ξ x) =
      -S.tensorF x a b (S.ξ x)
    rw [S.tensorF_ξ_ξ, mul_zero, add_zero]
  have h1 : TauCeti.Manifold.koszulBilinear I S.etaTensor X (fun y ↦ S.φ y (Y y)) Z x =
      (S.tensorF x (X x) (Y x) (S.ξ x) + S.tensorF x (S.φ x (Y x)) (S.φ x (X x)) (S.ξ x)) *
          S.η x (Z x) +
        (S.tensorF x (Z x) (Y x) (S.ξ x) + S.tensorF x (S.φ x (Y x)) (S.φ x (Z x)) (S.ξ x)) *
          S.η x (X x) := by
    rw [TauCeti.Manifold.koszulBilinear_apply, hd (fun y ↦ S.φ y (Y y)) Z hφY hZ (X x),
      hd Z X hZ hX (S.φ x (Y x)), hd X (fun y ↦ S.φ y (Y y)) hX hφY (Z x),
      S.etaTensor_apply, S.etaTensor_apply, S.etaTensor_apply,
      ← ht hX hφY, ← ht hX hZ, ← ht hφY hZ, map_sub, map_sub, map_sub]
    have hηφY : S.η x (S.cov (fun y ↦ S.φ y (Y y)) x (X x)) =
        S.tensorF x (X x) (Y x) (S.ξ x) := by
      have h0 := S.covDerivEta_eq_tensorF hφY (X x)
      have hz : (fun y ↦ S.η y (S.φ y (Y y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (Y y)
      rw [hz, mvfderiv_const, zero_apply, zero_sub, hφφ] at h0
      linarith
    rw [S.η_φ, hφφ (X x) (Y x), hφφ (Z x) (Y x), hηφY]
    ring
  have h2 : TauCeti.Manifold.koszulBilinear I S.etaTensor X Y (fun y ↦ S.φ y (Z y)) x =
      -(S.tensorF x (X x) (Z x) (S.ξ x) + S.tensorF x (S.φ x (Z x)) (S.φ x (X x)) (S.ξ x)) *
          S.η x (Y x) -
        (S.tensorF x (Y x) (Z x) (S.ξ x) + S.tensorF x (S.φ x (Z x)) (S.φ x (Y x)) (S.ξ x)) *
          S.η x (X x) := by
    rw [TauCeti.Manifold.koszulBilinear_apply, hd Y (fun y ↦ S.φ y (Z y)) hY hφZ (X x),
      hd (fun y ↦ S.φ y (Z y)) X hφZ hX (Y x), hd X Y hX hY (S.φ x (Z x)),
      S.etaTensor_apply, S.etaTensor_apply, S.etaTensor_apply,
      ← ht hX hY, ← ht hX hφZ, ← ht hY hφZ, map_sub, map_sub, map_sub]
    have hηφZ : S.η x (S.cov (fun y ↦ S.φ y (Z y)) x (X x)) =
        S.tensorF x (X x) (Z x) (S.ξ x) := by
      have h0 := S.covDerivEta_eq_tensorF hφZ (X x)
      have hz : (fun y ↦ S.η y (S.φ y (Z y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_φ y (Z y)
      rw [hz, mvfderiv_const, zero_apply, zero_sub, hφφ] at h0
      linarith
    rw [S.η_φ, hφφ (X x) (Z x), hφφ (Y x) (Z x), hηφZ]
    ring
  rw [h1, h2]
  ring

/-- General formula for the transformed fundamental tensor `2 F̄(X, Y, Z)` under an accR
transformation `(u, v, w)`, derived directly from the Koszul formula. -/
theorem accRTransform_tensorF [T2Space M] {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (X Y Z : TangentSpace I x) :
    2 * (accRTransform S u v w hu hv hw).tensorF x X Y Z =
      2 * Real.exp (2 * u x) * Real.cos (2 * v x) * S.tensorF x X Y Z +
        Real.exp (2 * u x) * Real.sin (2 * v x) *
          (S.tensorF x (S.φ x Y) Z X - S.tensorF x Y (S.φ x Z) X +
            S.tensorF x X (S.φ x Y) (S.ξ x) * S.η x Z +
            S.tensorF x (S.φ x Z) Y X - S.tensorF x Z (S.φ x Y) X +
            S.tensorF x X (S.φ x Z) (S.ξ x) * S.η x Y) +
        (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) *
          ((S.tensorF x X Y (S.ξ x) + S.tensorF x (S.φ x Y) (S.φ x X) (S.ξ x)) * S.η x Z +
            (S.tensorF x X Z (S.ξ x) + S.tensorF x (S.φ x Z) (S.φ x X) (S.ξ x)) * S.η x Y +
            (S.tensorF x Y Z (S.ξ x) + S.tensorF x (S.φ x Z) (S.φ x Y) (S.ξ x) +
              S.tensorF x Z Y (S.ξ x) + S.tensorF x (S.φ x Y) (S.φ x Z) (S.ξ x)) * S.η x X) -
        2 * Real.exp (2 * u x) *
          (Real.cos (2 * v x) * accRAlpha S u v x Z + Real.sin (2 * v x) * accRBeta S u v x Z) *
            S.metric x (S.φ x X) (S.φ x Y) -
        2 * Real.exp (2 * u x) *
          (Real.cos (2 * v x) * accRAlpha S u v x Y + Real.sin (2 * v x) * accRBeta S u v x Y) *
            S.metric x (S.φ x X) (S.φ x Z) -
        2 * Real.exp (2 * u x) *
          (Real.cos (2 * v x) * accRBeta S u v x Z - Real.sin (2 * v x) * accRAlpha S u v x Z) *
            S.metric x X (S.φ x Y) -
        2 * Real.exp (2 * u x) *
          (Real.cos (2 * v x) * accRBeta S u v x Y - Real.sin (2 * v x) * accRAlpha S u v x Y) *
            S.metric x X (S.φ x Z) +
        2 * Real.exp (2 * w x) * S.η x X *
          (S.η x Y * mvfderiv I w x (S.φ x Z) + S.η x Z * mvfderiv I w x (S.φ x Y)) := by
  let barS := accRTransform S u v w hu hv hw
  obtain ⟨Xf, hXf, rfl⟩ := exists_contMDiff_section_eq I E ∞ X
  obtain ⟨Yf, hYf, rfl⟩ := exists_contMDiff_section_eq I E ∞ Y
  obtain ⟨Zf, hZf, rfl⟩ := exists_contMDiff_section_eq I E ∞ Z
  have hX : MDiffAt (T% Xf) x := (hXf x).mdifferentiableAt (by simp)
  have hY : MDiffAt (T% Yf) x := (hYf x).mdifferentiableAt (by simp)
  have hZ : MDiffAt (T% Zf) x := (hZf x).mdifferentiableAt (by simp)
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Yf y)) x := S.mdifferentiableAt_φ_apply hY
  have hφZ : MDiffAt (T% fun y ↦ S.φ y (Zf y)) x := S.mdifferentiableAt_φ_apply hZ
  have hu_d : MDifferentiableAt I 𝓘(ℝ) u x := (hu x).mdifferentiableAt (by simp)
  have hv_d : MDifferentiableAt I 𝓘(ℝ) v x := (hv x).mdifferentiableAt (by simp)
  have hw_d : MDifferentiableAt I 𝓘(ℝ) w x := (hw x).mdifferentiableAt (by simp)
  let p : M → ℝ := fun y ↦ Real.exp (2 * u y) * Real.cos (2 * v y)
  let q : M → ℝ := fun y ↦ Real.exp (2 * u y) * Real.sin (2 * v y)
  let r : M → ℝ := fun y ↦ Real.exp (2 * w y) - Real.exp (2 * u y) * Real.cos (2 * v y)
  have h_exp2 (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
      MDiffAt (fun y ↦ Real.exp (2 * f y)) x :=
    ((Real.contDiff_exp.of_le le_top).comp_contMDiff (contMDiff_const.mul hf) x).mdifferentiableAt
      (by simp)
  have hcos_d : MDiffAt (fun y ↦ Real.cos (2 * v y)) x :=
    (((Real.contDiff_cos.of_le le_top).comp_contMDiff
      (contMDiff_const.mul hv)) x).mdifferentiableAt (by simp)
  have hsin_d : MDiffAt (fun y ↦ Real.sin (2 * v y)) x :=
    (((Real.contDiff_sin.of_le le_top).comp_contMDiff
      (contMDiff_const.mul hv)) x).mdifferentiableAt (by simp)
  have hp_d : MDiffAt p x := (h_exp2 u hu).mul hcos_d
  have hq_d : MDiffAt q x := (h_exp2 u hu).mul hsin_d
  have hr_d : MDiffAt r x := (h_exp2 w hw).sub hp_d
  have hdp (W : TangentSpace I x) :
      mvfderiv I p x W =
        2 * Real.exp (2 * u x) * Real.cos (2 * v x) * mvfderiv I u x W -
          2 * Real.exp (2 * u x) * Real.sin (2 * v x) * mvfderiv I v x W := by
    have he := mvfderiv_comp_hasDerivAt (g := fun t ↦ Real.exp (2 * t))
      (by simpa using ((hasDerivAt_id (u x)).const_mul 2).exp) hu_d W
    have hc := mvfderiv_comp_hasDerivAt (g := fun t ↦ Real.cos (2 * t))
      (by simpa using ((hasDerivAt_id (v x)).const_mul 2).cos) hv_d W
    have hmul := mvfderiv_fun_mul (h_exp2 u hu) hcos_d
    have hmulW := congrArg (fun L ↦ L W) hmul
    simp only [add_apply, smul_apply, smul_eq_mul, he, hc] at hmulW
    linarith
  have hdq (W : TangentSpace I x) :
      mvfderiv I q x W =
        2 * Real.exp (2 * u x) * Real.sin (2 * v x) * mvfderiv I u x W +
          2 * Real.exp (2 * u x) * Real.cos (2 * v x) * mvfderiv I v x W := by
    have he := mvfderiv_comp_hasDerivAt (g := fun t ↦ Real.exp (2 * t))
      (by simpa using ((hasDerivAt_id (u x)).const_mul 2).exp) hu_d W
    have hs := mvfderiv_comp_hasDerivAt (g := fun t ↦ Real.sin (2 * t))
      (by simpa using ((hasDerivAt_id (v x)).const_mul 2).sin) hv_d W
    have hmul := mvfderiv_fun_mul (h_exp2 u hu) hsin_d
    have hmulW := congrArg (fun L ↦ L W) hmul
    simp only [add_apply, smul_apply, smul_eq_mul, he, hs] at hmulW
    linarith
  have hdr (W : TangentSpace I x) :
      mvfderiv I r x W = 2 * Real.exp (2 * w x) * mvfderiv I w x W - mvfderiv I p x W := by
    have he := mvfderiv_comp_hasDerivAt (g := fun t ↦ Real.exp (2 * t))
      (by simpa using ((hasDerivAt_id (w x)).const_mul 2).exp) hw_d W
    have hsub := mvfderiv_fun_sub (h_exp2 w hw) hp_d
    have hsubW := congrArg (fun L ↦ L W) hsub
    dsimp only [r, p] at hsubW ⊢
    simp only [sub_apply, he] at hsubW
    linarith
  have hbarg : (fun y ↦ (accRTransform S u v w hu hv hw).metric y) =
      fun y ↦ p y • S.metric y + q y • phiMetricCLM S y + r y • S.etaTensor y := by
    ext y A B
    simp only [add_apply, smul_apply, smul_eq_mul,
      accRTransform_metric_apply, phiMetricCLM_apply, S.etaTensor_apply, p, q, r]
  have hphi_d (U V : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x)
      (hV : MDiffAt (T% V) x) : MDiffAt (fun y ↦ phiMetricCLM S y (U y) (V y)) x := by
    have heq : (fun y ↦ phiMetricCLM S y (U y) (V y)) =
        fun y ↦ S.metric y (U y) (S.φ y (V y)) := funext fun y ↦ phiMetricCLM_apply S y _ _
    rw [heq]; exact S.metric.mdifferentiableAt_apply hU (S.mdifferentiableAt_φ_apply hV)
  have heta_d (U V : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x)
      (hV : MDiffAt (T% V) x) : MDiffAt (fun y ↦ S.etaTensor y (U y) (V y)) x := by
    have heq : (fun y ↦ S.etaTensor y (U y) (V y)) = fun y ↦ S.η y (U y) * S.η y (V y) :=
      funext fun y ↦ S.etaTensor_apply y _ _
    rw [heq]; exact (S.mdifferentiableAt_η_apply hU).mul (S.mdifferentiableAt_η_apply hV)
  have hkoszul_eq (A B C : Π y : M, TangentSpace I y)
      (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x) :
      barS.metric.koszul A B C x =
        p x * TauCeti.Manifold.koszulBilinear I S.metric A B C x +
          q x * TauCeti.Manifold.koszulBilinear I (phiMetricCLM S) A B C x +
          r x * TauCeti.Manifold.koszulBilinear I S.etaTensor A B C x +
          (mvfderiv I p x (A x) * S.metric x (B x) (C x) +
            mvfderiv I p x (B x) * S.metric x (C x) (A x) -
            mvfderiv I p x (C x) * S.metric x (A x) (B x)) +
          (mvfderiv I q x (A x) * S.metric x (B x) (S.φ x (C x)) +
            mvfderiv I q x (B x) * S.metric x (C x) (S.φ x (A x)) -
            mvfderiv I q x (C x) * S.metric x (A x) (S.φ x (B x))) +
          (mvfderiv I r x (A x) * (S.η x (B x) * S.η x (C x)) +
            mvfderiv I r x (B x) * (S.η x (C x) * S.η x (A x)) -
            mvfderiv I r x (C x) * (S.η x (A x) * S.η x (B x))) := by
    have hsmul_d (f : M → ℝ) (F₀ : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (hf : MDiffAt f x) (U V : Π y : M, TangentSpace I y)
        (hF : MDiffAt (fun y ↦ F₀ y (U y) (V y)) x) :
        MDiffAt (fun y ↦ (f y • F₀ y) (U y) (V y)) x := hf.mul hF
    have hsum1 : MDiffAt (fun y ↦ (p y • S.metric y + q y • phiMetricCLM S y) (B y) (C y)) x :=
      (hsmul_d p S.metric hp_d B C (S.metric.mdifferentiableAt_apply hB hC)).add
        (hsmul_d q (phiMetricCLM S) hq_d B C (hphi_d B C hB hC))
    have hsum2 : MDiffAt (fun y ↦ (p y • S.metric y + q y • phiMetricCLM S y) (C y) (A y)) x :=
      (hsmul_d p S.metric hp_d C A (S.metric.mdifferentiableAt_apply hC hA)).add
        (hsmul_d q (phiMetricCLM S) hq_d C A (hphi_d C A hC hA))
    have hsum3 : MDiffAt (fun y ↦ (p y • S.metric y + q y • phiMetricCLM S y) (A y) (B y)) x :=
      (hsmul_d p S.metric hp_d A B (S.metric.mdifferentiableAt_apply hA hB)).add
        (hsmul_d q (phiMetricCLM S) hq_d A B (hphi_d A B hA hB))
    dsimp only [barS]
    rw [ContMDiffNondegenerateMetric.koszul_apply, ← TauCeti.Manifold.koszulBilinear_apply,
      show (⇑(accRTransform S u v w hu hv hw).metric.toContMDiffSection) =
        fun y ↦ (accRTransform S u v w hu hv hw).metric.toContMDiffSection y from rfl,
      hbarg,
      koszulBilinear_add_metric _ _ hsum1
        (hsmul_d r S.etaTensor hr_d B C (heta_d B C hB hC)) hsum2
        (hsmul_d r S.etaTensor hr_d C A (heta_d C A hC hA)) hsum3
        (hsmul_d r S.etaTensor hr_d A B (heta_d A B hA hB)),
      koszulBilinear_add_metric _ _
        (hsmul_d p S.metric hp_d B C (S.metric.mdifferentiableAt_apply hB hC))
        (hsmul_d q (phiMetricCLM S) hq_d B C (hphi_d B C hB hC))
        (hsmul_d p S.metric hp_d C A (S.metric.mdifferentiableAt_apply hC hA))
        (hsmul_d q (phiMetricCLM S) hq_d C A (hphi_d C A hC hA))
        (hsmul_d p S.metric hp_d A B (S.metric.mdifferentiableAt_apply hA hB))
        (hsmul_d q (phiMetricCLM S) hq_d A B (hphi_d A B hA hB)),
      koszulBilinear_smul_metric p S.metric hp_d (S.metric.mdifferentiableAt_apply hB hC)
        (S.metric.mdifferentiableAt_apply hC hA) (S.metric.mdifferentiableAt_apply hA hB),
      koszulBilinear_smul_metric q (phiMetricCLM S) hq_d (hphi_d B C hB hC)
        (hphi_d C A hC hA) (hphi_d A B hA hB),
      koszulBilinear_smul_metric r S.etaTensor hr_d (heta_d B C hB hC)
        (heta_d C A hC hA) (heta_d A B hA hB)]
    simp only [phiMetricCLM_apply, S.etaTensor_apply]
    ring
  have hbarF : 2 * barS.tensorF x (Xf x) (Yf x) (Zf x) =
      barS.metric.koszul Xf (fun y ↦ S.φ y (Yf y)) Zf x -
        barS.metric.koszul Xf Yf (fun y ↦ S.φ y (Zf y)) x := by
    have hk1 := barS.metric.two_apply_leviCivitaConnection_eq_koszul hX hφY hZ
    have hk2 := barS.metric.two_apply_leviCivitaConnection_eq_koszul hX hY hφZ
    rw [← barS.cov_def] at hk1 hk2
    rw [barS.tensorF_apply hY (Xf x) (Zf x), map_sub, sub_apply,
      barS.metric_φ_apply x (barS.cov Yf x (Xf x)) (Zf x)]
    change 2 * (barS.metric x (barS.cov (fun x ↦ S.φ x (Yf x)) x (Xf x)) (Zf x) -
      barS.metric x (barS.cov Yf x (Xf x)) (S.φ x (Zf x))) =
      barS.metric.koszul Xf (fun x ↦ S.φ x (Yf x)) Zf x -
        barS.metric.koszul Xf Yf (fun x ↦ S.φ x (Zf x)) x
    rw [mul_sub, hk1, hk2]
  rw [hbarF, hkoszul_eq Xf (fun y ↦ S.φ y (Yf y)) Zf hX hφY hZ,
    hkoszul_eq Xf Yf (fun y ↦ S.φ y (Zf y)) hX hY hφZ]
  have hm_diff := koszulBilinear_metric_diff S hX hY hZ
  have hpm_diff := koszulBilinear_phiMetric_diff S hX hY hZ
  have heta_diff := koszulBilinear_etaTensor_diff S hX hY hZ
  have hF_φ_add : S.tensorF x (Xf x) (S.φ x (Yf x)) (Zf x) +
      S.tensorF x (Xf x) (Yf x) (S.φ x (Zf x)) =
      S.tensorF x (Xf x) (S.φ x (Yf x)) (S.ξ x) * S.η x (Zf x) +
        S.tensorF x (Xf x) (S.φ x (Zf x)) (S.ξ x) * S.η x (Yf x) := by
    have h1' := S.tensorF_φ_φ x (Xf x) (S.φ x (Yf x)) (Zf x)
    rw [S.η_φ, zero_mul, sub_zero, S.φ_apply_φ, map_add, map_neg, map_smul] at h1'
    change -(S.tensorF x (Xf x) (Yf x) (S.φ x (Zf x))) +
        S.η x (Yf x) * S.tensorF x (Xf x) (S.ξ x) (S.φ x (Zf x)) =
      S.tensorF x (Xf x) (S.φ x (Yf x)) (Zf x) -
        S.η x (Zf x) * S.tensorF x (Xf x) (S.φ x (Yf x)) (S.ξ x) at h1'
    rw [S.tensorF_comm_right x (Xf x) (S.ξ x) (S.φ x (Zf x))] at h1'
    linarith
  have h1 : S.metric x (Yf x) (S.φ x (Zf x)) = S.metric x (S.φ x (Yf x)) (Zf x) :=
    (S.metric_φ_apply x (Yf x) (Zf x)).symm
  have h2 : S.metric x (S.φ x (Yf x)) (S.φ x (Zf x)) = S.metric x (Yf x) (S.φ x (S.φ x (Zf x))) :=
    S.metric_φ_apply x (Yf x) (S.φ x (Zf x))
  have h3 : S.metric x (Xf x) (S.φ x (S.φ x (Yf x))) = S.metric x (S.φ x (Xf x)) (S.φ x (Yf x)) :=
    (S.metric_φ_apply x (Xf x) (S.φ x (Yf x))).symm
  have h4 : S.metric x (Zf x) (S.φ x (Xf x)) = S.metric x (Xf x) (S.φ x (Zf x)) := by
    rw [S.metric.apply_comm, S.metric_φ_apply]
  have h5 : S.metric x (S.φ x (Zf x)) (S.φ x (Xf x)) = S.metric x (S.φ x (Xf x)) (S.φ x (Zf x)) :=
    S.metric.apply_comm x _ _
  have h5' : S.metric x (S.φ x (Zf x)) (Xf x) = S.metric x (Xf x) (S.φ x (Zf x)) :=
    S.metric.apply_comm x _ _
  have h6 : S.metric x (Zf x) (Xf x) = S.metric x (Xf x) (Zf x) := S.metric.apply_comm x _ _
  have h7 : S.metric x (Xf x) (Zf x) - S.η x (Xf x) * S.η x (Zf x) =
      -S.metric x (S.φ x (Xf x)) (S.φ x (Zf x)) := by
    rw [S.metric_φ_φ']; ring
  have h8 : S.metric x (Xf x) (Yf x) - S.η x (Xf x) * S.η x (Yf x) =
      -S.metric x (S.φ x (Xf x)) (S.φ x (Yf x)) := by
    rw [S.metric_φ_φ']; ring
  simp only [S.η_φ, hdp, hdq, hdr, accRAlpha_apply, accRBeta_apply, p, q, r,
    h1, h2, h3, h4, h5, h5', h6]
  linear_combination
    (Real.exp (2 * u x) * Real.cos (2 * v x)) * hm_diff +
    (Real.exp (2 * u x) * Real.sin (2 * v x)) * hpm_diff +
    (Real.exp (2 * u x) * Real.sin (2 * v x)) * hF_φ_add +
    (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) * heta_diff +
    (2 * Real.exp (2 * u x) * (Real.cos (2 * v x) * mvfderiv I u x (S.φ x (Yf x)) -
      Real.sin (2 * v x) * mvfderiv I v x (S.φ x (Yf x)))) * h7 +
    (2 * Real.exp (2 * u x) * (Real.cos (2 * v x) * mvfderiv I u x (S.φ x (Zf x)) -
      Real.sin (2 * v x) * mvfderiv I v x (S.φ x (Zf x)))) * h8

/-- Transformation law for the Lee `1`-form `ω`: `ω̄ = ω + dw ∘ φ`. -/
theorem accRTransform_leeFormOmega [T2Space M] {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (Z : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).leeFormOmega x Z =
      S.leeFormOmega x Z + mvfderiv I w x (S.φ x Z) := by
  let barS := accRTransform S u v w hu hv hw
  have hbarF := accRTransform_tensorF S hu hv hw x (S.ξ x) (S.ξ x) Z
  have hFξ : S.tensorF x (S.ξ x) (S.ξ x) (S.ξ x) = 0 := S.tensorF_ξ_ξ x (S.ξ x)
  have hFφZ : S.tensorF x (S.φ x Z) (S.ξ x) (S.ξ x) = 0 := S.tensorF_ξ_ξ x (S.φ x Z)
  have hFZ : S.tensorF x Z (S.ξ x) (S.ξ x) = 0 := S.tensorF_ξ_ξ x Z
  have hFcomm : S.tensorF x (S.ξ x) Z (S.ξ x) = S.leeFormOmega x Z := by
    rw [S.tensorF_comm_right, S.leeFormOmega_apply]
  have hφZ_comm : S.tensorF x (S.ξ x) (S.φ x Z) (S.ξ x) = S.tensorF x (S.ξ x) (S.ξ x) (S.φ x Z) :=
    S.tensorF_comm_right x (S.ξ x) (S.φ x Z) (S.ξ x)
  simp only [S.φ_ξ, S.η_ξ, map_zero, LinearMap.zero_apply, zero_apply,
    mul_zero, zero_mul, add_zero, sub_zero, mul_one,
    S.metric_ξ_apply, S.η_φ, hFξ, hFφZ, hFZ, hFcomm, hφZ_comm, ← S.leeFormOmega_apply] at hbarF
  have hew : Real.exp (-w x) * (Real.exp (-w x) * Real.exp (2 * w x)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  simp only [barS.leeFormOmega_apply, barS, accRTransform_ξ,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  calc
    Real.exp (-w x) * (Real.exp (-w x) * barS.tensorF x (S.ξ x) (S.ξ x) Z)
      = Real.exp (-w x) * (Real.exp (-w x) * (2 * barS.tensorF x (S.ξ x) (S.ξ x) Z)) / 2 := by
          ring
    _ = Real.exp (-w x) * (Real.exp (-w x) *
          (2 * Real.exp (2 * w x) * (S.leeFormOmega x Z + mvfderiv I w x (S.φ x Z)))) / 2 := by
          rw [hbarF]; ring
    _ = (Real.exp (-w x) * (Real.exp (-w x) * Real.exp (2 * w x))) *
          (S.leeFormOmega x Z + mvfderiv I w x (S.φ x Z)) := by ring
    _ = S.leeFormOmega x Z + mvfderiv I w x (S.φ x Z) := by rw [hew, one_mul]

private lemma metricTrace_accR_eq {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ((accRTransform S u v w hu hv hw).metric x).toBilinForm.metricTrace
        ((accRTransform S u v w hu hv hw).metric.nondegenerate x) B =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (B.compLeft (accRMetricEndoInv S u v w x)) := by
  let barS := accRTransform S u v w hu hv hw
  let g := (S.metric x).toBilinForm
  let hg := S.metric.nondegenerate x
  let gb := (barS.metric x).toBilinForm
  let hgb := barS.metric.nondegenerate x
  let L := accRMetricEndo S u v w x
  let Linv := accRMetricEndoInv S u v w x
  have hgb_eq : gb = g.compLeft L := accRBarMetricBilin_eq_compLeft S u v w x
  have hop1 : gb.metricOp hgb B = Linv.comp (g.metricOp hg B) := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff hgb B _).2 fun U V ↦ ?_).symm
    change gb (Linv (g.metricOp hg B U)) V = B U V
    rw [hgb_eq, LinearMap.BilinForm.compLeft_apply, accRMetricEndo_inv,
      LinearMap.BilinForm.apply_metricOp_apply]
  have hop2 : (g.metricOp hg B).comp Linv = g.metricOp hg (B.compLeft Linv) := by
    refine (LinearMap.BilinForm.eq_metricOp_iff hg (B.compLeft Linv) _).2 fun U V ↦ ?_
    change g ((g.metricOp hg B) (Linv U)) V = B (Linv U) V
    rw [LinearMap.BilinForm.apply_metricOp_apply]
  have htr_comm : LinearMap.trace ℝ (TangentSpace I x) (Linv.comp (g.metricOp hg B)) =
      LinearMap.trace ℝ (TangentSpace I x) ((g.metricOp hg B).comp Linv) :=
    LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.trace_comp_comm ℝ (TangentSpace I x) (TangentSpace I x)) Linv)
      (g.metricOp hg B)
  rw [LinearMap.BilinForm.metricTrace_def, hop1, htr_comm, hop2,
    ← LinearMap.BilinForm.metricTrace_def]

private def horizTrace (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (B.comp (S.horizProj x) (S.horizProj x))

private lemma horizTrace_add (x : M) (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    horizTrace S x (B₁ + B₂) = horizTrace S x B₁ + horizTrace S x B₂ := by
  have heq : (B₁ + B₂).comp (S.horizProj x) (S.horizProj x) =
      B₁.comp (S.horizProj x) (S.horizProj x) + B₂.comp (S.horizProj x) (S.horizProj x) := by
    ext U V; rfl
  rw [horizTrace, heq, LinearMap.BilinForm.metricTrace_add]; rfl

private lemma horizTrace_sub (x : M) (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    horizTrace S x (B₁ - B₂) = horizTrace S x B₁ - horizTrace S x B₂ := by
  have heq : (B₁ - B₂).comp (S.horizProj x) (S.horizProj x) =
      B₁.comp (S.horizProj x) (S.horizProj x) - B₂.comp (S.horizProj x) (S.horizProj x) := by
    ext U V; rfl
  rw [horizTrace, heq, LinearMap.BilinForm.metricTrace_sub]; rfl

private lemma horizTrace_smul (x : M) (c : ℝ) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    horizTrace S x (c • B) = c * horizTrace S x B := by
  have heq : (c • B).comp (S.horizProj x) (S.horizProj x) =
      c • B.comp (S.horizProj x) (S.horizProj x) := by
    ext U V; rfl
  rw [horizTrace, heq, LinearMap.BilinForm.metricTrace_smul]; rfl

private lemma horizTrace_flip (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    horizTrace S x B.flip = horizTrace S x B := by
  have heq : B.flip.comp (S.horizProj x) (S.horizProj x) =
      (B.comp (S.horizProj x) (S.horizProj x)).flip := by ext U V; rfl
  rw [horizTrace, heq, LinearMap.BilinForm.metricTrace_flip (S.metric.symm x)]; rfl

private lemma horizTrace_eq_zero_of_antisymm (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ U V : TangentSpace I x,
      B (S.horizProj x U) (S.horizProj x V) = -B (S.horizProj x V) (S.horizProj x U)) :
    horizTrace S x B = 0 := by
  have h1 : B.comp (S.horizProj x) (S.horizProj x) =
      -(B.flip.comp (S.horizProj x) (S.horizProj x)) := by
    ext U V; exact hB U V
  have h2 : horizTrace S x B = -horizTrace S x B := by
    calc horizTrace S x B
        = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
            (-(B.flip.comp (S.horizProj x) (S.horizProj x))) := by rw [horizTrace, h1]
      _ = -horizTrace S x B.flip := by rw [LinearMap.BilinForm.metricTrace_neg]; rfl
      _ = -horizTrace S x B := by rw [horizTrace_flip]
  linarith

private lemma horizTrace_φ_φ (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    horizTrace S x (B.comp (S.φ x) (S.φ x)) = -horizTrace S x B := by
  let g := (S.metric x).toBilinForm
  let hg := S.metric.nondegenerate x
  let g' : LinearMap.BilinForm ℝ (TangentSpace I x) := -g + (2 : ℝ) • (S.η x).smulRight (S.η x)
  have hg'_symm : g'.IsSymm := ⟨fun U V ↦ by
    dsimp only [g', g]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, smul_eq_mul, mul_comm (S.η x U) (S.η x V),
      (S.metric.symm x).eq U V]⟩
  let hJ : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    LinearEquiv.ofLinearMap (S.toAlmostContact x).fwdAssociatedEndo
      (S.toAlmostContact x).associatedEndo
      (S.toAlmostContact x).fwdAssociatedEndo_comp_associatedEndo
      (S.toAlmostContact x).associatedEndo_comp_fwdAssociatedEndo
  have hJ_apply (W : TangentSpace I x) : hJ W = S.φ x W + S.η x W • S.ξ x :=
    (S.toAlmostContact x).fwdAssociatedEndo_apply W
  have hisom : ∀ U V : TangentSpace I x, g' (hJ U) (hJ V) = g U V := fun U V ↦ by
    rw [hJ_apply, hJ_apply]
    dsimp only [g', g]
    change -S.metric x (S.φ x U + S.η x U • S.ξ x) (S.φ x V + S.η x V • S.ξ x) +
      2 * (S.η x (S.φ x U + S.η x U • S.ξ x) * S.η x (S.φ x V + S.η x V • S.ξ x)) =
      S.metric x U V
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, S.metric_apply_ξ, S.metric_ξ_apply, S.η_φ, S.η_ξ, mul_one,
      zero_add, S.metric_φ_φ']
    ring
  have hg'_nd : g'.Nondegenerate := by
    refine ⟨fun U hU ↦ ?_, fun V hV ↦ ?_⟩
    · have h0 : hJ.symm U = 0 := hg.1 _ fun W ↦ by
        rw [← hisom (hJ.symm U) W, LinearEquiv.apply_symm_apply]; exact hU (hJ W)
      exact (LinearEquiv.map_eq_zero_iff hJ.symm).mp h0
    · have h0 : hJ.symm V = 0 := hg.2 _ fun W ↦ by
        rw [← hisom W (hJ.symm V), LinearEquiv.apply_symm_apply]; exact hV (hJ W)
      exact (LinearEquiv.map_eq_zero_iff hJ.symm).mp h0
  let C := B.comp (S.horizProj x) (S.horizProj x)
  have hsharp : g.metricSharp hg (S.η x) = S.ξ x := (S.isBMetric x).metricSharp_η
  have hOp : g'.metricOp hg'_nd C = -(g.metricOp hg C) := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff hg'_nd C _).2 fun U V ↦ ?_).symm
    have hηW : S.η x (g.metricOp hg C U) = 0 := by
      rw [← S.metric_apply_ξ]
      change g (g.metricOp hg C U) (S.ξ x) = 0
      rw [LinearMap.BilinForm.apply_metricOp_apply]
      simp [C, S.horizProj_ξ]
    simp only [g', LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, map_neg, smul_eq_mul, hηW,
      zero_mul, mul_zero, add_zero, neg_neg, LinearMap.BilinForm.apply_metricOp_apply]
  have htr1 : g'.metricTrace hg'_nd C = -g.metricTrace hg C := by
    rw [LinearMap.BilinForm.metricTrace_def, hOp, map_neg, ← LinearMap.BilinForm.metricTrace_def]
  have htr2 := LinearMap.BilinForm.metricTrace_isometry hg hg'_nd C hJ hisom
  have hcomp : C.comp hJ.toLinearMap hJ.toLinearMap =
      (B.comp (S.φ x) (S.φ x)).comp (S.horizProj x) (S.horizProj x) := by
    ext U V
    have hJU (W : TangentSpace I x) : S.horizProj x (hJ W) = S.φ x (S.horizProj x W) := by
      rw [hJ_apply, S.horizProj_apply, S.horizProj_apply]
      simp only [map_add, map_sub, map_smul, S.η_φ, S.η_ξ, S.φ_ξ, smul_zero, zero_add,
        smul_eq_mul, mul_one, sub_zero, add_sub_cancel_right]
    change B (S.horizProj x (hJ U)) (S.horizProj x (hJ V)) =
      B (S.φ x (S.horizProj x U)) (S.φ x (S.horizProj x V))
    rw [hJU U, hJU V]
  rw [horizTrace, ← hcomp, ← htr2, htr1]; rfl

private lemma horizTrace_φ_left (x : M) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    horizTrace S x (B.compLeft (S.φ x)) = horizTrace S x (B.compRight (S.φ x)) := by
  have h := horizTrace_φ_φ S x (B.compRight (S.φ x))
  have heq : ((B.compRight (S.φ x)).comp (S.φ x) (S.φ x)).comp (S.horizProj x) (S.horizProj x) =
      -((B.compLeft (S.φ x)).comp (S.horizProj x) (S.horizProj x)) := by
    ext U V
    change B (S.φ x (S.horizProj x U)) (S.φ x (S.φ x (S.horizProj x V))) =
      -B (S.φ x (S.horizProj x U)) (S.horizProj x V)
    rw [S.φ_apply_φ, S.η_horizProj, zero_smul, add_zero, map_neg]
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (((B.compRight (S.φ x)).comp (S.φ x) (S.φ x)).comp (S.horizProj x) (S.horizProj x)) =
    -horizTrace S x (B.compRight (S.φ x)) at h
  rw [heq, LinearMap.BilinForm.metricTrace_neg] at h
  change -horizTrace S x (B.compLeft (S.φ x)) = -horizTrace S x (B.compRight (S.φ x)) at h
  linarith

private lemma horizTrace_eq_zero_of_φ_invar (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ U V : TangentSpace I x,
      B (S.φ x (S.horizProj x U)) (S.φ x (S.horizProj x V)) =
        B (S.horizProj x U) (S.horizProj x V)) :
    horizTrace S x B = 0 := by
  have heq : (B.comp (S.φ x) (S.φ x)).comp (S.horizProj x) (S.horizProj x) =
      B.comp (S.horizProj x) (S.horizProj x) := by
    ext U V; exact hB U V
  have h := horizTrace_φ_φ S x B
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    ((B.comp (S.φ x) (S.φ x)).comp (S.horizProj x) (S.horizProj x)) = -horizTrace S x B at h
  rw [heq] at h
  change horizTrace S x B = -horizTrace S x B at h
  linarith

private lemma horizTrace_g_φ_φ (x : M) :
    horizTrace S x ((S.metric x).toBilinForm.comp (S.φ x) (S.φ x)) = -(2 * (S.halfDim : ℝ)) := by
  have _ : Nonempty M := ⟨x⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have htrη : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight (S.η x)) = 1 := (S.isBMetric x).metricTrace_etaMulEta
  have heq : ((S.metric x).toBilinForm.comp (S.φ x) (S.φ x)).comp (S.horizProj x) (S.horizProj x) =
      -(S.metric x).toBilinForm + (S.η x).smulRight (S.η x) := by
    ext U V
    change S.metric x (S.φ x (S.horizProj x U)) (S.φ x (S.horizProj x V)) =
      -S.metric x U V + S.η x U * S.η x V
    rw [S.φ_horizProj, S.φ_horizProj, S.metric_φ_φ']
  rw [horizTrace, heq, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_neg,
    LinearMap.BilinForm.metricTrace_self, htrη, hdim]
  push_cast; ring

private lemma horizTrace_g_φ_right (x : M) :
    horizTrace S x ((S.metric x).toBilinForm.compRight (S.φ x)) = 0 := by
  have heq : ((S.metric x).toBilinForm.compRight (S.φ x)).comp (S.horizProj x) (S.horizProj x) =
      (S.metric x).toBilinForm.compRight (S.φ x) := by
    ext U V
    change S.metric x (S.horizProj x U) (S.φ x (S.horizProj x V)) = S.metric x U (S.φ x V)
    rw [S.φ_horizProj, S.horizProj_apply, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_φ, mul_zero, sub_zero]
  rw [horizTrace, heq, LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero]

private lemma horizTrace_smulRight_g (x : M) (ψ : TangentSpace I x →ₗ[ℝ] ℝ)
    (W : TangentSpace I x) :
    horizTrace S x (LinearMap.mk₂ ℝ (fun U V ↦ S.metric x U W * ψ V)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])) =
      ψ (S.horizProj x W) := by
  have hsharp : (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x)
      ((S.metric x (S.horizProj x W)).toLinearMap) = S.horizProj x W := by
    refine ((LinearMap.BilinForm.eq_metricSharp_iff
      (S.metric.nondegenerate x) _ _).2 fun _ ↦ ?_).symm
    rfl
  have heq : LinearMap.BilinForm.comp
      (LinearMap.mk₂ ℝ (fun U V ↦ S.metric x U W * ψ V)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
      (S.horizProj x) (S.horizProj x) =
      ((S.metric x (S.horizProj x W)).toLinearMap).smulRight (ψ.comp (S.horizProj x)) := by
    ext U V
    change S.metric x (S.horizProj x U) W * ψ (S.horizProj x V) =
      S.metric x (S.horizProj x W) U * ψ (S.horizProj x V)
    simp only [S.horizProj_apply, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, S.metric_ξ_apply, S.metric.apply_comm x U W]
    ring
  rw [horizTrace, heq, LinearMap.BilinForm.metricTrace_smulRight_symm (S.metric.symm x), hsharp]
  simp [S.horizProj_apply]

private lemma horizTrace_tensorF_left_eq_zero (x : M) (A : TangentSpace I x) :
    horizTrace S x (LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x A U V)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) = 0 := by
  refine horizTrace_eq_zero_of_φ_invar S x _ fun U V ↦ ?_
  change S.tensorF x A (S.φ x (S.horizProj x U)) (S.φ x (S.horizProj x V)) =
    S.tensorF x A (S.horizProj x U) (S.horizProj x V)
  have h := S.tensorF_φ_φ x A (S.horizProj x U) (S.horizProj x V)
  rw [S.η_horizProj, S.η_horizProj, zero_mul, zero_mul, sub_zero, sub_zero] at h
  exact h

private lemma horizTrace_tensorF_left_φ_eq_zero (x : M) (A : TangentSpace I x) :
    horizTrace S x (LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x A (S.φ x V) U)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) = 0 := by
  refine horizTrace_eq_zero_of_antisymm S x _ fun U V ↦ ?_
  let U' := S.horizProj x U; let V' := S.horizProj x V
  change S.tensorF x A (S.φ x V') U' = -S.tensorF x A (S.φ x U') V'
  have h := congrArg (fun a ↦ S.metric x a V') (S.covDerivPhi_φ_add_φ_covDerivPhi x A U')
  simp only [U', V', map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.η_horizProj, mul_zero, zero_smul, add_zero,
    S.metric_φ_apply, ← S.tensorF_apply_eq] at h
  rw [S.tensorF_comm_right x A U' (S.φ x V')] at h
  linarith

private lemma horizTrace_tensorF_slice (x : M) (Z : TangentSpace I x) :
    horizTrace S x (LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) = S.leeFormTheta x Z := by
  rw [S.leeFormTheta_def]; rfl

private lemma horizTrace_tensorF_slice_φ_right (x : M) (Z : TangentSpace I x) :
    horizTrace S x (LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U (S.φ x V) Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) = S.leeFormThetaStar x Z := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have h1 : LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U (S.φ x V) Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) = B.compRight (S.φ x) := by ext U V; rfl
  rw [h1, S.leeFormThetaStar_def]
  have h2 : (B.compRight (S.φ x)).comp (S.horizProj x) (S.horizProj x) =
      (B.compRight (S.φ x)) -
        (S.η x).smulRight ((S.tensorF x (S.ξ x)).flip Z ∘ₗ S.φ x) := by
    ext U V
    change S.tensorF x (S.horizProj x U) (S.φ x (S.horizProj x V)) Z =
      S.tensorF x U (S.φ x V) Z - S.η x U * S.tensorF x (S.ξ x) (S.φ x V) Z
    rw [S.φ_horizProj]
    conv_rhs => rw [← S.horizProj_add_smul_ξ x U]
    simp
  have hsharp : (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x) (S.η x) = S.ξ x :=
    (S.isBMetric x).metricSharp_η
  have htr : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight ((S.tensorF x (S.ξ x)).flip Z ∘ₗ S.φ x)) = 0 := by
    rw [LinearMap.BilinForm.metricTrace_smulRight_symm (S.metric.symm x), hsharp]; simp
  rw [horizTrace, h2, LinearMap.BilinForm.metricTrace_sub, htr, sub_zero]

private lemma horizTrace_tensorF_slice_φ_left (x : M) (Z : TangentSpace I x) :
    horizTrace S x (LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x U) V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) = S.leeFormThetaStar x Z := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have h1 : LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x U) V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) = B.compLeft (S.φ x) := by ext U V; rfl
  rw [h1, horizTrace_φ_left]
  exact horizTrace_tensorF_slice_φ_right S x Z

private lemma accRTransform_horizTrace_barF [T2Space M] {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (Z : TangentSpace I x) :
    horizTrace S x (LinearMap.mk₂ ℝ (fun U V ↦ (accRTransform S u v w hu hv hw).tensorF x U V Z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) =
      Real.exp (2 * u x) * Real.cos (2 * v x) * S.leeFormTheta x Z +
        Real.exp (2 * u x) * Real.sin (2 * v x) * S.leeFormThetaStar x Z +
        2 * (S.halfDim : ℝ) * Real.exp (2 * u x) *
          (Real.cos (2 * v x) * accRAlpha S u v x Z + Real.sin (2 * v x) * accRBeta S u v x Z) := by
  let c₁ := Real.exp (2 * u x) * Real.cos (2 * v x)
  let s₁ := Real.exp (2 * u x) * Real.sin (2 * v x)
  let pα := Real.cos (2 * v x) * accRAlpha S u v x Z + Real.sin (2 * v x) * accRBeta S u v x Z
  let pβ := Real.cos (2 * v x) * accRBeta S u v x Z - Real.sin (2 * v x) * accRAlpha S u v x Z
  let ψ₁ : TangentSpace I x →ₗ[ℝ] ℝ :=
    Real.cos (2 * v x) • accRAlpha S u v x + Real.sin (2 * v x) • accRBeta S u v x
  let ψ₂ : TangentSpace I x →ₗ[ℝ] ℝ :=
    Real.cos (2 * v x) • accRBeta S u v x - Real.sin (2 * v x) • accRAlpha S u v x
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ (accRTransform S u v w hu hv hw).tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T1 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T2 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x V) Z U)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T3 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.BilinForm.flip
      (LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U (S.φ x Z) V)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
  let T4 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U (S.φ x V) (S.ξ x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T5 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x Z) V U)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T6 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x Z (S.φ x V) U)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let Fξ : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V (S.ξ x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T7 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    Fξ + LinearMap.BilinForm.flip (Fξ.comp (S.φ x) (S.φ x))
  let rZ := (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) * S.η x Z
  let M1 := (S.metric x).toBilinForm.comp (S.φ x) (S.φ x)
  let M2 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.metric x U (S.φ x (S.φ x Z)) * ψ₁ V)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  let M3 := (S.metric x).toBilinForm.compRight (S.φ x)
  let M4 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.metric x U (S.φ x Z) * ψ₂ V)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  have hcomp : ((2 : ℝ) • B).comp (S.horizProj x) (S.horizProj x) =
      ((2 * c₁) • T1 + s₁ • (T2 - T3 + S.η x Z • T4 + T5 - T6) + rZ • T7 -
        (2 * Real.exp (2 * u x) * pα) • M1 - (2 * Real.exp (2 * u x)) • M2 -
        (2 * Real.exp (2 * u x) * pβ) • M3 - (2 * Real.exp (2 * u x)) • M4).comp
        (S.horizProj x) (S.horizProj x) := by
    ext U V
    change 2 * (accRTransform S u v w hu hv hw).tensorF x (S.horizProj x U) (S.horizProj x V) Z = _
    have hbarF := accRTransform_tensorF S hu hv hw x (S.horizProj x U) (S.horizProj x V) Z
    simp only [S.η_horizProj, mul_zero, zero_mul, add_zero,
      S.metric_φ_apply x (S.horizProj x U) (S.φ x Z),
      mul_comm _ (S.η x Z)] at hbarF
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.BilinForm.flip_apply, LinearMap.mk₂_apply,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.compRight_apply, smul_eq_mul,
      T1, T2, T3, T4, T5, T6, Fξ, T7, rZ, M1, M2, M3, M4, c₁, s₁, pα, pβ, ψ₁, ψ₂]
    linarith
  have htr_eq : 2 * horizTrace S x B =
      horizTrace S x ((2 * c₁) • T1 + s₁ • (T2 - T3 + S.η x Z • T4 + T5 - T6) + rZ • T7 -
        (2 * Real.exp (2 * u x) * pα) • M1 - (2 * Real.exp (2 * u x)) • M2 -
        (2 * Real.exp (2 * u x) * pβ) • M3 - (2 * Real.exp (2 * u x)) • M4) := by
    have h := congrArg ((S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)) hcomp
    have h2B : ((2 : ℝ) • B).comp (S.horizProj x) (S.horizProj x) =
        (2 : ℝ) • (B.comp (S.horizProj x) (S.horizProj x)) := by ext U V; rfl
    rw [h2B, LinearMap.BilinForm.metricTrace_smul] at h
    exact h
  have hη_φ_φ : S.η x (S.φ x (S.φ x Z)) = 0 := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.η_ξ, mul_one]
    ring
  have hT1 : horizTrace S x T1 = S.leeFormTheta x Z := horizTrace_tensorF_slice S x Z
  have hT2 : horizTrace S x T2 = S.leeFormThetaStar x Z := by
    let T2' : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x U) V Z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hflip : T2 = T2'.flip := by
      ext U V; exact S.tensorF_comm_right x (S.φ x V) Z U
    rw [congrArg (horizTrace S x) hflip, horizTrace_flip]
    exact horizTrace_tensorF_slice_φ_left S x Z
  have hT3 : horizTrace S x T3 = S.leeFormTheta x (S.φ x Z) := by
    rw [horizTrace_flip]
    have heq : LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U (S.φ x Z) V)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) =
        LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V (S.φ x Z))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by
      ext U V; exact S.tensorF_comm_right x U (S.φ x Z) V
    rw [congrArg (horizTrace S x) heq]
    exact horizTrace_tensorF_slice S x (S.φ x Z)
  have hT4 : horizTrace S x T4 = S.leeFormThetaStar x (S.ξ x) :=
    horizTrace_tensorF_slice_φ_right S x (S.ξ x)
  have hT5 : horizTrace S x T5 = 0 := by
    have heq : T5 = LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x Z) U V)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by
      ext U V; exact S.tensorF_comm_right x (S.φ x Z) V U
    rw [congrArg (horizTrace S x) heq]
    exact horizTrace_tensorF_left_eq_zero S x (S.φ x Z)
  have hT6 : horizTrace S x T6 = 0 := horizTrace_tensorF_left_φ_eq_zero S x Z
  have hT7 : horizTrace S x T7 = 0 := by
    dsimp only [T7]
    rw [horizTrace_add, horizTrace_flip, horizTrace_φ_φ, add_neg_cancel]
  have hM1 : horizTrace S x M1 = -(2 * (S.halfDim : ℝ)) := horizTrace_g_φ_φ S x
  have hM2 : horizTrace S x M2 = ψ₁ (S.φ x (S.φ x Z)) := by
    dsimp only [M2]
    rw [horizTrace_smulRight_g, S.horizProj_apply, hη_φ_φ, zero_smul, sub_zero]
  have hM3 : horizTrace S x M3 = 0 := horizTrace_g_φ_right S x
  have hM4 : horizTrace S x M4 = ψ₂ (S.φ x Z) := by
    dsimp only [M4]
    rw [horizTrace_smulRight_g, S.horizProj_apply, S.η_φ, zero_smul, sub_zero]
  have hψ_cancel : ψ₁ (S.φ x (S.φ x Z)) + ψ₂ (S.φ x Z) = 0 := by
    simp only [ψ₁, ψ₂, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have ha1 := accRAlpha_φ_φ_add_accRBeta_φ S u v x Z
    have ha2 := accRAlpha_φ_sub_accRBeta_φ_φ S u v x Z
    linear_combination Real.cos (2 * v x) * ha1 - Real.sin (2 * v x) * ha2
  have hlee_id : S.leeFormThetaStar x Z - S.leeFormTheta x (S.φ x Z) +
      S.η x Z * S.leeFormThetaStar x (S.ξ x) = 2 * S.leeFormThetaStar x Z := by
    have h1 := S.leeFormThetaStar_φ x (S.φ x Z)
    have hφ3 : S.φ x (S.φ x (S.φ x Z)) = -S.φ x Z := by
      rw [S.φ_apply_φ, S.η_φ, zero_smul, add_zero]
    rw [hφ3, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, map_neg] at h1
    linarith
  simp only [horizTrace_add, horizTrace_sub, horizTrace_smul, hT1, hT2, hT3, hT4, hT5, hT6, hT7,
    hM1, hM2, hM3, hM4] at htr_eq
  have h2 : 2 * horizTrace S x B =
      2 * (c₁ * S.leeFormTheta x Z + s₁ * S.leeFormThetaStar x Z +
        2 * (S.halfDim : ℝ) * Real.exp (2 * u x) * pα) := by
    linear_combination htr_eq + s₁ * hlee_id - (2 * Real.exp (2 * u x)) * hψ_cancel
  linarith

private lemma accRTransform_horizTrace_barF_φ [T2Space M] {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (Z : TangentSpace I x) :
    horizTrace S x (LinearMap.BilinForm.compLeft
        (LinearMap.mk₂ ℝ (fun U V ↦ (accRTransform S u v w hu hv hw).tensorF x U V Z)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x)) =
      Real.exp (2 * u x) * Real.cos (2 * v x) * S.leeFormThetaStar x Z -
        Real.exp (2 * u x) * Real.sin (2 * v x) * S.leeFormTheta x Z +
        2 * (S.halfDim : ℝ) * Real.exp (2 * u x) *
          (Real.cos (2 * v x) * accRBeta S u v x Z - Real.sin (2 * v x) * accRAlpha S u v x Z) := by
  let c₁ := Real.exp (2 * u x) * Real.cos (2 * v x)
  let s₁ := Real.exp (2 * u x) * Real.sin (2 * v x)
  let pα := Real.cos (2 * v x) * accRAlpha S u v x Z + Real.sin (2 * v x) * accRBeta S u v x Z
  let pβ := Real.cos (2 * v x) * accRBeta S u v x Z - Real.sin (2 * v x) * accRAlpha S u v x Z
  let ψ₁ : TangentSpace I x →ₗ[ℝ] ℝ :=
    Real.cos (2 * v x) • accRAlpha S u v x + Real.sin (2 * v x) • accRBeta S u v x
  let ψ₂ : TangentSpace I x →ₗ[ℝ] ℝ :=
    Real.cos (2 * v x) • accRBeta S u v x - Real.sin (2 * v x) • accRAlpha S u v x
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ (accRTransform S u v w hu hv hw).tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T1 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x U) V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T2 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x V) (S.φ x U) Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T3 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x V (S.φ x U) (S.φ x Z))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T4 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x U) (S.φ x V) (S.ξ x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T5 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x Z) (S.φ x U) V)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let T6 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x Z (S.φ x U) (S.φ x V))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let M1 := (S.metric x).toBilinForm.compRight (S.φ x)
  let M2 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.metric x U (S.φ x Z) * ψ₁ V)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  let M3 := (S.metric x).toBilinForm.comp (S.φ x) (S.φ x)
  let M4 : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.metric x U (S.φ x (S.φ x Z)) * ψ₂ V)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  let R : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x U) V (S.ξ x) +
      S.tensorF x (S.φ x V) (S.φ x (S.φ x U)) (S.ξ x))
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have hcomp : ((2 : ℝ) • B.compLeft (S.φ x)).comp (S.horizProj x) (S.horizProj x) =
      ((2 * c₁) • T1 + s₁ • (T2 - T3 + S.η x Z • T4 + T5 - T6) +
        ((Real.exp (2 * w x) - c₁) * S.η x Z) • R +
        (2 * Real.exp (2 * u x) * pα) • M1 + (2 * Real.exp (2 * u x)) • M2 -
        (2 * Real.exp (2 * u x) * pβ) • M3 - (2 * Real.exp (2 * u x)) • M4).comp
        (S.horizProj x) (S.horizProj x) := by
    ext U V
    change 2 * (accRTransform S u v w hu hv hw).tensorF x
      (S.φ x (S.horizProj x U)) (S.horizProj x V) Z = _
    have hbarF := accRTransform_tensorF S hu hv hw x
      (S.φ x (S.horizProj x U)) (S.horizProj x V) Z
    simp only [S.η_φ, S.η_horizProj, mul_zero, zero_mul, add_zero] at hbarF
    have hm1 : S.metric x (S.φ x (S.φ x (S.horizProj x U))) (S.φ x (S.horizProj x V)) =
        -S.metric x (S.horizProj x U) (S.φ x (S.horizProj x V)) := by
      rw [S.φ_apply_φ, S.η_horizProj, zero_smul, add_zero, map_neg, neg_apply]
    have hm2 : S.metric x (S.φ x (S.φ x (S.horizProj x U))) (S.φ x Z) =
        -S.metric x (S.horizProj x U) (S.φ x Z) := by
      rw [S.φ_apply_φ, S.η_horizProj, zero_smul, add_zero, map_neg, neg_apply]
    have hm3 : S.metric x (S.φ x (S.horizProj x U)) (S.φ x Z) =
        S.metric x (S.horizProj x U) (S.φ x (S.φ x Z)) :=
      S.metric_φ_apply x (S.horizProj x U) (S.φ x Z)
    rw [hm1, hm2, hm3,
      S.tensorF_comm_right x (S.φ x (S.horizProj x V)) Z (S.φ x (S.horizProj x U)),
      S.tensorF_comm_right x (S.horizProj x V) (S.φ x Z) (S.φ x (S.horizProj x U)),
      S.tensorF_comm_right x (S.φ x Z) (S.horizProj x V) (S.φ x (S.horizProj x U)),
      S.tensorF_comm_right x Z (S.φ x (S.horizProj x V)) (S.φ x (S.horizProj x U))] at hbarF
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.mk₂_apply, ContinuousLinearMap.toBilinForm_apply,
      LinearMap.BilinForm.compRight_apply, smul_eq_mul,
      T1, T2, T3, T4, T5, T6, M1, M2, M3, M4, R, c₁, s₁, pα, pβ, ψ₁, ψ₂]
    rw [hbarF]
    ring
  have htr_eq : 2 * horizTrace S x (B.compLeft (S.φ x)) =
      horizTrace S x ((2 * c₁) • T1 + s₁ • (T2 - T3 + S.η x Z • T4 + T5 - T6) +
        ((Real.exp (2 * w x) - c₁) * S.η x Z) • R +
        (2 * Real.exp (2 * u x) * pα) • M1 + (2 * Real.exp (2 * u x)) • M2 -
        (2 * Real.exp (2 * u x) * pβ) • M3 - (2 * Real.exp (2 * u x)) • M4) := by
    have hcomp' : (2 : ℝ) • ((B.compLeft (S.φ x)).comp (S.horizProj x) (S.horizProj x)) =
        ((2 * c₁) • T1 + s₁ • (T2 - T3 + S.η x Z • T4 + T5 - T6) +
          ((Real.exp (2 * w x) - c₁) * S.η x Z) • R +
          (2 * Real.exp (2 * u x) * pα) • M1 + (2 * Real.exp (2 * u x)) • M2 -
          (2 * Real.exp (2 * u x) * pβ) • M3 - (2 * Real.exp (2 * u x)) • M4).comp
          (S.horizProj x) (S.horizProj x) := by
      rw [← hcomp]; ext U V; rfl
    have h := congrArg ((S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)) hcomp'
    rw [LinearMap.BilinForm.metricTrace_smul] at h
    exact h
  have hη_φ_φ : S.η x (S.φ x (S.φ x Z)) = 0 := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.η_ξ, mul_one]
    ring
  have hR : horizTrace S x R = 0 := by
    let A : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x U) V (S.ξ x))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hR_comp : R.comp (S.horizProj x) (S.horizProj x) =
        (A - A.flip).comp (S.horizProj x) (S.horizProj x) := by
      ext U V
      simp only [R, A, LinearMap.BilinForm.comp_apply, LinearMap.sub_apply,
        LinearMap.BilinForm.flip_apply, LinearMap.mk₂_apply]
      rw [S.φ_apply_φ, S.η_horizProj, zero_smul, add_zero, map_neg, LinearMap.neg_apply]
      ring
    have htr_R : horizTrace S x R = horizTrace S x (A - A.flip) :=
      congrArg ((S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)) hR_comp
    rw [htr_R, horizTrace_sub, horizTrace_flip, sub_self]
  have hT1 : horizTrace S x T1 = S.leeFormThetaStar x Z := horizTrace_tensorF_slice_φ_left S x Z
  have hT2 : horizTrace S x T2 = -S.leeFormTheta x Z := by
    let Fz : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V Z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hflip : T2 = (Fz.comp (S.φ x) (S.φ x)).flip := by ext U V; rfl
    rw [congrArg (horizTrace S x) hflip, horizTrace_flip, horizTrace_φ_φ]
    simp [Fz, horizTrace_tensorF_slice]
  have hT3 : horizTrace S x T3 = S.leeFormThetaStar x (S.φ x Z) := by
    let T3' : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U (S.φ x V) (S.φ x Z))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hflip : T3 = T3'.flip := by ext U V; rfl
    rw [congrArg (horizTrace S x) hflip, horizTrace_flip]
    exact horizTrace_tensorF_slice_φ_right S x (S.φ x Z)
  have hT4 : horizTrace S x T4 = -S.leeFormTheta x (S.ξ x) := by
    let Fξ : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V (S.ξ x))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have heq : T4 = Fξ.comp (S.φ x) (S.φ x) := by ext U V; rfl
    rw [congrArg (horizTrace S x) heq, horizTrace_φ_φ]
    simp [Fξ, horizTrace_tensorF_slice]
  have hT5 : horizTrace S x T5 = 0 := by
    let T5' : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x (S.φ x Z) (S.φ x V) U)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hflip : T5 = T5'.flip := by ext U V; rfl
    rw [congrArg (horizTrace S x) hflip, horizTrace_flip]
    exact horizTrace_tensorF_left_φ_eq_zero S x (S.φ x Z)
  have hT6 : horizTrace S x T6 = 0 := by
    let FzL : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x Z U V)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have heq : T6 = FzL.comp (S.φ x) (S.φ x) := by ext U V; rfl
    rw [congrArg (horizTrace S x) heq, horizTrace_φ_φ, horizTrace_tensorF_left_eq_zero, neg_zero]
  have hM1 : horizTrace S x M1 = 0 := horizTrace_g_φ_right S x
  have hM2 : horizTrace S x M2 = ψ₁ (S.φ x Z) := by
    dsimp only [M2]
    rw [horizTrace_smulRight_g, S.horizProj_apply, S.η_φ, zero_smul, sub_zero]
  have hM3 : horizTrace S x M3 = -(2 * (S.halfDim : ℝ)) := horizTrace_g_φ_φ S x
  have hM4 : horizTrace S x M4 = ψ₂ (S.φ x (S.φ x Z)) := by
    dsimp only [M4]
    rw [horizTrace_smulRight_g, S.horizProj_apply, hη_φ_φ, zero_smul, sub_zero]
  have hψ_cancel : ψ₁ (S.φ x Z) - ψ₂ (S.φ x (S.φ x Z)) = 0 := by
    simp only [ψ₁, ψ₂, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have ha1 := accRAlpha_φ_φ_add_accRBeta_φ S u v x Z
    have ha2 := accRAlpha_φ_sub_accRBeta_φ_φ S u v x Z
    linear_combination Real.sin (2 * v x) * ha1 + Real.cos (2 * v x) * ha2
  have hlee_id : -S.leeFormTheta x Z - S.leeFormThetaStar x (S.φ x Z) +
      S.η x Z * (-S.leeFormTheta x (S.ξ x)) = -2 * S.leeFormTheta x Z := by
    have h1 := S.leeFormThetaStar_φ x Z
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul] at h1
    linarith
  simp only [horizTrace_add, horizTrace_sub, horizTrace_smul, hT1, hT2, hT3, hT4, hT5, hT6,
    hM1, hM2, hM3, hM4, hR, mul_zero, add_zero] at htr_eq
  have h2 : 2 * horizTrace S x (B.compLeft (S.φ x)) =
      2 * (c₁ * S.leeFormThetaStar x Z - s₁ * S.leeFormTheta x Z +
        2 * (S.halfDim : ℝ) * Real.exp (2 * u x) * pβ) := by
    linear_combination htr_eq + s₁ * hlee_id + (2 * Real.exp (2 * u x)) * hψ_cancel
  change horizTrace S x (B.compLeft (S.φ x)) = _
  linarith

/-- Transformation law for the horizontal Lee `1`-form `θ`: `θ̄ = θ + 2n α`. -/
theorem accRTransform_leeFormTheta [T2Space M] {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (Z : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).leeFormTheta x Z =
      S.leeFormTheta x Z + 2 * (S.halfDim : ℝ) * accRAlpha S u v x Z := by
  let barS := accRTransform S u v w hu hv hw
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ barS.tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hθ_bar : barS.leeFormTheta x Z =
      (Real.exp (-2 * u x) * Real.cos (2 * v x)) * horizTrace S x B -
        (Real.exp (-2 * u x) * Real.sin (2 * v x)) * horizTrace S x (B.compLeft (S.φ x)) := by
    rw [barS.leeFormTheta_def]
    change (barS.metric x).toBilinForm.metricTrace (barS.metric.nondegenerate x)
      (B.comp (barS.horizProj x) (barS.horizProj x)) = _
    rw [metricTrace_accR_eq S hu hv hw x]
    have hcomp : (B.comp (barS.horizProj x) (barS.horizProj x)).compLeft
          (accRMetricEndoInv S u v w x) =
        (Real.exp (-2 * u x) * Real.cos (2 * v x)) • (B.comp (S.horizProj x) (S.horizProj x)) -
          (Real.exp (-2 * u x) * Real.sin (2 * v x)) •
            ((B.compLeft (S.φ x)).comp (S.horizProj x) (S.horizProj x)) := by
      ext U V
      have hp_inv : S.horizProj x (accRMetricEndoInv S u v w x U) =
          (Real.exp (-2 * u x) * Real.cos (2 * v x)) • S.horizProj x U -
            (Real.exp (-2 * u x) * Real.sin (2 * v x)) • S.φ x (S.horizProj x U) := by
        rw [accRMetricEndoInv_apply, S.horizProj_apply, S.horizProj_apply]
        simp only [map_add, map_sub, map_smul, S.η_φ, S.η_ξ, S.φ_ξ]
        module
      change B (barS.horizProj x (accRMetricEndoInv S u v w x U)) (barS.horizProj x V) =
        (Real.exp (-2 * u x) * Real.cos (2 * v x)) * B (S.horizProj x U) (S.horizProj x V) -
          (Real.exp (-2 * u x) * Real.sin (2 * v x)) *
            B (S.φ x (S.horizProj x U)) (S.horizProj x V)
      rw [accRTransform_horizProj, accRTransform_horizProj, hp_inv, map_sub, map_smul, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hcomp, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_smul]; rfl
  have he : Real.exp (-2 * u x) * Real.exp (2 * u x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  rw [hθ_bar, accRTransform_horizTrace_barF S hu hv hw x Z,
    accRTransform_horizTrace_barF_φ S hu hv hw x Z]
  calc
    Real.exp (-2 * u x) * Real.cos (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.leeFormTheta x Z +
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.leeFormThetaStar x Z +
            2 * (S.halfDim : ℝ) * Real.exp (2 * u x) *
              (Real.cos (2 * v x) * accRAlpha S u v x Z +
                Real.sin (2 * v x) * accRBeta S u v x Z)) -
        Real.exp (-2 * u x) * Real.sin (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.leeFormThetaStar x Z -
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.leeFormTheta x Z +
            2 * (S.halfDim : ℝ) * Real.exp (2 * u x) *
              (Real.cos (2 * v x) * accRBeta S u v x Z -
                Real.sin (2 * v x) * accRAlpha S u v x Z))
      = (Real.exp (-2 * u x) * Real.exp (2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2) *
          (S.leeFormTheta x Z + 2 * (S.halfDim : ℝ) * accRAlpha S u v x Z) := by ring
    _ = S.leeFormTheta x Z + 2 * (S.halfDim : ℝ) * accRAlpha S u v x Z := by
        rw [he, htrig]; ring

/-- Transformation law for the associated Lee `1`-form `θ^*`: `θ̄^* = θ^* + 2n β`. -/
theorem accRTransform_leeFormThetaStar [T2Space M] {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (Z : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).leeFormThetaStar x Z =
      S.leeFormThetaStar x Z + 2 * (S.halfDim : ℝ) * accRBeta S u v x Z := by
  let barS := accRTransform S u v w hu hv hw
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun U V ↦ barS.tensorF x U V Z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hθs_bar : barS.leeFormThetaStar x Z =
      (Real.exp (-2 * u x) * Real.cos (2 * v x)) * horizTrace S x (B.compLeft (S.φ x)) +
        (Real.exp (-2 * u x) * Real.sin (2 * v x)) * horizTrace S x B := by
    rw [barS.leeFormThetaStar_def]
    let γ : Module.Dual ℝ (TangentSpace I x) := (barS.tensorF x (barS.ξ x)).flip Z ∘ₗ S.φ x
    have hdecomp : B.compRight (S.φ x) =
        (B.compRight (S.φ x)).comp (barS.horizProj x) (barS.horizProj x) +
          (barS.η x).smulRight γ := by
      ext U V
      change barS.tensorF x U (S.φ x V) Z =
        barS.tensorF x (barS.horizProj x U) (S.φ x (barS.horizProj x V)) Z +
          barS.η x U * barS.tensorF x (barS.ξ x) (S.φ x V) Z
      have hφ_hp : S.φ x (barS.horizProj x V) = S.φ x V := by
        rw [accRTransform_horizProj, S.φ_horizProj]
      rw [hφ_hp]
      conv_lhs => rw [← barS.horizProj_add_smul_ξ x U]
      simp
    have hsharp : (barS.metric x).toBilinForm.metricSharp (barS.metric.nondegenerate x)
        (barS.η x) = barS.ξ x := (barS.isBMetric x).metricSharp_η
    have htr_rank1 : (barS.metric x).toBilinForm.metricTrace (barS.metric.nondegenerate x)
        ((barS.η x).smulRight γ) = 0 := by
      rw [LinearMap.BilinForm.metricTrace_smulRight_symm (barS.metric.symm x), hsharp]
      dsimp only [γ, LinearMap.comp_apply, LinearMap.flip_apply]
      rw [← accRTransform_φ S hu hv hw, barS.φ_ξ, map_zero]
      exact LinearMap.zero_apply Z
    change (barS.metric x).toBilinForm.metricTrace (barS.metric.nondegenerate x)
      (B.compRight (S.φ x)) = _
    rw [hdecomp, LinearMap.BilinForm.metricTrace_add, htr_rank1, add_zero,
      metricTrace_accR_eq S hu hv hw x]
    have hcomp : ((B.compRight (S.φ x)).comp (barS.horizProj x) (barS.horizProj x)).compLeft
          (accRMetricEndoInv S u v w x) =
        (Real.exp (-2 * u x) * Real.cos (2 * v x)) •
            ((B.compRight (S.φ x)).comp (barS.horizProj x) (barS.horizProj x)) -
          (Real.exp (-2 * u x) * Real.sin (2 * v x)) •
            ((B.comp (S.φ x) (S.φ x)).comp (barS.horizProj x) (barS.horizProj x)) := by
      ext U V
      have hp_inv : S.horizProj x (accRMetricEndoInv S u v w x U) =
          (Real.exp (-2 * u x) * Real.cos (2 * v x)) • S.horizProj x U -
            (Real.exp (-2 * u x) * Real.sin (2 * v x)) • S.φ x (S.horizProj x U) := by
        rw [accRMetricEndoInv_apply, S.horizProj_apply, S.horizProj_apply]
        simp only [map_add, map_sub, map_smul, S.η_φ, S.η_ξ, S.φ_ξ]
        module
      change B (barS.horizProj x (accRMetricEndoInv S u v w x U))
          (S.φ x (barS.horizProj x V)) =
        (Real.exp (-2 * u x) * Real.cos (2 * v x)) *
            B (barS.horizProj x U) (S.φ x (barS.horizProj x V)) -
          (Real.exp (-2 * u x) * Real.sin (2 * v x)) *
            B (S.φ x (barS.horizProj x U)) (S.φ x (barS.horizProj x V))
      rw [accRTransform_horizProj, hp_inv, accRTransform_horizProj, accRTransform_horizProj,
        map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hcomp, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_smul,
      show barS.horizProj x = S.horizProj x from
        LinearMap.ext (accRTransform_horizProj S hu hv hw x)]
    change (Real.exp (-2 * u x) * Real.cos (2 * v x)) * horizTrace S x (B.compRight (S.φ x)) -
        (Real.exp (-2 * u x) * Real.sin (2 * v x)) * horizTrace S x (B.comp (S.φ x) (S.φ x)) = _
    rw [horizTrace_φ_left, horizTrace_φ_φ]
    ring
  have he : Real.exp (-2 * u x) * Real.exp (2 * u x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  rw [hθs_bar, accRTransform_horizTrace_barF S hu hv hw x Z,
    accRTransform_horizTrace_barF_φ S hu hv hw x Z]
  calc
    Real.exp (-2 * u x) * Real.cos (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.leeFormThetaStar x Z -
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.leeFormTheta x Z +
            2 * (S.halfDim : ℝ) * Real.exp (2 * u x) *
              (Real.cos (2 * v x) * accRBeta S u v x Z -
                Real.sin (2 * v x) * accRAlpha S u v x Z)) +
        Real.exp (-2 * u x) * Real.sin (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.leeFormTheta x Z +
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.leeFormThetaStar x Z +
            2 * (S.halfDim : ℝ) * Real.exp (2 * u x) *
              (Real.cos (2 * v x) * accRAlpha S u v x Z +
                Real.sin (2 * v x) * accRBeta S u v x Z))
      = (Real.exp (-2 * u x) * Real.exp (2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2) *
          (S.leeFormThetaStar x Z + 2 * (S.halfDim : ℝ) * accRBeta S u v x Z) := by ring
    _ = S.leeFormThetaStar x Z + 2 * (S.halfDim : ℝ) * accRBeta S u v x Z := by
        rw [he, htrig]; ring

end KoszulAndLeeForms

end Papers.arxiv_2212_10982

end
