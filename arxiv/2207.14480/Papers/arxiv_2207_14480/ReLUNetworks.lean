/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2207_14480.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Quasi-Homogeneity, Multi-Layer Neural Networks, and ReLU Regularizers (`arxiv-2207.14480`)

Formalization of Section 4.4 of Obmann–Haltmeier, *Convergence analysis of
critical point regularization with non-convex regularizers* (`arXiv:2207.14480`):

1. Calculus rules for quasi-derivatives and quasi-homogeneous maps (Lemma 4.3 (1)–(5),
   `main.tex:838-847`): composition, linear combinations, continuous affine maps, Hilbert
   inner-product pairings, and compositions with nonnegative convex subdifferentiable potentials of
   polynomial growth.
2. Multi-layer feedforward networks: backpropagation chain rule for
   `QuasiNet` quasi-derivatives, quasi-homogeneity of `QuasiNet.eval`, and relative
   subdifferentiability of `ψ ∘ net.eval` with backpropagation relative subgradients.
3. ReLU and parametric ReLU (`PReLU`) activations (Example 4.5, `main.tex:872-875`) on scalar `ℝ`,
   sequence spaces `lp (fun _ : Λ ↦ ℝ) r`, finite-dimensional `EuclideanSpace ℝ (Fin n)`, Lebesgue
   spaces `MeasureTheory.Lp ℝ p μ`, and Bochner sequence spaces `ℓ^r(Λ, L^p(Ω, μ))`.
4. Concrete nonconvex multi-layer ReLU network witnesses with `ψ v = ‖v‖ ^ 2` on both
   `EuclideanSpace ℝ (Fin 2)` and the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

* `Papers.arxiv_2207_14480.HasQuasiDeriv.comp`, `IsQuasiHomogeneous.comp`,
  `HasQuasiDeriv.add_smul`, `IsQuasiHomogeneous.add_smul`, `hasQuasiDeriv_affine`,
  `isQuasiHomogeneous_affine`, `isRelSubdiff_innerMap_of_hasQuasiDeriv`,
  `isRelSubdiff_inner_of_hasQuasiDeriv`, `isRelSubdiff_comp_of_hasQuasiDeriv`.
* `Papers.arxiv_2207_14480.hasQuasiDeriv_eval_base`, `hasQuasiDeriv_eval_step`,
  `QuasiNet.IsBackpropQuasiDeriv`, `QuasiNet.AllQuasiHomogeneous.exists_hasQuasiDeriv`,
  `QuasiNet.AllQuasiHomogeneous.isQuasiHomogeneous`,
  `QuasiNet.AllQuasiHomogeneous.isRelSubdiff_comp`,
  `QuasiNet.AllQuasiHomogeneous.exists_relSubdiff_comp_chain`.
* `Papers.arxiv_2207_14480.preluSlope`, `preluScalar`, `reluScalar`,
  `preluScalar_zero_eq_reluScalar`.
* `Papers.arxiv_2207_14480.preluLp`, `reluLp`, `hasQuasiDeriv_preluLp`,
  `isQuasiHomogeneous_preluLp`, `isQuasiHomogeneous_reluLp`.
* `Papers.arxiv_2207_14480.diagMulEuclideanCLM`, `preluEuclidean`, `reluEuclidean`,
  `isQuasiHomogeneous_preluEuclidean`, `isQuasiHomogeneous_reluEuclidean`.
* `Papers.arxiv_2207_14480.memLp_mul_of_bdd`, `diagMulMeasureLpCLM`, `preluMeasureLp`,
  `reluMeasureLp`, `preluMulMeasureLpCLM`, `hasQuasiDeriv_preluMeasureLp`, `diagOpLpCLM`,
  `preluLpLp`, `reluLpLp`, `isQuasiHomogeneous_preluLpLp`, `isQuasiHomogeneous_reluLpLp`.
* `Papers.arxiv_2207_14480.isRelSubdiff_norm_sq`, `reluNetEuclideanWitness`,
  `isRelSubdiff_reluNetEuclideanWitness`, `not_convexOn_reluNetEuclideanWitness`,
  `reluNetLpWitness`, `isRelSubdiff_reluNetLpWitness`, `not_convexOn_reluNetLpWitness`.

## Source correspondence

* `main.tex`, Section 4.4: Lemma 4.3 (1)–(5) (`main.tex:838-847`), Theorem 4.4
  (`main.tex:854-861`), Example 4.5 (ReLU and PReLU on `ℓ^r`, `ℝ^n`, and `ℓ^r(Λ, L^p(Ω, μ))`,
  `main.tex:872-875`), and Remark 4.6 (`main.tex:881-885`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14480

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

/-! ### Quasi-homogeneity rules and relative subdifferentiability (Lemma 4.3) -/

section QuasiCalculus

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Composition rule (Lemma 4.3 (1)) for quasi-derivatives: if `g` has quasi-derivative `Lg`
and `f` has quasi-derivative `Lf`, then `g ∘ f` has quasi-derivative
`x ↦ (Lg (f x)).comp (Lf x)`. -/
theorem HasQuasiDeriv.comp {V U : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → V} {Lf : X → X →L[ℝ] V} {g : V → U} {Lg : V → V →L[ℝ] U}
    (hg : HasQuasiDeriv g Lg) (hf : HasQuasiDeriv f Lf) :
    HasQuasiDeriv (g ∘ f) (fun x ↦ (Lg (f x)).comp (Lf x)) := by
  obtain ⟨⟨Cf, _, hCf⟩, ⟨Df, _, hDf⟩⟩ := hf.exists_nonneg_bounds
  obtain ⟨⟨Cg, hCg_nn, hCg⟩, ⟨Dg, _, hDg⟩⟩ := hg.exists_nonneg_bounds
  rw [hasQuasiDeriv_iff]
  refine ⟨⟨Cg * Cf, fun x ↦ ((Lg (f x)).opNorm_comp_le (Lf x)).trans
      (mul_le_mul (hCg (f x)) (hCf x) (norm_nonneg _) hCg_nn)⟩, ⟨Dg + Cg * Df, fun x ↦ ?_⟩⟩
  have hsplit : (g ∘ f) x - ((Lg (f x)).comp (Lf x)) x =
      (g (f x) - Lg (f x) (f x)) + Lg (f x) (f x - Lf x x) := by
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hDg (f x))
    (((Lg (f x)).le_opNorm (f x - Lf x x)).trans
      (mul_le_mul (hCg (f x)) (hDf x) (norm_nonneg _) hCg_nn)))

/-- Composition of two quasi-homogeneous maps is quasi-homogeneous (Lemma 4.3 (1)). -/
theorem IsQuasiHomogeneous.comp {V U : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {g : V → U} {f : X → V} (hg : IsQuasiHomogeneous g) (hf : IsQuasiHomogeneous f) :
    IsQuasiHomogeneous (g ∘ f) :=
  let ⟨_, hLg⟩ := isQuasiHomogeneous_iff.mp hg
  let ⟨_, hLf⟩ := isQuasiHomogeneous_iff.mp hf
  (hLg.comp hLf).isQuasiHomogeneous

/-- Linear-combination rule (Lemma 4.3 (2)) for quasi-derivatives: `f + c • h` has
quasi-derivative `Lf + c • Lh`. -/
theorem HasQuasiDeriv.add_smul {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {f h : X → V} {Lf Lh : X → X →L[ℝ] V}
    (hf : HasQuasiDeriv f Lf) (hh : HasQuasiDeriv h Lh) (c : ℝ) :
    HasQuasiDeriv (fun x ↦ f x + c • h x) (fun x ↦ Lf x + c • Lh x) := by
  obtain ⟨⟨Cf, _, hCf⟩, ⟨Df, _, hDf⟩⟩ := hf.exists_nonneg_bounds
  obtain ⟨⟨Ch, _, hCh⟩, ⟨Dh, _, hDh⟩⟩ := hh.exists_nonneg_bounds
  rw [hasQuasiDeriv_iff]
  refine ⟨⟨Cf + |c| * Ch, fun x ↦ (norm_add_le _ _).trans (add_le_add (hCf x) ?_)⟩,
    ⟨Df + |c| * Dh, fun x ↦ ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hCh x) (abs_nonneg c)
  · have hsplit : f x + c • h x - (Lf x + c • Lh x) x =
        (f x - Lf x x) + c • (h x - Lh x x) := by
      simp only [add_apply, smul_apply, smul_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hDf x) (by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hDh x) (abs_nonneg c)))

/-- Linear combination `f + c • h` of quasi-homogeneous maps is quasi-homogeneous
(Lemma 4.3 (2)). -/
theorem IsQuasiHomogeneous.add_smul {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {f h : X → V} (hf : IsQuasiHomogeneous f) (hh : IsQuasiHomogeneous h) (c : ℝ) :
    IsQuasiHomogeneous (fun x ↦ f x + c • h x) :=
  let ⟨_, hLf⟩ := isQuasiHomogeneous_iff.mp hf
  let ⟨_, hLh⟩ := isQuasiHomogeneous_iff.mp hh
  (hLf.add_smul hLh c).isQuasiHomogeneous

/-- Continuous affine map `x ↦ W x + b` has constant quasi-derivative `fun _ ↦ W`
(Lemma 4.3 (3)). -/
theorem hasQuasiDeriv_affine {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : X →L[ℝ] V) (b : V) : HasQuasiDeriv (fun x ↦ W x + b) (fun _ ↦ W) :=
  hasQuasiDeriv_iff.mpr ⟨⟨‖W‖, fun _ ↦ le_rfl⟩, ⟨‖b‖, fun x ↦ by rw [add_sub_cancel_left]⟩⟩

/-- Every continuous affine map `x ↦ W x + b` is quasi-homogeneous (Lemma 4.3 (3)). -/
theorem isQuasiHomogeneous_affine {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : X →L[ℝ] V) (b : V) : IsQuasiHomogeneous (fun x ↦ W x + b) :=
  (hasQuasiDeriv_affine W b).isQuasiHomogeneous

/-- Inner-product pairing with a quasi-homogeneous map (Lemma 4.3 (4)) over any real inner
product space `V`, using `InnerProductSpace.toDualMap ℝ V`. -/
theorem isRelSubdiff_innerMap_of_hasQuasiDeriv {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : X → V} {Lf : X → X →L[ℝ] V} (hf : HasQuasiDeriv f Lf) (v : V) :
    ∃ φ : X → ℝ, (∀ u : X, 0 ≤ φ u) ∧
      IsRelSubdiff (fun z ↦ ⟪v, f z⟫_ℝ) φ ∧
      ∀ x : X, (InnerProductSpace.toDualMap ℝ V v).comp (Lf x) ∈
        relSubdiff (fun z ↦ ⟪v, f z⟫_ℝ) φ x := by
  obtain ⟨⟨C, _, hC⟩, ⟨D, _, hD⟩⟩ := hf.exists_nonneg_bounds
  let φ : X → ℝ := fun u ↦ 2 * ‖v‖ * (D + C * ‖u‖)
  have hbound : ∀ x u : X,
      ⟪v, f x⟫_ℝ + ((InnerProductSpace.toDualMap ℝ V v).comp (Lf x)) (u - x) ≤
        ⟪v, f u⟫_ℝ + φ u := by
    intro x u
    have hdual : ((InnerProductSpace.toDualMap ℝ V v).comp (Lf x)) (u - x) =
        ⟪v, Lf x u⟫_ℝ - ⟪v, Lf x x⟫_ℝ := by
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDualMap_apply_apply, map_sub]
    have h1 : ⟪v, f x⟫_ℝ - ⟪v, Lf x x⟫_ℝ ≤ ‖v‖ * D := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left (hD x) (norm_nonneg v))
    have h2 : ⟪v, Lf x u⟫_ℝ ≤ ‖v‖ * (C * ‖u‖) := (real_inner_le_norm v _).trans
      (mul_le_mul_of_nonneg_left (((Lf x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg u))) (norm_nonneg v))
    have hfu : ‖f u‖ ≤ D + C * ‖u‖ := by
      rw [show f u = (f u - Lf u u) + Lf u u by abel]
      exact (norm_add_le _ _).trans (add_le_add (hD u)
        (((Lf u).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hC u) (norm_nonneg u))))
    have h3 : -⟪v, f u⟫_ℝ ≤ ‖v‖ * (D + C * ‖u‖) := by
      rw [← inner_neg_right]
      exact (real_inner_le_norm v (-f u)).trans
        (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left hfu (norm_nonneg v))
    rw [hdual]; dsimp [φ]; linarith
  exact ⟨φ, fun u ↦ by dsimp [φ]; positivity,
    isRelSubdiff_iff.mpr
      fun x ↦ ⟨(InnerProductSpace.toDualMap ℝ V v).comp (Lf x), mem_relSubdiff_iff.mpr (hbound x)⟩,
    fun x ↦ mem_relSubdiff_iff.mpr (hbound x)⟩

/-- Inner-product pairing with a quasi-homogeneous map (Lemma 4.3 (4)) over a real Hilbert
space `V`, producing `(InnerProductSpace.toDual ℝ V v).comp (Lf x)` as a relative subgradient. -/
theorem isRelSubdiff_inner_of_hasQuasiDeriv {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : X → V} {Lf : X → X →L[ℝ] V} (hf : HasQuasiDeriv f Lf) (v : V) :
    ∃ φ : X → ℝ, (∀ u : X, 0 ≤ φ u) ∧
      IsRelSubdiff (fun z ↦ ⟪v, f z⟫_ℝ) φ ∧
      ∀ x : X, (InnerProductSpace.toDual ℝ V v).comp (Lf x) ∈
        relSubdiff (fun z ↦ ⟪v, f z⟫_ℝ) φ x := by
  simpa only [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using
    isRelSubdiff_innerMap_of_hasQuasiDeriv hf v

/-- Inner-product pairing with any quasi-homogeneous map is relatively subdifferentiable. -/
theorem isRelSubdiff_inner_of_isQuasiHomogeneous {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {f : X → V} (hf : IsQuasiHomogeneous f)
    (v : V) : ∃ φ : X → ℝ, (∀ u : X, 0 ≤ φ u) ∧ IsRelSubdiff (fun z ↦ ⟪v, f z⟫_ℝ) φ :=
  let ⟨_, hLf⟩ := isQuasiHomogeneous_iff.mp hf
  let ⟨φ, hφ_nn, hφ_sub, _⟩ := isRelSubdiff_innerMap_of_hasQuasiDeriv hLf v; ⟨φ, hφ_nn, hφ_sub⟩

/-- Composition of a nonnegative `0`-subdifferentiable potential `ψ` of polynomial growth with a
quasi-homogeneous map `f` (Lemma 4.3 (5)), with explicit subgradient chain rule
`(ψ' (f x)).comp (Lf x) ∈ relSubdiff (fun z ↦ ψ (f z)) φ x`. -/
theorem isRelSubdiff_comp_of_hasQuasiDeriv {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {Lf : X → X →L[ℝ] V} (hf : HasQuasiDeriv f Lf)
    {ψ : V → ℝ} (hψ_nn : ∀ w : V, 0 ≤ ψ w)
    {ψ' : V → StrongDual ℝ V} (hψ' : ∀ w : V, ψ' w ∈ relSubdiff ψ 0 w)
    {C p : ℝ} (hC : 0 < C) (hp : 1 ≤ p) (hψ_growth : ∀ w : V, ψ w ≤ C * ‖w‖ ^ p) :
    ∃ φ : X → ℝ, (∀ u : X, 0 ≤ φ u) ∧
      IsRelSubdiff (fun z ↦ ψ (f z)) φ ∧
      ∀ x : X, (ψ' (f x)).comp (Lf x) ∈ relSubdiff (fun z ↦ ψ (f z)) φ x := by
  obtain ⟨⟨Cf, _, hCf⟩, ⟨Df, _, hDf⟩⟩ := hf.exists_nonneg_bounds
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let φ : X → ℝ := fun u ↦ C * (Cf * ‖u‖ + Df) ^ p
  have hbound : ∀ x u : X, ψ (f x) + ((ψ' (f x)).comp (Lf x)) (u - x) ≤ ψ (f u) + φ u := by
    intro x u
    let y : V := Lf x u + (f x - Lf x x)
    have hsub : ψ (f x) + ((ψ' (f x)).comp (Lf x)) (u - x) ≤ ψ y := by
      have h0 := mem_relSubdiff_iff.mp (hψ' (f x)) y
      rwa [Pi.zero_apply, add_zero, show y - f x = Lf x (u - x) by dsimp [y]; rw [map_sub]; abel]
        at h0
    have hy_norm : ‖y‖ ≤ Cf * ‖u‖ + Df := (norm_add_le _ _).trans (add_le_add
      (((Lf x).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hCf x) (norm_nonneg u))) (hDf x))
    have hψy : ψ y ≤ φ u := (hψ_growth y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg y) hy_norm hp0) hC.le)
    linarith [hψ_nn (f u)]
  exact ⟨φ, fun u ↦ mul_nonneg hC.le (Real.rpow_nonneg (by positivity) p),
    isRelSubdiff_iff.mpr fun x ↦ ⟨(ψ' (f x)).comp (Lf x), mem_relSubdiff_iff.mpr (hbound x)⟩,
    fun x ↦ mem_relSubdiff_iff.mpr (hbound x)⟩

/-- Composition of a nonnegative `0`-subdifferentiable potential `ψ` of polynomial growth with a
quasi-homogeneous map `f` is relatively subdifferentiable. -/
theorem isRelSubdiff_comp_of_isQuasiHomogeneous {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} (hf : IsQuasiHomogeneous f)
    {ψ : V → ℝ} (hψ_nn : ∀ w : V, 0 ≤ ψ w) (hψ_sub : IsRelSubdiff ψ 0)
    {C p : ℝ} (hC : 0 < C) (hp : 1 ≤ p) (hψ_growth : ∀ w : V, ψ w ≤ C * ‖w‖ ^ p) :
    ∃ φ : X → ℝ, (∀ u : X, 0 ≤ φ u) ∧ IsRelSubdiff (fun z ↦ ψ (f z)) φ := by
  classical
  obtain ⟨_, hLf⟩ := isQuasiHomogeneous_iff.mp hf
  let ψ' : V → StrongDual ℝ V := fun w ↦ Classical.choose (isRelSubdiff_iff.mp hψ_sub w)
  obtain ⟨φ, hφ_nn, hφ_sub, _⟩ := isRelSubdiff_comp_of_hasQuasiDeriv hLf hψ_nn
    (fun w ↦ Classical.choose_spec (isRelSubdiff_iff.mp hψ_sub w)) hC hp hψ_growth
  exact ⟨φ, hφ_nn, hφ_sub⟩

end QuasiCalculus

/-! ### Multi-layer feedforward networks (Theorem 4.4) -/

section Network

universe u

variable {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Single-layer backpropagation quasi-derivative rule for `QuasiNet.base W b σ`. -/
theorem hasQuasiDeriv_eval_base {U' V : Type u}
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U'] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : X →L[ℝ] U') (b : U') {σ : U' → V} {Lσ : U' → U' →L[ℝ] V} (hσ : HasQuasiDeriv σ Lσ) :
    HasQuasiDeriv (QuasiNet.base W b σ).eval (fun x ↦ (Lσ (W x + b)).comp W) := by
  have hev : (QuasiNet.base W b σ).eval = σ ∘ (fun x ↦ W x + b) := funext fun x ↦ by simp
  rw [hev]
  exact hσ.comp (hasQuasiDeriv_affine W b)

/-- Inductive-layer backpropagation quasi-derivative rule for `QuasiNet.step rest W b σ`. -/
theorem hasQuasiDeriv_eval_step {U U' V : Type u} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U'] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {rest : QuasiNet X U} {Lrest : X → X →L[ℝ] U} (hrest : HasQuasiDeriv rest.eval Lrest)
    (W : U →L[ℝ] U') (b : U') {σ : U' → V} {Lσ : U' → U' →L[ℝ] V} (hσ : HasQuasiDeriv σ Lσ) :
    HasQuasiDeriv (QuasiNet.step rest W b σ).eval
      (fun x ↦ (Lσ (W (rest.eval x) + b)).comp (W.comp (Lrest x))) := by
  have hev : (QuasiNet.step rest W b σ).eval = σ ∘ (fun x ↦ W x + b) ∘ rest.eval :=
    funext fun x ↦ by simp
  rw [hev]
  exact hσ.comp ((hasQuasiDeriv_affine W b).comp hrest)

/-- Predicate asserting that `Lnet : X → X →L[ℝ] V` is obtained from layerwise quasi-derivatives
of `net : QuasiNet X V` via the backpropagation chain rule. -/
def QuasiNet.IsBackpropQuasiDeriv :
    {V : Type u} → [SeminormedAddCommGroup V] → [NormedSpace ℝ V] →
      QuasiNet X V → (X → X →L[ℝ] V) → Prop
  | _, _, _, @QuasiNet.base _ _ _ _ _ _ _ W b σ, Lnet =>
      ∃ Lσ, HasQuasiDeriv σ Lσ ∧ ∀ x : X, Lnet x = (Lσ (W x + b)).comp W
  | _, _, _, @QuasiNet.step _ _ _ _ _ _ _ _ _ _ rest W b σ, Lnet =>
      ∃ Lrest Lσ, rest.IsBackpropQuasiDeriv Lrest ∧ HasQuasiDeriv σ Lσ ∧
        ∀ x : X, Lnet x = (Lσ (W (rest.eval x) + b)).comp (W.comp (Lrest x))

@[simp, grind =]
theorem QuasiNet.isBackpropQuasiDeriv_base {U' V : Type u}
    [SeminormedAddCommGroup U'] [NormedSpace ℝ U'] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (W : X →L[ℝ] U') (b : U') (σ : U' → V) (Lnet : X → X →L[ℝ] V) :
    (QuasiNet.base W b σ).IsBackpropQuasiDeriv Lnet ↔
      ∃ Lσ, HasQuasiDeriv σ Lσ ∧ ∀ x : X, Lnet x = (Lσ (W x + b)).comp W := Iff.rfl

@[simp, grind =]
theorem QuasiNet.isBackpropQuasiDeriv_step {U U' V : Type u}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (rest : QuasiNet X U) (W : U →L[ℝ] U')
    (b : U') (σ : U' → V) (Lnet : X → X →L[ℝ] V) :
    (QuasiNet.step rest W b σ).IsBackpropQuasiDeriv Lnet ↔
      ∃ Lrest Lσ, rest.IsBackpropQuasiDeriv Lrest ∧ HasQuasiDeriv σ Lσ ∧
        ∀ x : X, Lnet x = (Lσ (W (rest.eval x) + b)).comp (W.comp (Lrest x)) := Iff.rfl

/-- Any backpropagation chain-rule operator family for `net` is a valid quasi-derivative of
`net.eval`. -/
theorem QuasiNet.IsBackpropQuasiDeriv.hasQuasiDeriv :
    ∀ {V : Type u} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
      {net : QuasiNet X V} {Lnet : X → X →L[ℝ] V},
      net.IsBackpropQuasiDeriv Lnet → HasQuasiDeriv net.eval Lnet
  | _, _, _, @QuasiNet.base _ _ _ _ _ _ _ W b σ, Lnet, hbp => by
      obtain ⟨Lσ, hLσ, hLnet⟩ := hbp
      rw [show Lnet = fun x ↦ (Lσ (W x + b)).comp W from funext hLnet]
      exact hasQuasiDeriv_eval_base W b hLσ
  | _, _, _, @QuasiNet.step _ _ _ _ _ _ _ _ _ _ rest W b σ, Lnet, hbp => by
      obtain ⟨Lrest, Lσ, hLrest, hLσ, hLnet⟩ := hbp
      rw [show Lnet = fun x ↦ (Lσ (W (rest.eval x) + b)).comp (W.comp (Lrest x)) from
        funext hLnet]
      exact hasQuasiDeriv_eval_step hLrest.hasQuasiDeriv W b hLσ

/-- Every network with quasi-homogeneous activations admits a quasi-derivative obtained by
backpropagation (Theorem 4.4). -/
theorem QuasiNet.AllQuasiHomogeneous.exists_isBackpropQuasiDeriv :
    ∀ {V : Type u} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
      {net : QuasiNet X V}, net.AllQuasiHomogeneous →
      ∃ Lnet : X → X →L[ℝ] V, net.IsBackpropQuasiDeriv Lnet
  | _, _, _, @QuasiNet.base _ _ _ _ _ _ _ W b σ, hnet => by
      obtain ⟨Lσ, hLσ⟩ :=
        isQuasiHomogeneous_iff.mp ((QuasiNet.allQuasiHomogeneous_base W b σ).mp hnet)
      exact ⟨fun x ↦ (Lσ (W x + b)).comp W, Lσ, hLσ, fun _ ↦ rfl⟩
  | _, _, _, @QuasiNet.step _ _ _ _ _ _ _ _ _ _ rest W b σ, hnet => by
      obtain ⟨hrest, hσ⟩ := QuasiNet.allQuasiHomogeneous_step rest W b σ |>.mp hnet
      obtain ⟨Lrest, hLrest⟩ := exists_isBackpropQuasiDeriv hrest
      obtain ⟨Lσ, hLσ⟩ := isQuasiHomogeneous_iff.mp hσ
      exact ⟨fun x ↦ (Lσ (W (rest.eval x) + b)).comp (W.comp (Lrest x)),
        Lrest, Lσ, hLrest, hLσ, fun _ ↦ rfl⟩

/-- Every network with quasi-homogeneous activations admits a quasi-derivative (Theorem 4.4). -/
theorem QuasiNet.AllQuasiHomogeneous.exists_hasQuasiDeriv {V : Type u}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {net : QuasiNet X V}
    (hnet : net.AllQuasiHomogeneous) : ∃ Lnet : X → X →L[ℝ] V, HasQuasiDeriv net.eval Lnet :=
  let ⟨Lnet, hbp⟩ := hnet.exists_isBackpropQuasiDeriv; ⟨Lnet, hbp.hasQuasiDeriv⟩

/-- Every network with quasi-homogeneous activations evaluates to a quasi-homogeneous map
(Theorem 4.4). -/
theorem QuasiNet.AllQuasiHomogeneous.isQuasiHomogeneous {V : Type u}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {net : QuasiNet X V}
    (hnet : net.AllQuasiHomogeneous) : IsQuasiHomogeneous net.eval :=
  let ⟨_, hLnet⟩ := hnet.exists_hasQuasiDeriv; hLnet.isQuasiHomogeneous

/-- Composition of a nonnegative `0`-subdifferentiable outer potential `ψ` of polynomial growth
with a quasi-homogeneous neural network `net` is relatively subdifferentiable (Theorem 4.4). -/
theorem QuasiNet.AllQuasiHomogeneous.isRelSubdiff_comp {V : Type u}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {net : QuasiNet X V}
    (hnet : net.AllQuasiHomogeneous) {ψ : V → ℝ} (hψ_nn : ∀ w : V, 0 ≤ ψ w)
    (hψ_sub : IsRelSubdiff ψ 0) {C p : ℝ} (hC : 0 < C) (hp : 1 ≤ p)
    (hψ_growth : ∀ w : V, ψ w ≤ C * ‖w‖ ^ p) :
    ∃ φ : X → ℝ, (∀ u : X, 0 ≤ φ u) ∧ IsRelSubdiff (fun x ↦ ψ (net.eval x)) φ :=
  isRelSubdiff_comp_of_isQuasiHomogeneous hnet.isQuasiHomogeneous hψ_nn hψ_sub hC hp hψ_growth

/-- Explicit backpropagation chain-rule formula (Theorem 4.4) for relative subgradients of
`ψ ∘ net.eval` given any convex subgradient selection `ψ'` of `ψ`. -/
theorem QuasiNet.AllQuasiHomogeneous.exists_relSubdiff_comp_chain {V : Type u}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {net : QuasiNet X V}
    (hnet : net.AllQuasiHomogeneous) {ψ : V → ℝ} (hψ_nn : ∀ w : V, 0 ≤ ψ w)
    {ψ' : V → StrongDual ℝ V} (hψ' : ∀ w : V, ψ' w ∈ relSubdiff ψ 0 w)
    {C p : ℝ} (hC : 0 < C) (hp : 1 ≤ p) (hψ_growth : ∀ w : V, ψ w ≤ C * ‖w‖ ^ p) :
    ∃ (φ : X → ℝ) (Lnet : X → X →L[ℝ] V), (∀ u : X, 0 ≤ φ u) ∧
      net.IsBackpropQuasiDeriv Lnet ∧ HasQuasiDeriv net.eval Lnet ∧
      IsRelSubdiff (fun x ↦ ψ (net.eval x)) φ ∧
      ∀ x : X, (ψ' (net.eval x)).comp (Lnet x) ∈ relSubdiff (fun z ↦ ψ (net.eval z)) φ x := by
  obtain ⟨Lnet, hbp⟩ := hnet.exists_isBackpropQuasiDeriv
  obtain ⟨φ, hφ_nn, hφ_sub, hmem⟩ :=
    isRelSubdiff_comp_of_hasQuasiDeriv hbp.hasQuasiDeriv hψ_nn hψ' hC hp hψ_growth
  exact ⟨φ, Lnet, hφ_nn, hbp, hbp.hasQuasiDeriv, hφ_sub, hmem⟩

end Network

/-! ### ReLU and PReLU activations on `lp`, `EuclideanSpace`, and `ℓ^r(Λ, L^p(Ω, μ))` -/

section ScalarReLU

/-- Slope multiplier `g_a(t) = if t ≤ 0 then a else 1` associated to parametric ReLU. -/
noncomputable def preluSlope (a t : ℝ) : ℝ := if t ≤ 0 then a else 1

theorem preluSlope_def (a t : ℝ) : preluSlope a t = if t ≤ 0 then a else 1 := by
  rw [preluSlope]

/-- Uniform absolute bound `|preluSlope a t| ≤ max |a| 1`. -/
theorem abs_preluSlope_le (a t : ℝ) : |preluSlope a t| ≤ max |a| 1 := by
  rw [preluSlope_def]; split_ifs
  · exact le_max_left |a| 1
  · simpa only [abs_one] using le_max_right |a| 1

/-- Borel measurability of `t ↦ preluSlope a t`. -/
theorem measurable_preluSlope (a : ℝ) : Measurable (preluSlope a) := by
  rw [show preluSlope a = fun t ↦ if t ≤ 0 then a else 1 from funext (preluSlope_def a)]
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Scalar parametric ReLU activation `PReLU_a(t) = if t ≤ 0 then a * t else t`. -/
noncomputable def preluScalar (a t : ℝ) : ℝ := if t ≤ 0 then a * t else t

theorem preluScalar_def (a t : ℝ) : preluScalar a t = if t ≤ 0 then a * t else t := by
  rw [preluScalar]

/-- Nonpositive branch of `Papers.arxiv_2207_14480.preluScalar`. -/
theorem preluScalar_of_nonpos {a t : ℝ} (ht : t ≤ 0) : preluScalar a t = a * t := by
  rw [preluScalar_def]; exact ite_eq_left ht

/-- Positive branch of `Papers.arxiv_2207_14480.preluScalar`. -/
theorem preluScalar_of_pos {a t : ℝ} (ht : 0 < t) : preluScalar a t = t := by
  rw [preluScalar_def]; exact ite_eq_right (not_le_of_gt ht)

@[simp, grind =]
theorem preluScalar_zero (a : ℝ) : preluScalar a 0 = 0 := by
  rw [preluScalar_of_nonpos le_rfl, mul_zero]

/-- Multiplicative factorization `preluScalar a t = preluSlope a t * t`. -/
theorem preluScalar_eq_preluSlope_mul (a t : ℝ) : preluScalar a t = preluSlope a t * t := by
  rw [preluScalar_def, preluSlope_def]; split_ifs <;> ring

/-- Scalar `preluScalar a` is globally Lipschitz with constant `max ‖a‖₊ 1`. -/
theorem lipschitzWith_preluScalar (a : ℝ) : LipschitzWith (max ‖a‖₊ 1) (preluScalar a) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s t; rw [Real.dist_eq, Real.dist_eq]
  change |preluScalar a s - preluScalar a t| ≤ max |a| 1 * |s - t|
  have h1 : (1 : ℝ) ≤ max |a| 1 := le_max_right |a| 1
  have ha : |a| ≤ max |a| 1 := le_max_left |a| 1
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
  · rw [preluScalar_of_nonpos hs, preluScalar_of_nonpos ht, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  · rw [preluScalar_of_nonpos hs, preluScalar_of_pos ht, abs_of_neg (sub_neg.mpr (hs.trans_lt ht)),
      neg_sub]
    have hle : |a * s - t| ≤ |a| * (-s) + t :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonpos hs, abs_of_pos ht])
    exact hle.trans (by nlinarith [ha, h1])
  · rw [preluScalar_of_pos hs, preluScalar_of_nonpos ht, abs_of_pos (sub_pos.mpr (ht.trans_lt hs))]
    have hle : |s - a * t| ≤ s + |a| * (-t) :=
      (abs_sub _ _).trans (by rw [abs_of_pos hs, abs_mul, abs_of_nonpos ht])
    exact hle.trans (by nlinarith [ha, h1])
  · rw [preluScalar_of_pos hs, preluScalar_of_pos ht]
    exact le_mul_of_one_le_left (abs_nonneg _) h1

/-- Scalar ReLU activation `ReLU(t) = max 0 t`. -/
def reluScalar (t : ℝ) : ℝ := max 0 t

theorem reluScalar_def (t : ℝ) : reluScalar t = max 0 t := by
  rw [reluScalar]

/-- `preluScalar 0` agrees pointwise with `reluScalar`. -/
theorem preluScalar_zero_eq_reluScalar (t : ℝ) : preluScalar 0 t = reluScalar t := by
  rw [preluScalar_def, reluScalar_def]; split_ifs with h
  · rw [zero_mul, max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]

@[simp, grind =]
theorem reluScalar_zero : reluScalar 0 = 0 := by
  rw [reluScalar_def, max_self]

end ScalarReLU

section SequenceLpReLU

/-- Coordinatewise `PReLU_a` activation on `lp (fun _ : Λ ↦ ℝ) r`. -/
noncomputable def preluLp (Λ : Type*) (r : ℝ≥0∞) (a : ℝ) (x : lp (fun _ : Λ ↦ ℝ) r) :
    lp (fun _ : Λ ↦ ℝ) r :=
  ⟨fun i ↦ preluScalar a (x i), by
    have hmem : Memℓp (fun i ↦ preluSlope a (x i) • x i) r :=
      memℓp_smul_of_bdd (fun i ↦ abs_preluSlope_le a (x i))
    simp only [smul_eq_mul, ← preluScalar_eq_preluSlope_mul] at hmem
    exact hmem⟩

theorem preluLp_def (Λ : Type*) (r : ℝ≥0∞) (a : ℝ) (x : lp (fun _ : Λ ↦ ℝ) r) :
    (preluLp Λ r a x : ∀ _ : Λ, ℝ) = fun i ↦ preluScalar a (x i) := by
  unfold preluLp; rfl

@[simp, grind =]
theorem preluLp_apply {Λ : Type*} {r : ℝ≥0∞} (a : ℝ) (x : lp (fun _ : Λ ↦ ℝ) r) (i : Λ) :
    preluLp Λ r a x i = preluScalar a (x i) := by
  unfold preluLp; rfl

/-- Coordinatewise `ReLU` activation on `lp (fun _ : Λ ↦ ℝ) r`. -/
noncomputable def reluLp (Λ : Type*) (r : ℝ≥0∞) (x : lp (fun _ : Λ ↦ ℝ) r) :
    lp (fun _ : Λ ↦ ℝ) r :=
  ⟨fun i ↦ reluScalar (x i), by
    have hmem : Memℓp (fun i ↦ preluSlope 0 (x i) • x i) r :=
      memℓp_smul_of_bdd (fun i ↦ abs_preluSlope_le 0 (x i))
    simp only [smul_eq_mul, ← preluScalar_eq_preluSlope_mul, preluScalar_zero_eq_reluScalar] at hmem
    exact hmem⟩

theorem reluLp_def (Λ : Type*) (r : ℝ≥0∞) (x : lp (fun _ : Λ ↦ ℝ) r) :
    (reluLp Λ r x : ∀ _ : Λ, ℝ) = fun i ↦ reluScalar (x i) := by
  unfold reluLp; rfl

@[simp, grind =]
theorem reluLp_apply {Λ : Type*} {r : ℝ≥0∞} (x : lp (fun _ : Λ ↦ ℝ) r) (i : Λ) :
    reluLp Λ r x i = reluScalar (x i) := by
  unfold reluLp; rfl

/-- `preluLp Λ r 0` coincides with `reluLp Λ r`. -/
theorem preluLp_zero_eq_reluLp (Λ : Type*) (r : ℝ≥0∞) : preluLp Λ r 0 = reluLp Λ r := by
  ext x i; exact preluScalar_zero_eq_reluScalar (x i)

/-- Explicit diagonal quasi-derivative of `preluLp Λ r a` using `diagMulLpCLM` (Example 4.5). -/
theorem hasQuasiDeriv_preluLp (Λ : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] (a : ℝ) :
    HasQuasiDeriv (preluLp Λ r a)
      (fun x ↦ diagMulLpCLM r (fun i ↦ preluSlope a (x i))
        ⟨max |a| 1, fun i ↦ abs_preluSlope_le a (x i)⟩) := by
  rw [hasQuasiDeriv_iff]
  have hmax : (0 : ℝ) ≤ max |a| 1 := le_trans zero_le_one (le_max_right |a| 1)
  refine ⟨⟨max |a| 1, fun x ↦ norm_diagMulLpCLM_le r _ _ hmax (fun i ↦ abs_preluSlope_le a (x i))⟩,
    ⟨0, fun x ↦ ?_⟩⟩
  have heq : preluLp Λ r a x = diagMulLpCLM r (fun i ↦ preluSlope a (x i))
      ⟨max |a| 1, fun i ↦ abs_preluSlope_le a (x i)⟩ x := by
    ext i; rw [preluLp_apply, diagMulLpCLM_apply, smul_eq_mul, preluScalar_eq_preluSlope_mul]
  rw [heq, sub_self, norm_zero]

/-- `preluLp Λ r a` is quasi-homogeneous on `lp (fun _ : Λ ↦ ℝ) r` for every `1 ≤ r`. -/
theorem isQuasiHomogeneous_preluLp (Λ : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] (a : ℝ) :
    IsQuasiHomogeneous (preluLp Λ r a) := (hasQuasiDeriv_preluLp Λ r a).isQuasiHomogeneous

/-- `reluLp Λ r` is quasi-homogeneous on `lp (fun _ : Λ ↦ ℝ) r` for every `1 ≤ r`
(Example 4.5). -/
theorem isQuasiHomogeneous_reluLp (Λ : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    IsQuasiHomogeneous (reluLp Λ r) := by
  rw [← preluLp_zero_eq_reluLp Λ r]; exact isQuasiHomogeneous_preluLp Λ r 0

end SequenceLpReLU

section EuclideanReLU

/-- Auxiliary Euclidean norm bound for coordinatewise multiplication by `k : Fin n → ℝ`. -/
theorem norm_toLp_mul_le {n : ℕ} (k : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    {C : ℝ} (hC : 0 ≤ C) (hk : ∀ i : Fin n, |k i| ≤ C) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ k i * x i)‖ ≤ C * ‖x‖ := by
  rw [← Real.sqrt_sq (mul_nonneg hC (norm_nonneg x)), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖(WithLp.toLp 2 (fun j : Fin n ↦ k j * x j)) i‖ ^ 2
      = ∑ i : Fin n, |k i| ^ 2 * ‖x i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply, norm_mul, Real.norm_eq_abs, mul_pow]
    _ ≤ ∑ i : Fin n, C ^ 2 * ‖x i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hk i) 2) (sq_nonneg _)
    _ = (C * ‖x‖) ^ 2 := by rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]; ring

/-- Diagonal coordinatewise multiplier operator `y ↦ (k_i * y_i)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def diagMulEuclideanCLM {n : ℕ} (k : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ k i * x i)
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; ring
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
    ((Finset.univ.sup fun i : Fin n ↦ ‖k i‖₊ : ℝ≥0) : ℝ)
    (fun x ↦ norm_toLp_mul_le k x (NNReal.coe_nonneg _) fun i ↦ by
      have hle : ‖k i‖₊ ≤ Finset.univ.sup (fun j : Fin n ↦ ‖k j‖₊) :=
        Finset.le_sup (f := fun j : Fin n ↦ ‖k j‖₊) (Finset.mem_univ i)
      simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle)

@[simp, grind =]
theorem diagMulEuclideanCLM_apply {n : ℕ} (k : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : diagMulEuclideanCLM k x i = k i * x i := by
  unfold diagMulEuclideanCLM; rfl

/-- Operator norm bound for `Papers.arxiv_2207_14480.diagMulEuclideanCLM`. -/
theorem norm_diagMulEuclideanCLM_le {n : ℕ} (k : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ i : Fin n, |k i| ≤ C) : ‖diagMulEuclideanCLM k‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ norm_toLp_mul_le k x hC hk

/-- Coordinatewise `PReLU_a` activation on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def preluEuclidean (n : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ preluScalar a (x i))

theorem preluEuclidean_def (n : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    preluEuclidean n a x = WithLp.toLp 2 (fun i : Fin n ↦ preluScalar a (x i)) := by
  rw [preluEuclidean]

@[simp, grind =]
theorem preluEuclidean_apply {n : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    preluEuclidean n a x i = preluScalar a (x i) := by
  rw [preluEuclidean_def]

/-- Coordinatewise `ReLU` activation on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def reluEuclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ reluScalar (x i))

theorem reluEuclidean_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    reluEuclidean n x = WithLp.toLp 2 (fun i : Fin n ↦ reluScalar (x i)) := by
  rw [reluEuclidean]

@[simp, grind =]
theorem reluEuclidean_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reluEuclidean n x i = reluScalar (x i) := by
  rw [reluEuclidean_def]

/-- `preluEuclidean n 0` coincides with `reluEuclidean n`. -/
theorem preluEuclidean_zero_eq_reluEuclidean (n : ℕ) : preluEuclidean n 0 = reluEuclidean n := by
  ext x i; exact preluScalar_zero_eq_reluScalar (x i)

/-- Explicit diagonal quasi-derivative of `preluEuclidean n a`. -/
theorem hasQuasiDeriv_preluEuclidean (n : ℕ) (a : ℝ) :
    HasQuasiDeriv (preluEuclidean n a)
      (fun x ↦ diagMulEuclideanCLM (fun i ↦ preluSlope a (x i))) := by
  rw [hasQuasiDeriv_iff]
  have hmax : (0 : ℝ) ≤ max |a| 1 := le_trans zero_le_one (le_max_right |a| 1)
  refine ⟨⟨max |a| 1, fun x ↦ norm_diagMulEuclideanCLM_le _ hmax
    (fun i ↦ abs_preluSlope_le a (x i))⟩, ⟨0, fun x ↦ ?_⟩⟩
  rw [show preluEuclidean n a x = diagMulEuclideanCLM (fun i ↦ preluSlope a (x i)) x by
    ext i; rw [preluEuclidean_apply, diagMulEuclideanCLM_apply, preluScalar_eq_preluSlope_mul],
    sub_self, norm_zero]

/-- `preluEuclidean n a` is quasi-homogeneous on `EuclideanSpace ℝ (Fin n)`. -/
theorem isQuasiHomogeneous_preluEuclidean (n : ℕ) (a : ℝ) :
    IsQuasiHomogeneous (preluEuclidean n a) := (hasQuasiDeriv_preluEuclidean n a).isQuasiHomogeneous

/-- `reluEuclidean n` is quasi-homogeneous on `EuclideanSpace ℝ (Fin n)` (Example 4.5). -/
theorem isQuasiHomogeneous_reluEuclidean (n : ℕ) : IsQuasiHomogeneous (reluEuclidean n) := by
  rw [← preluEuclidean_zero_eq_reluEuclidean n]; exact isQuasiHomogeneous_preluEuclidean n 0

end EuclideanReLU

section MeasureLpAndBochnerLpReLU

section MeasureLp

variable {Ω : Type*} [MeasurableSpace Ω] (p : ℝ≥0∞) (μ : Measure Ω)

/-- Pointwise multiplication by an a.e. strongly measurable uniformly bounded function preserves
`MemLp`. -/
theorem memLp_mul_of_bdd {p : ℝ≥0∞} {μ : Measure Ω} {k : Ω → ℝ}
    (hk_meas : AEStronglyMeasurable k μ) {C : ℝ} (hkC : ∀ ω : Ω, |k ω| ≤ C)
    (g : MeasureTheory.Lp ℝ p μ) : MemLp (fun ω ↦ k ω * g ω) p μ :=
  MemLp.of_le_mul (c := C) (Lp.memLp g)
    (hk_meas.aemeasurable.mul (Lp.aestronglyMeasurable g).aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hkC ω) (abs_nonneg _))

/-- Pointwise multiplication on `MeasureTheory.Lp ℝ p μ` by an a.e. strongly measurable uniformly
bounded scalar function `k : Ω → ℝ`. -/
noncomputable def diagMulMeasureLpCLM [Fact (1 ≤ p)] (k : Ω → ℝ)
    (hk_meas : AEStronglyMeasurable k μ) (hk_bdd : ∃ C : ℝ, ∀ ω : Ω, |k ω| ≤ C) :
    MeasureTheory.Lp ℝ p μ →L[ℝ] MeasureTheory.Lp ℝ p μ := by
  classical
  let C : ℝ := max (Classical.choose hk_bdd) 0
  have hkC : ∀ ω : Ω, |k ω| ≤ C := fun ω ↦ (Classical.choose_spec hk_bdd ω).trans (le_max_left _ _)
  have hmem : ∀ g : MeasureTheory.Lp ℝ p μ, MemLp (fun ω ↦ k ω * g ω) p μ :=
    memLp_mul_of_bdd hk_meas hkC
  refine LinearMap.mkContinuous
    { toFun := fun g ↦ (hmem g).toLp (fun ω ↦ k ω * g ω)
      map_add' := fun g₁ g₂ ↦ by
        ext1; filter_upwards [(hmem (g₁ + g₂)).coeFn_toLp, (hmem g₁).coeFn_toLp,
          (hmem g₂).coeFn_toLp, Lp.coeFn_add ((hmem g₁).toLp _) ((hmem g₂).toLp _),
          Lp.coeFn_add g₁ g₂] with ω h12 h1 h2 haddL haddR
        simp only [Pi.add_apply] at haddL haddR; rw [h12, haddL, h1, h2, haddR, mul_add]
      map_smul' := fun c g ↦ by
        ext1; filter_upwards [(hmem (c • g)).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_smul c ((hmem g).toLp _), Lp.coeFn_smul c g] with ω hcg hg hsmL hsmR
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsmL hsmR ⊢
        rw [hcg, hsmL, hg, hsmR, mul_left_comm] }
    C fun g ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| (hmem g).coeFn_toLp.mono fun ω hω ↦ by
      change ‖((hmem g).toLp (fun ω ↦ k ω * g ω)) ω‖ ≤ C * ‖g ω‖
      rw [hω, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hkC ω) (abs_nonneg _)

/-- Almost-everywhere evaluation characterization of `diagMulMeasureLpCLM`. -/
theorem coeFn_diagMulMeasureLpCLM [Fact (1 ≤ p)] (k : Ω → ℝ)
    (hk_meas : AEStronglyMeasurable k μ) (hk_bdd : ∃ C : ℝ, ∀ ω : Ω, |k ω| ≤ C)
    (g : MeasureTheory.Lp ℝ p μ) :
    (diagMulMeasureLpCLM p μ k hk_meas hk_bdd g : Ω → ℝ) =ᵐ[μ] fun ω ↦ k ω * g ω := by
  classical
  exact (memLp_mul_of_bdd hk_meas
    (fun ω ↦ (Classical.choose_spec hk_bdd ω).trans (le_max_left _ 0)) g).coeFn_toLp

/-- Operator norm bound for `diagMulMeasureLpCLM`. -/
theorem norm_diagMulMeasureLpCLM_le [Fact (1 ≤ p)] (k : Ω → ℝ)
    (hk_meas : AEStronglyMeasurable k μ) (hk_bdd : ∃ C' : ℝ, ∀ ω : Ω, |k ω| ≤ C')
    {C : ℝ} (hC : 0 ≤ C) (hk : ∀ ω : Ω, |k ω| ≤ C) :
    ‖diagMulMeasureLpCLM p μ k hk_meas hk_bdd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun g ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_diagMulMeasureLpCLM p μ k hk_meas hk_bdd g] with ω hω
  rw [hω, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hk ω) (abs_nonneg _)

/-- Pointwise `PReLU_a` activation on `MeasureTheory.Lp ℝ p μ`. -/
noncomputable def preluMeasureLp (a : ℝ) (f : MeasureTheory.Lp ℝ p μ) :
    MeasureTheory.Lp ℝ p μ := (lipschitzWith_preluScalar a).compLp (preluScalar_zero a) f

theorem preluMeasureLp_def (a : ℝ) (f : MeasureTheory.Lp ℝ p μ) :
    preluMeasureLp p μ a f = (lipschitzWith_preluScalar a).compLp (preluScalar_zero a) f := by
  rw [preluMeasureLp]

/-- Almost-everywhere evaluation formula for `Papers.arxiv_2207_14480.preluMeasureLp`. -/
theorem coeFn_preluMeasureLp (a : ℝ) (f : MeasureTheory.Lp ℝ p μ) :
    (preluMeasureLp p μ a f : Ω → ℝ) =ᵐ[μ] fun ω ↦ preluScalar a (f ω) :=
  LipschitzWith.coeFn_compLp (lipschitzWith_preluScalar a) (preluScalar_zero a) f

/-- `Lp` norm bound `‖preluMeasureLp p μ a f‖ ≤ max |a| 1 * ‖f‖`. -/
theorem norm_preluMeasureLp_le (a : ℝ) (f : MeasureTheory.Lp ℝ p μ) :
    ‖preluMeasureLp p μ a f‖ ≤ max |a| 1 * ‖f‖ := by
  rw [preluMeasureLp_def]
  simpa [NNReal.coe_max, coe_nnNorm, Real.norm_eq_abs] using
    LipschitzWith.norm_compLp_le (lipschitzWith_preluScalar a) (preluScalar_zero a) f

/-- Pointwise `ReLU` activation on `MeasureTheory.Lp ℝ p μ`, equal to `MeasureTheory.Lp.posPart`. -/
noncomputable def reluMeasureLp (f : MeasureTheory.Lp ℝ p μ) : MeasureTheory.Lp ℝ p μ :=
  MeasureTheory.Lp.posPart f

theorem reluMeasureLp_def (f : MeasureTheory.Lp ℝ p μ) :
    reluMeasureLp p μ f = MeasureTheory.Lp.posPart f := by
  rw [reluMeasureLp]

/-- Almost-everywhere evaluation formula for `Papers.arxiv_2207_14480.reluMeasureLp`. -/
theorem coeFn_reluMeasureLp (f : MeasureTheory.Lp ℝ p μ) :
    (reluMeasureLp p μ f : Ω → ℝ) =ᵐ[μ] fun ω ↦ reluScalar (f ω) := by
  rw [reluMeasureLp_def]; filter_upwards [Lp.coeFn_posPart f] with ω hω
  rw [hω, max_comm, reluScalar_def]

/-- `preluMeasureLp p μ 0` coincides with `reluMeasureLp p μ`. -/
theorem preluMeasureLp_zero_eq_reluMeasureLp : preluMeasureLp p μ 0 = reluMeasureLp p μ := by
  ext f; filter_upwards [coeFn_preluMeasureLp p μ 0 f, coeFn_reluMeasureLp p μ f] with ω h1 h2
  rw [h1, h2, preluScalar_zero_eq_reluScalar]

/-- Bounded pointwise multiplier operator `g ↦ preluSlope a (f ·) * g` on
`MeasureTheory.Lp ℝ p μ`. -/
noncomputable def preluMulMeasureLpCLM [Fact (1 ≤ p)] (a : ℝ) (f : MeasureTheory.Lp ℝ p μ) :
    MeasureTheory.Lp ℝ p μ →L[ℝ] MeasureTheory.Lp ℝ p μ :=
  diagMulMeasureLpCLM p μ (fun ω ↦ preluSlope a (f ω))
    ((measurable_preluSlope a).comp (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
    ⟨max |a| 1, fun ω ↦ abs_preluSlope_le a (f ω)⟩

/-- Almost-everywhere evaluation characterization of `preluMulMeasureLpCLM`. -/
theorem coeFn_preluMulMeasureLpCLM [Fact (1 ≤ p)] (a : ℝ) (f g : MeasureTheory.Lp ℝ p μ) :
    (preluMulMeasureLpCLM p μ a f g : Ω → ℝ) =ᵐ[μ] fun ω ↦ preluSlope a (f ω) * g ω :=
  coeFn_diagMulMeasureLpCLM p μ _ _ _ g

/-- Self-evaluation identity `preluMulMeasureLpCLM p μ a f f = preluMeasureLp p μ a f`. -/
theorem preluMulMeasureLpCLM_self [Fact (1 ≤ p)] (a : ℝ) (f : MeasureTheory.Lp ℝ p μ) :
    preluMulMeasureLpCLM p μ a f f = preluMeasureLp p μ a f := by
  ext1; filter_upwards [coeFn_preluMulMeasureLpCLM p μ a f f, coeFn_preluMeasureLp p μ a f]
    with ω h1 h2; rw [h1, h2, preluScalar_eq_preluSlope_mul]

/-- Uniform operator norm bound `‖preluMulMeasureLpCLM p μ a f‖ ≤ max |a| 1`. -/
theorem norm_preluMulMeasureLpCLM_le [Fact (1 ≤ p)] (a : ℝ) (f : MeasureTheory.Lp ℝ p μ) :
    ‖preluMulMeasureLpCLM p μ a f‖ ≤ max |a| 1 :=
  norm_diagMulMeasureLpCLM_le p μ _ _ _ (le_trans zero_le_one (le_max_right |a| 1))
    (fun ω ↦ abs_preluSlope_le a (f ω))

/-- `preluMeasureLp p μ a` has quasi-derivative `preluMulMeasureLpCLM p μ a`. -/
theorem hasQuasiDeriv_preluMeasureLp [Fact (1 ≤ p)] (a : ℝ) :
    HasQuasiDeriv (preluMeasureLp p μ a) (preluMulMeasureLpCLM p μ a) :=
  hasQuasiDeriv_iff.mpr ⟨⟨max |a| 1, norm_preluMulMeasureLpCLM_le p μ a⟩,
    ⟨0, fun f ↦ by rw [preluMulMeasureLpCLM_self p μ a f, sub_self, norm_zero]⟩⟩

/-- `preluMeasureLp p μ a` is quasi-homogeneous on `MeasureTheory.Lp ℝ p μ`. -/
theorem isQuasiHomogeneous_preluMeasureLp [Fact (1 ≤ p)] (a : ℝ) :
    IsQuasiHomogeneous (preluMeasureLp p μ a) :=
  (hasQuasiDeriv_preluMeasureLp p μ a).isQuasiHomogeneous

/-- `reluMeasureLp p μ` is quasi-homogeneous on `MeasureTheory.Lp ℝ p μ`. -/
theorem isQuasiHomogeneous_reluMeasureLp [Fact (1 ≤ p)] :
    IsQuasiHomogeneous (reluMeasureLp p μ) := by
  rw [← preluMeasureLp_zero_eq_reluMeasureLp p μ]; exact isQuasiHomogeneous_preluMeasureLp p μ 0

end MeasureLp

section BochnerLp

variable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Auxiliary `lp` norm bound for coordinatewise application of a uniformly bounded operator family
`T : ∀ i : α, E i →L[ℝ] E i`. -/
theorem norm_diagOp_apply_le {r : ℝ≥0∞} [Fact (1 ≤ r)] {T : ∀ i : α, E i →L[ℝ] E i}
    {C : ℝ} (hC : 0 ≤ C) (hTC : ∀ i : α, ‖T i‖ ≤ C) (y : lp E r)
    (hmem : Memℓp (fun i ↦ T i (y i)) r) : ‖(⟨fun i ↦ T i (y i), hmem⟩ : lp E r)‖ ≤ C * ‖y‖ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hmono : ‖(⟨fun i ↦ T i (y i), hmem⟩ : lp E r)‖ ≤ ‖C • y‖ := by
    refine lp.norm_mono hr0 fun i ↦ ?_
    change ‖T i (y i)‖ ≤ ‖C • y i‖; rw [norm_smul, Real.norm_of_nonneg hC]
    exact ((T i).le_opNorm (y i)).trans (mul_le_mul_of_nonneg_right (hTC i) (norm_nonneg _))
  exact hmono.trans ((norm_smul_le C y).trans_eq (by rw [Real.norm_of_nonneg hC]))

/-- Coordinatewise bounded continuous linear operator on `lp E r` induced by a uniformly
norm-bounded family `T : ∀ i : α, E i →L[ℝ] E i`. -/
noncomputable def diagOpLpCLM (r : ℝ≥0∞) [Fact (1 ≤ r)] (T : ∀ i : α, E i →L[ℝ] E i)
    (hT : ∃ C : ℝ, ∀ i : α, ‖T i‖ ≤ C) : lp E r →L[ℝ] lp E r := by
  classical
  let C : ℝ := max (Classical.choose hT) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hTC : ∀ i : α, ‖T i‖ ≤ C := fun i ↦ (Classical.choose_spec hT i).trans (le_max_left _ _)
  have hmem : ∀ y : lp E r, Memℓp (fun i ↦ T i (y i)) r := fun y ↦
    ((lp.memℓp y).norm.const_smul C).mono fun i ↦
      ((T i).le_opNorm (y i)).trans (mul_le_mul_of_nonneg_right (hTC i) (norm_nonneg _))
  exact LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun i ↦ T i (y i), hmem y⟩
      map_add' := fun y₁ y₂ ↦ by ext i; exact (T i).map_add (y₁ i) (y₂ i)
      map_smul' := fun c y ↦ by ext i; exact (T i).map_smul c (y i) }
    C (fun y ↦ norm_diagOp_apply_le hC hTC y (hmem y))

@[simp, grind =]
theorem diagOpLpCLM_apply (r : ℝ≥0∞) [Fact (1 ≤ r)] (T : ∀ i : α, E i →L[ℝ] E i)
    (hT : ∃ C : ℝ, ∀ i : α, ‖T i‖ ≤ C) (y : lp E r) (i : α) :
    diagOpLpCLM r T hT y i = T i (y i) := by
  unfold diagOpLpCLM; rfl

/-- Operator norm bound for `Papers.arxiv_2207_14480.diagOpLpCLM`. -/
theorem norm_diagOpLpCLM_le (r : ℝ≥0∞) [Fact (1 ≤ r)] (T : ∀ i : α, E i →L[ℝ] E i)
    (hT' : ∃ C' : ℝ, ∀ i : α, ‖T i‖ ≤ C') {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i : α, ‖T i‖ ≤ C) :
    ‖diagOpLpCLM r T hT'‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ norm_diagOp_apply_le hC hT y _

end BochnerLp

section BochnerLpReLU

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coordinatewise `PReLU_a` activation on the Bochner sequence space
`ℓ^r(Λ, L^p(Ω, μ)) = lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r`. -/
noncomputable def preluLpLp (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)] (a : ℝ)
    (x : lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r) :
    lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r :=
  ⟨fun i ↦ preluMeasureLp p μ a (x i),
    ((lp.memℓp x).norm.const_smul (max |a| 1)).mono fun i ↦ norm_preluMeasureLp_le p μ a (x i)⟩

theorem preluLpLp_def (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)] (a : ℝ)
    (x : lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r) :
    (preluLpLp Λ p r μ a x : ∀ _ : Λ, MeasureTheory.Lp ℝ p μ) =
      fun i ↦ preluMeasureLp p μ a (x i) := by
  unfold preluLpLp; rfl

@[simp, grind =]
theorem preluLpLp_apply {Λ : Type*} {p r : ℝ≥0∞} {μ : Measure Ω} [Fact (1 ≤ p)] (a : ℝ)
    (x : lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r) (i : Λ) :
    preluLpLp Λ p r μ a x i = preluMeasureLp p μ a (x i) := by
  unfold preluLpLp; rfl

/-- Coordinatewise `ReLU` activation on `ℓ^r(Λ, L^p(Ω, μ))`. -/
noncomputable def reluLpLp (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)]
    (x : lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r) :
    lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r :=
  ⟨fun i ↦ reluMeasureLp p μ (x i),
    ((lp.memℓp x).norm.const_smul (1 : ℝ)).mono fun i ↦ by
      simpa [← preluMeasureLp_zero_eq_reluMeasureLp] using norm_preluMeasureLp_le p μ 0 (x i)⟩

theorem reluLpLp_def (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)]
    (x : lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r) :
    (reluLpLp Λ p r μ x : ∀ _ : Λ, MeasureTheory.Lp ℝ p μ) =
      fun i ↦ reluMeasureLp p μ (x i) := by
  unfold reluLpLp; rfl

@[simp, grind =]
theorem reluLpLp_apply {Λ : Type*} {p r : ℝ≥0∞} {μ : Measure Ω} [Fact (1 ≤ p)]
    (x : lp (fun _ : Λ ↦ MeasureTheory.Lp ℝ p μ) r) (i : Λ) :
    reluLpLp Λ p r μ x i = reluMeasureLp p μ (x i) := by
  unfold reluLpLp; rfl

/-- `preluLpLp Λ p r μ 0` coincides with `reluLpLp Λ p r μ`. -/
theorem preluLpLp_zero_eq_reluLpLp (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)] :
    preluLpLp Λ p r μ 0 = reluLpLp Λ p r μ := by
  ext x i; rw [preluLpLp_apply, reluLpLp_apply, preluMeasureLp_zero_eq_reluMeasureLp]

/-- Explicit quasi-derivative of `preluLpLp` on `ℓ^r(Λ, L^p(Ω, μ))` (Example 4.5). -/
theorem hasQuasiDeriv_preluLpLp (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω)
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (a : ℝ) :
    HasQuasiDeriv (preluLpLp Λ p r μ a)
      (fun x ↦ diagOpLpCLM r (fun i ↦ preluMulMeasureLpCLM p μ a (x i))
        ⟨max |a| 1, fun i ↦ norm_preluMulMeasureLpCLM_le p μ a (x i)⟩) := by
  rw [hasQuasiDeriv_iff]
  have hmax : (0 : ℝ) ≤ max |a| 1 := le_trans zero_le_one (le_max_right |a| 1)
  refine ⟨⟨max |a| 1, fun x ↦ norm_diagOpLpCLM_le r _ _ hmax
    (fun i ↦ norm_preluMulMeasureLpCLM_le p μ a (x i))⟩, ⟨0, fun x ↦ ?_⟩⟩
  have heq : preluLpLp Λ p r μ a x = diagOpLpCLM r (fun i ↦ preluMulMeasureLpCLM p μ a (x i))
      ⟨max |a| 1, fun i ↦ norm_preluMulMeasureLpCLM_le p μ a (x i)⟩ x := by
    ext i; rw [preluLpLp_apply, diagOpLpCLM_apply, preluMulMeasureLpCLM_self]
  rw [heq, sub_self, norm_zero]

/-- `preluLpLp Λ p r μ a` is quasi-homogeneous on `ℓ^r(Λ, L^p(Ω, μ))` for all `1 ≤ p, r`. -/
theorem isQuasiHomogeneous_preluLpLp (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω)
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (a : ℝ) : IsQuasiHomogeneous (preluLpLp Λ p r μ a) :=
  (hasQuasiDeriv_preluLpLp Λ p r μ a).isQuasiHomogeneous

/-- `reluLpLp Λ p r μ` is quasi-homogeneous on `ℓ^r(Λ, L^p(Ω, μ))` for all `1 ≤ p, r`
(Example 4.5). -/
theorem isQuasiHomogeneous_reluLpLp (Λ : Type*) (p r : ℝ≥0∞) (μ : Measure Ω)
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] : IsQuasiHomogeneous (reluLpLp Λ p r μ) := by
  rw [← preluLpLp_zero_eq_reluLpLp Λ p r μ]; exact isQuasiHomogeneous_preluLpLp Λ p r μ 0

end BochnerLpReLU

end MeasureLpAndBochnerLpReLU

/-! ### Concrete nonconvex multi-layer ReLU network witnesses (Theorem 4.4, Remark 4.6) -/

section ConcreteWitnesses

/-- On any real inner product space `V`, `2 • innerSL ℝ v` belongs to the `0`-subdifferential of
`w ↦ ‖w‖ ^ 2` at `v`. -/
theorem two_smul_innerSL_mem_relSubdiff_norm_sq {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V) :
    (2 : ℝ) • innerSL ℝ v ∈ relSubdiff (fun w : V ↦ ‖w‖ ^ 2) 0 v := by
  rw [mem_relSubdiff_iff]; intro u
  rw [Pi.zero_apply, add_zero, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hsq : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hinner : ⟪v, u - v⟫_ℝ = ⟪u, v⟫_ℝ - ‖v‖ ^ 2 := by
    rw [inner_sub_right, real_inner_comm v u, real_inner_self_eq_norm_sq]
  linarith

/-- On any real inner product space `V`, `w ↦ ‖w‖ ^ 2` is `0`-relatively subdifferentiable. -/
theorem isRelSubdiff_norm_sq (V : Type*) [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsRelSubdiff (fun w : V ↦ ‖w‖ ^ 2) 0 := isRelSubdiff_iff.mpr fun v ↦
  ⟨(2 : ℝ) • innerSL ℝ v, two_smul_innerSL_mem_relSubdiff_norm_sq v⟩

/-- Non-trivial two-layer ReLU `QuasiNet` on `EuclideanSpace ℝ (Fin 2)` using `cumsumOp 2`,
nonzero bias, and negated second-layer weights. -/
noncomputable def reluNetEuclideanWitness :
    QuasiNet (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  QuasiNet.step
    (QuasiNet.base (cumsumOp 2) (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) (reluEuclidean 2))
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    (WithLp.toLp 2 ![(1 : ℝ), 1]) (reluEuclidean 2)

/-- All activations of `reluNetEuclideanWitness` are quasi-homogeneous. -/
theorem reluNetEuclideanWitness_allQuasiHomogeneous :
    reluNetEuclideanWitness.AllQuasiHomogeneous := by
  rw [reluNetEuclideanWitness, QuasiNet.allQuasiHomogeneous_step,
    QuasiNet.allQuasiHomogeneous_base]
  exact ⟨isQuasiHomogeneous_reluEuclidean 2, isQuasiHomogeneous_reluEuclidean 2⟩

/-- The squared-norm regularizer `x ↦ ‖reluNetEuclideanWitness.eval x‖ ^ 2` is relatively
subdifferentiable for a nonnegative bound `φ`. -/
theorem isRelSubdiff_reluNetEuclideanWitness :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ u, 0 ≤ φ u) ∧
      IsRelSubdiff (fun x ↦ ‖reluNetEuclideanWitness.eval x‖ ^ 2) φ :=
  reluNetEuclideanWitness_allQuasiHomogeneous.isRelSubdiff_comp (p := (2 : ℝ))
    (fun _ ↦ sq_nonneg _) (isRelSubdiff_norm_sq _)
    zero_lt_one (by norm_num) (fun w ↦ by rw [Real.rpow_two, one_mul])

/-- `x ↦ ‖reluNetEuclideanWitness.eval x‖ ^ 2` is genuinely nonconvex on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convexOn_reluNetEuclideanWitness :
    ¬ ConvexOn ℝ Set.univ (fun x ↦ ‖reluNetEuclideanWitness.eval x‖ ^ 2) := by
  intro hconv
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hmid := hconv.2 (mem_univ (-u)) (mem_univ u)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero_in : (1 / 2 : ℝ) • (-u) + (1 / 2 : ℝ) • u = 0 := by rw [smul_neg, neg_add_cancel]
  have heval_zero : ‖reluNetEuclideanWitness.eval 0‖ ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [reluNetEuclideanWitness, QuasiNet.eval_step, QuasiNet.eval_base,
      reluEuclidean_apply, neg_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.neg_apply, map_zero, zero_add]; norm_num [reluScalar_def]
  have heval_neg : ‖reluNetEuclideanWitness.eval (-u)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [reluNetEuclideanWitness, QuasiNet.eval_step, QuasiNet.eval_base,
      reluEuclidean_apply, neg_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.neg_apply, cumsumOp_apply, Fin.sum_univ_two, u]; norm_num [reluScalar_def]
  have heval_pos : ‖reluNetEuclideanWitness.eval u‖ ^ 2 = 0 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [reluNetEuclideanWitness, QuasiNet.eval_step, QuasiNet.eval_base,
      reluEuclidean_apply, neg_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.neg_apply, cumsumOp_apply, Fin.sum_univ_two, u]; norm_num [reluScalar_def]
  dsimp only at hmid; rw [hzero_in, heval_zero, heval_neg, heval_pos] at hmid
  simp only [smul_eq_mul] at hmid; linarith

/-- Non-trivial two-layer ReLU `QuasiNet` on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`, using the compact diagonal operator `(n + 1)⁻¹`, `reluLp`, and
a nonzero bias `lp.single 2 0 1`. -/
noncomputable def reluNetLpWitness : QuasiNet (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) :=
  QuasiNet.step
    (QuasiNet.base (diagMulLpCLM 2 (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) ⟨1, fun n ↦ by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩) 0 (reluLp ℕ 2))
    (-ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (lp.single 2 0 (1 : ℝ)) (reluLp ℕ 2)

/-- All activations of `reluNetLpWitness` are quasi-homogeneous. -/
theorem reluNetLpWitness_allQuasiHomogeneous : reluNetLpWitness.AllQuasiHomogeneous := by
  rw [reluNetLpWitness, QuasiNet.allQuasiHomogeneous_step, QuasiNet.allQuasiHomogeneous_base]
  exact ⟨isQuasiHomogeneous_reluLp ℕ 2, isQuasiHomogeneous_reluLp ℕ 2⟩

/-- The squared-norm regularizer `x ↦ ‖reluNetLpWitness.eval x‖ ^ 2` is relatively
subdifferentiable for a nonnegative bound `φ`. -/
theorem isRelSubdiff_reluNetLpWitness :
    ∃ φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ, (∀ u, 0 ≤ φ u) ∧
      IsRelSubdiff (fun x ↦ ‖reluNetLpWitness.eval x‖ ^ 2) φ :=
  reluNetLpWitness_allQuasiHomogeneous.isRelSubdiff_comp (p := (2 : ℝ)) (fun _ ↦ sq_nonneg _)
    (isRelSubdiff_norm_sq _) zero_lt_one (by norm_num) (fun w ↦ by rw [Real.rpow_two, one_mul])

/-- `x ↦ ‖reluNetLpWitness.eval x‖ ^ 2` is genuinely nonconvex on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_convexOn_reluNetLpWitness :
    ¬ ConvexOn ℝ Set.univ (fun x ↦ ‖reluNetLpWitness.eval x‖ ^ 2) := by
  intro hconv
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hmid := hconv.2 (mem_univ (-u)) (mem_univ u)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero_in : (1 / 2 : ℝ) • (-u) + (1 / 2 : ℝ) • u = 0 := by rw [smul_neg, neg_add_cancel]
  have hzero_eval : reluNetLpWitness.eval 0 = u := by
    ext n; simp only [reluNetLpWitness, QuasiNet.eval_step, QuasiNet.eval_base, reluLp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_zero, add_zero, lp.coeFn_add, lp.coeFn_neg,
      Pi.add_apply, Pi.neg_apply, lp.coeFn_zero, Pi.zero_apply, reluScalar_zero, neg_zero,
      zero_add, lp.single_apply, u]
    by_cases hn : n = 0 <;> simp [hn, reluScalar_def]
  have hneg_eval : reluNetLpWitness.eval (-u) = u := by
    ext n; simp only [reluNetLpWitness, QuasiNet.eval_step, QuasiNet.eval_base, reluLp_apply,
      neg_apply, ContinuousLinearMap.id_apply, add_zero, lp.coeFn_add, lp.coeFn_neg,
      Pi.add_apply, Pi.neg_apply, diagMulLpCLM_apply, smul_eq_mul, lp.single_apply, u]
    (by_cases hn : n = 0 <;> simp [hn]); norm_num [reluScalar_def]
  have hpos_eval : reluNetLpWitness.eval u = 0 := by
    ext n; simp only [reluNetLpWitness, QuasiNet.eval_step, QuasiNet.eval_base, reluLp_apply,
      neg_apply, ContinuousLinearMap.id_apply, add_zero, lp.coeFn_add, lp.coeFn_neg,
      Pi.add_apply, Pi.neg_apply, diagMulLpCLM_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply,
      lp.single_apply, u]
    (by_cases hn : n = 0 <;> simp [hn]); norm_num [reluScalar_def]
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    dsimp [u]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
  dsimp only at hmid; rw [hzero_in, hzero_eval, hneg_eval, hpos_eval, norm_zero, hu_norm] at hmid
  simp only [smul_eq_mul] at hmid; linarith

end ConcreteWitnesses

end Papers.arxiv_2207_14480

end
