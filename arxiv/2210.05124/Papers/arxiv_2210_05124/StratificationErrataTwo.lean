module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram
   Bundles: A Multidimensional Generalization of Vineyards", arXiv:2210.05124,
   https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2210_05124.StratificationExamples

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Strict Weak Order Counterexample (`S²`, Statement Refinement 2)

Explicit, compiling counterexample on the compact 2-manifold
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` demonstrating that `IsStrictWeakOrder` cannot be
weakened to `IsStrictOrder` on `prec₀` in `\label{lem:Zboundary}` (`theory.tex:1236-1254`),
proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_05124.erratum2Filtration`,
  `Papers.arxiv_2210_05124.erratum2NorthPole`,
  `Papers.arxiv_2210_05124.erratum2Prec₀`,
  `Papers.arxiv_2210_05124.erratum2Prec₁`,
  `Papers.arxiv_2210_05124.erratum2_counterexample`.

## Source correspondence
- `theory.tex` (`arXiv:2210.05124v2`):
  `\label{lem:Zboundary}` (lines 1236–1288).

## Formalization notes
See `Papers/arxiv_2210_05124/README.md` (`## Formalization Notes`, Section 2).
-/

public section

namespace Papers.arxiv_2210_05124

open Function Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

private lemma fin7_cases_two (u : Fin 7) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega

private lemma fin2_cases_two (u : Fin 2) : u = 0 ∨ u = 1 := by omega

private noncomputable abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Smooth filtration on `(simplex2Complex, S²)`:
`{0} ↦ 0`, `{1} ↦ p.1 0`, `{2} ↦ p.1 1`, higher faces `↦ 10, 11, 12, 13`. -/
def erratum2Filtration (σ : Finset (Fin 3))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  if σ = {0} then 0 else if σ = {1} then (p : EuclideanSpace ℝ (Fin 3)) 0
  else if σ = {2} then (p : EuclideanSpace ℝ (Fin 3)) 1
  else if σ = {0, 1} then 10 else if σ = {0, 2} then 11
  else if σ = {1, 2} then 12 else if σ = {0, 1, 2} then 13 else 0

theorem erratum2Filtration_def (σ : Finset (Fin 3))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration σ p =
      if σ = {0} then 0 else if σ = {1} then (p : EuclideanSpace ℝ (Fin 3)) 0
      else if σ = {2} then (p : EuclideanSpace ℝ (Fin 3)) 1
      else if σ = {0, 1} then 10 else if σ = {0, 2} then 11
      else if σ = {1, 2} then 12 else if σ = {0, 1, 2} then 13 else 0 := by rfl

@[simp] theorem erratum2_0 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration {0} p = 0 := by
  rw [erratum2Filtration_def, ite_eq_left rfl]
@[simp] theorem erratum2_1 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration {1} p = (p : EuclideanSpace ℝ (Fin 3)) 0 := by
  rw [erratum2Filtration_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum2_2 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration {2} p = (p : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [erratum2Filtration_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum2_01 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration {0, 1} p = 10 := by
  rw [erratum2Filtration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum2_02 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration {0, 2} p = 11 := by
  rw [erratum2Filtration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum2_12 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration {1, 2} p = 12 := by
  rw [erratum2Filtration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum2_012 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    erratum2Filtration {0, 1, 2} p = 13 := by
  rw [erratum2Filtration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

/-- North pole `(0, 0, 1) ∈ S²`. -/
noncomputable def erratum2NorthPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, 0, 1], mem_sphere_zero_iff_norm.2 <| by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

@[simp] theorem erratum2NorthPole_coord (k : Fin 3) :
    (erratum2NorthPole : EuclideanSpace ℝ (Fin 3)) k = if k = 2 then 1 else 0 := by
  fin_cases k <;> rfl

/-- Non-weak strict partial order on `Face simplex2Complex`: `{0} ≺₀ {1}`, `{2}` incomparable to
`{0}, {1}`, and `{0}, {1}, {2} ≺₀ {0, 1} ≺₀ {0, 2} ≺₀ {1, 2} ≺₀ {0, 1, 2}`. -/
def erratum2Prec₀ (σ τ : TauCeti.SetLike.Face simplex2Complex) : Prop :=
  (simplex2Idx₀ σ = 0 ∧ simplex2Idx₀ τ = 1) ∨
    (simplex2Idx₀ σ < simplex2Idx₀ τ ∧ (3 : ℕ) ≤ (simplex2Idx₀ τ).1)

/-- Strict weak order on `Face simplex2Complex` at `erratum2NorthPole`: `{0}, {1}, {2}` mutually
incomparable and `< {0, 1} < {0, 2} < {1, 2} < {0, 1, 2}`. -/
def erratum2Prec₁ :
    TauCeti.SetLike.Face simplex2Complex → TauCeti.SetLike.Face simplex2Complex → Prop :=
  simplexOrder simplex2Complex (fun σ ↦ erratum2Filtration σ erratum2NorthPole)

private lemma erratum2_val (k : Fin 7) (p : Sphere2) :
    perturbedFiltration simplex2Idx₀ erratum2Filtration 0 (simplex2Idx₀.symm k).1 p =
      if k = 0 then 0 else if k = 1 then (p : EuclideanSpace ℝ (Fin 3)) 0
      else if k = 2 then (p : EuclideanSpace ℝ (Fin 3)) 1
      else if k = 3 then 10 else if k = 4 then 11 else if k = 5 then 12 else 13 := by
  rw [perturbedFiltration_symm_apply]
  rcases fin7_cases_two k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma sphere2_coord_abs_le_one (p : Sphere2) (k : Fin 3) :
    |(p : EuclideanSpace ℝ (Fin 3)) k| ≤ 1 := by
  have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hsq : ∑ i : Fin 3, (p : EuclideanSpace ℝ (Fin 3)) i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hnorm, one_pow]
  have hk : (p : EuclideanSpace ℝ (Fin 3)) k ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow, ← hsq]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  exact abs_le.2 (abs_le_of_sq_le_sq' hk (by norm_num))

private noncomputable def sphere2X : Sphere2 :=
  ⟨!₂[1, 0, 0], mem_sphere_zero_iff_norm.2 <| by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

private noncomputable def sphere2Y : Sphere2 :=
  ⟨!₂[0, 1, 0], mem_sphere_zero_iff_norm.2 <| by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

@[simp] private lemma sphere2X_coord (k : Fin 3) :
    (sphere2X : EuclideanSpace ℝ (Fin 3)) k = if k = 0 then 1 else 0 := by
  fin_cases k <;> rfl

@[simp] private lemma sphere2Y_coord (k : Fin 3) :
    (sphere2Y : EuclideanSpace ℝ (Fin 3)) k = if k = 1 then 1 else 0 := by
  fin_cases k <;> rfl

private def erratum2Set10 : Set Sphere2 := {p : Sphere2 | (p : EuclideanSpace ℝ (Fin 3)) 0 = 0}
private def erratum2Set20 : Set Sphere2 := {p : Sphere2 | (p : EuclideanSpace ℝ (Fin 3)) 1 = 0}
private def erratum2Set21 : Set Sphere2 :=
  {p : Sphere2 | (p : EuclideanSpace ℝ (Fin 3)) 1 - (p : EuclideanSpace ℝ (Fin 3)) 0 = 0}
private def erratum2Set01 : Set Sphere2 :=
  {p : Sphere2 | (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (p : EuclideanSpace ℝ (Fin 3)) 1 = 0}

private lemma sphere2_inner_basis (p v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ p v = p 0 * v 0 + p 1 * v 1 + p 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma erratum2Set10_sub : Manifold.IsEmbeddedSubmanifold (𝓡 2) ∞ 1 erratum2Set10 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hpre : (fun p : Sphere2 ↦ 0 + (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (p : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0} =
      erratum2Set10 := by
    ext p; simp [erratum2Set10]
  have hs := contMDiff_sphere_const_add_clm (n := 2) 0
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hreg := isRegularValue_sphere_const_add_clm (n := 2) 0
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 fun p hp ↦ by
    simp only [zero_add, PiLp.proj_apply] at hp
    refine ⟨!₂[1, 0, 0], ?_, by simp⟩
    rw [sphere2_inner_basis]; simp [hp]
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    hs BoundarylessManifold.isInteriorPoint hreg
    (by simp : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  rwa [hpre, finrank_euclideanSpace_fin, Module.finrank_self] at hsub

private lemma erratum2Set20_sub : Manifold.IsEmbeddedSubmanifold (𝓡 2) ∞ 1 erratum2Set20 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hpre : (fun p : Sphere2 ↦ 0 + (EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (p : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0} =
      erratum2Set20 := by
    ext p; simp [erratum2Set20]
  have hs := contMDiff_sphere_const_add_clm (n := 2) 0
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hreg := isRegularValue_sphere_const_add_clm (n := 2) 0
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 fun p hp ↦ by
    simp only [zero_add, PiLp.proj_apply] at hp
    refine ⟨!₂[0, 1, 0], ?_, by simp⟩
    rw [sphere2_inner_basis]; simp [hp]
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    hs BoundarylessManifold.isInteriorPoint hreg
    (by simp : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  rwa [hpre, finrank_euclideanSpace_fin, Module.finrank_self] at hsub

private lemma erratum2Set21_sub : Manifold.IsEmbeddedSubmanifold (𝓡 2) ∞ 1 erratum2Set21 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hpre : (fun p : Sphere2 ↦ 0 + L (p : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0} =
      erratum2Set21 := by
    ext p; simp [erratum2Set21, L]
  have hs := contMDiff_sphere_const_add_clm (n := 2) 0 L
  have hreg := isRegularValue_sphere_const_add_clm (n := 2) 0 L 0 fun p hp ↦ by
    simp only [zero_add, L, sub_apply, PiLp.proj_apply] at hp ⊢
    refine ⟨!₂[-1, 1, 0], ?_, by norm_num⟩
    rw [sphere2_inner_basis]; simp; linarith [hp]
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    hs BoundarylessManifold.isInteriorPoint hreg
    (by simp : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  rwa [hpre, finrank_euclideanSpace_fin, Module.finrank_self] at hsub

private noncomputable def sphere2ProjXY : Sphere2 → (Fin 2 → ℝ) := fun p ↦
  ContinuousLinearMap.pi
    ![(EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)]
    (p : EuclideanSpace ℝ (Fin 3))

private lemma contMDiff_sphere2ProjXY : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 2 → ℝ) ∞ sphere2ProjXY := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let Lxy := ContinuousLinearMap.pi
    ![(EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)]
  exact Lxy.contDiff.contMDiff.comp contMDiff_coe_sphere

private lemma isRegularValue_sphere2ProjXY :
    TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ, Fin 2 → ℝ) sphere2ProjXY 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let Lxy := ContinuousLinearMap.pi
    ![(EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)]
  rw [TauCeti.isRegularValue_iff]
  intro p hp
  rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
  intro w
  let u : EuclideanSpace ℝ (Fin 3) := !₂[w 0, w 1, 0]
  have hp0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := congrFun hp 0
  have hp1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrFun hp 1
  have hu_orth : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) u = 0 := by
    rw [sphere2_inner_basis]; simp [u, hp0, hp1]
  have hu_mem : u ∈ (mvfderiv (𝓡 2) ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) p).range := by
    rw [range_mvfderiv_subtypeVal p, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu_orth
  rcases hu_mem with ⟨v, hv⟩
  change mvfderiv (𝓡 2) ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) p v = u at hv
  refine ⟨v, ?_⟩
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) p :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) p).mdifferentiableAt (by simp)
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt Lxy.differentiableAt hcoe v
  change mvfderiv (𝓡 2) (Lxy ∘ ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3))) p v = w
  rw [hcomp, Lxy.hasFDerivAt.fderiv]
  change Lxy (mvfderiv (𝓡 2) ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) p v) = w
  rw [hv]
  ext r; fin_cases r <;> simp [Lxy, u]

private lemma erratum2Set01_eq_preimage :
    sphere2ProjXY ⁻¹' {0} = erratum2Set01 := by
  ext p
  simp only [mem_preimage, mem_singleton_iff, erratum2Set01, mem_ofPred_eq, funext_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ r ↦ ?_⟩
  rcases fin2_cases_two r with rfl | rfl <;> simp [sphere2ProjXY, h0, h1]

private lemma erratum2Set01_sub : Manifold.IsEmbeddedSubmanifold (𝓡 2) ∞ 0 erratum2Set01 := by
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    contMDiff_sphere2ProjXY BoundarylessManifold.isInteriorPoint isRegularValue_sphere2ProjXY
    (by simp : Module.finrank ℝ (Fin 2 → ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  rwa [erratum2Set01_eq_preimage, finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hsub

private lemma erratum2_locus_cases (i j : Fin 7) (hij : i ≠ j) :
    perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 i j = ∅ ∨
    perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 i j = erratum2Set10 ∨
    perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 i j = erratum2Set20 ∨
    perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 i j = erratum2Set21 := by
  by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
  · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases fin7_cases_two i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by
      rcases fin7_cases_two j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl
    · exact (hij rfl).elim
    · refine Or.inr (Or.inl (Set.ext fun p ↦ ?_))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum2_val, Fin.reduceEq, ↓reduceIte,
        erratum2Set10, mem_ofPred_eq]
      exact eq_comm
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun p ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum2_val, Fin.reduceEq, ↓reduceIte,
        erratum2Set20, mem_ofPred_eq]
      exact eq_comm
    · refine Or.inr (Or.inl (Set.ext fun p ↦ ?_))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum2_val, Fin.reduceEq, ↓reduceIte,
        erratum2Set10, mem_ofPred_eq]
    · exact (hij rfl).elim
    · refine Or.inr (Or.inr (Or.inr (Set.ext fun p ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum2_val, Fin.reduceEq, ↓reduceIte,
        erratum2Set21, mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun p ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum2_val, Fin.reduceEq, ↓reduceIte,
        erratum2Set20, mem_ofPred_eq]
    · refine Or.inr (Or.inr (Or.inr (Set.ext fun p ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum2_val, Fin.reduceEq, ↓reduceIte,
        erratum2Set21, mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · exact (hij rfl).elim
  all_goals
    refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_)
    rw [mem_perturbedCoincidenceLocus_iff, erratum2_val, erratum2_val] at hp
    have h0 := abs_le.1 (sphere2_coord_abs_le_one p 0)
    have h1 := abs_le.1 (sphere2_coord_abs_le_one p 1)
    rcases fin7_cases_two i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin7_cases_two j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hij rfl | omega |
        (simp only [Fin.reduceEq, ↓reduceIte] at hp; linarith [h0.1, h0.2, h1.1, h1.2])

private lemma erratum2_pair_inter_eq {S₁ S₂ : Set Sphere2}
    (h₁ : S₁ = erratum2Set10 ∨ S₁ = erratum2Set20 ∨ S₁ = erratum2Set21)
    (h₂ : S₂ = erratum2Set10 ∨ S₂ = erratum2Set20 ∨ S₂ = erratum2Set21)
    (hne : S₁ ≠ S₂) : S₁ ∩ S₂ = erratum2Set01 := by
  ext p
  simp only [Set.mem_inter_iff, erratum2Set01, mem_ofPred_eq]
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
  all_goals try exact (hne rfl).elim
  all_goals simp only [erratum2Set10, erratum2Set20, erratum2Set21, mem_ofPred_eq]
  all_goals constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩

private lemma erratum2_iInter_cases {m : ℕ} (i j : Fin m → Fin 7) :
    (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r)) = ∅ ∨
    (∀ r, i r = j r) ∨
    (∃ S, (S = erratum2Set10 ∨ S = erratum2Set20 ∨ S = erratum2Set21) ∧
      (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r)) = S ∧
      ∀ r, i r ≠ j r →
        perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r) = S) ∨
    ((⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r)) =
        erratum2Set01 ∧
      ∃ r₁ r₂,
        perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₁) (j r₁) ≠
          perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₂) (j r₂) ∧
        (perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₁) (j r₁) =
            erratum2Set10 ∨
          perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₁) (j r₁) =
            erratum2Set20 ∨
          perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₁) (j r₁) =
            erratum2Set21) ∧
        (perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₂) (j r₂) =
            erratum2Set10 ∨
          perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₂) (j r₂) =
            erratum2Set20 ∨
          perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₂) (j r₂) =
            erratum2Set21)) := by
  by_cases hempty : ∃ r,
      perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r) = ∅
  · rcases hempty with ⟨r, hr⟩
    exact Or.inl (Set.eq_empty_of_subset_empty ((Set.iInter_subset _ r).trans_eq hr))
  · push Not at hempty
    by_cases hall : ∀ r, i r = j r
    · exact Or.inr (Or.inl hall)
    · push Not at hall
      rcases hall with ⟨r₀, hr₀⟩
      have h0 := (erratum2_locus_cases (i r₀) (j r₀) hr₀).resolve_left (hempty r₀).ne_empty
      by_cases hsame : ∀ r, i r ≠ j r →
          perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r) =
            perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₀) (j r₀)
      · refine Or.inr (Or.inr (Or.inl ⟨
            perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r₀) (j r₀), h0,
            Set.Subset.antisymm (Set.iInter_subset _ r₀) fun p hp ↦ Set.mem_iInter.2 fun r ↦ ?_,
            hsame⟩))
        by_cases hr : i r = j r
        · rw [hr, perturbedCoincidenceLocus_self]; trivial
        · rw [hsame r hr]; exact hp
      · push Not at hsame
        rcases hsame with ⟨r₁, hr₁, hne⟩
        have h1 := (erratum2_locus_cases (i r₁) (j r₁) hr₁).resolve_left (hempty r₁).ne_empty
        have hinter := erratum2_pair_inter_eq h1 h0 hne
        have heq01 :
            (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r)) =
              erratum2Set01 := by
          refine Set.Subset.antisymm (Set.Subset.trans (Set.subset_inter (Set.iInter_subset _ r₁)
            (Set.iInter_subset _ r₀)) hinter.le) fun p hp ↦ Set.mem_iInter.2 fun r ↦ ?_
          by_cases hr : i r = j r
          · rw [hr, perturbedCoincidenceLocus_self]; trivial
          · rcases (erratum2_locus_cases (i r) (j r) hr).resolve_left (hempty r).ne_empty with
                h | h | h <;>
              rw [h] <;> simp only [erratum2Set10, erratum2Set20, erratum2Set21, erratum2Set01,
                mem_ofPred_eq] at hp ⊢
            · exact hp.1
            · exact hp.2
            · linarith [hp.1, hp.2]
        exact Or.inr (Or.inr (Or.inr ⟨heq01, r₁, r₀, hne, h1, h0⟩))

private lemma erratum2_contMDiff_clm (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun p : Sphere2 ↦ L (p : EuclideanSpace ℝ (Fin 3))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  simpa only [zero_add] using contMDiff_sphere_const_add_clm (n := 2) 0 L

private lemma erratum2_hsmooth :
    IsSmoothFiltration (𝓡 2) simplex2Complex erratum2Filtration := by
  intro σ hσ
  rw [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
  have hcases : ∀ s : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨
        s = {0, 1, 2} := by decide
  rcases hcases σ hσ.1 hσ.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [erratum2_0]; exact contMDiff_const
  · simp only [erratum2_1]
    simpa only [PiLp.proj_apply] using
      erratum2_contMDiff_clm (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  · simp only [erratum2_2]
    simpa only [PiLp.proj_apply] using
      erratum2_contMDiff_clm (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  all_goals
    simp only [erratum2_01, erratum2_02, erratum2_12, erratum2_012]
    exact contMDiff_const

private lemma erratum2_hmono (p : Sphere2) :
    simplex2Complex.IsFaceMonotone (fun σ ↦ erratum2Filtration σ p) := by
  rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
  intro σ τ hσ hτ hτσ
  rw [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
  have h0 := abs_le.1 (sphere2_coord_abs_le_one p 0)
  have h1 := abs_le.1 (sphere2_coord_abs_le_one p 1)
  have hcases : ∀ s t : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
      t.Nonempty → t ⊆ s →
      s = t ∨
      (s = {0, 1} ∧ (t = {0} ∨ t = {1})) ∨
      (s = {0, 2} ∧ (t = {0} ∨ t = {2})) ∨
      (s = {1, 2} ∧ (t = {1} ∨ t = {2})) ∨
      (s = {0, 1, 2} ∧
        (t = {0} ∨ t = {1} ∨ t = {2} ∨ t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2})) := by decide
  rcases hcases σ τ hσ.1 hσ.2 hτ hτσ with rfl | hrest
  · exact le_rfl
  · rcases hrest with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩
    all_goals
      simp only [erratum2_0, erratum2_1, erratum2_2, erratum2_01, erratum2_02, erratum2_12,
        erratum2_012]
      linarith [h0.1, h0.2, h1.1, h1.2]

private lemma erratum2_np_val (k : Fin 7) :
    perturbedFiltration simplex2Idx₀ erratum2Filtration 0 (simplex2Idx₀.symm k).1
      erratum2NorthPole = if k.1 < 3 then 0 else (k.1 : ℝ) + 7 := by
  rw [erratum2_val]
  rcases fin7_cases_two k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> norm_num

private lemma erratum2_np_not_mem_locus {c d : Fin 7} (hc3 : 3 ≤ c.1) (hdc : d < c) :
    erratum2NorthPole ∉ perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 c d := by
  rw [mem_perturbedCoincidenceLocus_iff, erratum2_np_val, erratum2_np_val,
    ite_eq_right (by omega)]
  split_ifs with hd3
  · have : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
    linarith
  · intro heq
    have hdeq : c.1 = d.1 := by exact_mod_cast (by linarith : (c.1 : ℝ) = d.1)
    change d.1 < c.1 at hdc
    omega

private lemma erratum2_lt3_of_locus_eq {u v : Fin 7} (hvu : v < u)
    (hu : perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 u v = erratum2Set10 ∨
      perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 u v = erratum2Set20 ∨
      perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 u v = erratum2Set21) :
    u = 1 ∨ u = 2 := by
  by_cases hu1 : u = 1
  · exact Or.inl hu1
  · by_cases hu2 : u = 2
    · exact Or.inr hu2
    · exfalso
      have hu0 : u ≠ 0 := by rintro rfl; exact absurd hvu (Fin.not_lt_zero _)
      have hvu' : v.1 < u.1 := hvu
      have hu3 : 3 ≤ u.1 := by
        have : u.1 ≠ 0 := fun h ↦ hu0 (Fin.ext h)
        have : u.1 ≠ 1 := fun h ↦ hu1 (Fin.ext h)
        have : u.1 ≠ 2 := fun h ↦ hu2 (Fin.ext h)
        omega
      have hmem : erratum2NorthPole ∈
          perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 u v := by
        rcases hu with hh | hh | hh <;> rw [hh] <;>
          simp [erratum2Set10, erratum2Set20, erratum2Set21]
      exact erratum2_np_not_mem_locus hu3 hvu hmem

private lemma erratum2_locus_ne {a b c d : Fin 7} (hba : b < a) (hdc : d < c) (hac : a ≠ c)
    (ha : perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 a b = erratum2Set10 ∨
      perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 a b = erratum2Set20 ∨
      perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 a b = erratum2Set21) :
    perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 a b ≠
      perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 c d := by
  intro hab
  rcases erratum2_lt3_of_locus_eq hba ha with rfl | rfl
  · have hb0 : b = 0 := Fin.ext (by change b.1 < 1 at hba; omega)
    rcases fin7_cases_two c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hdc (Fin.not_lt_zero _)
    · exact hac rfl
    · rcases fin7_cases_two d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hc := congrArg (sphere2X ∈ ·) hab
        simp [hb0, mem_perturbedCoincidenceLocus_iff] at hc
      · have hc := congrArg (sphere2Y ∈ ·) hab
        simp [hb0, mem_perturbedCoincidenceLocus_iff] at hc
      all_goals exact absurd hdc (by decide)
    all_goals
      refine erratum2_np_not_mem_locus (by decide) hdc ?_
      rw [← hab, mem_perturbedCoincidenceLocus_iff, erratum2_np_val, erratum2_np_val, hb0]
      simp
  · rcases fin7_cases_two c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hdc (Fin.not_lt_zero _)
    · have hd0 : d = 0 := Fin.ext (by change d.1 < 1 at hdc; omega)
      rcases fin7_cases_two b with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hc := congrArg (sphere2X ∈ ·) hab
        simp [hd0, mem_perturbedCoincidenceLocus_iff] at hc
      · have hc := congrArg (sphere2Y ∈ ·) hab
        simp [hd0, mem_perturbedCoincidenceLocus_iff] at hc
      all_goals exact absurd hba (by decide)
    · exact hac rfl
    all_goals
      refine erratum2_np_not_mem_locus (by decide) hdc ?_
      rw [← hab, mem_perturbedCoincidenceLocus_iff, erratum2_np_val, erratum2_np_val,
        ite_eq_left (by decide : (2 : Fin 7).1 < 3),
        ite_eq_left (by change b.1 < 2 at hba; omega)]

private lemma erratum2_htr (i j : Fin 7) (hij : i ≠ j) :
    IsTransverseSubmanifolds ((𝓡 2).prod 𝓘(ℝ))
      (perturbedSimplexGraph simplex2Idx₀ erratum2Filtration 0 i)
      (perturbedSimplexGraph simplex2Idx₀ erratum2Filtration 0 j) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hfa_s : ∀ k : Fin 7, ContMDiff (𝓡 2) 𝓘(ℝ) ∞
      (fun p ↦ perturbedFiltration simplex2Idx₀ erratum2Filtration 0 (simplex2Idx₀.symm k).1 p) :=
    fun k ↦ isSmoothFiltration_perturbedFiltration simplex2Idx₀ erratum2_hsmooth 0 _
      (simplex2Idx₀.symm k).2
  rw [perturbedSimplexGraph_def, perturbedSimplexGraph_def,
    isTransverseSubmanifolds_functionGraph_iff (hfa_s i) (hfa_s j)]
  have hfun : (fun p : Sphere2 ↦
      perturbedFiltration simplex2Idx₀ erratum2Filtration 0 (simplex2Idx₀.symm i).1 p -
      perturbedFiltration simplex2Idx₀ erratum2Filtration 0 (simplex2Idx₀.symm j).1 p) =
      fun p : Sphere2 ↦
        (if i = 0 then (0 : ℝ) else if i = 1 then (p : EuclideanSpace ℝ (Fin 3)) 0
          else if i = 2 then (p : EuclideanSpace ℝ (Fin 3)) 1
          else if i = 3 then 10 else if i = 4 then 11 else if i = 5 then 12 else 13) -
        (if j = 0 then (0 : ℝ) else if j = 1 then (p : EuclideanSpace ℝ (Fin 3)) 0
          else if j = 2 then (p : EuclideanSpace ℝ (Fin 3)) 1
          else if j = 3 then 10 else if j = 4 then 11 else if j = 5 then 12 else 13) :=
    funext fun p ↦ by rw [erratum2_val, erratum2_val]
  rw [hfun]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  have hr01 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
      (fun p : Sphere2 ↦ (0 : ℝ) - (p : EuclideanSpace ℝ (Fin 3)) 0) 0 := by
    rw [show (fun p : Sphere2 ↦ (0 : ℝ) - (p : EuclideanSpace ℝ (Fin 3)) 0) =
        fun p : Sphere2 ↦ 0 + (-p0) (p : EuclideanSpace ℝ (Fin 3)) from funext fun p ↦ by simp [p0]]
    exact isRegularValue_sphere_const_add_clm (n := 2) 0 (-p0) 0 fun p hp ↦
      ⟨!₂[1, 0, 0], by rw [sphere2_inner_basis]; simp [p0] at hp; simp [hp], by simp [p0]⟩
  have hr02 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
      (fun p : Sphere2 ↦ (0 : ℝ) - (p : EuclideanSpace ℝ (Fin 3)) 1) 0 := by
    rw [show (fun p : Sphere2 ↦ (0 : ℝ) - (p : EuclideanSpace ℝ (Fin 3)) 1) =
        fun p : Sphere2 ↦ 0 + (-p1) (p : EuclideanSpace ℝ (Fin 3)) from funext fun p ↦ by simp [p1]]
    exact isRegularValue_sphere_const_add_clm (n := 2) 0 (-p1) 0 fun p hp ↦
      ⟨!₂[0, 1, 0], by rw [sphere2_inner_basis]; simp [p1] at hp; simp [hp], by simp [p1]⟩
  have hr10 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
      (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0 - (0 : ℝ)) 0 := by
    rw [show (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0 - (0 : ℝ)) =
        fun p : Sphere2 ↦ 0 + p0 (p : EuclideanSpace ℝ (Fin 3)) from funext fun p ↦ by simp [p0]]
    exact isRegularValue_sphere_const_add_clm (n := 2) 0 p0 0 fun p hp ↦
      ⟨!₂[1, 0, 0], by rw [sphere2_inner_basis]; simp [p0] at hp; simp [hp], by simp [p0]⟩
  have hr12 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
      (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0 -
        (p : EuclideanSpace ℝ (Fin 3)) 1) 0 := by
    rw [show (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0 -
          (p : EuclideanSpace ℝ (Fin 3)) 1) =
        fun p : Sphere2 ↦ 0 + (p0 - p1) (p : EuclideanSpace ℝ (Fin 3)) from funext fun p ↦ by
          simp [p0, p1]]
    exact isRegularValue_sphere_const_add_clm (n := 2) 0 (p0 - p1) 0 fun p hp ↦
      ⟨!₂[-1, 1, 0],
        by rw [sphere2_inner_basis]; simp [p0, p1] at hp ⊢; linarith,
        by norm_num [p0, p1]⟩
  have hr20 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
      (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 1 - (0 : ℝ)) 0 := by
    rw [show (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 1 - (0 : ℝ)) =
        fun p : Sphere2 ↦ 0 + p1 (p : EuclideanSpace ℝ (Fin 3)) from funext fun p ↦ by simp [p1]]
    exact isRegularValue_sphere_const_add_clm (n := 2) 0 p1 0 fun p hp ↦
      ⟨!₂[0, 1, 0], by rw [sphere2_inner_basis]; simp [p1] at hp; simp [hp], by simp [p1]⟩
  have hr21 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
      (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 1 -
        (p : EuclideanSpace ℝ (Fin 3)) 0) 0 := by
    rw [show (fun p : Sphere2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 1 -
          (p : EuclideanSpace ℝ (Fin 3)) 0) =
        fun p : Sphere2 ↦ 0 + (p1 - p0) (p : EuclideanSpace ℝ (Fin 3)) from funext fun p ↦ by
          simp [p0, p1]]
    exact isRegularValue_sphere_const_add_clm (n := 2) 0 (p1 - p0) 0 fun p hp ↦
      ⟨!₂[-1, 1, 0],
        by rw [sphere2_inner_basis]; simp [p0, p1] at hp ⊢; linarith,
        by norm_num [p0, p1]⟩
  rcases fin7_cases_two i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases_two j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact (hij rfl).elim
  all_goals simp only [Fin.reduceEq, ↓reduceIte]
  all_goals first
    | exact hr01 | exact hr02 | exact hr10 | exact hr12 | exact hr20 | exact hr21
    | exact TauCeti.isRegularValue_of_notMem_range fun ⟨p, hp⟩ ↦ by
        dsimp only at hp
        have h0 := abs_le.1 (sphere2_coord_abs_le_one p 0)
        have h1 := abs_le.1 (sphere2_coord_abs_le_one p 1)
        linarith [h0.1, h0.2, h1.1, h1.2]

private lemma erratum2_mem_preimage_clm {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {p : Sphere2}
    (hL : L (p : EuclideanSpace ℝ (Fin 3)) = 0) :
    p ∈ (fun q : Sphere2 ↦ 0 + L (q : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0} := by
  change 0 + L (p : EuclideanSpace ℝ (Fin 3)) = 0
  rw [hL, add_zero]

private lemma erratum2_htan {m : ℕ} (i j : Fin m → Fin 7) (p : Sphere2)
    (hp : p ∈ (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r))) :
    Manifold.submanifoldTangentSubspace (𝓡 2)
      (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r)) p =
      ⨅ r, Manifold.submanifoldTangentSubspace (𝓡 2)
        (perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r)) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  rcases erratum2_iInter_cases i j with heq | hall | ⟨S', hS0, heq, hsame⟩ |
      ⟨heq, r₁, r₂, hne, h1, h2⟩
  · rw [heq] at hp; exact hp.elim
  · have huniv : (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0
        (i r) (j r)) = Set.univ :=
      Set.iInter_eq_univ.2 fun r ↦ by rw [hall r, perturbedCoincidenceLocus_self]
    rw [huniv, Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p)]
    symm; rw [iInf_eq_top]; intro r
    rw [hall r, perturbedCoincidenceLocus_self,
      Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p)]
  · have hSsub : Manifold.IsEmbeddedSubmanifold (𝓡 2) ∞ 1 S' := by
      rcases hS0 with rfl | rfl | rfl
      exacts [erratum2Set10_sub, erratum2Set20_sub, erratum2Set21_sub]
    have hpS : p ∈ S' := heq ▸ hp
    have ⟨r₀, hr₀⟩ : ∃ r₀, i r₀ ≠ j r₀ := by
      by_contra hnone; push Not at hnone
      have huniv : S' = Set.univ := heq.symm.trans
        (Set.iInter_eq_univ.2 fun r ↦ by rw [hnone r, perturbedCoincidenceLocus_self])
      have hfin1 := hSsub.finrank_submanifoldTangentSubspace (by simp) hpS
      rw [huniv, Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p),
        finrank_top] at hfin1
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 at hfin1
      rw [finrank_euclideanSpace_fin] at hfin1
      omega
    refine le_antisymm
      (le_iInf fun r ↦ Manifold.submanifoldTangentSubspace_mono (Set.iInter_subset _ r) p) ?_
    rw [heq]
    exact iInf_le_of_le r₀ (by rw [hsame r₀ hr₀])
  · have hp01 : p ∈ erratum2Set01 := heq ▸ hp
    have hp0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := hp01.1
    have hp1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := hp01.2
    rw [heq, submanifoldTangentSubspace_eq_bot_of_dim_zero erratum2Set01_sub hp01]
    symm; rw [eq_bot_iff]
    intro v hv
    let u : EuclideanSpace ℝ (Fin 3) :=
      mvfderiv (𝓡 2) ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) p v
    let L10 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
    let L20 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
    let L21 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := L20 - L10
    have hker_clm : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (hregL : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
          (fun q : Sphere2 ↦ 0 + L (q : EuclideanSpace ℝ (Fin 3))) 0)
        (hpL : p ∈ (fun q : Sphere2 ↦ 0 + L (q : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0})
        (hvL : v ∈ Manifold.submanifoldTangentSubspace (𝓡 2)
          ((fun q : Sphere2 ↦ 0 + L (q : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0}) p),
        L u = 0 := by
      intro L hregL hpL hvL
      rw [Manifold.submanifoldTangentSubspace_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
        (contMDiff_sphere_const_add_clm (n := 2) 0 L) BoundarylessManifold.isInteriorPoint
        hregL hpL, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_sphere_const_add_clm (n := 2) 0 L p v] at hvL
      change L u = 0 at hvL
      exact hvL
    have hpre10 : (fun q : Sphere2 ↦ 0 + L10 (q : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0} =
        erratum2Set10 := by ext q; simp [erratum2Set10, L10]
    have hpre20 : (fun q : Sphere2 ↦ 0 + L20 (q : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0} =
        erratum2Set20 := by ext q; simp [erratum2Set20, L20]
    have hpre21 : (fun q : Sphere2 ↦ 0 + L21 (q : EuclideanSpace ℝ (Fin 3))) ⁻¹' {0} =
        erratum2Set21 := by ext q; simp [erratum2Set21, L21, L10, L20]
    have hreg10 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
        (fun q : Sphere2 ↦ 0 + L10 (q : EuclideanSpace ℝ (Fin 3))) 0 :=
      isRegularValue_sphere_const_add_clm (n := 2) 0 L10 0 fun q hq ↦
        ⟨!₂[1, 0, 0], by rw [sphere2_inner_basis]; simp [L10] at hq; simp [hq], by simp [L10]⟩
    have hreg20 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
        (fun q : Sphere2 ↦ 0 + L20 (q : EuclideanSpace ℝ (Fin 3))) 0 :=
      isRegularValue_sphere_const_add_clm (n := 2) 0 L20 0 fun q hq ↦
        ⟨!₂[0, 1, 0], by rw [sphere2_inner_basis]; simp [L20] at hq; simp [hq], by simp [L20]⟩
    have hreg21 : TauCeti.IsRegularValue (𝓡 2) 𝓘(ℝ)
        (fun q : Sphere2 ↦ 0 + L21 (q : EuclideanSpace ℝ (Fin 3))) 0 :=
      isRegularValue_sphere_const_add_clm (n := 2) 0 L21 0 fun q hq ↦
        ⟨!₂[-1, 1, 0],
          by
            rw [sphere2_inner_basis]
            simp only [zero_add, L21, L10, L20, sub_apply, PiLp.proj_apply] at hq
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            linarith,
          by norm_num [L21, L10, L20]⟩
    have hpL10 : L10 (p : EuclideanSpace ℝ (Fin 3)) = 0 := by simp [L10, hp0]
    have hpL20 : L20 (p : EuclideanSpace ℝ (Fin 3)) = 0 := by simp [L20, hp1]
    have hpL21 : L21 (p : EuclideanSpace ℝ (Fin 3)) = 0 := by simp [L21, L10, L20, hp0, hp1]
    have h_mem10 : v ∈ Manifold.submanifoldTangentSubspace (𝓡 2) erratum2Set10 p →
        u 0 = 0 := fun hvS ↦
      hker_clm L10 hreg10 (erratum2_mem_preimage_clm hpL10) (hpre10.symm ▸ hvS)
    have h_mem20 : v ∈ Manifold.submanifoldTangentSubspace (𝓡 2) erratum2Set20 p →
        u 1 = 0 := fun hvS ↦
      hker_clm L20 hreg20 (erratum2_mem_preimage_clm hpL20) (hpre20.symm ▸ hvS)
    have h_mem21 : v ∈ Manifold.submanifoldTangentSubspace (𝓡 2) erratum2Set21 p →
        u 1 - u 0 = 0 := fun hvS ↦
      hker_clm L21 hreg21 (erratum2_mem_preimage_clm hpL21) (hpre21.symm ▸ hvS)
    have hv1 := (Submodule.mem_iInf _).1 hv r₁
    have hv2 := (Submodule.mem_iInf _).1 hv r₂
    have ⟨hu0, hu1⟩ : u 0 = 0 ∧ u 1 = 0 := by
      rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb
      · exact absurd (ha.trans hb.symm) hne
      · exact ⟨h_mem10 (ha ▸ hv1), h_mem20 (hb ▸ hv2)⟩
      · have h0 := h_mem10 (ha ▸ hv1)
        have hdiff := h_mem21 (hb ▸ hv2)
        exact ⟨h0, by linarith⟩
      · exact ⟨h_mem10 (hb ▸ hv2), h_mem20 (ha ▸ hv1)⟩
      · exact absurd (ha.trans hb.symm) hne
      · have h1' := h_mem20 (ha ▸ hv1)
        have hdiff := h_mem21 (hb ▸ hv2)
        exact ⟨by linarith, h1'⟩
      · have h0 := h_mem10 (hb ▸ hv2)
        have hdiff := h_mem21 (ha ▸ hv1)
        exact ⟨h0, by linarith⟩
      · have h1' := h_mem20 (hb ▸ hv2)
        have hdiff := h_mem21 (ha ▸ hv1)
        exact ⟨by linarith, h1'⟩
      · exact absurd (ha.trans hb.symm) hne
    let Lxy := ContinuousLinearMap.pi ![L10, L20]
    have hmd_coe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3)) p :=
      (contMDiff_coe_sphere (n := 2) (m := ∞) p).mdifferentiableAt (by simp)
    have hcomp : mvfderiv (𝓡 2) sphere2ProjXY p v = Lxy u := by
      change mvfderiv (𝓡 2) (Lxy ∘ ((↑) : Sphere2 → EuclideanSpace ℝ (Fin 3))) p v = Lxy u
      simpa only [u, Lxy.hasFDerivAt.fderiv] using
        TauCeti.mvfderiv_comp_apply_of_differentiableAt Lxy.differentiableAt hmd_coe v
    have hzero_mv : mvfderiv (𝓡 2) sphere2ProjXY p v = 0 := by
      rw [hcomp]
      ext k; rcases fin2_cases_two k with rfl | rfl <;> simp [Lxy, L10, L20, hu0, hu1]
    have hzero_mf : mfderiv (𝓡 2) 𝓘(ℝ, Fin 2 → ℝ) sphere2ProjXY p v = 0 := by
      rwa [← mvfderiv_apply_eq_mfderiv_apply]
    have hv01 : v ∈ Manifold.submanifoldTangentSubspace (𝓡 2) erratum2Set01 p := by
      rw [← erratum2Set01_eq_preimage,
        Manifold.submanifoldTangentSubspace_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
          contMDiff_sphere2ProjXY BoundarylessManifold.isInteriorPoint
          isRegularValue_sphere2ProjXY (erratum2Set01_eq_preimage.symm ▸ hp01)]
      exact hzero_mf
    rw [submanifoldTangentSubspace_eq_bot_of_dim_zero erratum2Set01_sub hp01] at hv01
    exact hv01

private lemma erratum2_hreg :
    IsOrderStrataRegular (𝓡 2) simplex2Idx₀ erratum2Filtration 0 := by
  rw [isOrderStrataRegular_iff, isCodimensionProper_iff]
  refine ⟨⟨fun ℓ hℓ S hS ↦ ?_, fun m hm S hS ↦ ?_⟩, erratum2_htr, fun m i j ↦ ?_,
    fun _ ↦ erratum2_htan⟩
  · simp only [finrank_euclideanSpace_fin] at hℓ hS
    rcases hS with ⟨i, j, hred, rfl⟩
    have hm_pos : 1 ≤ 2 - ℓ := by omega
    have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases hℓ_cases with rfl | rfl
    · rcases erratum2_iInter_cases i j with heq | hall | ⟨S', hS0, heq, hsame⟩ | ⟨heq, _⟩
      · exact heq ▸ Manifold.isEmbeddedSubmanifold_empty (𝓡 2) ∞ (by simp)
      · exact absurd (hall ⟨0, hm_pos⟩) (hred.2 ⟨0, hm_pos⟩).ne'
      · exfalso
        have h01 : (i ⟨0, by norm_num⟩).1 ≠ (i ⟨1, by norm_num⟩).1 := fun h ↦
          hred.1.injective.ne (by decide : (⟨0, by norm_num⟩ : Fin (2 - 0)) ≠ ⟨1, by norm_num⟩)
            (Fin.ext h)
        have hne0 : i ⟨0, by norm_num⟩ ≠ j ⟨0, by norm_num⟩ := (hred.2 ⟨0, by norm_num⟩).ne'
        have hne1 : i ⟨1, by norm_num⟩ ≠ j ⟨1, by norm_num⟩ := (hred.2 ⟨1, by norm_num⟩).ne'
        have h0' := hsame ⟨0, by norm_num⟩ hne0
        have h1' := hsame ⟨1, by norm_num⟩ hne1
        rw [← h0'] at hS0
        exact erratum2_locus_ne (hred.2 ⟨0, by norm_num⟩) (hred.2 ⟨1, by norm_num⟩)
          (fun h ↦ h01 (congrArg Fin.val h)) hS0 (h0'.trans h1'.symm)
      · rw [heq]; exact erratum2Set01_sub
    · rcases erratum2_iInter_cases i j with heq | hall | ⟨S', hS0, heq, _⟩ | ⟨heq, r₁, r₂, hne, _⟩
      · exact heq ▸ Manifold.isEmbeddedSubmanifold_empty (𝓡 2) ∞ (by simp)
      · exact absurd (hall ⟨0, hm_pos⟩) (hred.2 ⟨0, hm_pos⟩).ne'
      · rw [heq]
        rcases hS0 with rfl | rfl | rfl
        exacts [erratum2Set10_sub, erratum2Set20_sub, erratum2Set21_sub]
      · exfalso
        have hr1 : r₁ = r₂ := Fin.ext (by have := r₁.2; have := r₂.2; omega)
        exact hne (by subst hr1; rfl)
  · simp only [finrank_euclideanSpace_fin] at hm
    rcases hS with ⟨i, j, hred, rfl⟩
    by_cases hempty : ∃ r,
        perturbedCoincidenceLocus simplex2Idx₀ erratum2Filtration 0 (i r) (j r) = ∅
    · rcases hempty with ⟨r, hr⟩
      exact Set.eq_empty_of_subset_empty ((Set.iInter_subset _ r).trans_eq hr)
    · push Not at hempty
      exfalso
      have hlt3 : ∀ r : Fin m, (i r).1 < 3 := fun r ↦ by
        have h := (erratum2_locus_cases (i r) (j r) (hred.2 r).ne').resolve_left
          (hempty r).ne_empty
        rcases erratum2_lt3_of_locus_eq (hred.2 r) h with hu | hu <;> rw [hu] <;> norm_num
      have hm3 := hred.add_one_le_of_lt (by omega) hlt3
      omega
  · simp only [finrank_euclideanSpace_fin]
    rcases erratum2_iInter_cases i j with heq | hall | ⟨S', hS0, heq, _⟩ | ⟨heq, _⟩
    · exact ⟨0, by simp, heq ▸ Manifold.isEmbeddedSubmanifold_empty (𝓡 2) ∞ (by simp)⟩
    · rw [Set.iInter_eq_univ.2 fun r ↦ by rw [hall r, perturbedCoincidenceLocus_self]]
      exact ⟨2, le_rfl, by
        simpa only [finrank_euclideanSpace_fin] using Manifold.isEmbeddedSubmanifold_univ (𝓡 2) ∞⟩
    · rw [heq]; refine ⟨1, by norm_num, ?_⟩
      rcases hS0 with rfl | rfl | rfl
      exacts [erratum2Set10_sub, erratum2Set20_sub, erratum2Set21_sub]
    · rw [heq]; exact ⟨0, by simp, erratum2Set01_sub⟩

/-- **Refinement 2 counterexample (`\label{lem:Zboundary}`, `theory.tex:1236-1254`):**
`erratum2Filtration` on `(simplex2Complex, S²)` at `a = 0` satisfies smoothness, face
monotonicity, `0 ∈ perturbationCone 7`, and full `IsOrderStrataRegular (𝓡 2)` (including
`IsCodimensionProper`, graph transversality, arbitrary-intersection submanifolds, and tangent-space
intersections), yet for the strict partial (non-weak) order `erratum2Prec₀`,
`closure (orderLocus ... erratum2Prec₀) \ orderLocus ... erratum2Prec₀ = ∅` while
`erratum2NorthPole ∈ ⋃ prec ∈ boundaryOrders simplex2Complex erratum2Prec₀, orderLocus ... prec`. -/
theorem erratum2_counterexample :
    IsSmoothFiltration (𝓡 2) simplex2Complex erratum2Filtration ∧
    (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      simplex2Complex.IsFaceMonotone (fun σ ↦ erratum2Filtration σ p)) ∧
    (0 : Fin 7 → ℝ) ∈ perturbationCone 7 ∧
    IsOrderStrataRegular (𝓡 2) simplex2Idx₀ erratum2Filtration 0 ∧
    IsStrictOrder (TauCeti.SetLike.Face simplex2Complex) erratum2Prec₀ ∧
    ¬ IsStrictWeakOrder (TauCeti.SetLike.Face simplex2Complex) erratum2Prec₀ ∧
    erratum2Prec₁ ∈ boundaryOrders simplex2Complex erratum2Prec₀ ∧
    erratum2NorthPole ∈ (⋃ prec ∈ boundaryOrders simplex2Complex erratum2Prec₀,
      orderLocus simplex2Idx₀ erratum2Filtration 0 prec) ∧
    closure (orderLocus simplex2Idx₀ erratum2Filtration 0 erratum2Prec₀) \
      orderLocus simplex2Idx₀ erratum2Filtration 0 erratum2Prec₀ = ∅ := by
  have hstrict : IsStrictOrder (TauCeti.SetLike.Face simplex2Complex) erratum2Prec₀ :=
    { irrefl := fun σ h ↦ by
        simp only [erratum2Prec₀, Fin.ext_iff, Fin.lt_def, Fin.val_zero, Fin.val_one] at h
        omega
      trans := fun σ τ ρ h1 h2 ↦ by
        simp only [erratum2Prec₀, Fin.ext_iff, Fin.lt_def, Fin.val_zero, Fin.val_one] at h1 h2 ⊢
        omega }
  have hnotweak : ¬ IsStrictWeakOrder (TauCeti.SetLike.Face simplex2Complex) erratum2Prec₀ := by
    intro hw
    have h02 : ¬ erratum2Prec₀ (simplex2Idx₀.symm 0) (simplex2Idx₀.symm 2) ∧
        ¬ erratum2Prec₀ (simplex2Idx₀.symm 2) (simplex2Idx₀.symm 0) := by
      simp [erratum2Prec₀, Fin.ext_iff, Fin.lt_def]
    have h21 : ¬ erratum2Prec₀ (simplex2Idx₀.symm 2) (simplex2Idx₀.symm 1) ∧
        ¬ erratum2Prec₀ (simplex2Idx₀.symm 1) (simplex2Idx₀.symm 2) := by
      simp [erratum2Prec₀, Fin.ext_iff, Fin.lt_def]
    have h01 := (hw.incomp_trans _ _ _ h02 h21).1
    exact h01 (Or.inl ⟨by simp, by simp⟩)
  have herr2_np : ∀ σ : TauCeti.SetLike.Face simplex2Complex,
      erratum2Filtration σ.1 erratum2NorthPole =
        if (simplex2Idx₀ σ).1 < 3 then 0 else ((simplex2Idx₀ σ).1 : ℝ) + 7 := by
    intro σ
    have h := erratum2_np_val (simplex2Idx₀ σ)
    rwa [perturbedFiltration_face_apply, Pi.zero_apply, add_zero, Equiv.symm_apply_apply] at h
  have hmem_bdry : erratum2Prec₁ ∈ boundaryOrders simplex2Complex erratum2Prec₀ := by
    rw [mem_boundaryOrders_iff]
    refine ⟨(isStrictWeakOrder_simplexOrder simplex2Complex _).toIsStrictOrder, ?_, ?_, ?_⟩
    · intro σ τ _ h0
      simp only [erratum2Prec₀, erratum2Prec₁, simplexOrder_iff, herr2_np, Fin.ext_iff,
        Fin.lt_def, Fin.val_zero, Fin.val_one] at h0 ⊢
      rcases h0 with ⟨ha, hb⟩ | ⟨hab, hb⟩
      · right; simp [ha, hb]
      · left
        have hnt : ¬ (simplex2Idx₀ τ).1 < 3 := by omega
        by_cases hns : (simplex2Idx₀ σ).1 < 3
        · simp only [hnt, hns, ↓reduceIte]
          exact_mod_cast (by omega : 0 < (simplex2Idx₀ τ).1 + 7)
        · simp only [hnt, hns, ↓reduceIte]
          exact_mod_cast (by omega : (simplex2Idx₀ σ).1 + 7 < (simplex2Idx₀ τ).1 + 7)
    · intro σ τ h1 h2
      simp only [erratum2Prec₀, erratum2Prec₁, simplexOrder_iff, herr2_np, Fin.ext_iff,
        Fin.lt_def, Fin.val_zero, Fin.val_one, not_or, not_and, not_lt] at h1 h2 ⊢
      have ha3 : (simplex2Idx₀ σ).1 < 3 ∧ (simplex2Idx₀ τ).1 < 3 ∨
          simplex2Idx₀ σ = simplex2Idx₀ τ := by omega
      rcases ha3 with ⟨hsa, htb⟩ | heq
      · simp [hsa, htb]
      · simp [heq]
    · intro hEq
      have h01 := congrFun (congrFun hEq (simplex2Idx₀.symm 0)) (simplex2Idx₀.symm 1)
      simp only [erratum2Prec₀, erratum2Prec₁, simplexOrder_iff, simplex2Idx₀_symm_zero,
        simplex2Idx₀_symm_one, erratum2_0, erratum2_1, erratum2NorthPole_coord,
        Equiv.apply_symm_apply] at h01
      norm_num at h01
  have hnp_mem_bdry : erratum2NorthPole ∈ ⋃ prec ∈ boundaryOrders simplex2Complex erratum2Prec₀,
      orderLocus simplex2Idx₀ erratum2Filtration 0 prec :=
    mem_biUnion hmem_bdry <| by
      rw [mem_orderLocus_iff]
      ext σ τ
      simp only [erratum2Prec₁, simplexOrder_iff, perturbedFiltration_face_apply, Pi.zero_apply,
        add_zero]
  have hlocus0_empty : orderLocus simplex2Idx₀ erratum2Filtration 0 erratum2Prec₀ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_orderLocus_iff] at hp
    have h01 := congrFun (congrFun hp (simplex2Idx₀.symm 0)) (simplex2Idx₀.symm 1)
    have h02 := congrFun (congrFun hp (simplex2Idx₀.symm 0)) (simplex2Idx₀.symm 2)
    have h20 := congrFun (congrFun hp (simplex2Idx₀.symm 2)) (simplex2Idx₀.symm 0)
    have h12 := congrFun (congrFun hp (simplex2Idx₀.symm 1)) (simplex2Idx₀.symm 2)
    have h21 := congrFun (congrFun hp (simplex2Idx₀.symm 2)) (simplex2Idx₀.symm 1)
    simp only [erratum2Prec₀, simplexOrder_iff, perturbedFiltration_symm_apply, Pi.zero_apply,
      add_zero, Equiv.apply_symm_apply] at h01 h02 h20 h12 h21
    simp only [simplex2Idx₀_symm_zero, simplex2Idx₀_symm_one, simplex2Idx₀_symm_two,
      erratum2_0, erratum2_1, erratum2_2] at h01 h02 h20 h12 h21
    have hlt0 : 0 < (p : EuclideanSpace ℝ (Fin 3)) 0 := by rw [h01]; simp
    have h02' : ¬ (0 : ℝ) < (p : EuclideanSpace ℝ (Fin 3)) 1 := by rw [h02]; decide
    have h20' : ¬ (p : EuclideanSpace ℝ (Fin 3)) 1 < 0 := by rw [h20]; decide
    have h12' : ¬ (p : EuclideanSpace ℝ (Fin 3)) 0 < (p : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [h12]; decide
    have h21' : ¬ (p : EuclideanSpace ℝ (Fin 3)) 1 < (p : EuclideanSpace ℝ (Fin 3)) 0 := by
      rw [h21]; decide
    linarith
  have hsdiff : closure (orderLocus simplex2Idx₀ erratum2Filtration 0 erratum2Prec₀) \
      orderLocus simplex2Idx₀ erratum2Filtration 0 erratum2Prec₀ = ∅ := by
    rw [hlocus0_empty, closure_empty, Set.empty_sdiff]
  exact ⟨erratum2_hsmooth, erratum2_hmono, fun _ _ _ ↦ le_rfl, erratum2_hreg, hstrict, hnotweak,
    hmem_bdry, hnp_mem_bdry, hsdiff⟩

end Papers.arxiv_2210_05124

end
