module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2210_05124.Defs
public import Papers.arxiv_2210_05124.GenericStratification
public import Papers.arxiv_2210_05124.OrderStrata
public import Papers.arxiv_2210_05124.ReducedIntersections
public import Papers.arxiv_2210_05124.SimplexPairing
public import Papers.arxiv_2210_05124.SubmanifoldTransversality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Papers.arxiv_2210_05124.LocalFlattening
import Papers.arxiv_2210_05124.PrefixHomology
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Concrete `S¹` Stratification Witness and Shared Sphere Regularity Helpers

Non-vacuity witness on `B = Circle` for `thm_stratified` and
`stratification_of_isOrderStrataRegular`, together with shared sphere linear-functional regularity
lemmas and canonical `witnessComplex` / `simplex2Complex` indexings used by
`StratificationErrata`, proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_05124.witnessComplex`,
  `Papers.arxiv_2210_05124.witnessIdx₀`,
  `Papers.arxiv_2210_05124.isFaceCompatibleOrder_witnessIdx₀`,
  `Papers.arxiv_2210_05124.simplex2Complex`,
  `Papers.arxiv_2210_05124.simplex2Idx₀`,
  `Papers.arxiv_2210_05124.isFaceCompatibleOrder_simplex2Idx₀`.
- `Papers.arxiv_2210_05124.witnessFiltration`,
  `Papers.arxiv_2210_05124.witnessA`,
  `Papers.arxiv_2210_05124.isOrderStrataRegular_witness`,
  `Papers.arxiv_2210_05124.submanifoldTangentSubspace_eq_bot_of_dim_zero`,
  `Papers.arxiv_2210_05124.exists_circle_stratification_witness`.

## Source correspondence (`theory.tex`)
- Theorem 4.15 (lines 640–645): `exists_circle_stratification_witness`.

## Formalization notes
Explicit counterexamples for boundary codimension refinements 1A,
1B, and 2 appear in `StratificationErrata`, `StratificationErrataTwo`,
and `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_05124

open CategoryTheory Filter Function Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 0. Shared Sphere Linear-Functional Regularity and Simplicial Indexings -/

section SharedHelpers

/-- Smoothness of `z ↦ c + L (z : ℂ)` on `Circle`. -/
theorem contMDiff_circle_const_add_clm (c : ℝ) (L : ℂ →L[ℝ] ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z : Circle ↦ c + L (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ)) :=
    contMDiff_coe_sphere
  exact contMDiff_const.add (L.contDiff.contMDiff.comp hcoe)

/-- Regular-point criterion for `z ↦ c + L (z : ℂ)` on `Circle`. -/
theorem isRegularPoint_circle_const_add_clm (c : ℝ) (L : ℂ →L[ℝ] ℝ) (z : Circle)
    (hL : L (Complex.I * (z : ℂ)) ≠ 0) :
    TauCeti.IsRegularPoint (𝓡 1) 𝓘(ℝ) (fun w : Circle ↦ c + L (w : ℂ)) z := by
  let t : ℝ := Complex.arg (z : ℂ)
  have hexp : Circle.exp t = z := by
    apply Subtype.ext
    have hnorm : ‖(z : ℂ)‖ = 1 := z.norm_coe
    have hmul := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hnorm, Complex.ofReal_one, one_mul] at hmul
    simp [t]
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun w : Circle ↦ c + L (w : ℂ)) :=
    contMDiff_circle_const_add_clm c L
  have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ) (fun w : Circle ↦ c + L (w : ℂ)) (Circle.exp t) :=
    (hg (Circle.exp t)).mdifferentiableAt (by simp)
  have hspan := TauCeti.toSpanSingleton_deriv_comp_circleExp (f := fun w : Circle ↦ c + L (w : ℂ))
    (t := t) hmd
  have hd_cexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simpa using HasDerivAt.cexp
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const Complex.I)
  have hd_L : HasDerivAt (fun s : ℝ ↦ c + L (Complex.exp (s * Complex.I)))
      (L (Complex.exp (t * Complex.I) * Complex.I)) t :=
    (L.hasFDerivAt.comp_hasDerivAt t hd_cexp).const_add c
  have hderiv : deriv ((fun w : Circle ↦ c + L (w : ℂ)) ∘ Circle.exp) t =
      L (Complex.I * (z : ℂ)) := by
    have hfun : ((fun w : Circle ↦ c + L (w : ℂ)) ∘ Circle.exp) =
        fun s : ℝ ↦ c + L (Complex.exp (s * Complex.I)) := rfl
    rw [hfun, hd_L.deriv]
    have hcexp : Complex.exp (t * Complex.I) = (z : ℂ) := by
      simpa [Circle.coe_exp] using congrArg Subtype.val hexp
    rw [hcexp, mul_comm]
  rw [TauCeti.isRegularPoint_iff_mvfderiv_ne_zero]
  intro hzero
  have hz0 : mfderiv (𝓡 1) 𝓘(ℝ) (fun w : Circle ↦ c + L (w : ℂ)) (Circle.exp t) = 0 := by
    rw [hexp]
    exact TauCeti.mvfderiv_eq_zero_iff.1 hzero
  have hval := DFunLike.congr_fun hspan (1 : ℝ)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hval
  rw [hz0] at hval
  simp only [ContinuousLinearMap.zero_comp] at hval
  rw [hderiv] at hval
  exact hL hval

/-- Regular-value criterion for `z ↦ c + L (z : ℂ)` on `Circle`. -/
theorem isRegularValue_circle_const_add_clm (c : ℝ) (L : ℂ →L[ℝ] ℝ) (y : ℝ)
    (h : ∀ z : Circle, c + L (z : ℂ) = y → L (Complex.I * (z : ℂ)) ≠ 0) :
    TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ) (fun w : Circle ↦ c + L (w : ℂ)) y := by
  rw [TauCeti.isRegularValue_iff]
  intro z hz
  exact isRegularPoint_circle_const_add_clm c L z (h z hz)

/-- Smoothness of `p ↦ c + L (p : E)` on a unit sphere `Metric.sphere (0 : E) 1`. -/
theorem contMDiff_sphere_const_add_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (c : ℝ) (L : E →L[ℝ] ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun p : Metric.sphere (0 : E) 1 ↦ c + L (p : E)) := by
  have hcoe : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : Metric.sphere (0 : E) 1 → E) :=
    contMDiff_coe_sphere
  exact contMDiff_const.add (L.contDiff.contMDiff.comp hcoe)

/-- Differential of `p ↦ c + L (p : E)` on a unit sphere `Metric.sphere (0 : E) 1`. -/
theorem mvfderiv_sphere_const_add_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (c : ℝ) (L : E →L[ℝ] ℝ) (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ c + L (q : E)) p v =
      L (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v) := by
  have hφ : HasFDerivAt (fun x : E ↦ c + L x) L (p : E) := L.hasFDerivAt.const_add c
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : Metric.sphere (0 : E) 1 → E) p :=
    (contMDiff_coe_sphere (n := n) (m := ∞) p).mdifferentiableAt (by simp)
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt hφ.differentiableAt hcoe v
  simpa only [Function.comp_def, hφ.fderiv] using hcomp

/-- Regular-point criterion for `p ↦ c + L (p : E)` on a unit sphere. -/
theorem isRegularPoint_sphere_const_add_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (c : ℝ) (L : E →L[ℝ] ℝ) (p : Metric.sphere (0 : E) 1) (w : E)
    (hw_orth : inner ℝ (p : E) w = 0) (hw_ne : L w ≠ 0) :
    TauCeti.IsRegularPoint (𝓡 n) 𝓘(ℝ) (fun q : Metric.sphere (0 : E) 1 ↦ c + L (q : E)) p := by
  rw [TauCeti.isRegularPoint_iff_mvfderiv_ne_zero]
  have hw_mem : w ∈ (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p).range := by
    rw [range_mvfderiv_subtypeVal p, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hw_orth
  rcases hw_mem with ⟨v, hv⟩
  change mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p v = w at hv
  intro hzero
  have hval := DFunLike.congr_fun hzero v
  rw [zero_apply, mvfderiv_sphere_const_add_clm, hv] at hval
  exact hw_ne hval

/-- Regular-value criterion for `p ↦ c + L (p : E)` on a unit sphere. -/
theorem isRegularValue_sphere_const_add_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (c : ℝ) (L : E →L[ℝ] ℝ) (y : ℝ)
    (h : ∀ p : Metric.sphere (0 : E) 1, c + L (p : E) = y →
      ∃ w : E, inner ℝ (p : E) w = 0 ∧ L w ≠ 0) :
    TauCeti.IsRegularValue (𝓡 n) 𝓘(ℝ) (fun q : Metric.sphere (0 : E) 1 ↦ c + L (q : E)) y := by
  rw [TauCeti.isRegularValue_iff]
  intro p hp
  obtain ⟨w, hw_orth, hw_ne⟩ := h p hp
  exact isRegularPoint_sphere_const_add_clm c L p w hw_orth hw_ne

/-- Unit-norm identity `(z.re)^2 + (z.im)^2 = 1` on `Circle`. -/
theorem circle_re_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h : Complex.normSq (z : ℂ) = 1 := z.normSq_coe
  rw [Complex.normSq_apply, ← sq, ← sq] at h
  exact h

/-- Bound `|(z : ℂ).re| ≤ 1` on `Circle`. -/
theorem circle_abs_re_le_one (z : Circle) : |(z : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm (z : ℂ)).trans_eq z.norm_coe

/-- Bound `|(z : ℂ).im| ≤ 1` on `Circle`. -/
theorem circle_abs_im_le_one (z : Circle) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm (z : ℂ)).trans_eq z.norm_coe

/-- A `0`-dimensional embedded submanifold has `⊥` intrinsic tangent subspace. -/
theorem submanifoldTangentSubspace_eq_bot_of_dim_zero {E H B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace B] [ChartedSpace H B]
    [IsManifold I ∞ B] {S : Set B} (hS : Manifold.IsEmbeddedSubmanifold I ∞ 0 S) {p : B}
    (hp : p ∈ S) :
    Manifold.submanifoldTangentSubspace I S p = ⊥ :=
  Submodule.finrank_eq_zero.1 (hS.finrank_submanifoldTangentSubspace (by simp) hp)

private theorem m_le_head_of_isMReducedTuple {N m : ℕ} (hm : 1 ≤ m) {i j : Fin m → Fin N}
    (hred : IsMReducedTuple i j) : m ≤ (i (Fin.mk 0 hm)).1 := by
  let _ : NeZero m := ⟨by omega⟩
  have hlt : ∀ r : Fin m, (i r).1 < (i (Fin.mk 0 hm)).1 + 1 :=
    fun r ↦ Nat.lt_succ_of_le (hred.1.antitone (Fin.zero_le r))
  have h := hred.add_one_le_of_lt hm hlt
  omega

/-- Canonical 1-simplex complex `simplex {0, 1}` on `Fin 2`. -/
def witnessComplex : PreAbstractSimplicialComplex (Fin 2) :=
  PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 2))

/-- Unfolding definition of `witnessComplex`. -/
theorem witnessComplex_def :
    witnessComplex = PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 2)) := by rfl

private def witnessOfFin : Fin 3 → TauCeti.SetLike.Face witnessComplex
  | 0 => ⟨{0}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩⟩
  | 1 => ⟨{1}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨1, by decide⟩, by decide⟩⟩
  | 2 => ⟨{0, 1}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩⟩

/-- Face-compatible indexing `Face witnessComplex ≃ Fin 3` (`0 ↦ {0}, 1 ↦ {1}, 2 ↦ {0, 1}`). -/
def witnessIdx₀ : TauCeti.SetLike.Face witnessComplex ≃ Fin 3 where
  toFun σ := if σ.1 = {0} then 0 else if σ.1 = {1} then 1 else 2
  invFun := witnessOfFin
  left_inv := by
    rintro ⟨σ, hσ⟩
    rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
    apply Subtype.ext
    have h : ∀ s : Finset (Fin 2), s.Nonempty → s ⊆ ({0, 1} : Finset (Fin 2)) →
        (witnessOfFin (if s = {0} then 0 else if s = {1} then 1 else 2)).1 = s := by decide
    exact h σ hσ.1 hσ.2
  right_inv := fun k ↦ by fin_cases k <;> rfl

@[simp] theorem witnessIdx₀_symm_zero :
    (witnessIdx₀.symm 0).1 = ({0} : Finset (Fin 2)) := by rfl
@[simp] theorem witnessIdx₀_symm_one :
    (witnessIdx₀.symm 1).1 = ({1} : Finset (Fin 2)) := by rfl
@[simp] theorem witnessIdx₀_symm_two :
    (witnessIdx₀.symm 2).1 = ({0, 1} : Finset (Fin 2)) := by rfl

/-- `witnessIdx₀` is face-compatible on `witnessComplex`. -/
theorem isFaceCompatibleOrder_witnessIdx₀ :
    IsFaceCompatibleOrder witnessComplex witnessIdx₀ := by
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ hss
  rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ hτ
  have h : ∀ s t : Finset (Fin 2), s.Nonempty → s ⊆ ({0, 1} : Finset (Fin 2)) →
      t.Nonempty → t ⊆ ({0, 1} : Finset (Fin 2)) → s ⊂ t →
      (if s = {0} then (0 : Fin 3) else if s = {1} then 1 else 2) <
        (if t = {0} then 0 else if t = {1} then 1 else 2) := by decide
  exact h σ τ hσ.1 hσ.2 hτ.1 hτ.2 hss

/-- Canonical 2-simplex complex `simplex {0, 1, 2}` on `Fin 3`. -/
def simplex2Complex : PreAbstractSimplicialComplex (Fin 3) :=
  PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 3))

/-- Unfolding definition of `simplex2Complex`. -/
theorem simplex2Complex_def :
    simplex2Complex = PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 3)) := by rfl

private def simplex2ToFinVal (s : Finset (Fin 3)) : Fin 7 :=
  if s = {0} then 0 else if s = {1} then 1 else if s = {2} then 2
  else if s = {0, 1} then 3 else if s = {0, 2} then 4 else if s = {1, 2} then 5 else 6

private def simplex2OfFin : Fin 7 → TauCeti.SetLike.Face simplex2Complex
  | 0 => ⟨{0}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩⟩
  | 1 => ⟨{1}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨1, by decide⟩, by decide⟩⟩
  | 2 => ⟨{2}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨2, by decide⟩, by decide⟩⟩
  | 3 => ⟨{0, 1}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩⟩
  | 4 => ⟨{0, 2}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩⟩
  | 5 => ⟨{1, 2}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨1, by decide⟩, by decide⟩⟩
  | 6 => ⟨{0, 1, 2}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩⟩

/-- Face-compatible indexing `Face simplex2Complex ≃ Fin 7` ordering vertices before edges and the
2-simplex. -/
def simplex2Idx₀ : TauCeti.SetLike.Face simplex2Complex ≃ Fin 7 where
  toFun σ := simplex2ToFinVal σ.1
  invFun := simplex2OfFin
  left_inv := by
    rintro ⟨σ, hσ⟩
    rw [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
    apply Subtype.ext
    have h : ∀ s : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
        (simplex2OfFin (simplex2ToFinVal s)).1 = s := by decide
    exact h σ hσ.1 hσ.2
  right_inv := fun k ↦ by fin_cases k <;> rfl

@[simp] theorem simplex2Idx₀_symm_zero :
    (simplex2Idx₀.symm 0).1 = ({0} : Finset (Fin 3)) := by rfl
@[simp] theorem simplex2Idx₀_symm_one :
    (simplex2Idx₀.symm 1).1 = ({1} : Finset (Fin 3)) := by rfl
@[simp] theorem simplex2Idx₀_symm_two :
    (simplex2Idx₀.symm 2).1 = ({2} : Finset (Fin 3)) := by rfl
@[simp] theorem simplex2Idx₀_symm_three :
    (simplex2Idx₀.symm 3).1 = ({0, 1} : Finset (Fin 3)) := by rfl
@[simp] theorem simplex2Idx₀_symm_four :
    (simplex2Idx₀.symm 4).1 = ({0, 2} : Finset (Fin 3)) := by rfl
@[simp] theorem simplex2Idx₀_symm_five :
    (simplex2Idx₀.symm 5).1 = ({1, 2} : Finset (Fin 3)) := by rfl
@[simp] theorem simplex2Idx₀_symm_six :
    (simplex2Idx₀.symm 6).1 = ({0, 1, 2} : Finset (Fin 3)) := by rfl

/-- `simplex2Idx₀` is face-compatible on `simplex2Complex`. -/
theorem isFaceCompatibleOrder_simplex2Idx₀ :
    IsFaceCompatibleOrder simplex2Complex simplex2Idx₀ := by
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ hss
  rw [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ hτ
  have h : ∀ s t : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
      t.Nonempty → t ⊆ ({0, 1, 2} : Finset (Fin 3)) → s ⊂ t →
      simplex2ToFinVal s < simplex2ToFinVal t := by decide
  exact h σ τ hσ.1 hσ.2 hτ.1 hτ.2 hss

end SharedHelpers

/-! ### 1. Non-Vacuity Witness for `thm_stratified` on `Circle` -/

section CircleWitness

/-- Smooth fibered filtration on `witnessComplex` over `Circle`: `{0} ↦ 0`, `{1} ↦ z.1.im`,
`{0, 1} ↦ 3`. -/
def witnessFiltration (σ : Finset (Fin 2)) (z : Circle) : ℝ :=
  if σ = {0} then 0 else if σ = {1} then (z : ℂ).im else if σ = {0, 1} then 3 else 0

/-- Unfolding definition of `witnessFiltration`. -/
theorem witnessFiltration_def (σ : Finset (Fin 2)) (z : Circle) :
    witnessFiltration σ z =
      if σ = {0} then 0 else if σ = {1} then (z : ℂ).im else if σ = {0, 1} then 3 else 0 := by
  rfl

@[simp] theorem witnessFiltration_zero (z : Circle) : witnessFiltration {0} z = 0 := by
  rw [witnessFiltration_def, ite_eq_left rfl]

@[simp] theorem witnessFiltration_one (z : Circle) : witnessFiltration {1} z = (z : ℂ).im := by
  rw [witnessFiltration_def, ite_eq_right (by decide), ite_eq_left rfl]

@[simp] theorem witnessFiltration_zero_one (z : Circle) : witnessFiltration {0, 1} z = 3 := by
  rw [witnessFiltration_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

/-- Perturbation vector `witnessA = ![0, 1 / 2, 2] ∈ perturbationCone 3`. -/
noncomputable def witnessA : Fin 3 → ℝ := ![0, 1 / 2, 2]

/-- Unfolding definition of `witnessA`. -/
theorem witnessA_def : witnessA = ![0, 1 / 2, 2] := by rfl

@[simp] theorem witnessA_zero : witnessA 0 = 0 := by rw [witnessA_def]; rfl
@[simp] theorem witnessA_one : witnessA 1 = 1 / 2 := by rw [witnessA_def]; rfl
@[simp] theorem witnessA_two : witnessA 2 = 2 := by rw [witnessA_def]; rfl

/-- `witnessA` lies in `perturbationCone 3`. -/
theorem witnessA_mem_perturbationCone : witnessA ∈ perturbationCone 3 := by
  rw [mem_perturbationCone_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all ; norm_num

/-- `witnessFiltration` is smooth (`C^∞`) on `(Circle, 𝓡 1)`. -/
theorem isSmoothFiltration_witnessFiltration :
    IsSmoothFiltration (𝓡 1) witnessComplex witnessFiltration := by
  intro σ hσ
  rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
  have hcases : ∀ s : Finset (Fin 2), s.Nonempty → s ⊆ ({0, 1} : Finset (Fin 2)) →
      s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
  rcases hcases σ hσ.1 hσ.2 with rfl | rfl | rfl
  · simp only [witnessFiltration_zero]; exact contMDiff_const
  · simp only [witnessFiltration_one]
    simpa only [zero_add, Complex.imCLM_apply] using
      contMDiff_circle_const_add_clm 0 Complex.imCLM
  · simp only [witnessFiltration_zero_one]; exact contMDiff_const

/-- `witnessFiltration · z` is face-monotone on `witnessComplex` for every `z : Circle`. -/
theorem isFaceMonotone_witnessFiltration (z : Circle) :
    witnessComplex.IsFaceMonotone (fun σ ↦ witnessFiltration σ z) := by
  rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
  intro σ τ hσ hτ hτσ
  rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
  have hle : (z : ℂ).im ≤ 3 := by linarith [(abs_le.1 (circle_abs_im_le_one z)).2]
  have hcases : ∀ s t : Finset (Fin 2), s.Nonempty → s ⊆ ({0, 1} : Finset (Fin 2)) →
      t.Nonempty → t ⊆ s → (s = {0} ∧ t = {0}) ∨ (s = {1} ∧ t = {1}) ∨
        (s = {0, 1} ∧ (t = {0} ∨ t = {1} ∨ t = {0, 1})) := by decide
  rcases hcases σ τ hσ.1 hσ.2 hτ hτσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  all_goals simp [hle]

private lemma isRegularValue_circle_im_shift (c s : ℝ) (hs : s = 1 ∨ s = -1) (hc : |c| < 1) :
    TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ) (fun z : Circle ↦ c + s * (z : ℂ).im) 0 := by
  have h := isRegularValue_circle_const_add_clm c (s • Complex.imCLM) 0 fun p hp ↦ by
    simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul, Complex.I_mul_im] at hp ⊢
    intro hre
    have hsq := circle_re_im_sq p
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hre2 : (p : ℂ).re ^ 2 = 0 := by
      calc (p : ℂ).re ^ 2 = s ^ 2 * (p : ℂ).re ^ 2 := by rw [hs2, one_mul]
        _ = (s * (p : ℂ).re) ^ 2 := by ring
        _ = 0 := by rw [hre]; ring
    have him2 : (p : ℂ).im ^ 2 = c ^ 2 := by
      have him : s * (p : ℂ).im = -c := by linarith
      calc (p : ℂ).im ^ 2 = s ^ 2 * (p : ℂ).im ^ 2 := by rw [hs2, one_mul]
        _ = (s * (p : ℂ).im) ^ 2 := by ring
        _ = (-c) ^ 2 := by rw [him]
        _ = c ^ 2 := by ring
    rw [hre2, him2] at hsq
    nlinarith [abs_lt.1 hc]
  simpa only [smul_apply, Complex.imCLM_apply, smul_eq_mul] using h

private lemma witness_locus_eq_empty_of_two {u v : Fin 3} (hne : u ≠ v) (h2 : u = 2 ∨ v = 2) :
    perturbedCoincidenceLocus witnessIdx₀ witnessFiltration witnessA u v = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_perturbedCoincidenceLocus_iff, perturbedFiltration_symm_apply,
    perturbedFiltration_symm_apply] at hp
  have him : -1 ≤ (p : ℂ).im ∧ (p : ℂ).im ≤ 1 := abs_le.1 (circle_abs_im_le_one p)
  fin_cases u <;> fin_cases v <;> simp at hne h2 hp <;> linarith

private def witnessZeroSet : Set Circle := {z : Circle | (z : ℂ).im = -1 / 2}

private lemma fin3_cases (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega

private lemma witness_locus_ne_two {u v : Fin 3} (hne : u ≠ v) (hu : u ≠ 2) (hv : v ≠ 2) :
    perturbedCoincidenceLocus witnessIdx₀ witnessFiltration witnessA u v = witnessZeroSet := by
  ext z
  rw [mem_perturbedCoincidenceLocus_iff, perturbedFiltration_symm_apply,
    perturbedFiltration_symm_apply]
  rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl
  all_goals try exact (hne rfl).elim
  all_goals try exact (hu rfl).elim
  all_goals try exact (hv rfl).elim
  · rw [witnessIdx₀_symm_zero, witnessIdx₀_symm_one, witnessFiltration_zero,
      witnessFiltration_one, witnessA_zero, witnessA_one]
    exact ⟨fun h ↦ by change (z : ℂ).im = -1 / 2; linarith,
      fun h ↦ by change (z : ℂ).im = -1 / 2 at h; linarith⟩
  · rw [witnessIdx₀_symm_one, witnessIdx₀_symm_zero, witnessFiltration_zero,
      witnessFiltration_one, witnessA_zero, witnessA_one]
    exact ⟨fun h ↦ by change (z : ℂ).im = -1 / 2; linarith,
      fun h ↦ by change (z : ℂ).im = -1 / 2 at h; linarith⟩

private lemma isEmbeddedSubmanifold_witnessZeroSet :
    Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0 witnessZeroSet := by
  have hpre : (fun z : Circle ↦ 1 / 2 + 1 * (z : ℂ).im) ⁻¹' {0} = witnessZeroSet := by
    ext z; simp only [mem_preimage, mem_singleton_iff, witnessZeroSet, one_mul, mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z : Circle ↦ 1 / 2 + 1 * (z : ℂ).im) := by
    simpa only [one_mul, Complex.imCLM_apply] using
      contMDiff_circle_const_add_clm (1 / 2) Complex.imCLM
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    hs BoundarylessManifold.isInteriorPoint
    (isRegularValue_circle_im_shift (1 / 2) 1 (Or.inl rfl) (by norm_num))
    (by simp : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
  rwa [hpre, finrank_euclideanSpace_fin, Module.finrank_self] at hsub

private lemma witness_iInter_cases {m : ℕ} (i j : Fin m → Fin 3) :
    (⋂ r, perturbedCoincidenceLocus witnessIdx₀ witnessFiltration witnessA (i r) (j r)) = ∅ ∨
    (∀ r, i r = j r) ∨
    ((⋂ r, perturbedCoincidenceLocus witnessIdx₀ witnessFiltration witnessA (i r) (j r)) =
        witnessZeroSet ∧
      ∃ r₀, perturbedCoincidenceLocus witnessIdx₀ witnessFiltration witnessA (i r₀) (j r₀) =
        witnessZeroSet) := by
  by_cases hempty : ∃ r : Fin m, i r ≠ j r ∧ (i r = 2 ∨ j r = 2)
  · rcases hempty with ⟨r, hne, h2⟩
    exact Or.inl (Set.eq_empty_of_subset_empty
      ((Set.iInter_subset _ r).trans_eq (witness_locus_eq_empty_of_two hne h2)))
  · push Not at hempty
    by_cases hall : ∀ r : Fin m, i r = j r
    · exact Or.inr (Or.inl hall)
    · push Not at hall
      rcases hall with ⟨r₀, hr₀⟩
      have hnot2₀ := hempty r₀ hr₀
      have heq_r₀ := witness_locus_ne_two hr₀ hnot2₀.1 hnot2₀.2
      refine Or.inr (Or.inr ⟨Set.Subset.antisymm ((Set.iInter_subset _ r₀).trans_eq heq_r₀)
        fun z hz ↦ Set.mem_iInter.2 fun s ↦ ?_, r₀, heq_r₀⟩)
      by_cases hs : i s = j s
      · rw [hs, perturbedCoincidenceLocus_self]; trivial
      · have hnot2s := hempty s hs
        rwa [witness_locus_ne_two hs hnot2s.1 hnot2s.2]

/-- `IsOrderStrataRegular (𝓡 1)` holds for `(witnessIdx₀, witnessFiltration, witnessA)` on
`Circle`. -/
theorem isOrderStrataRegular_witness :
    IsOrderStrataRegular (𝓡 1) witnessIdx₀ witnessFiltration witnessA := by
  have hf := isSmoothFiltration_witnessFiltration
  have hfa_s : ∀ k : Fin 3, ContMDiff (𝓡 1) 𝓘(ℝ) ∞
      (fun p ↦ perturbedFiltration witnessIdx₀ witnessFiltration witnessA
        (witnessIdx₀.symm k).1 p) :=
    fun k ↦ isSmoothFiltration_perturbedFiltration witnessIdx₀ hf witnessA _ (witnessIdx₀.symm k).2
  rw [isOrderStrataRegular_iff, isCodimensionProper_iff]
  refine ⟨⟨fun ℓ hℓ S hS ↦ ?_, fun m hm S hS ↦ ?_⟩, fun i j hij ↦ ?_, fun m i j ↦ ?_,
      fun m i j p hp ↦ ?_⟩
  · have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    simp only [finrank_euclideanSpace_fin, tsub_zero] at hS
    rcases hS with ⟨i, j, hred, rfl⟩
    rcases witness_iInter_cases i j with heq | hall | ⟨heq, _⟩
    · rw [heq]; exact Manifold.isEmbeddedSubmanifold_empty (𝓡 1) ∞ (by simp)
    · exact absurd (hall 0) (hred.2 0).ne'
    · rw [heq]; exact isEmbeddedSubmanifold_witnessZeroSet
  · simp only [finrank_euclideanSpace_fin] at hm
    have h1m : 1 ≤ m := by omega
    rcases hS with ⟨i, j, hred, rfl⟩
    have hm_le := m_le_head_of_isMReducedTuple h1m hred
    have hi2 : i ⟨0, h1m⟩ = 2 := Fin.ext (by have := (i ⟨0, h1m⟩).2; omega)
    exact Set.eq_empty_of_subset_empty ((Set.iInter_subset _ ⟨0, h1m⟩).trans_eq
      (witness_locus_eq_empty_of_two (hred.2 ⟨0, h1m⟩).ne' (Or.inl hi2)))
  · rw [perturbedSimplexGraph_def, perturbedSimplexGraph_def,
      isTransverseSubmanifolds_functionGraph_iff (hfa_s i) (hfa_s j)]
    have hval (k : Fin 3) (p : Circle) :
        perturbedFiltration witnessIdx₀ witnessFiltration witnessA (witnessIdx₀.symm k).1 p =
          if k = 0 then 0 else if k = 1 then (p : ℂ).im + 1 / 2 else 5 := by
      rw [perturbedFiltration_symm_apply]
      rcases fin3_cases k with rfl | rfl | rfl <;>
        simp [witnessFiltration_zero, witnessFiltration_one, witnessFiltration_zero_one]
      norm_num
    rw [show (fun p ↦ perturbedFiltration witnessIdx₀ witnessFiltration witnessA
          (witnessIdx₀.symm i).1 p - perturbedFiltration witnessIdx₀ witnessFiltration witnessA
          (witnessIdx₀.symm j).1 p) =
        fun p : Circle ↦ (if i = 0 then (0 : ℝ) else if i = 1 then (p : ℂ).im + 1 / 2 else 5) -
          (if j = 0 then 0 else if j = 1 then (p : ℂ).im + 1 / 2 else 5) from
      funext fun p ↦ by rw [hval i p, hval j p]]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · rw [show (fun p : Circle ↦
          (if (0 : Fin 3) = 0 then (0 : ℝ)
            else if (0 : Fin 3) = 1 then (p : ℂ).im + 1 / 2 else 5) -
          (if (1 : Fin 3) = 0 then 0
            else if (1 : Fin 3) = 1 then (p : ℂ).im + 1 / 2 else 5)) =
          fun p : Circle ↦ -1 / 2 + -1 * (p : ℂ).im from funext fun p ↦ by simp; ring]
      exact isRegularValue_circle_im_shift (-1 / 2) (-1) (Or.inr rfl) (by norm_num)
    · exact TauCeti.isRegularValue_of_notMem_range fun ⟨_, hp⟩ ↦ by norm_num at hp
    · rw [show (fun p : Circle ↦
          (if (1 : Fin 3) = 0 then (0 : ℝ)
            else if (1 : Fin 3) = 1 then (p : ℂ).im + 1 / 2 else 5) -
          (if (0 : Fin 3) = 0 then 0
            else if (0 : Fin 3) = 1 then (p : ℂ).im + 1 / 2 else 5)) =
          fun p : Circle ↦ 1 / 2 + 1 * (p : ℂ).im from funext fun p ↦ by simp; ring]
      exact isRegularValue_circle_im_shift (1 / 2) 1 (Or.inl rfl) (by norm_num)
    · exact (hij rfl).elim
    · exact TauCeti.isRegularValue_of_notMem_range fun ⟨p, hp⟩ ↦ by
        simp at hp; linarith [(abs_le.1 (circle_abs_im_le_one p)).2]
    · exact TauCeti.isRegularValue_of_notMem_range fun ⟨_, hp⟩ ↦ by norm_num at hp
    · exact TauCeti.isRegularValue_of_notMem_range fun ⟨p, hp⟩ ↦ by
        simp at hp; linarith [(abs_le.1 (circle_abs_im_le_one p)).2]
    · exact (hij rfl).elim
  · rcases witness_iInter_cases i j with heq | hall | ⟨heq, _⟩
    · rw [heq]; exact ⟨0, by simp, Manifold.isEmbeddedSubmanifold_empty (𝓡 1) ∞ (by simp)⟩
    · rw [Set.iInter_eq_univ.2 fun s ↦ by rw [hall s, perturbedCoincidenceLocus_self]]
      exact ⟨1, by simp, by
        simpa only [finrank_euclideanSpace_fin] using Manifold.isEmbeddedSubmanifold_univ (𝓡 1) ∞⟩
    · rw [heq]; exact ⟨0, by simp, isEmbeddedSubmanifold_witnessZeroSet⟩
  · rcases witness_iInter_cases i j with heq | hall | ⟨heq, r₀, heq_r₀⟩
    · rw [heq] at hp; exact hp.elim
    · have huniv : (⋂ s, perturbedCoincidenceLocus witnessIdx₀ witnessFiltration witnessA
          (i s) (j s)) = Set.univ :=
        Set.iInter_eq_univ.2 fun s ↦ by rw [hall s, perturbedCoincidenceLocus_self]
      rw [huniv, Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p)]
      symm; rw [iInf_eq_top]; intro r
      rw [hall r, perturbedCoincidenceLocus_self,
        Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p)]
    · have hp_w : p ∈ witnessZeroSet := heq ▸ hp
      rw [heq, submanifoldTangentSubspace_eq_bot_of_dim_zero isEmbeddedSubmanifold_witnessZeroSet
        hp_w]
      symm; rw [eq_bot_iff]
      refine iInf_le_of_le r₀ ?_
      rw [heq_r₀, submanifoldTangentSubspace_eq_bot_of_dim_zero
        isEmbeddedSubmanifold_witnessZeroSet hp_w]

section DegreeZeroHomology

private noncomputable def scConcrete0 {V : Type} (L : PreAbstractSimplicialComplex V) :
    ShortComplex (ModuleCat.{0} (ZMod 2)) :=
  ShortComplex.moduleCatMk (L.zmodTwoBoundary 0)
    (0 : L.ZModTwoChain 0 →ₗ[ZMod 2] L.ZModTwoChain 0) (LinearMap.zero_comp _)

private noncomputable def isoScConcrete0 {V : Type} (L : PreAbstractSimplicialComplex V) :
    L.zmodTwoChainComplex.sc 0 ≅ scConcrete0 L :=
  (L.zmodTwoChainComplex.isoSc' 1 0 0
    ((ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk 1 0 rfl))
    ((ComplexShape.down ℕ).next_eq_self' 0 fun k ↦ Nat.succ_ne_zero k)) ≪≫
    ShortComplex.isoMk (eqToIso rfl) (eqToIso rfl) (eqToIso rfl)
      (by dsimp [scConcrete0]; rw [L.zmodTwoChainComplex_d 0]; exact ModuleCat.hom_ext rfl)
      (by
        dsimp [scConcrete0]
        rw [L.zmodTwoChainComplex.shape 0 0 (by simp)]
        exact ModuleCat.hom_ext rfl)

private noncomputable abbrev CyclesSub0 {V : Type} (L : PreAbstractSimplicialComplex V) :
    Submodule (ZMod 2) (L.ZModTwoChain 0) :=
  LinearMap.ker (0 : L.ZModTwoChain 0 →ₗ[ZMod 2] L.ZModTwoChain 0)

private noncomputable def toCycles0 {V : Type} (L : PreAbstractSimplicialComplex V) :
    L.ZModTwoChain 1 →ₗ[ZMod 2] CyclesSub0 L :=
  (L.zmodTwoBoundary 0).codRestrict (CyclesSub0 L) fun c ↦ by simp

private noncomputable abbrev HomQuot0 {V : Type} (L : PreAbstractSimplicialComplex V) :=
  CyclesSub0 L ⧸ LinearMap.range (toCycles0 L)

private noncomputable def isoHomology0 {V : Type} (L : PreAbstractSimplicialComplex V) :
    ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj L) ≃ₗ[ZMod 2] HomQuot0 L :=
  (ShortComplex.homologyMapIso (isoScConcrete0 L) ≪≫
    (scConcrete0 L).moduleCatHomologyIso).toLinearEquiv

private noncomputable def cyclesMap0 {V : Type} {L M : PreAbstractSimplicialComplex V}
    (hLM : L ≤ M) : CyclesSub0 L →ₗ[ZMod 2] CyclesSub0 M :=
  ((PreAbstractSimplicialComplex.zmodTwoChainMap hLM 0).comp (CyclesSub0 L).subtype).codRestrict
    _ fun _ ↦ by simp

private noncomputable def homMapExplicit0 {V : Type} {L M : PreAbstractSimplicialComplex V}
    (hLM : L ≤ M) : HomQuot0 L →ₗ[ZMod 2] HomQuot0 M :=
  Submodule.mapQ _ _ (cyclesMap0 hLM) (Submodule.map_le_iff_le_comap.mp <| by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨PreAbstractSimplicialComplex.zmodTwoChainMap hLM 1 c, Subtype.ext <|
      LinearMap.congr_fun
        (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 0) c⟩)

private lemma isoHomology0_homMap {V : Type} {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M)
    (v : (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj L) :
    isoHomology0 M (((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).map
        (homOfLE hLM)).hom v) =
      homMapExplicit0 hLM (isoHomology0 L v) := by
  let ψ := PreAbstractSimplicialComplex.zmodTwoChainComplexMap hLM
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} (ZMod 2))
    (ComplexShape.down ℕ) 0).map ψ
  let φc : scConcrete0 L ⟶ scConcrete0 M :=
    { τ₁ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 1)
      τ₂ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 0)
      τ₃ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 0)
      comm₁₂ := ModuleCat.hom_ext
        (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 0)
      comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        change (0 : M.ZModTwoChain 0) = (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 0) 0
        rw [map_zero]) }
  let αIso := HomologicalComplex.natIsoSc' (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ) 1 0 0
    ((ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk 1 0 rfl))
    ((ComplexShape.down ℕ).next_eq_self' 0 fun k ↦ Nat.succ_ne_zero k)
  let isoId (C : PreAbstractSimplicialComplex V) :
      C.zmodTwoChainComplex.sc' 1 0 0 ≅ scConcrete0 C :=
    ShortComplex.isoMk (eqToIso rfl) (eqToIso rfl) (eqToIso rfl)
      (by dsimp [scConcrete0]; rw [C.zmodTwoChainComplex_d 0]; exact ModuleCat.hom_ext rfl)
      (by
        dsimp [scConcrete0]
        rw [C.zmodTwoChainComplex.shape 0 0 (by simp)]
        exact ModuleCat.hom_ext rfl)
  have h1 := αIso.hom.naturality ψ
  have h2 : (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} (ZMod 2))
        (ComplexShape.down ℕ) 1 0 0).map ψ ≫ (isoId M).hom =
      (isoId L).hom ≫ φc :=
    ShortComplex.hom_ext _ _
      (by rw [ShortComplex.comp_τ₁, ShortComplex.comp_τ₁,
          HomologicalComplex.shortComplexFunctor'_map_τ₁]; rfl)
      (by rw [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂,
          HomologicalComplex.shortComplexFunctor'_map_τ₂]; rfl)
      (by rw [ShortComplex.comp_τ₃, ShortComplex.comp_τ₃,
          HomologicalComplex.shortComplexFunctor'_map_τ₃]; rfl)
  have hsq : φ ≫ (isoScConcrete0 M).hom = (isoScConcrete0 L).hom ≫ φc := by
    change φ ≫ (αIso.hom.app M.zmodTwoChainComplex ≫ (isoId M).hom) =
      (αIso.hom.app L.zmodTwoChainComplex ≫ (isoId L).hom) ≫ φc
    rw [← Category.assoc]
    rw [h1, Category.assoc, h2, ← Category.assoc]
  let γ : ShortComplex.LeftHomologyMapData φc (scConcrete0 L).moduleCatLeftHomologyData
      (scConcrete0 M).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom (cyclesMap0 hLM)
      φH := ModuleCat.ofHom (homMapExplicit0 hLM)
      commi := ModuleCat.hom_ext rfl
      commf' := ModuleCat.hom_ext (LinearMap.ext fun c ↦ Subtype.ext
        (LinearMap.congr_fun
          (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 0) c).symm)
      commπ := ModuleCat.hom_ext rfl }
  have htot : (ShortComplex.homologyMap φ ≫ ShortComplex.homologyMap (isoScConcrete0 M).hom) ≫
      (scConcrete0 M).moduleCatHomologyIso.hom = ShortComplex.homologyMap (isoScConcrete0 L).hom ≫
        (scConcrete0 L).moduleCatHomologyIso.hom ≫ ModuleCat.ofHom (homMapExplicit0 hLM) := by
    rw [← ShortComplex.homologyMap_comp, hsq, ShortComplex.homologyMap_comp, Category.assoc]
    exact congrArg (ShortComplex.homologyMap (isoScConcrete0 L).hom ≫ ·) γ.homologyMap_comm
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp htot) v

private noncomputable def aug0 {V : Type} (L : PreAbstractSimplicialComplex V) :
    L.ZModTwoChain 0 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun _ : L.Simplex 0 ↦ (1 : ZMod 2))

@[simp] private lemma aug0_single {V : Type} (L : PreAbstractSimplicialComplex V) (σ : L.Simplex 0)
    (a : ZMod 2) : aug0 L (Finsupp.single σ a) = a := by
  simp [aug0]

private lemma aug0_comp_zmodTwoBoundary {V : Type} (L : PreAbstractSimplicialComplex V) :
    (aug0 L).comp (L.zmodTwoBoundary 0) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul]
  rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def, map_sum]
  have h1 : ∀ v ∈ σ.1.attach,
      aug0 L (Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2) 1) = 1 :=
    fun v _ ↦ aug0_single L _ 1
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, σ.2.2]
  decide

private lemma aug0_comp_zmodTwoChainMap {V : Type} {L M : PreAbstractSimplicialComplex V}
    (hLM : L ≤ M) :
    (aug0 M).comp (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 0) = aug0 L := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    PreAbstractSimplicialComplex.zmodTwoChainMap_single, aug0_single]

private noncomputable def aug0Quot {V : Type} (L : PreAbstractSimplicialComplex V) :
    HomQuot0 L →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (LinearMap.range (toCycles0 L)) ((aug0 L).comp (CyclesSub0 L).subtype) (by
    rintro _ ⟨c, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      toCycles0, LinearMap.codRestrict_apply]
    exact LinearMap.congr_fun (aug0_comp_zmodTwoBoundary L) c)

private noncomputable def aug0Hom {V : Type} (L : PreAbstractSimplicialComplex V) :
    ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj L) →ₗ[ZMod 2] ZMod 2 :=
  (aug0Quot L).comp (isoHomology0 L).toLinearMap

private lemma aug0Hom_homMap {V : Type} {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M)
    (x : (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj L) :
    aug0Hom M (((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).map
      (homOfLE hLM)).hom x) = aug0Hom L x := by
  simp only [aug0Hom, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    isoHomology0_homMap]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (isoHomology0 L x)
  rw [← hz]
  change aug0Quot M (Submodule.Quotient.mk (cyclesMap0 hLM z)) =
    aug0Quot L (Submodule.Quotient.mk z)
  simp only [aug0Quot, Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, cyclesMap0]
  exact LinearMap.congr_fun (aug0_comp_zmodTwoChainMap hLM) z.1

private lemma inclusionBetti_ofVertex_eq_one {V : Type} {M : PreAbstractSimplicialComplex V}
    (v : V) (hLM : PreAbstractSimplicialComplex.ofVertex v ≤ M) :
    inclusionBetti hLM 0 = 1 := by
  have : FiniteDimensional (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj
        (PreAbstractSimplicialComplex.ofVertex v)) :=
    PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite
      (PreAbstractSimplicialComplex.finite_faces_ofVertex v) 0
  have hle : inclusionBetti hLM 0 ≤ 1 := by
    rw [inclusionBetti_def, ← PreAbstractSimplicialComplex.finrank_zmodTwoHomology_ofVertex_zero v]
    exact LinearMap.finrank_range_le _
  let s : (PreAbstractSimplicialComplex.ofVertex v).Simplex 0 :=
    ⟨{v}, PreAbstractSimplicialComplex.mem_ofVertex_iff.mpr rfl, Finset.card_singleton v⟩
  let z : CyclesSub0 (PreAbstractSimplicialComplex.ofVertex v) := ⟨Finsupp.single s 1, by simp⟩
  let x := (isoHomology0 (PreAbstractSimplicialComplex.ofVertex v)).symm (Submodule.Quotient.mk z)
  have haug_x : aug0Hom (PreAbstractSimplicialComplex.ofVertex v) x = 1 := by
    change aug0Quot (PreAbstractSimplicialComplex.ofVertex v)
      (isoHomology0 _ ((isoHomology0 _).symm (Submodule.Quotient.mk z))) = 1
    rw [LinearEquiv.apply_symm_apply]
    exact aug0_single _ s 1
  have hne : ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).map (homOfLE hLM)).hom x ≠
      0 := fun h0 ↦ by
    have h1 := aug0Hom_homMap hLM x
    rw [h0, map_zero, haug_x] at h1
    exact one_ne_zero h1.symm
  have hpos : 0 < inclusionBetti hLM 0 := by
    rw [inclusionBetti_def]
    exact Submodule.one_le_finrank_iff.2 fun hbot ↦ by
      have hx_mem :
          ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).map (homOfLE hLM)).hom x ∈
            (⊥ : Submodule (ZMod 2)
              ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj M)) :=
        hbot ▸ ⟨x, rfl⟩
      exact hne ((Submodule.mem_bot (ZMod 2)).1 hx_mem)
  omega

private lemma witness_finrank_homology_zero_le_one :
    Module.finrank (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 2) 0).obj witnessComplex) ≤ 1 := by
  have hinj : Injective (aug0Hom witnessComplex) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (isoHomology0 witnessComplex v)
    have hz_aug : aug0 witnessComplex z.1 = 0 := by
      have h0 : aug0Quot witnessComplex (Submodule.Quotient.mk z) = 0 := by rwa [hz]
      exact h0
    let s₀ : witnessComplex.Simplex 0 :=
      ⟨{0}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩, by decide⟩
    let s₁ : witnessComplex.Simplex 0 :=
      ⟨{1}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨1, by decide⟩, by decide⟩, by decide⟩
    let e₀₁ : witnessComplex.Simplex 1 :=
      ⟨{0, 1}, PreAbstractSimplicialComplex.mem_simplex.mpr ⟨⟨0, by decide⟩, by decide⟩, by decide⟩
    have hne₀₁ : s₀ ≠ s₁ := fun h ↦ by
      have := congrArg (fun x : witnessComplex.Simplex 0 ↦ x.1) h
      simp [s₀, s₁] at this
    have hs_cases : ∀ s : witnessComplex.Simplex 0, s = s₀ ∨ s = s₁ := fun s ↦ by
      have hmem : s.1 ∈ PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 2)) :=
        witnessComplex_def ▸ s.2.1
      rw [PreAbstractSimplicialComplex.mem_simplex] at hmem
      have hdec : ∀ t : Finset (Fin 2), t ⊆ ({0, 1} : Finset (Fin 2)) → t.card = 1 →
          t = {0} ∨ t = {1} := by decide
      exact (hdec s.1 hmem.2 s.2.2).imp Subtype.ext Subtype.ext
    have hdecomp : ∀ c : witnessComplex.ZModTwoChain 0,
        c = c s₀ • Finsupp.single s₀ 1 + c s₁ • Finsupp.single s₁ 1 := fun c ↦ by
      ext s
      rcases hs_cases s with rfl | rfl <;>
        simp [Finsupp.single_eq_of_ne hne₀₁, Finsupp.single_eq_of_ne hne₀₁.symm]
    have hbdry : witnessComplex.zmodTwoBoundary 0 (Finsupp.single e₀₁ 1) =
        Finsupp.single s₀ 1 + Finsupp.single s₁ 1 := by
      rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul]
      ext s
      rcases hs_cases s with rfl | rfl
      · rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset (by decide :
          s₀.1 ⊆ e₀₁.1)]
        simp [Finsupp.single_eq_of_ne hne₀₁]
      · rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset (by decide :
          s₁.1 ⊆ e₀₁.1)]
        simp [Finsupp.single_eq_of_ne hne₀₁.symm]
    have hz_sum : z.1 s₀ + z.1 s₁ = 0 := by
      rw [hdecomp z.1, map_add, map_smul, map_smul, aug0_single, aug0_single, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one] at hz_aug
      exact hz_aug
    have hz_eq : z.1 s₀ = z.1 s₁ := by
      revert hz_sum
      generalize z.1 s₀ = a0
      generalize z.1 s₁ = a1
      decide +revert
    have hz_bdry : toCycles0 witnessComplex (z.1 s₀ • Finsupp.single e₀₁ 1) = z := by
      apply Subtype.ext
      change witnessComplex.zmodTwoBoundary 0 (z.1 s₀ • Finsupp.single e₀₁ 1) = z.1
      rw [map_smul, hbdry, smul_add]
      conv_lhs => rhs; rw [hz_eq]
      exact (hdecomp z.1).symm
    apply (isoHomology0 witnessComplex).injective
    rw [← hz,
      (Submodule.Quotient.mk_eq_zero (LinearMap.range (toCycles0 witnessComplex))).2
        ⟨z.1 s₀ • Finsupp.single e₀₁ 1, hz_bdry⟩,
      map_zero]
  calc
    Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 2) 0).obj witnessComplex)
      ≤ Module.finrank (ZMod 2) (ZMod 2) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 1 := Module.finrank_self (ZMod 2)

end DegreeZeroHomology

private lemma ofVertex_le_witnessComplex (v : Fin 2) :
    PreAbstractSimplicialComplex.ofVertex v ≤ witnessComplex := by
  intro σ h
  change σ ∈ PreAbstractSimplicialComplex.ofVertex v at h
  rw [PreAbstractSimplicialComplex.mem_ofVertex_iff] at h
  subst h
  change ({v} : Finset (Fin 2)) ∈ witnessComplex
  · rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex]
    exact ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩

private lemma witness_prefix_one_eq_ofVertex {v : Fin 2} {fp : Finset (Fin 2) → ℝ}
    (hfp : witnessComplex.IsFaceMonotone fp)
    (hv0 : inducedSimplexIndexing witnessIdx₀ fp
      ⟨{v}, ofVertex_le_witnessComplex v (PreAbstractSimplicialComplex.mem_ofVertex_iff.2 rfl)⟩ =
      0) :
    prefixComplex (isFaceCompatibleOrder_induced isFaceCompatibleOrder_witnessIdx₀ hfp) 1 =
      PreAbstractSimplicialComplex.ofVertex v := by
  apply SetLike.ext
  intro τ
  rw [mem_prefixComplex_iff, PreAbstractSimplicialComplex.mem_ofVertex_iff]
  refine ⟨fun ⟨hτ, hlt⟩ ↦ ?_, ?_⟩
  · have hτ0 : inducedSimplexIndexing witnessIdx₀ fp ⟨τ, hτ⟩ = 0 := Fin.ext (by omega)
    exact congrArg Subtype.val
      ((inducedSimplexIndexing witnessIdx₀ fp).injective (hτ0.trans hv0.symm))
  · rintro rfl
    exact ⟨ofVertex_le_witnessComplex v (PreAbstractSimplicialComplex.mem_ofVertex_iff.2 rfl),
      by rw [hv0]; norm_num⟩

/-- **Non-vacuity witness for Theorem 4.15 on `Circle`:** applying
`stratification_of_isOrderStrataRegular` to `(witnessIdx₀, witnessFiltration, witnessA)` produces a
finite `ManifoldStratification (𝓡 1) Circle 1` having a `0`-dimensional stratum `Y₀` and two
distinct `1`-dimensional strata `YPos, YNeg` with distinct degree-`0` `birthDeathTemplate`s. -/
theorem exists_circle_stratification_witness :
    ∃ (S : ManifoldStratification (𝓡 1) Circle 1)
      (Y₀ YPos YNeg : Set Circle)
      (prec₀ precPos precNeg : TauCeti.SetLike.Face witnessComplex →
        TauCeti.SetLike.Face witnessComplex → Prop)
      (TPos TNeg : ℕ → Finset (BirthDeathEntry witnessComplex)),
      S.skeleton = genericSkeleton witnessIdx₀ witnessFiltration witnessA 1 ∧
      S.strata.Finite ∧
      Y₀ ∈ S.strata ∧ YPos ∈ S.strata ∧ YNeg ∈ S.strata ∧
      Y₀ ≠ YPos ∧ Y₀ ≠ YNeg ∧ YPos ≠ YNeg ∧
      Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0 Y₀ ∧
      Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 1 YPos ∧
      Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 1 YNeg ∧
      Y₀.Nonempty ∧ YPos.Nonempty ∧ YNeg.Nonempty ∧
      (∀ p ∈ Y₀, simplexOrder witnessComplex
        (fun σ ↦ perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ p) = prec₀) ∧
      (∀ p ∈ YPos, simplexOrder witnessComplex
        (fun σ ↦ perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ p) = precPos) ∧
      (∀ p ∈ YNeg, simplexOrder witnessComplex
        (fun σ ↦ perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ p) = precNeg) ∧
      (∀ p ∈ YPos, ∀ q : ℕ,
        birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_witnessIdx₀
          (isFaceMonotone_perturbedFiltration isFaceCompatibleOrder_witnessIdx₀
            (isFaceMonotone_witnessFiltration p) witnessA_mem_perturbationCone)) q = TPos q) ∧
      (∀ p ∈ YNeg, ∀ q : ℕ,
        birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_witnessIdx₀
          (isFaceMonotone_perturbedFiltration isFaceCompatibleOrder_witnessIdx₀
            (isFaceMonotone_witnessFiltration p) witnessA_mem_perturbationCone)) q = TNeg q) ∧
      (⟨({0} : Finset (Fin 2)), by
          rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex]
          exact ⟨Finset.singleton_nonempty 0, by decide⟩⟩,
        (none : Option (TauCeti.SetLike.Face witnessComplex))) ∈ TPos 0 ∧
      (⟨({1} : Finset (Fin 2)), by
          rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex]
          exact ⟨Finset.singleton_nonempty 1, by decide⟩⟩,
        (none : Option (TauCeti.SetLike.Face witnessComplex))) ∈ TNeg 0 ∧
      TPos 0 ≠ TNeg 0 := by
  classical
  obtain ⟨S, hskel, hfin, hstrata⟩ := stratification_of_isOrderStrataRegular (B := Circle)
    witnessIdx₀ isFaceCompatibleOrder_witnessIdx₀ isSmoothFiltration_witnessFiltration
    isFaceMonotone_witnessFiltration witnessA_mem_perturbationCone isOrderStrataRegular_witness
  revert S hskel hfin hstrata
  rw [finrank_euclideanSpace_fin]
  intro S hskel hfin hstrata
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hskel_zero :
      genericSkeleton witnessIdx₀ witnessFiltration witnessA 1 0 = witnessZeroSet := by
    rw [genericSkeleton_of_lt _ _ _ (Fin.lt_def.2 (by norm_num : (0 : ℕ) < 1))]
    ext z
    simp only [Fin.val_zero, nonpos_iff_eq_zero, mem_iUnion, exists_prop]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨ℓ, rfl, S', ⟨i, j, hred, rfl⟩, hz⟩
      by_cases hi2 : i 0 = 2
      · have hz0 := mem_iInter.1 hz 0
        rw [witness_locus_eq_empty_of_two (hred.2 0).ne' (Or.inl hi2)] at hz0
        exact hz0.elim
      · have hjlt : (j 0).1 < (i 0).1 := hred.2 0
        have hi1 : i 0 = 1 := Fin.ext (by have : (i 0).1 ≠ 2 := fun h ↦ hi2 (Fin.ext h); omega)
        have hj0 : j 0 = 0 := Fin.ext (by rw [hi1] at hjlt; change (j 0).1 < 1 at hjlt; omega)
        have hz0 := mem_iInter.1 hz 0
        rwa [hi1, hj0, witness_locus_ne_two (by decide) (by decide) (by decide)] at hz0
    · refine ⟨0, rfl, witnessZeroSet, ?_, hz⟩
      dsimp only [Nat.sub_zero]
      exact ⟨fun _ ↦ 1, fun _ ↦ 0,
        ⟨fun a b hab ↦ (lt_irrefl _ (Subsingleton.elim a b ▸ hab)).elim,
          fun _ ↦ by exact (by decide : (0 : Fin 3) < 1)⟩,
        by ext w; simp [witness_locus_ne_two]⟩
  have hdiff0 : diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 0 =
      witnessZeroSet := by
    rw [diffSkeleton_zero, hskel_zero]
  have hdiff1 : diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 1 =
      witnessZeroSetᶜ := by
    change diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1)
      (Fin.succ (0 : Fin 1)) = _
    rw [diffSkeleton_succ, show (Fin.succ (0 : Fin 1)) = Fin.last 1 from rfl,
      genericSkeleton_last, Fin.castSucc_zero, hskel_zero, Set.compl_eq_univ_sdiff]
  let z₀ : Circle := ⟨⟨Real.sqrt 3 / 2, -1 / 2⟩, mem_sphere_zero_iff_norm.2 <| by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hnorm : ({ re := Real.sqrt 3 / 2, im := -1 / 2 } : ℂ).re *
          ({ re := Real.sqrt 3 / 2, im := -1 / 2 } : ℂ).re +
        ({ re := Real.sqrt 3 / 2, im := -1 / 2 } : ℂ).im *
          ({ re := Real.sqrt 3 / 2, im := -1 / 2 } : ℂ).im = 1 := by
      dsimp only; nlinarith
    rw [hnorm, Real.sqrt_one]⟩
  let zPos : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
  let zNeg : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
  have hz₀_mem :
      z₀ ∈ diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 0 := by
    rw [hdiff0]; rfl
  have hzPos_mem :
      zPos ∈ diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 1 := by
    rw [hdiff1]; change (Complex.I).im ≠ -1 / 2; norm_num
  have hzNeg_mem :
      zNeg ∈ diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 1 := by
    rw [hdiff1]; change (-Complex.I).im ≠ -1 / 2; norm_num
  let Y₀ := connectedComponentIn (diffSkeleton
    (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 0) z₀
  let YPos := connectedComponentIn (diffSkeleton
    (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 1) zPos
  let YNeg := connectedComponentIn (diffSkeleton
    (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) 1) zNeg
  have hY₀_mem : Y₀ ∈ S.strata := by
    rw [ManifoldStratification.strata_def, hskel]; exact ⟨0, z₀, hz₀_mem, rfl⟩
  have hYPos_mem : YPos ∈ S.strata := by
    rw [ManifoldStratification.strata_def, hskel]; exact ⟨1, zPos, hzPos_mem, rfl⟩
  have hYNeg_mem : YNeg ∈ S.strata := by
    rw [ManifoldStratification.strata_def, hskel]; exact ⟨1, zNeg, hzNeg_mem, rfl⟩
  have hsub_of_dim : ∀ (d : ℕ), d = 1 →
      (∀ (m : Fin (d + 1)) (z : Circle),
        z ∈ diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA d) m →
        Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ m.1
          (connectedComponentIn (diffSkeleton
            (genericSkeleton witnessIdx₀ witnessFiltration witnessA d) m) z)) →
      (∀ (m : Fin 2) (z : Circle),
        z ∈ diffSkeleton (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) m →
        Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ m.1
          (connectedComponentIn (diffSkeleton
            (genericSkeleton witnessIdx₀ witnessFiltration witnessA 1) m) z)) := by
    rintro d rfl h m z hz; exact h m z hz
  have hgen_sub := hsub_of_dim _ h1 fun m z hz ↦
    isEmbeddedSubmanifold_of_mem_genericStrata witnessIdx₀
      isSmoothFiltration_witnessFiltration.isContinuousFiltration
      isOrderStrataRegular_witness.codimensionProper ⟨z, hz, rfl⟩
  have hY₀_sub : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0 Y₀ := hgen_sub 0 z₀ hz₀_mem
  have hYPos_sub : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 1 YPos := hgen_sub 1 zPos hzPos_mem
  have hYNeg_sub : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 1 YNeg := hgen_sub 1 zNeg hzNeg_mem
  have hz₀Y₀ : z₀ ∈ Y₀ := mem_connectedComponentIn hz₀_mem
  have hzPosY : zPos ∈ YPos := mem_connectedComponentIn hzPos_mem
  have hzNegY : zNeg ∈ YNeg := mem_connectedComponentIn hzNeg_mem
  obtain ⟨prec₀, _, hconst₀, _⟩ := hstrata Y₀ hY₀_mem
  obtain ⟨precPos, TPos, hconstPos, hpdPos⟩ := hstrata YPos hYPos_mem
  obtain ⟨precNeg, TNeg, hconstNeg, hpdNeg⟩ := hstrata YNeg hYNeg_mem
  let σ₀ : TauCeti.SetLike.Face witnessComplex := witnessIdx₀.symm 0
  let σ₁ : TauCeti.SetLike.Face witnessComplex := witnessIdx₀.symm 1
  let σ₂ : TauCeti.SetLike.Face witnessComplex := witnessIdx₀.symm 2
  have hY₀_ne_YPos : Y₀ ≠ YPos := fun h ↦
    (hdiff1 ▸ connectedComponentIn_subset _ _ (h ▸ hz₀Y₀))
      (hdiff0 ▸ connectedComponentIn_subset _ _ hz₀Y₀)
  have hY₀_ne_YNeg : Y₀ ≠ YNeg := fun h ↦
    (hdiff1 ▸ connectedComponentIn_subset _ _ (h ▸ hz₀Y₀))
      (hdiff0 ▸ connectedComponentIn_subset _ _ hz₀Y₀)
  have hYPos_ne_YNeg : YPos ≠ YNeg := fun h ↦ by
    have hord := (hconstPos zPos hzPosY).symm.trans (hconstNeg zPos (h ▸ hzPosY))
    have hlt_plus : perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ₀.1 zPos <
        perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ₁.1 zPos := by
      dsimp only [σ₀, σ₁]
      rw [perturbedFiltration_symm_apply, perturbedFiltration_symm_apply]
      simp only [witnessIdx₀_symm_zero, witnessIdx₀_symm_one, witnessFiltration_zero,
        witnessFiltration_one, witnessA_zero, witnessA_one]
      norm_num [zPos]
    have hord_eq := (hconstNeg zNeg hzNegY).trans (hord.symm.trans (hconstPos zPos hzPosY).symm)
    have hlt_minus : perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ₀.1 zNeg <
        perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ₁.1 zNeg :=
      simplexOrder_iff.1 (Eq.mpr (congrFun (congrFun hord_eq σ₀) σ₁)
        (simplexOrder_iff.2 hlt_plus))
    dsimp only [σ₀, σ₁] at hlt_minus
    rw [perturbedFiltration_symm_apply, perturbedFiltration_symm_apply] at hlt_minus
    simp only [witnessIdx₀_symm_zero, witnessIdx₀_symm_one, witnessFiltration_zero,
      witnessFiltration_one, witnessA_zero, witnessA_one] at hlt_minus
    change 0 + 0 < (zNeg : ℂ).im + 1 / 2 at hlt_minus; norm_num [zNeg] at hlt_minus
  let fpPos := fun σ ↦ perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ zPos
  let hfpPos := isFaceMonotone_perturbedFiltration isFaceCompatibleOrder_witnessIdx₀
    (isFaceMonotone_witnessFiltration zPos) witnessA_mem_perturbationCone
  let idxPos := inducedSimplexIndexing witnessIdx₀ fpPos
  let hidxPos := isFaceCompatibleOrder_induced isFaceCompatibleOrder_witnessIdx₀ hfpPos
  have hidxPos_σ₀ : idxPos σ₀ = 0 := Fin.ext (by
    have h01 : idxPos σ₀ < idxPos σ₁ := (inducedSimplexIndexing_lt_iff _ _ _ _).2 (Or.inl <| by
      dsimp only [fpPos, σ₀, σ₁]
      rw [perturbedFiltration_symm_apply, perturbedFiltration_symm_apply]
      simp only [witnessIdx₀_symm_zero, witnessIdx₀_symm_one, witnessFiltration_zero,
        witnessFiltration_one, witnessA_zero, witnessA_one]
      norm_num [zPos])
    have h12 : idxPos σ₁ < idxPos σ₂ := (inducedSimplexIndexing_lt_iff _ _ _ _).2 (Or.inl <| by
      dsimp only [fpPos, σ₁, σ₂]
      rw [perturbedFiltration_symm_apply, perturbedFiltration_symm_apply]
      simp only [witnessIdx₀_symm_one, witnessIdx₀_symm_two, witnessFiltration_one,
        witnessFiltration_zero_one, witnessA_one, witnessA_two]
      norm_num [zPos])
    have h2 : (idxPos σ₂).1 < 3 := (idxPos σ₂).2
    have a01 : (idxPos σ₀).1 < (idxPos σ₁).1 := h01
    have a12 : (idxPos σ₁).1 < (idxPos σ₂).1 := h12
    omega)
  have hprefPos_1 := witness_prefix_one_eq_ofVertex hfpPos
    ((congrArg idxPos (Subtype.ext witnessIdx₀_symm_zero.symm)).trans hidxPos_σ₀)
  have hprefPos_3 : prefixComplex hidxPos 3 = witnessComplex := prefixComplex_eq_self hidxPos le_rfl
  have hσ₀_mem_TPos : (σ₀, (none : Option (TauCeti.SetLike.Face witnessComplex))) ∈ TPos 0 := by
    rw [← (hpdPos zPos hzPosY 0).1, mem_birthDeathTemplate_none_iff, indexUnpairedMult_def,
      hidxPos_σ₀, Fin.val_zero, zero_add, prefixBetti_zero_left, Nat.sub_zero,
      prefixBetti_of_le hidxPos 0 (by norm_num : 1 ≤ 3)]
    rw [inclusionBetti_congr hprefPos_1 hprefPos_3 (prefixComplex_mono hidxPos (by norm_num))
      (ofVertex_le_witnessComplex 0) 0]
    exact inclusionBetti_ofVertex_eq_one (0 : Fin 2) _
  let fpNeg := fun σ ↦ perturbedFiltration witnessIdx₀ witnessFiltration witnessA σ zNeg
  let hfpNeg := isFaceMonotone_perturbedFiltration isFaceCompatibleOrder_witnessIdx₀
    (isFaceMonotone_witnessFiltration zNeg) witnessA_mem_perturbationCone
  let idxNeg := inducedSimplexIndexing witnessIdx₀ fpNeg
  let hidxNeg := isFaceCompatibleOrder_induced isFaceCompatibleOrder_witnessIdx₀ hfpNeg
  have hidxNeg_10 : idxNeg σ₁ < idxNeg σ₀ := (inducedSimplexIndexing_lt_iff _ _ _ _).2 (Or.inl <| by
    dsimp only [fpNeg, σ₀, σ₁]
    rw [perturbedFiltration_symm_apply, perturbedFiltration_symm_apply]
    simp only [witnessIdx₀_symm_zero, witnessIdx₀_symm_one, witnessFiltration_zero,
      witnessFiltration_one, witnessA_zero, witnessA_one]
    norm_num [zNeg])
  have hidxNeg_02 : idxNeg σ₀ < idxNeg σ₂ := (inducedSimplexIndexing_lt_iff _ _ _ _).2 (Or.inl <| by
    dsimp only [fpNeg, σ₀, σ₂]
    rw [perturbedFiltration_symm_apply, perturbedFiltration_symm_apply]
    simp only [witnessIdx₀_symm_zero, witnessIdx₀_symm_two, witnessFiltration_zero,
      witnessFiltration_zero_one, witnessA_zero, witnessA_two]
    norm_num)
  have hidxNeg_σ₁ : idxNeg σ₁ = 0 := Fin.ext (by
    have h2 : (idxNeg σ₂).1 < 3 := (idxNeg σ₂).2
    have a10 : (idxNeg σ₁).1 < (idxNeg σ₀).1 := hidxNeg_10
    have a02 : (idxNeg σ₀).1 < (idxNeg σ₂).1 := hidxNeg_02
    omega)
  have hidxNeg_σ₀ : idxNeg σ₀ = 1 := Fin.ext (by
    have h2 : (idxNeg σ₂).1 < 3 := (idxNeg σ₂).2
    have a10 : (idxNeg σ₁).1 < (idxNeg σ₀).1 := hidxNeg_10
    have a02 : (idxNeg σ₀).1 < (idxNeg σ₂).1 := hidxNeg_02
    omega)
  have hprefNeg_1 := witness_prefix_one_eq_ofVertex hfpNeg
    ((congrArg idxNeg (Subtype.ext witnessIdx₀_symm_one.symm)).trans hidxNeg_σ₁)
  have hprefNeg_3 : prefixComplex hidxNeg 3 = witnessComplex := prefixComplex_eq_self hidxNeg le_rfl
  have hσ₁_mem_TNeg : (σ₁, (none : Option (TauCeti.SetLike.Face witnessComplex))) ∈ TNeg 0 := by
    rw [← (hpdNeg zNeg hzNegY 0).1, mem_birthDeathTemplate_none_iff, indexUnpairedMult_def,
      hidxNeg_σ₁, Fin.val_zero, zero_add, prefixBetti_zero_left, Nat.sub_zero,
      prefixBetti_of_le hidxNeg 0 (by norm_num : 1 ≤ 3)]
    rw [inclusionBetti_congr hprefNeg_1 hprefNeg_3 (prefixComplex_mono hidxNeg (by norm_num))
      (ofVertex_le_witnessComplex 1) 0]
    exact inclusionBetti_ofVertex_eq_one (1 : Fin 2) _
  have hσ₀_notMem_TNeg : (σ₀, (none : Option (TauCeti.SetLike.Face witnessComplex))) ∉ TNeg 0 := by
    rw [← (hpdNeg zNeg hzNegY 0).1, mem_birthDeathTemplate_none_iff, indexUnpairedMult_def,
      hidxNeg_σ₀, Fin.val_one, prefixBetti_of_le hidxNeg 0 (by norm_num : 2 ≤ 3),
      prefixBetti_of_le hidxNeg 0 (by norm_num : 1 ≤ 3)]
    have hb1 : inclusionBetti (prefixComplex_mono hidxNeg (by norm_num : 1 ≤ 3)) 0 = 1 := by
      rw [inclusionBetti_congr hprefNeg_1 hprefNeg_3 (prefixComplex_mono hidxNeg (by norm_num))
        (ofVertex_le_witnessComplex 1) 0]
      exact inclusionBetti_ofVertex_eq_one (1 : Fin 2) _
    have hb2 : inclusionBetti (prefixComplex_mono hidxNeg (by norm_num : 2 ≤ 3)) 0 ≤ 1 := by
      have : FiniteDimensional (ZMod 2)
          ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 2) 0).obj witnessComplex) :=
        PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite
          (PreAbstractSimplicialComplex.finite_faces_simplex _) 0
      rw [inclusionBetti_congr rfl hprefNeg_3 (prefixComplex_mono hidxNeg (by norm_num))
        (prefixComplex_le_self hidxNeg 2) 0, inclusionBetti_def]
      exact (Submodule.finrank_le _).trans witness_finrank_homology_zero_le_one
    omega
  refine ⟨S, Y₀, YPos, YNeg, prec₀, precPos, precNeg, TPos, TNeg, hskel, hfin, hY₀_mem,
    hYPos_mem, hYNeg_mem, hY₀_ne_YPos, hY₀_ne_YNeg, hYPos_ne_YNeg, hY₀_sub, hYPos_sub, hYNeg_sub,
    ⟨z₀, hz₀Y₀⟩, ⟨zPos, hzPosY⟩, ⟨zNeg, hzNegY⟩, hconst₀, hconstPos, hconstNeg,
    fun p hp q ↦ (hpdPos p hp q).1, fun p hp q ↦ (hpdNeg p hp q).1, hσ₀_mem_TPos,
    hσ₁_mem_TNeg, fun hEq ↦ hσ₀_notMem_TNeg (hEq ▸ hσ₀_mem_TPos)⟩

end CircleWitness

end Papers.arxiv_2210_05124

end

