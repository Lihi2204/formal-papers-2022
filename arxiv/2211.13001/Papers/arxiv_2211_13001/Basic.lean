module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohyun Kim, Hansol Park, Woojoo Shim,
   "Higher-order interaction model from geometric measurements", arXiv:2211.13001v1,
   https://arxiv.org/abs/2211.13001. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexVolume
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Foundations, Simplex Potentials, Gradients, and Global Flow

This module formalizes the mathematical foundations and model constructions from Sections 1 and
2 of Dohyun Kim, Hansol Park, and Woojoo Shim, "Higher-order interaction model
from geometric measurements" (`arXiv:2211.13001v1`), under standard Lean axioms.

## Main declarations

* **Configuration space and affine subspaces**:
  `Config`, `configEquivEuclidean`, `gradient_comp_configEquivEuclidean`,
  `hasGradientAt_comp_configEquivEuclidean`, `affineSubspaces`, `mem_affineSubspaces_iff`,
  `mem_affineSubspaces_iff_finDim`, `affineSubspaces_eq_empty_of_lt`.
* **Center of mass and linear consensus model**:
  `centerOfMass`, `linearConsensusField`, `linearConsensusPotential`,
  `hasGradientAt_linearConsensusPotential`, `linearConsensusExplicit`,
  `hasDerivAt_linearConsensusExplicit`, `eq_linearConsensusExplicit_of_hasDerivWithinAt`,
  `centerOfMass_linearConsensus_eq`, `centerOfMass_eq_of_hasDerivWithinAt_linearConsensus`,
  `tendsto_linearConsensus_centerOfMass`, `tendsto_linearConsensus_centerOfMass_apply`,
  `linearConsensusPotential_linearConsensus`, `tendsto_linearConsensusPotential_zero`.
* **Higher-order simplex potential, Cayley–Menger and Heron formulas, gradients, and global flow**:
  `simplexPotential`, `simplexPotential_one_eq_linearConsensusPotential`,
  `simplexPotential_vadd_const`, `simplexVol_sq_eq_cayleyMenger`,
  `simplexVol_two_sq_cayleyMenger`, `simplexVol_two_sq_heron`,
  `simplexVol_three_sq_cayleyMenger`, `hasGradientAt_simplexPotential`,
  `gradient_simplexPotential_apply`, `hasGradientAt_simplexPotential_component`,
  `gradient_simplexPotential_succ_apply`, `gradient_simplexPotential_apply_of_one_le`,
  `contDiff_simplexPotential`, `simplexPotentialPoly`, `simplexPotential_eq_eval_poly`,
  `simplexPotential_smul`, `inner_gradient_simplexPotential_self`, `IsSimplexFlowSolution`,
  `norm_sq_antitoneOn_of_isSimplexFlowSolution`,
  `simplexPotential_antitoneOn_of_isSimplexFlowSolution`, and
  `exists_unique_isSimplexFlowSolution`.

## Source correspondence

* Section 1 (Introduction and Linear Consensus): `centerOfMass`, `linearConsensusField`,
  `linearConsensusPotential`, `hasGradientAt_linearConsensusPotential`, `linearConsensusExplicit`,
  `eq_linearConsensusExplicit_of_hasDerivWithinAt`, `centerOfMass_linearConsensus_eq`,
  `centerOfMass_eq_of_hasDerivWithinAt_linearConsensus`, `tendsto_linearConsensus_centerOfMass`,
  `tendsto_linearConsensus_centerOfMass_apply`, `linearConsensusPotential_linearConsensus`,
  `tendsto_linearConsensusPotential_zero`, and `affineSubspaces`.
* Section 2 (`\label{sec:3}`, Construction of Higher-Order Models, Proposition 2.1 `\label{P2.1}`,
  and Example 2.1 `\label{E2.1}`): `simplexPotential`,
  `simplexPotential_one_eq_linearConsensusPotential`, `simplexVol_sq_eq_cayleyMenger`,
  `simplexVol_two_sq_cayleyMenger`, `simplexVol_two_sq_heron`,
  `simplexVol_three_sq_cayleyMenger`, `hasGradientAt_simplexPotential_component`, and
  `gradient_simplexPotential_succ_apply`.
* Flow regularity, homogeneity, dissipation, and global well-posedness:
  `contDiff_simplexPotential`, `simplexPotentialPoly`, `simplexPotential_smul`,
  `inner_gradient_simplexPotential_self`, `IsSimplexFlowSolution`,
  `norm_sq_antitoneOn_of_isSimplexFlowSolution`,
  `simplexPotential_antitoneOn_of_isSimplexFlowSolution`, and
  `exists_unique_isSimplexFlowSolution`.

## Formalization notes

None for Sections 1–2.
-/

@[expose] public section

open Filter Metric Set PaperLib
open scoped Gradient Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2211_13001

/-! ### 1. Configuration space, Euclidean identification, and affine subspaces -/

section ConfigurationSpace

/-- Configuration space of `N` particles in `EuclideanSpace ℝ (Fin d)`, equipped with the
`ℓ²` product inner product and norm. -/
abbrev Config (d N : ℕ) := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- Canonical linear isometry equivalence identifying `Config d N` with
`EuclideanSpace ℝ (Fin (N * d))` via `finProdFinEquiv`. -/
noncomputable def configEquivEuclidean (d N : ℕ) :
    Config d N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * d)) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin N) (_ : Fin d) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.sigmaEquivProd (Fin N) (Fin d)).trans finProdFinEquiv))

/-- Coordinate evaluation of `configEquivEuclidean d N X` at `k : Fin (N * d)`. -/
theorem configEquivEuclidean_apply (d N : ℕ) (X : Config d N) (k : Fin (N * d)) :
    configEquivEuclidean d N X k =
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Coordinate evaluation of `configEquivEuclidean d N X` at `finProdFinEquiv (i, j)`. -/
@[simp]
theorem configEquivEuclidean_apply_finProdFinEquiv (d N : ℕ) (X : Config d N) (i : Fin N)
    (j : Fin d) :
    configEquivEuclidean d N X (finProdFinEquiv (i, j)) = X i j := by
  simp [configEquivEuclidean_apply]

/-- Coordinate evaluation of `(configEquivEuclidean d N).symm y` at `(i, j)`. -/
@[simp]
theorem configEquivEuclidean_symm_apply (d N : ℕ) (y : EuclideanSpace ℝ (Fin (N * d)))
    (i : Fin N) (j : Fin d) :
    (configEquivEuclidean d N).symm y i j = y (finProdFinEquiv (i, j)) := by
  rw [← configEquivEuclidean_apply_finProdFinEquiv, LinearIsometryEquiv.apply_symm_apply]

/-- Compatibility of `HasGradientAt` with the linear isometry equivalence
`configEquivEuclidean d N`. -/
theorem hasGradientAt_comp_configEquivEuclidean_iff {d N : ℕ} {f : Config d N → ℝ}
    {v X : Config d N} :
    HasGradientAt (f ∘ (configEquivEuclidean d N).symm)
        (configEquivEuclidean d N v) (configEquivEuclidean d N X) ↔
      HasGradientAt f v X := by
  let e := configEquivEuclidean d N
  constructor
  · intro h
    have hcomp :
        HasFDerivAt ((f ∘ e.symm) ∘ e)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N * d))) (e v)).comp
            (e : Config d N →L[ℝ] EuclideanSpace ℝ (Fin (N * d)))) X :=
      h.hasFDerivAt.comp X e.hasFDerivAt
    have hfun : (f ∘ e.symm) ∘ e = f := by
      ext Y
      simp
    have hdual :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N * d))) (e v)).comp
            (e : Config d N →L[ℝ] EuclideanSpace ℝ (Fin (N * d))) =
          InnerProductSpace.toDual ℝ (Config d N) v := by
      ext w
      simp [e.inner_map_map]
    rw [hfun, hdual] at hcomp
    simpa using hcomp.hasGradientAt
  · intro h
    have hcomp :
        HasFDerivAt (f ∘ e.symm)
          ((InnerProductSpace.toDual ℝ (Config d N) v).comp
            (e.symm : EuclideanSpace ℝ (Fin (N * d)) →L[ℝ] Config d N)) (e X) :=
      (e.symm_apply_apply X ▸ h.hasFDerivAt).comp (e X) e.symm.hasFDerivAt
    have hdual :
        (InnerProductSpace.toDual ℝ (Config d N) v).comp
            (e.symm : EuclideanSpace ℝ (Fin (N * d)) →L[ℝ] Config d N) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N * d))) (e v) := by
      ext w
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        InnerProductSpace.toDual_apply_apply]
      change ⟪v, e.symm w⟫ = ⟪e v, w⟫
      rw [← e.inner_map_map v (e.symm w), e.apply_symm_apply]
    rw [hdual] at hcomp
    simpa using hcomp.hasGradientAt

/-- Forward direction of `hasGradientAt_comp_configEquivEuclidean_iff`. -/
theorem hasGradientAt_comp_configEquivEuclidean {d N : ℕ} {f : Config d N → ℝ}
    {v X : Config d N} (h : HasGradientAt f v X) :
    HasGradientAt (f ∘ (configEquivEuclidean d N).symm)
      (configEquivEuclidean d N v) (configEquivEuclidean d N X) :=
  hasGradientAt_comp_configEquivEuclidean_iff.mpr h

/-- Pulling back a scalar function along `(configEquivEuclidean d N).symm` intertwines
`gradient` with `configEquivEuclidean d N`. -/
theorem gradient_comp_configEquivEuclidean {d N : ℕ} (f : Config d N → ℝ) (X : Config d N) :
    ∇ (f ∘ (configEquivEuclidean d N).symm) (configEquivEuclidean d N X) =
      configEquivEuclidean d N (∇ f X) := by
  let e := configEquivEuclidean d N
  by_cases hf : DifferentiableAt ℝ f X
  · exact (hasGradientAt_comp_configEquivEuclidean hf.hasGradientAt).gradient
  · have hnot : ¬ DifferentiableAt ℝ (f ∘ e.symm) (e X) := by
      intro hcomp
      have h' : DifferentiableAt ℝ ((f ∘ e.symm) ∘ e) X :=
        hcomp.comp X e.differentiableAt
      have hfun : (f ∘ e.symm) ∘ e = f := by
        ext Y
        simp
      rw [hfun] at h'
      exact hf h'
    rw [gradient_eq_zero_of_not_differentiableAt hf,
      gradient_eq_zero_of_not_differentiableAt hnot, map_zero]

/-- The set of `m`-dimensional nonempty affine subspaces of `EuclideanSpace ℝ (Fin d)`. -/
def affineSubspaces (d m : ℕ) : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
  {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) |
    (P : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ P.direction = m}

/-- Definitional unfolding of `affineSubspaces`. -/
theorem affineSubspaces_def (d m : ℕ) :
    affineSubspaces d m =
      {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) |
        (P : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ P.direction = m} :=
  rfl

/-- Membership characterization for `affineSubspaces`. -/
@[simp, grind =]
theorem mem_affineSubspaces_iff {d m : ℕ} {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    P ∈ affineSubspaces d m ↔
      (P : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ P.direction = m :=
  Iff.rfl

/-- Characterization of `affineSubspaces d m` in terms of `AffineSubspace.finDim`. -/
theorem mem_affineSubspaces_iff_finDim {d m : ℕ}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    P ∈ affineSubspaces d m ↔ P.finDim = (m : WithBot ℕ) := by
  rw [mem_affineSubspaces_iff]
  constructor
  · rintro ⟨hne, hrank⟩
    have hbot : P ≠ ⊥ := fun h ↦ by
      subst h
      simp at hne
    rw [AffineSubspace.finDim_eq_finrank hbot, hrank]
  · intro hfin
    have hne_bot : P.finDim ≠ ⊥ := by
      rw [hfin]
      exact WithBot.coe_ne_bot
    have hne : (P : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      AffineSubspace.finDim_ne_bot_iff.mp hne_bot
    have hbot : P ≠ ⊥ := fun h ↦ by
      subst h
      simp at hne
    rw [AffineSubspace.finDim_eq_finrank hbot] at hfin
    exact ⟨hne, Nat.cast_injective (WithBot.coe_injective hfin)⟩

/-- No `m`-dimensional affine subspace exists inside `EuclideanSpace ℝ (Fin d)` when `d < m`. -/
theorem affineSubspaces_eq_empty_of_lt {d m : ℕ} (h : d < m) :
    affineSubspaces d m = ∅ := by
  ext P
  simp only [mem_affineSubspaces_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hrank⟩
  have hle : Module.finrank ℝ P.direction ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.finrank_le P.direction
  rw [finrank_euclideanSpace_fin] at hle
  omega

end ConfigurationSpace

/-! ### 2. Center of mass and linear consensus model -/

section LinearConsensus

/-- Center of mass (barycenter) `(N : ℝ)⁻¹ • ∑ i, X i` of a configuration `X : Config d N`. -/
noncomputable def centerOfMass {d N : ℕ} (X : Config d N) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, X i

/-- Definitional unfolding of `centerOfMass`. -/
theorem centerOfMass_def {d N : ℕ} (X : Config d N) :
    centerOfMass X = (N : ℝ)⁻¹ • ∑ i : Fin N, X i :=
  rfl

/-- The center of mass of the zero configuration is zero. -/
@[simp]
theorem centerOfMass_zero (d N : ℕ) :
    centerOfMass (0 : Config d N) = 0 := by
  simp [centerOfMass_def]

/-- Scaling a configuration scales its center of mass. -/
@[simp]
theorem centerOfMass_smul {d N : ℕ} (c : ℝ) (X : Config d N) :
    centerOfMass (c • X) = c • centerOfMass X := by
  rw [centerOfMass_def, centerOfMass_def]
  simp only [PiLp.smul_apply, ← Finset.smul_sum]
  rw [smul_comm]

/-- Center of mass is additive. -/
@[simp]
theorem centerOfMass_add {d N : ℕ} (X Y : Config d N) :
    centerOfMass (X + Y) = centerOfMass X + centerOfMass Y := by
  simp only [centerOfMass_def, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

/-- Center of mass respects subtraction. -/
@[simp]
theorem centerOfMass_sub {d N : ℕ} (X Y : Config d N) :
    centerOfMass (X - Y) = centerOfMass X - centerOfMass Y := by
  simp only [centerOfMass_def, PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- Center of mass of a constant configuration (`N ≠ 0`). -/
theorem centerOfMass_const {d N : ℕ} (hN : N ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    centerOfMass (WithLp.toLp 2 fun _ : Fin N ↦ v) = v := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [centerOfMass_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNr, one_smul]

/-- Vector field of the linear consensus model: at particle `i`,
`(κ₁ / N) • ∑ k, (X k - X i)`. -/
noncomputable def linearConsensusField (κ₁ : ℝ) {d : ℕ} (N : ℕ) (X : Config d N) : Config d N :=
  WithLp.toLp 2 fun i : Fin N ↦ (κ₁ / N) • ∑ k : Fin N, (X k - X i)

/-- Definitional unfolding of `linearConsensusField`. -/
theorem linearConsensusField_def (κ₁ : ℝ) {d : ℕ} (N : ℕ) (X : Config d N) :
    linearConsensusField κ₁ N X =
      WithLp.toLp 2 fun i : Fin N ↦ (κ₁ / N) • ∑ k : Fin N, (X k - X i) :=
  rfl

/-- Componentwise evaluation of `linearConsensusField`. -/
@[simp]
theorem linearConsensusField_apply (κ₁ : ℝ) {d : ℕ} (N : ℕ) (X : Config d N) (i : Fin N) :
    linearConsensusField κ₁ N X i = (κ₁ / N) • ∑ k : Fin N, (X k - X i) :=
  rfl

/-- Relation between the linear consensus vector field and the center of mass. -/
theorem linearConsensusField_apply_eq_sub_centerOfMass (κ₁ : ℝ) {d N : ℕ} (hN : N ≠ 0)
    (X : Config d N) (i : Fin N) :
    linearConsensusField κ₁ N X i = κ₁ • (centerOfMass X - X i) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [linearConsensusField_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h1 : κ₁ / (N : ℝ) * (N : ℝ) = κ₁ := div_mul_cancel₀ _ hNr
  rw [h1, div_eq_mul_inv, ← smul_smul, ← centerOfMass_def, smul_sub]

private noncomputable def linearConsensusLinearMap (κ₁ : ℝ) (d N : ℕ) :
    Config d N →ₗ[ℝ] Config d N where
  toFun := linearConsensusField κ₁ N
  map_add' X Y := by
    ext i j
    simp only [linearConsensusField_apply, PiLp.add_apply, add_sub_add_comm,
      Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    ext i j
    rw [linearConsensusField_apply, RingHom.id_apply, PiLp.smul_apply]
    simp only [PiLp.smul_apply, ← smul_sub, ← Finset.smul_sum]
    rw [smul_comm]
    rfl

private lemma continuous_linearConsensusField (κ₁ : ℝ) {d N : ℕ} :
    Continuous (linearConsensusField κ₁ (d := d) N) := by
  have hpi : Continuous fun X : Config d N ↦
      fun i : Fin N ↦ (κ₁ / N) • ∑ k : Fin N, (X k - X i) := by
    refine continuous_pi fun i ↦ ?_
    have hterm : ∀ k : Fin N, Continuous fun X : Config d N ↦ X k - X i := fun k ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) k).continuous.sub
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous
    have hsum_set : ∀ s : Finset (Fin N),
        Continuous fun X : Config d N ↦ ∑ k ∈ s, (X k - X i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih => simpa [Finset.sum_insert ha] using (hterm a).fun_add ih
    exact (hsum_set Finset.univ).const_smul (κ₁ / N)
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.continuous.comp hpi

private noncomputable def linearConsensusCLM (κ₁ : ℝ) (d N : ℕ) :
    Config d N →L[ℝ] Config d N :=
  ⟨linearConsensusLinearMap κ₁ d N, continuous_linearConsensusField κ₁⟩

private lemma lipschitzWith_linearConsensusField (κ₁ : ℝ) (d N : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (linearConsensusField κ₁ (d := d) N) :=
  ⟨‖linearConsensusCLM κ₁ d N‖₊, (linearConsensusCLM κ₁ d N).lipschitzWith⟩

/-- Quadratic pairwise distance potential for the linear consensus model:
`(κ₁ / (4 * N)) * ∑ k, ∑ ℓ, ‖X k - X ℓ‖ ^ 2`. -/
noncomputable def linearConsensusPotential (κ₁ : ℝ) {d : ℕ} (N : ℕ) (X : Config d N) : ℝ :=
  (κ₁ / (4 * N)) * ∑ k : Fin N, ∑ ℓ : Fin N, ‖X k - X ℓ‖ ^ 2

/-- Definitional unfolding of `linearConsensusPotential`. -/
theorem linearConsensusPotential_def (κ₁ : ℝ) {d : ℕ} (N : ℕ) (X : Config d N) :
    linearConsensusPotential κ₁ N X =
      (κ₁ / (4 * N)) * ∑ k : Fin N, ∑ ℓ : Fin N, ‖X k - X ℓ‖ ^ 2 :=
  rfl

/-- For nonnegative coupling `0 ≤ κ₁`, `linearConsensusPotential` is nonnegative. -/
theorem linearConsensusPotential_nonneg {κ₁ : ℝ} (hκ : 0 ≤ κ₁) {d : ℕ} (N : ℕ)
    (X : Config d N) :
    0 ≤ linearConsensusPotential κ₁ N X := by
  rw [linearConsensusPotential_def]
  positivity

/-- The linear consensus vector field equals the negative gradient of
`linearConsensusPotential`. -/
theorem hasGradientAt_linearConsensusPotential (κ₁ : ℝ) {d : ℕ} (N : ℕ) (X : Config d N) :
    HasGradientAt (linearConsensusPotential κ₁ N) (-linearConsensusField κ₁ N X) X := by
  let E := EuclideanSpace ℝ (Fin d)
  let p : Fin N → Config d N →L[ℝ] E := fun k ↦ PiLp.proj 2 (fun _ : Fin N ↦ E) k
  have hterm : ∀ k ℓ : Fin N,
      HasFDerivAt (fun Y : Config d N ↦ ‖Y k - Y ℓ‖ ^ 2)
        (2 • (innerSL ℝ (X k - X ℓ)).comp (p k - p ℓ)) X :=
    fun k ℓ ↦ (p k - p ℓ).hasFDerivAt.norm_sq
  have hsum :
      HasFDerivAt (fun Y : Config d N ↦ ∑ k : Fin N, ∑ ℓ : Fin N, ‖Y k - Y ℓ‖ ^ 2)
        (∑ k : Fin N, ∑ ℓ : Fin N, 2 • (innerSL ℝ (X k - X ℓ)).comp (p k - p ℓ)) X :=
    HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun ℓ _ ↦ hterm k ℓ
  have hpot :
      HasFDerivAt (linearConsensusPotential κ₁ N)
        ((κ₁ / (4 * N)) •
          ∑ k : Fin N, ∑ ℓ : Fin N, 2 • (innerSL ℝ (X k - X ℓ)).comp (p k - p ℓ)) X :=
    hsum.const_smul (κ₁ / (4 * N))
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hpot using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [PiLp.neg_apply, linearConsensusField_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hp : ∀ k : Fin N, p k v = v k := fun _ ↦ rfl
  simp_rw [hp]
  have hswap :
      (∑ k : Fin N, ∑ ℓ : Fin N, 2 * ⟪X k - X ℓ, v k - v ℓ⟫) =
        4 * ∑ k : Fin N, ∑ ℓ : Fin N, ⟪X k - X ℓ, v k⟫ := by
    have hsplit :
        (∑ k : Fin N, ∑ ℓ : Fin N, 2 * ⟪X k - X ℓ, v k - v ℓ⟫) =
          2 * ∑ k : Fin N, ∑ ℓ : Fin N, ⟪X k - X ℓ, v k⟫ -
            2 * ∑ k : Fin N, ∑ ℓ : Fin N, ⟪X k - X ℓ, v ℓ⟫ := by
      simp only [inner_sub_right, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    have hcomm :
        (∑ k : Fin N, ∑ ℓ : Fin N, ⟪X k - X ℓ, v ℓ⟫) =
          -(∑ k : Fin N, ∑ ℓ : Fin N, ⟪X k - X ℓ, v k⟫) := by
      rw [Finset.sum_comm]
      trans ∑ ℓ : Fin N, ∑ k : Fin N, (-⟪X ℓ - X k, v ℓ⟫)
      · refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← inner_neg_left, neg_sub]
      · simp only [Finset.sum_neg_distrib]
    linarith
  rw [hswap]
  have hinner :
      (∑ i : Fin N, ⟪-((κ₁ / (N : ℝ)) • ∑ k : Fin N, (X k - X i)), v i⟫) =
        (κ₁ / (N : ℝ)) * ∑ k : Fin N, ∑ ℓ : Fin N, ⟪X k - X ℓ, v k⟫ := by
    trans ∑ i : Fin N, (κ₁ / (N : ℝ)) * ∑ k : Fin N, ⟪X i - X k, v i⟫
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_neg_left, real_inner_smul_left, ← mul_neg, sum_inner,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← inner_neg_left, neg_sub]
    · rw [← Finset.mul_sum]
  rw [hinner]
  ring

/-- Explicit closed-form trajectory for the linear consensus ODE from `X₀`:
`(1 - Real.exp (-κ₁ * t)) • centerOfMass X₀ + Real.exp (-κ₁ * t) • X₀ i`. -/
noncomputable def linearConsensusExplicit (κ₁ : ℝ) {d N : ℕ} (X₀ : Config d N) (t : ℝ) :
    Config d N :=
  WithLp.toLp 2 fun i : Fin N ↦
    (1 - Real.exp (-κ₁ * t)) • centerOfMass X₀ + Real.exp (-κ₁ * t) • X₀ i

/-- Definitional unfolding of `linearConsensusExplicit`. -/
theorem linearConsensusExplicit_def (κ₁ : ℝ) {d N : ℕ} (X₀ : Config d N) (t : ℝ) :
    linearConsensusExplicit κ₁ X₀ t =
      WithLp.toLp 2 fun i : Fin N ↦
        (1 - Real.exp (-κ₁ * t)) • centerOfMass X₀ + Real.exp (-κ₁ * t) • X₀ i :=
  rfl

/-- Componentwise evaluation of `linearConsensusExplicit`. -/
@[simp]
theorem linearConsensusExplicit_apply (κ₁ : ℝ) {d N : ℕ} (X₀ : Config d N) (t : ℝ) (i : Fin N) :
    linearConsensusExplicit κ₁ X₀ t i =
      (1 - Real.exp (-κ₁ * t)) • centerOfMass X₀ + Real.exp (-κ₁ * t) • X₀ i :=
  rfl

/-- At `t = 0`, `linearConsensusExplicit` equals the initial configuration `X₀`. -/
@[simp]
theorem linearConsensusExplicit_zero (κ₁ : ℝ) {d N : ℕ} (X₀ : Config d N) :
    linearConsensusExplicit κ₁ X₀ 0 = X₀ := by
  ext i j
  simp

/-- Conservation of the center of mass along `linearConsensusExplicit`. -/
theorem centerOfMass_linearConsensus_eq (κ₁ : ℝ) {d N : ℕ} (X₀ : Config d N) (t : ℝ) :
    centerOfMass (linearConsensusExplicit κ₁ X₀ t) = centerOfMass X₀ := by
  by_cases hN : N = 0
  · subst hN
    simp [centerOfMass_def]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [centerOfMass_def]
  simp only [linearConsensusExplicit_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hNr, one_mul,
    smul_smul, mul_comm (N : ℝ)⁻¹ (Real.exp (-κ₁ * t)), ← smul_smul, ← centerOfMass_def,
    ← add_smul, sub_add_cancel, one_smul]

/-- `linearConsensusExplicit` satisfies the linear consensus ODE at every time `t : ℝ`. -/
theorem hasDerivAt_linearConsensusExplicit (κ₁ : ℝ) {d N : ℕ} (X₀ : Config d N) (t : ℝ) :
    HasDerivAt (linearConsensusExplicit κ₁ X₀)
      (linearConsensusField κ₁ N (linearConsensusExplicit κ₁ X₀ t)) t := by
  let cBar : Config d N := WithLp.toLp 2 fun _ : Fin N ↦ centerOfMass X₀
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-κ₁ * s)) (-κ₁ * Real.exp (-κ₁ * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -κ₁ * s) (-κ₁) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ₁)
    simpa [mul_comm] using hlin.exp
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-κ₁ * s)) • cBar)
      ((κ₁ * Real.exp (-κ₁ * t)) • cBar) t := by
    convert (hexp.const_sub 1).smul_const cBar using 2
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-κ₁ * s) • X₀)
      ((-κ₁ * Real.exp (-κ₁ * t)) • X₀) t :=
    hexp.smul_const X₀
  have hfun : (linearConsensusExplicit κ₁ X₀ : ℝ → Config d N) =
      fun s : ℝ ↦ (1 - Real.exp (-κ₁ * s)) • cBar + Real.exp (-κ₁ * s) • X₀ := by
    ext s i j
    simp [cBar, linearConsensusExplicit_apply]
  rw [hfun]
  convert h1.fun_add h2 using 1
  ext i j
  have hN : N ≠ 0 := Fin.pos i |>.ne'
  rw [linearConsensusField_apply_eq_sub_centerOfMass κ₁ hN, ← hfun,
    centerOfMass_linearConsensus_eq, linearConsensusExplicit_apply]
  have hvec :
      (κ₁ * Real.exp (-κ₁ * t)) • cBar i + (-κ₁ * Real.exp (-κ₁ * t)) • X₀ i =
        κ₁ • (centerOfMass X₀ - ((1 - Real.exp (-κ₁ * t)) • centerOfMass X₀ +
          Real.exp (-κ₁ * t) • X₀ i)) := by
    dsimp [cBar]
    module
  exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) hvec.symm

private lemma ode_unique_Ici_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {f g : ℝ → E}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt f (v (f t)) t)
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt g (v (g t)) t)
    (h0 : f 0 = g 0) :
    ∀ t : ℝ, 0 ≤ t → f t = g t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact h0
  have hdist_le : ∀ ε ∈ Set.Ioo 0 t,
      dist (f t) (g t) ≤ dist (f ε) (g ε) * Real.exp ((K : ℝ) * (t - ε)) := by
    intro ε hε
    have hsub : Set.Icc ε t ⊆ Set.Ici 0 := fun s hs ↦ le_trans hε.1.le hs.1
    have hsub_co : Set.Ico ε t ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le hε.1 hs.1
    exact dist_le_of_trajectories_ODE (fun _ ↦ hv) (hf_cont.mono hsub)
      (fun s hs ↦ (hf_deriv s (hsub_co hs)).hasDerivWithinAt) (hg_cont.mono hsub)
      (fun s hs ↦ (hg_deriv s (hsub_co hs)).hasDerivWithinAt) le_rfl t
      ⟨hε.2.le, le_rfl⟩
  have hmem : Set.Ioo 0 t ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht_pos
  have hf0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    (hf_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
    (hg_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hcont_exp : Continuous fun ε : ℝ ↦ Real.exp ((K : ℝ) * (t - ε)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hbound : Tendsto (fun ε : ℝ ↦ dist (f ε) (g ε) * Real.exp ((K : ℝ) * (t - ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (dist (f 0) (g 0) * Real.exp ((K : ℝ) * (t - 0)))) :=
    (hf0.dist hg0).mul ((hcont_exp.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [h0, dist_self, zero_mul] at hbound
  by_contra hne
  have hpos : 0 < dist (f t) (g t) := dist_pos.mpr hne
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dist (f t) (g t) ≤ dist (f ε) (g ε) * Real.exp ((K : ℝ) * (t - ε)) :=
    Filter.eventually_of_mem hmem hdist_le
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dist (f ε) (g ε) * Real.exp ((K : ℝ) * (t - ε)) < dist (f t) (g t) :=
    hbound (Iio_mem_nhds hpos)
  obtain ⟨ε, h1, h2⟩ := (hev.and hlt).exists
  linarith

/-- Uniqueness of solutions on `[0, ∞)` to the linear consensus ODE. -/
theorem eq_linearConsensusExplicit_of_hasDerivWithinAt {κ₁ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hcont : ContinuousOn X (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi 0, HasDerivAt X (linearConsensusField κ₁ N (X t)) t) :
    ∀ t : ℝ, 0 ≤ t → X t = linearConsensusExplicit κ₁ (X 0) t := by
  obtain ⟨K, hK⟩ := lipschitzWith_linearConsensusField κ₁ d N
  exact ode_unique_Ici_zero hK hcont hderiv
    (fun t _ ↦ (hasDerivAt_linearConsensusExplicit κ₁ (X 0) t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_linearConsensusExplicit κ₁ (X 0) t)
    (linearConsensusExplicit_zero κ₁ (X 0)).symm

/-- Conservation of the center of mass along any solution of the linear consensus ODE on
`[0, ∞)`. -/
theorem centerOfMass_eq_of_hasDerivWithinAt_linearConsensus {κ₁ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hcont : ContinuousOn X (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi 0, HasDerivAt X (linearConsensusField κ₁ N (X t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    centerOfMass (X t) = centerOfMass (X 0) := by
  rw [eq_linearConsensusExplicit_of_hasDerivWithinAt hcont hderiv t ht,
    centerOfMass_linearConsensus_eq]

/-- Exponential convergence of `linearConsensusExplicit` to the initial center of mass
for `0 < κ₁`. -/
theorem tendsto_linearConsensus_centerOfMass {κ₁ : ℝ} (hκ : 0 < κ₁) {d N : ℕ}
    (X₀ : Config d N) :
    Tendsto (linearConsensusExplicit κ₁ X₀) atTop
      (𝓝 (WithLp.toLp 2 fun _ : Fin N ↦ centerOfMass X₀)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-κ₁ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -κ₁ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ) tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul
  have hpi : Tendsto (fun t : ℝ ↦ fun i : Fin N ↦ linearConsensusExplicit κ₁ X₀ t i) atTop
      (𝓝 (fun _ : Fin N ↦ centerOfMass X₀)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-κ₁ * t)) • centerOfMass X₀) atTop
        (𝓝 ((1 - (0 : ℝ)) • centerOfMass X₀)) :=
      (tendsto_const_nhds.sub hexp).smul tendsto_const_nhds
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-κ₁ * t) • X₀ i) atTop (𝓝 ((0 : ℝ) • X₀ i)) :=
      hexp.smul tendsto_const_nhds
    simpa [linearConsensusExplicit_apply] using h1.add h2
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.continuous.tendsto _ |>.comp hpi

/-- Particlewise exponential convergence of `linearConsensusExplicit` to the initial center of
mass for `0 < κ₁`. -/
theorem tendsto_linearConsensus_centerOfMass_apply {κ₁ : ℝ} (hκ : 0 < κ₁) {d N : ℕ}
    (X₀ : Config d N) (i : Fin N) :
    Tendsto (fun t ↦ linearConsensusExplicit κ₁ X₀ t i) atTop (𝓝 (centerOfMass X₀)) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous.tendsto _
    |>.comp (tendsto_linearConsensus_centerOfMass hκ X₀)

/-- Exact exponential decay law for `linearConsensusPotential` along
`linearConsensusExplicit`. -/
theorem linearConsensusPotential_linearConsensus (κ₁ : ℝ) {d N : ℕ} (X₀ : Config d N)
    (t : ℝ) :
    linearConsensusPotential κ₁ N (linearConsensusExplicit κ₁ X₀ t) =
      Real.exp (-2 * κ₁ * t) * linearConsensusPotential κ₁ N X₀ := by
  rw [linearConsensusPotential_def, linearConsensusPotential_def]
  have hdiff : ∀ k ℓ : Fin N,
      ‖linearConsensusExplicit κ₁ X₀ t k - linearConsensusExplicit κ₁ X₀ t ℓ‖ ^ 2 =
        Real.exp (-2 * κ₁ * t) * ‖X₀ k - X₀ ℓ‖ ^ 2 := by
    intro k ℓ
    have hsub : linearConsensusExplicit κ₁ X₀ t k - linearConsensusExplicit κ₁ X₀ t ℓ =
        Real.exp (-κ₁ * t) • (X₀ k - X₀ ℓ) := by
      simp only [linearConsensusExplicit_apply]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]
    congr 1
    rw [show (2 : ℕ) * (-κ₁ * t) = -2 * κ₁ * t by push_cast; ring]
  simp_rw [hdiff, ← Finset.mul_sum]
  ring

/-- Exponential vanishing of `linearConsensusPotential` along `linearConsensusExplicit`
when `0 < κ₁`. -/
theorem tendsto_linearConsensusPotential_zero {κ₁ : ℝ} (hκ : 0 < κ₁) {d N : ℕ}
    (X₀ : Config d N) :
    Tendsto (fun t ↦ linearConsensusPotential κ₁ N (linearConsensusExplicit κ₁ X₀ t)) atTop
      (𝓝 0) := by
  have hfun : (fun t ↦ linearConsensusPotential κ₁ N (linearConsensusExplicit κ₁ X₀ t)) =
      fun t ↦ Real.exp (-2 * κ₁ * t) * linearConsensusPotential κ₁ N X₀ :=
    funext (linearConsensusPotential_linearConsensus κ₁ X₀)
  rw [hfun]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * κ₁ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -2 * κ₁ * t) atTop atBot := by
      simpa [mul_assoc] using Tendsto.const_mul_atTop_of_neg (by linarith : (-2 * κ₁) < 0)
        tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul
  simpa using hexp.mul tendsto_const_nhds

end LinearConsensus

/-! ### 3. Higher-order simplex potential, Cayley–Menger, Heron, gradient, and global flow -/

section SimplexPotential

/-- The `n`-simplex potential
`(κ / (2 * (n + 1) * N^n)) * ∑ j : Fin (n + 1) → Fin N, simplexVol (fun k ↦ X (j k)) ^ 2`. -/
noncomputable def simplexPotential (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N) : ℝ :=
  (κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n)) *
    ∑ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ X (j k)) ^ 2

/-- Definitional unfolding of `simplexPotential`. -/
theorem simplexPotential_def (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N) :
    simplexPotential n κ X =
      (κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n)) *
        ∑ j : Fin (n + 1) → Fin N, Affine.simplexVol (fun k ↦ X (j k)) ^ 2 :=
  rfl

/-- For nonnegative coupling `0 ≤ κ`, `simplexPotential` is nonnegative. -/
theorem simplexPotential_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ} (X : Config d N) :
    0 ≤ simplexPotential n κ X := by
  rw [simplexPotential_def]
  positivity

/-- For `n = 1`, `simplexPotential 1 κ` coincides with `linearConsensusPotential κ N`. -/
theorem simplexPotential_one_eq_linearConsensusPotential (κ : ℝ) {d N : ℕ} (X : Config d N) :
    simplexPotential 1 κ X = linearConsensusPotential κ N X := by
  rw [simplexPotential_def, linearConsensusPotential_def]
  have hcoeff : κ / (2 * ((1 : ℕ) + 1 : ℝ) * (N : ℝ) ^ 1) = κ / (4 * (N : ℝ)) := by
    push_cast
    ring
  rw [hcoeff]
  congr 1
  let e : (Fin 2 → Fin N) ≃ Fin N × Fin N :=
    { toFun := fun j ↦ (j 0, j 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun j ↦ by
        ext k
        fin_cases k <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ ‖X p.1 - X p.2‖ ^ 2) fun j ↦ by
    rw [Affine.simplexVol_one, dist_eq_norm]
    rfl]
  exact Fintype.sum_prod_type _

/-- Translating all particles by a constant vector `ξ` preserves `simplexPotential`. -/
theorem simplexPotential_vadd_const (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    simplexPotential n κ (WithLp.toLp 2 (fun i ↦ ξ + X i)) = simplexPotential n κ X := by
  simp only [simplexPotential_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : (fun k ↦ ξ + X (j k)) = fun k ↦ ξ +ᵥ X (j k) := rfl
  rw [hv, Affine.simplexVol_vadd_const (fun k ↦ X (j k)) ξ]

/-- Cayley–Menger determinant formula for the squared `n`-simplex volume of `n + 1` points
in `EuclideanSpace ℝ (Fin d)`. -/
theorem simplexVol_sq_eq_cayleyMenger {n d : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Affine.simplexVol p ^ 2 =
      ((-1 : ℝ) ^ (n + 1) / (2 ^ n * (n.factorial : ℝ) ^ 2)) *
        EuclideanGeometry.abstractCayleyMengerDet
          (fun i j : Fin (n + 1) ↦ ‖p i - p j‖ ^ 2) := by
  simpa only [dist_eq_norm] using Affine.simplexVol_sq_eq_cayleyMengerDet p

/-- Two-dimensional Cayley–Menger determinant formula for the squared area of a triangle in
`EuclideanSpace ℝ (Fin d)`. -/
theorem simplexVol_two_sq_cayleyMenger {d : ℕ} (p : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    Affine.simplexVol p ^ 2 =
      -(1 / 16 : ℝ) *
        EuclideanGeometry.abstractCayleyMengerDet
          (fun i j : Fin 3 ↦ ‖p i - p j‖ ^ 2) := by
  have h := simplexVol_sq_eq_cayleyMenger p
  norm_num [Nat.factorial] at h
  linarith

/-- Heron's formula for the squared area of a triangle in `EuclideanSpace ℝ (Fin d)`. -/
theorem simplexVol_two_sq_heron {d : ℕ} (p : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    Affine.simplexVol p ^ 2 =
      -(1 / 16 : ℝ) *
        (-2 * ‖p 0 - p 1‖ ^ 2 * ‖p 1 - p 2‖ ^ 2 - 2 * ‖p 1 - p 2‖ ^ 2 * ‖p 2 - p 0‖ ^ 2 -
          2 * ‖p 2 - p 0‖ ^ 2 * ‖p 0 - p 1‖ ^ 2 +
          ‖p 0 - p 1‖ ^ 4 + ‖p 1 - p 2‖ ^ 4 + ‖p 2 - p 0‖ ^ 4) := by
  have h := Affine.simplexVol_two_sq_heron p
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev (p 0) (p 2)] at h
  linarith

/-- Three-dimensional Cayley–Menger formula for the squared volume of a tetrahedron in
`EuclideanSpace ℝ (Fin d)`. -/
theorem simplexVol_three_sq_cayleyMenger {d : ℕ} (p : Fin 4 → EuclideanSpace ℝ (Fin d)) :
    Affine.simplexVol p ^ 2 =
      (1 / 288 : ℝ) *
        EuclideanGeometry.abstractCayleyMengerDet
          (fun i j : Fin 4 ↦ ‖p i - p j‖ ^ 2) := by
  simpa only [dist_eq_norm] using Affine.simplexVol_three_sq_cayleyMenger p

private noncomputable def snocLastCLM (n d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) where
  toFun := fun w ↦ Pi.single (Fin.last n) w
  map_add' := fun x y ↦ by simp [Pi.single_add]
  map_smul' := fun c x ↦ by simp [Pi.single_smul]
  cont := by
    refine continuous_pi fun a ↦ ?_
    by_cases ha : a = Fin.last n
    · subst ha
      simpa using continuous_id'
    · simpa [Pi.single_apply, ha] using continuous_const

private lemma hasFDerivAt_snoc {n d : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Fin.snoc q y) (snocLastCLM n d) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ Fin.snoc q y) =
      fun y ↦ (Fin.snoc q (0 : EuclideanSpace ℝ (Fin d)) :
        Fin (n + 1) → EuclideanSpace ℝ (Fin d)) + snocLastCLM n d y := by
    ext y a j
    rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
    · simp [snocLastCLM, Fin.castSucc_ne_last]
    · simp [snocLastCLM]
  rw [hfun]
  simpa using (hasFDerivAt_const (Fin.snoc q (0 : EuclideanSpace ℝ (Fin d))) x).fun_add
    (snocLastCLM n d).hasFDerivAt

private noncomputable def swapFinCLM (n d : ℕ) (k : Fin (n + 1)) :
    (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) where
  toFun := fun p ↦ p ∘ Equiv.swap k (Fin.last n)
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := continuous_pi fun _ ↦ continuous_apply _

private noncomputable def snocSwapEquiv (n N : ℕ) (k : Fin (n + 1)) :
    (Fin n → Fin N) × Fin N ≃ (Fin (n + 1) → Fin N) where
  toFun := fun p ↦ (Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n)
  invFun := fun j ↦
    (fun a : Fin n ↦ j ((Equiv.swap k (Fin.last n)) a.castSucc),
      j ((Equiv.swap k (Fin.last n)) (Fin.last n)))
  left_inv := fun ⟨j', i⟩ ↦ by
    ext a
    · simp
    · simp
  right_inv := fun j ↦ by
    ext a
    dsimp
    have hsnoc : ∀ x : Fin (n + 1),
        Fin.snoc (α := fun _ ↦ Fin N)
          (fun b : Fin n ↦ j ((Equiv.swap k (Fin.last n)) b.castSucc))
          (j ((Equiv.swap k (Fin.last n)) (Fin.last n))) x =
          j ((Equiv.swap k (Fin.last n)) x) := by
      intro x
      rcases Fin.eq_castSucc_or_eq_last x with ⟨b, rfl⟩ | rfl <;> simp
    rw [hsnoc, Equiv.swap_apply_self]

/-- Exact gradient of `simplexPotential n κ` at `X : Config d N`, expressed componentwise in
terms of the vertex gradient of `y ↦ Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2`. -/
theorem hasGradientAt_simplexPotential (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N) :
    HasGradientAt (simplexPotential n κ)
      (WithLp.toLp 2 fun i : Fin N ↦
        (κ / (2 * (N : ℝ) ^ n)) •
          ∑ j : Fin n → Fin N,
            ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
              Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i))
      X := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : (Fin (n + 1) → E) → ℝ := fun p ↦ Affine.simplexVol p ^ 2
  have hφ_diff : Differentiable ℝ φ :=
    (Affine.contDiff_simplexVol_sq (V := E) 1).differentiable one_ne_zero
  let L : (Fin (n + 1) → Fin N) → Config d N →L[ℝ] (Fin (n + 1) → E) := fun j ↦
    ContinuousLinearMap.pi fun k ↦ PiLp.proj 2 (fun _ : Fin N ↦ E) (j k)
  have hterm : ∀ j : Fin (n + 1) → Fin N,
      HasFDerivAt (fun Y : Config d N ↦ φ (L j Y)) ((fderiv ℝ φ (L j X)).comp (L j)) X :=
    fun j ↦ (hφ_diff (L j X)).hasFDerivAt.comp X (L j).hasFDerivAt
  have hsum :
      HasFDerivAt (fun Y : Config d N ↦ ∑ j : Fin (n + 1) → Fin N, φ (L j Y))
        (∑ j : Fin (n + 1) → Fin N, (fderiv ℝ φ (L j X)).comp (L j)) X :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hpot :
      HasFDerivAt (simplexPotential n κ)
        ((κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n)) •
          ∑ j : Fin (n + 1) → Fin N, (fderiv ℝ φ (L j X)).comp (L j)) X :=
    hsum.const_smul (κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n))
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hpot using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Finset.sum_apply, Function.comp_apply, smul_eq_mul]
  have hL : ∀ (j : Fin (n + 1) → Fin N) (Y : Config d N),
      L j Y = fun k ↦ Y (j k) := fun j Y ↦ rfl
  simp_rw [hL]
  have hcomp_deriv : ∀ (j : Fin (n + 1) → Fin N),
      fderiv ℝ φ (fun k ↦ X (j k)) (fun k ↦ v (j k)) =
        ∑ k : Fin (n + 1), fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k))) := by
    intro j
    have hv : (fun k ↦ v (j k)) = ∑ k : Fin (n + 1), Pi.single k (v (j k)) := by
      ext a c
      simp [Pi.single_apply]
    nth_rw 1 [hv]
    exact map_sum (fderiv ℝ φ (fun a ↦ X (j a))) _ Finset.univ
  simp_rw [hcomp_deriv]
  rw [Finset.sum_comm]
  have hslice : ∀ k : Fin (n + 1),
      (∑ j : Fin (n + 1) → Fin N,
          fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k)))) =
        ∑ i : Fin N, ∑ j' : Fin n → Fin N,
          ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j' a)) y)) (X i), v i⟫ := by
    intro k
    let σ := Equiv.swap k (Fin.last n)
    have hswap_φ : ∀ p : Fin (n + 1) → E, φ (swapFinCLM n d k p) = φ p := fun p ↦ by
      simp only [φ, swapFinCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [Affine.simplexVol_comp_equiv]
    have hswap_deriv : ∀ (p w : Fin (n + 1) → E),
        fderiv ℝ φ p w = fderiv ℝ φ (p ∘ σ) (w ∘ σ) := by
      intro p w
      have hc : HasFDerivAt (fun q ↦ φ (swapFinCLM n d k q))
          ((fderiv ℝ φ (swapFinCLM n d k p)).comp (swapFinCLM n d k)) p :=
        (hφ_diff _).hasFDerivAt.comp p (swapFinCLM n d k).hasFDerivAt
      have hfun : (fun q ↦ φ (swapFinCLM n d k q)) = φ := funext hswap_φ
      rw [hfun] at hc
      have heq := hc.unique (hφ_diff p).hasFDerivAt
      exact DFunLike.congr_fun heq w |>.symm
    have hsum_eq :
        (∑ j : Fin (n + 1) → Fin N,
            fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k)))) =
          ∑ p : (Fin n → Fin N) × Fin N,
            ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (p.1 a)) y)) (X p.2), v p.2⟫ := by
      refine (Fintype.sum_equiv (snocSwapEquiv n N k) _ _ fun ⟨j', i⟩ ↦ ?_).symm
      have hidx : (snocSwapEquiv n N k (j', i)) k = i := by
        simp [snocSwapEquiv]
      have hvec : (fun a ↦ X ((snocSwapEquiv n N k (j', i)) a)) ∘ σ =
          Fin.snoc (fun a ↦ X (j' a)) (X i) := by
        ext a c
        dsimp [snocSwapEquiv, σ]
        rw [Equiv.swap_apply_self]
        rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl <;> simp
      have hw : Pi.single k (v i) ∘ σ = Pi.single (Fin.last n) (v i) := by
        ext a c
        simp [Pi.single_apply, σ, Equiv.swap_apply_eq_iff]
      rw [hidx, hswap_deriv, hvec, hw]
      have hsnoc_grad :
          HasFDerivAt (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j' a)) y))
            ((fderiv ℝ φ (Fin.snoc (fun a ↦ X (j' a)) (X i))).comp (snocLastCLM n d)) (X i) :=
        (hφ_diff _).hasFDerivAt.comp (X i) (hasFDerivAt_snoc (fun a ↦ X (j' a)) (X i))
      have hgrad_eq :
          ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j' a)) y)) (X i), v i⟫ =
            fderiv ℝ φ (Fin.snoc (fun a ↦ X (j' a)) (X i)) (snocLastCLM n d (v i)) := by
        rw [inner_gradient_left, hsnoc_grad.fderiv]
        rfl
      change ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j' a)) y)) (X i), v i⟫ =
        fderiv ℝ φ (Fin.snoc (fun a ↦ X (j' a)) (X i)) (snocLastCLM n d (v i))
      exact hgrad_eq
    rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hinner_lhs :
      (∑ i : Fin N,
          ⟪(κ / (2 * (N : ℝ) ^ n)) •
            ∑ j : Fin n → Fin N,
              ∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j a)) y)) (X i), v i⟫) =
        (κ / (2 * (N : ℝ) ^ n)) *
          ∑ i : Fin N, ∑ j : Fin n → Fin N,
            ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j a)) y)) (X i), v i⟫ := by
    simp_rw [real_inner_smul_left, sum_inner, ← Finset.mul_sum]
  rw [hinner_lhs, ← mul_assoc]
  congr 1
  field_simp
  push_cast
  ring

/-- Componentwise formula for `∇ (simplexPotential n κ) X i`. -/
theorem gradient_simplexPotential_apply (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N)
    (i : Fin N) :
    ∇ (simplexPotential n κ) X i =
      (κ / (2 * (N : ℝ) ^ n)) •
        ∑ j : Fin n → Fin N,
          ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
            Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i) := by
  rw [(hasGradientAt_simplexPotential n κ X).gradient]

/-- Exact gradient of the `i`-th coordinate slice of `simplexPotential n κ` matches
`∇ (simplexPotential n κ) X i`. -/
theorem hasGradientAt_simplexPotential_component (n : ℕ) (κ : ℝ) {d N : ℕ}
    (X : Config d N) (i : Fin N) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        simplexPotential n κ (WithLp.toLp 2 (Function.update (WithLp.ofLp X) i y)))
      ((κ / (2 * (N : ℝ) ^ n)) •
        ∑ j : Fin n → Fin N,
          ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
            Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i))
      (X i) := by
  let E := EuclideanSpace ℝ (Fin d)
  let singleCLM : E →L[ℝ] Config d N :=
    { toFun := fun w ↦ WithLp.toLp 2 (Pi.single i w)
      map_add' := fun a b ↦ PiLp.ext fun k ↦ by
        by_cases hk : k = i <;> simp [hk]
      map_smul' := fun c a ↦ PiLp.ext fun k ↦ by
        by_cases hk : k = i <;> simp [hk]
      cont := by
        refine (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin N ↦ E)).symm.continuous.comp (continuous_pi fun k ↦ ?_)
        by_cases hk : k = i
        · subst hk
          simpa [Pi.single_apply] using continuous_id'
        · simpa [Pi.single_apply, hk] using continuous_const }
  have hsingle : ∀ (w : E) (k : Fin N),
      singleCLM w k = if k = i then w else 0 := fun w k ↦ by
    change Pi.single (M := fun _ : Fin N ↦ E) i w k = if k = i then w else 0
    simp [Pi.single_apply]
  have hupd_eq :
      (fun y : E ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp X) i y)) =
        fun y : E ↦ (X - singleCLM (X i)) + singleCLM y := by
    ext y k j
    rw [PiLp.add_apply, PiLp.sub_apply, hsingle, hsingle]
    by_cases hk : k = i
    · subst hk
      simp [Function.update]
    · simp [Function.update, hk]
  have hupd_fderiv :
      HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp X) i y))
        singleCLM (X i) := by
    rw [hupd_eq]
    simpa using (hasFDerivAt_const (X - singleCLM (X i)) (X i)).fun_add singleCLM.hasFDerivAt
  have hx_eq : WithLp.toLp 2 (Function.update (WithLp.ofLp X) i (X i)) = X := by
    ext k j
    by_cases hk : k = i <;> simp [Function.update, hk]
  have hgrad_pot : HasFDerivAt (simplexPotential n κ)
      (InnerProductSpace.toDual ℝ (Config d N) (∇ (simplexPotential n κ) X))
      (WithLp.toLp 2 (Function.update (WithLp.ofLp X) i (X i))) := by
    rw [hx_eq]
    have hg := (hasGradientAt_simplexPotential n κ X).hasFDerivAt
    rw [← (hasGradientAt_simplexPotential n κ X).gradient] at hg
    exact hg
  have hcomp := hgrad_pot.comp (X i) hupd_fderiv
  have hgrad_at :
      HasFDerivAt
        (fun y : E ↦
          simplexPotential n κ (WithLp.toLp 2 (Function.update (WithLp.ofLp X) i y)))
        (InnerProductSpace.toDual ℝ E (∇ (simplexPotential n κ) X i)) (X i) := by
    change HasFDerivAt
      (simplexPotential n κ ∘ fun y : E ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp X) i y))
      (InnerProductSpace.toDual ℝ E (∇ (simplexPotential n κ) X i)) (X i)
    convert hcomp using 1
    ext w
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply]
    change ⟪∇ (simplexPotential n κ) X i, w⟫ =
      ∑ k : Fin N, ⟪∇ (simplexPotential n κ) X k, singleCLM w k⟫
    simp_rw [hsingle]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← gradient_simplexPotential_apply]
  simpa using hgrad_at.hasGradientAt

/-- Explicit orthogonal-projection formula for `∇ (simplexPotential (m + 1) κ) X i` using the
base-and-height decomposition. -/
theorem gradient_simplexPotential_succ_apply (m : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N)
    (i : Fin N) :
    ∇ (simplexPotential (m + 1) κ) X i =
      (κ / ((N : ℝ) ^ (m + 1) * ((m + 1 : ℝ) ^ 2))) •
        ∑ j : Fin (m + 1) → Fin N,
          Affine.simplexVol (fun a ↦ X (j a)) ^ 2 •
            (X i - (EuclideanGeometry.orthProj
              (affineSpan ℝ (Set.range fun a ↦ X (j a)))
              ⟨X (j 0), subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ (X i) :
              EuclideanSpace ℝ (Fin d))) := by
  rw [gradient_simplexPotential_apply]
  have hterm : ∀ j : Fin (m + 1) → Fin N,
      ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
          Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i) =
        (2 / ((m + 1 : ℝ) ^ 2) * Affine.simplexVol (fun a ↦ X (j a)) ^ 2) •
          (X i - (EuclideanGeometry.orthProj
            (affineSpan ℝ (Set.range fun a ↦ X (j a)))
            ⟨X (j 0), subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ (X i) :
            EuclideanSpace ℝ (Fin d))) := by
    intro j
    exact (Affine.hasGradientAt_simplexVol_snoc_sq (fun a ↦ X (j a)) (X i)).gradient
  simp_rw [hterm]
  have hfactor : ∀ j : Fin (m + 1) → Fin N,
      (2 / ((m + 1 : ℝ) ^ 2) * Affine.simplexVol (fun a ↦ X (j a)) ^ 2) •
          (X i - (EuclideanGeometry.orthProj
            (affineSpan ℝ (Set.range fun a ↦ X (j a)))
            ⟨X (j 0), subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ (X i) :
            EuclideanSpace ℝ (Fin d))) =
        (2 / ((m + 1 : ℝ) ^ 2)) •
          (Affine.simplexVol (fun a ↦ X (j a)) ^ 2 •
            (X i - (EuclideanGeometry.orthProj
              (affineSpan ℝ (Set.range fun a ↦ X (j a)))
              ⟨X (j 0), subset_affineSpan ℝ _ ⟨0, rfl⟩⟩ (X i) :
              EuclideanSpace ℝ (Fin d)))) := by
    intro j
    rw [smul_smul]
  simp_rw [hfactor, ← Finset.smul_sum, smul_smul]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  rw [show (N : ℝ) ^ (m + 1) * (m + 1 : ℝ) ^ 2 = ((N : ℝ) * (N : ℝ) ^ m) * ((m + 1 : ℝ) ^ 2)
    by rw [pow_succ']]
  rw [show (N : ℝ) ^ (m + 1) = (N : ℝ) * (N : ℝ) ^ m by rw [pow_succ']]
  simp only [mul_inv]
  ring

/-- Orthogonal-projection formula for `∇ (simplexPotential n κ) X i` when `1 ≤ n`. -/
theorem gradient_simplexPotential_apply_of_one_le {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) {d N : ℕ}
    (X : Config d N) (i : Fin N) :
    ∇ (simplexPotential n κ) X i =
      (κ / ((N : ℝ) ^ n * (n : ℝ) ^ 2)) •
        ∑ j : Fin n → Fin N,
          Affine.simplexVol
              (fun a : Fin ((n - 1) + 1) ↦ X (j (finCongr (Nat.sub_add_cancel hn) a))) ^
              2 •
            (X i - (EuclideanGeometry.orthProj
              (affineSpan ℝ (Set.range fun a : Fin n ↦ X (j a)))
              ⟨X (j ⟨0, hn⟩), subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩⟩ (X i) :
              EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [gradient_simplexPotential_succ_apply]
  congr 1
  push_cast
  ring

/-- `simplexPotential n κ` is `C^m` on `Config d N` for every smoothness order `m : WithTop ℕ∞`
(including `∞` and `ω`). -/
theorem contDiff_simplexPotential (n : ℕ) (κ : ℝ) {d N : ℕ} (m : WithTop ℕ∞) :
    ContDiff ℝ m (simplexPotential n κ (d := d) (N := N)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : (Fin (n + 1) → Fin N) → Config d N →L[ℝ] (Fin (n + 1) → E) := fun j ↦
    ContinuousLinearMap.pi fun k ↦ PiLp.proj 2 (fun _ : Fin N ↦ E) (j k)
  change ContDiff ℝ m fun X : Config d N ↦
    (κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n)) •
      ∑ j : Fin (n + 1) → Fin N, Affine.simplexVol (L j X) ^ 2
  refine ContDiff.const_smul _ (ContDiff.sum fun j _ ↦ ?_)
  exact (Affine.contDiff_simplexVol_sq m).comp (L j).contDiff

/-- Multivariate polynomial on `Fin (N * d)` representing `simplexPotential n κ` via
Cayley–Menger coordinate polynomials. -/
noncomputable def simplexPotentialPoly (n : ℕ) (κ : ℝ) (d N : ℕ) :
    MvPolynomial (Fin (N * d)) ℝ :=
  MvPolynomial.C (κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n)) *
    ∑ j : Fin (n + 1) → Fin N,
      MvPolynomial.rename (fun ik : Fin (n + 1) × Fin d ↦ finProdFinEquiv (j ik.1, ik.2))
        (Affine.cayleyMengerVolumeSqPoly n d)

/-- Definitional unfolding of `simplexPotentialPoly`. -/
theorem simplexPotentialPoly_def (n : ℕ) (κ : ℝ) (d N : ℕ) :
    simplexPotentialPoly n κ d N =
      MvPolynomial.C (κ / (2 * (n + 1 : ℝ) * (N : ℝ) ^ n)) *
        ∑ j : Fin (n + 1) → Fin N,
          MvPolynomial.rename (fun ik : Fin (n + 1) × Fin d ↦ finProdFinEquiv (j ik.1, ik.2))
            (Affine.cayleyMengerVolumeSqPoly n d) :=
  rfl

/-- Evaluation of `simplexPotentialPoly n κ d N` at the flattened Euclidean coordinates of `X`
equals `simplexPotential n κ X`. -/
theorem simplexPotential_eq_eval_poly (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N) :
    simplexPotential n κ X =
      MvPolynomial.eval (WithLp.ofLp (configEquivEuclidean d N X))
        (simplexPotentialPoly n κ d N) := by
  rw [simplexPotential_def, simplexPotentialPoly_def, map_mul, MvPolynomial.eval_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.eval_rename, Affine.simplexVol_sq_eq_eval_cayleyMengerVolumeSqPoly]
  congr 2
  funext ik
  exact (configEquivEuclidean_apply_finProdFinEquiv d N X (j ik.1) ik.2).symm

private lemma simplexVol_smul_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (c : ℝ) (p : Fin (n + 1) → V) :
    Affine.simplexVol (c • p) ^ 2 = c ^ (2 * n) * Affine.simplexVol p ^ 2 := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 := Affine.simplexVol_sq_eq_gram_det (c • p)
  have h2 := Affine.simplexVol_sq_eq_gram_det p
  have hgram :
      Matrix.gram ℝ (fun i : Fin n ↦ (c • p) i.succ -ᵥ (c • p) 0) =
        (c ^ 2) • Matrix.gram ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.smul_apply, Pi.smul_apply, vsub_eq_sub, ← smul_sub,
      inner_smul_left, inner_smul_right, smul_eq_mul, starRingEnd_apply, star_trivial]
    ring
  rw [hgram, Matrix.det_smul, Fintype.card_fin, ← h2] at h1
  have hmul : (n.factorial : ℝ) ^ 2 * Affine.simplexVol (c • p) ^ 2 =
      (n.factorial : ℝ) ^ 2 * (c ^ (2 * n) * Affine.simplexVol p ^ 2) := by
    calc
      (n.factorial : ℝ) ^ 2 * Affine.simplexVol (c • p) ^ 2
          = ((n.factorial : ℝ) * Affine.simplexVol (c • p)) ^ 2 := by ring
      _ = (c ^ 2) ^ n * ((n.factorial : ℝ) * Affine.simplexVol p) ^ 2 := h1
      _ = (n.factorial : ℝ) ^ 2 * (c ^ (2 * n) * Affine.simplexVol p ^ 2) := by
          rw [← pow_mul, mul_comm 2 n, mul_pow]
          ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hfac) hmul

/-- Positive-integer degree `2 * n` homogeneity of `simplexPotential n κ`. -/
theorem simplexPotential_smul (n : ℕ) (κ : ℝ) {d N : ℕ} (c : ℝ) (X : Config d N) :
    simplexPotential n κ (c • X) = c ^ (2 * n) * simplexPotential n κ X := by
  simp only [simplexPotential_def]
  have hterm : ∀ j : Fin (n + 1) → Fin N,
      Affine.simplexVol (fun k ↦ (c • X) (j k)) ^ 2 =
        c ^ (2 * n) * Affine.simplexVol (fun k ↦ X (j k)) ^ 2 := by
    intro j
    exact simplexVol_smul_sq c (fun k ↦ X (j k))
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Euler's homogeneous function identity for `simplexPotential n κ`:
`⟪X, ∇ (simplexPotential n κ) X⟫ = (2 * n) * simplexPotential n κ X`. -/
theorem inner_gradient_simplexPotential_self (n : ℕ) (κ : ℝ) {d N : ℕ} (X : Config d N) :
    ⟪X, ∇ (simplexPotential n κ) X⟫ = (2 * n : ℝ) * simplexPotential n κ X := by
  let φ : ℝ → ℝ := fun c ↦ simplexPotential n κ (c • X)
  have hdiff_pot : DifferentiableAt ℝ (simplexPotential n κ) X :=
    (contDiff_simplexPotential n κ 1).differentiable one_ne_zero X
  have hgrad_pot : HasGradientAt (simplexPotential n κ) (∇ (simplexPotential n κ) X) X :=
    hdiff_pot.hasGradientAt
  have hcurve : HasDerivAt (fun c : ℝ ↦ c • X) X (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const X
  have hd1 : HasDerivAt φ ⟪∇ (simplexPotential n κ) X, X⟫ (1 : ℝ) := by
    have hcomp := ((one_smul ℝ X).symm ▸ hgrad_pot.hasFDerivAt).comp_hasDerivAt (1 : ℝ) hcurve
    change HasDerivAt (simplexPotential n κ ∘ fun c : ℝ ↦ c • X) ⟪∇ (simplexPotential n κ) X, X⟫
      (1 : ℝ)
    convert hcomp using 1
    simp
  have hd2 : HasDerivAt φ ((2 * n : ℝ) * simplexPotential n κ X) (1 : ℝ) := by
    have hpow : HasDerivAt (fun c : ℝ ↦ c ^ (2 * n) * simplexPotential n κ X)
        ((((2 * n : ℕ) : ℝ) * (1 : ℝ) ^ (2 * n - 1)) * simplexPotential n κ X) (1 : ℝ) :=
      (hasDerivAt_pow (2 * n) (1 : ℝ)).mul_const (simplexPotential n κ X)
    have heq : φ = fun c : ℝ ↦ c ^ (2 * n) * simplexPotential n κ X :=
      funext fun c ↦ simplexPotential_smul n κ c X
    rw [heq]
    convert hpow using 1
    push_cast
    simp
  rw [real_inner_comm]
  exact hd1.unique hd2

/-- A curve `X : ℝ → Config d N` is a solution on `[0, ∞)` of the `n`-simplex gradient flow
ODE if it is continuous on `[0, ∞)` and satisfies `HasDerivAt X (-∇ (simplexPotential n κ) (X t)) t`
for every `t > 0`. -/
def IsSimplexFlowSolution (n : ℕ) (κ : ℝ) {d N : ℕ} (X : ℝ → Config d N) : Prop :=
  ContinuousOn X (Set.Ici 0) ∧
    ∀ t ∈ Set.Ioi 0, HasDerivAt X (-∇ (simplexPotential n κ) (X t)) t

/-- Definitional unfolding of `IsSimplexFlowSolution`. -/
theorem isSimplexFlowSolution_def (n : ℕ) (κ : ℝ) {d N : ℕ} (X : ℝ → Config d N) :
    IsSimplexFlowSolution n κ X ↔
      ContinuousOn X (Set.Ici 0) ∧
        ∀ t ∈ Set.Ioi 0, HasDerivAt X (-∇ (simplexPotential n κ) (X t)) t :=
  Iff.rfl

/-- Characterization of `IsSimplexFlowSolution`. -/
theorem isSimplexFlowSolution_iff (n : ℕ) (κ : ℝ) {d N : ℕ} (X : ℝ → Config d N) :
    IsSimplexFlowSolution n κ X ↔
      ContinuousOn X (Set.Ici 0) ∧
        ∀ t ∈ Set.Ioi 0, HasDerivAt X (-∇ (simplexPotential n κ) (X t)) t :=
  Iff.rfl

/-- Exact time derivative of `‖X t‖ ^ 2` along any `IsSimplexFlowSolution`. -/
theorem hasDerivAt_norm_sq_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ ‖X s‖ ^ 2) (-4 * (n : ℝ) * simplexPotential n κ (X t)) t := by
  have hd := (hX.2 t ht).norm_sq
  convert hd using 1
  rw [inner_neg_right, inner_gradient_simplexPotential_self]
  ring

/-- For `0 ≤ κ`, `t ↦ ‖X t‖ ^ 2` is non-increasing on `[0, ∞)` along any
`IsSimplexFlowSolution`. -/
theorem norm_sq_antitoneOn_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) :
    AntitoneOn (fun t ↦ ‖X t‖ ^ 2) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (hX.1.norm.pow 2)
    (f' := fun t ↦ -4 * (n : ℝ) * simplexPotential n κ (X t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_norm_sq_of_isSimplexFlowSolution hX ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hpot := simplexPotential_nonneg n hκ (X t)
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

/-- For `0 ≤ κ`, `t ↦ ‖X t‖` is non-increasing on `[0, ∞)` along any
`IsSimplexFlowSolution`. -/
theorem norm_antitoneOn_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) :
    AntitoneOn (fun t ↦ ‖X t‖) (Set.Ici 0) := by
  intro s hs t ht hst
  have hsq := norm_sq_antitoneOn_of_isSimplexFlowSolution hκ hX hs ht hst
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Exact time derivative of `simplexPotential n κ (X t)` along any
`IsSimplexFlowSolution`. -/
theorem hasDerivAt_simplexPotential_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
    HasDerivAt (fun s ↦ simplexPotential n κ (X s))
      (-(‖∇ (simplexPotential n κ) (X t)‖ ^ 2)) t := by
  have hdiff : DifferentiableAt ℝ (simplexPotential n κ) (X t) :=
    (contDiff_simplexPotential n κ 1).differentiable one_ne_zero (X t)
  have hd := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hX.2 t ht)
  change HasDerivAt (simplexPotential n κ ∘ X) (-(‖∇ (simplexPotential n κ) (X t)‖ ^ 2)) t
  convert hd using 1
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Along any `IsSimplexFlowSolution`, the potential `t ↦ simplexPotential n κ (X t)` is
non-increasing on `[0, ∞)`. -/
theorem simplexPotential_antitoneOn_of_isSimplexFlowSolution {n : ℕ} {κ : ℝ} {d N : ℕ}
    {X : ℝ → Config d N} (hX : IsSimplexFlowSolution n κ X) :
    AntitoneOn (fun t ↦ simplexPotential n κ (X t)) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun t ↦ simplexPotential n κ (X t)) (Set.Ici 0) :=
    (contDiff_simplexPotential n κ 1).continuous.comp_continuousOn hX.1
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (f' := fun t ↦ -(‖∇ (simplexPotential n κ) (X t)‖ ^ 2))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_simplexPotential_of_isSimplexFlowSolution hX ht).hasDerivWithinAt
  · exact neg_nonpos.mpr (sq_nonneg _)

/-- Global existence and uniqueness on `[0, ∞)` of the `n`-simplex gradient flow solution for
nonnegative coupling `0 ≤ κ` and arbitrary initial data `X₀ : Config d N`. -/
theorem exists_unique_isSimplexFlowSolution {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ}
    (X₀ : Config d N) :
    ∃ X : ℝ → Config d N,
      X 0 = X₀ ∧
      IsSimplexFlowSolution n κ X ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-∇ (simplexPotential n κ) (X t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖X t‖ ≤ ‖X₀‖) ∧
      ∀ Y : ℝ → Config d N, Y 0 = X₀ → IsSimplexFlowSolution n κ Y →
        ∀ t : ℝ, 0 ≤ t → Y t = X t := by
  let R : ℝ := ‖X₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let F : Config d N → Config d N := fun X ↦ -∇ (simplexPotential n κ) X
  have hpot_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (simplexPotential n κ (d := d) (N := N)) :=
    contDiff_simplexPotential n κ 2
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ (simplexPotential n κ (d := d) (N := N))) :=
    (contDiff_succ_iff_fderiv.mp hpot_c2).2.2
  have hgrad_c1 : ContDiff ℝ 1 (∇ (simplexPotential n κ (d := d) (N := N))) := by
    have hfun : ∇ (simplexPotential n κ (d := d) (N := N)) =
        (InnerProductSpace.toDual ℝ (Config d N)).symm ∘
          fderiv ℝ (simplexPotential n κ (d := d) (N := N)) := rfl
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ (Config d N)).symm.contDiff.comp hfderiv_c1
  have hF_c1 : ContDiff ℝ 1 F := hgrad_c1.neg
  have hF_diff : Differentiable ℝ F := hF_c1.differentiable one_ne_zero
  have hF_cont : Continuous (fderiv ℝ F) := hF_c1.continuous_fderiv one_ne_zero
  have hcompact : IsCompact (Metric.closedBall (0 : Config d N) R) := by
    let e := configEquivEuclidean d N
    have himg : e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (N * d))) R =
        Metric.closedBall (0 : Config d N) R := by
      ext X
      simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [e.symm.norm_map] using hy
      · intro hX
        refine ⟨e X, ?_, e.symm_apply_apply X⟩
        simpa [e.norm_map] using hX
    rw [← himg]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N * d))) R).image e.symm.continuous
  have hne : (Metric.closedBall (0 : Config d N) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨Xmax, _, hmax⟩ := hcompact.exists_isMaxOn hne hF_cont.nnNorm.continuousOn
  let K₀ : ℝ≥0 := ‖fderiv ℝ F Xmax‖₊
  have hF_lip : LipschitzOnWith K₀ F (Metric.closedBall 0 R) :=
    (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun X _ ↦ hF_diff X) (fun X hX ↦ hmax hX)
  let v : Config d N → Config d N := F ∘ TauCeti.centeredRadialRetraction 0 R
  have hv : LipschitzWith (K₀ * 2) v := hF_lip.comp_centeredRadialRetraction hR_pos.le
  let γ : ℝ → Config d N := ODE.globalSolution v hv X₀
  have hγ_zero : γ 0 = X₀ := ODE.globalSolution_zero v hv X₀
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply v hv X₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := ODE.hasDerivAt_globalSolution v hv X₀
  have hγ_bound : ∀ t : ℝ, 0 ≤ t → ‖γ t‖ < ‖X₀‖ + 1 / 2 := by
    let r : ℝ := ‖X₀‖ + 1 / 2
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ r ≤ ‖γ t‖}
    have hS_ne : S.Nonempty := hnot
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (isClosed_le continuous_const hγ_cont.norm)
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_ne : t₁ ≠ 0 := by
      intro h0
      have hle : r ≤ ‖γ 0‖ := h0 ▸ ht₁_mem.2
      rw [hγ_zero] at hle
      dsimp [r] at hle
      linarith
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (Ne.symm ht₁_ne)
    have hlt_R : ∀ s ∈ Set.Ioo 0 t₁, ‖γ s‖ ≤ R := by
      intro s hs
      have hnot_mem : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
      have hs_lt : ‖γ s‖ < r := by
        by_contra hge
        exact hnot_mem ⟨hs.1.le, not_lt.mp hge⟩
      linarith [show r < R by dsimp [r, R]; linarith]
    have hnorm_deriv : ∀ s ∈ interior (Set.Icc 0 t₁),
        HasDerivWithinAt (fun u ↦ ‖γ u‖ ^ 2) (-4 * (n : ℝ) * simplexPotential n κ (γ s))
          (interior (Set.Icc 0 t₁)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hmem_ball : γ s ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hlt_R s hs
      have hv_eq : v (γ s) = F (γ s) := by
        simp only [v, Function.comp_apply, TauCeti.centeredRadialRetraction_of_mem_closedBall
          hmem_ball]
      have hds : HasDerivAt γ (-∇ (simplexPotential n κ) (γ s)) s := by
        simpa [F, hv_eq] using hγ_deriv s
      have hnsq := hds.norm_sq
      convert hnsq.hasDerivWithinAt using 1
      rw [inner_neg_right, inner_gradient_simplexPotential_self]
      ring
    have hanti : AntitoneOn (fun u ↦ ‖γ u‖ ^ 2) (Set.Icc 0 t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁)
        (hγ_cont.norm.pow 2).continuousOn
        (f' := fun u ↦ -4 * (n : ℝ) * simplexPotential n κ (γ u)) hnorm_deriv fun s _ ↦ ?_
      have hpot := simplexPotential_nonneg n hκ (γ s)
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hsq_le : ‖γ t₁‖ ^ 2 ≤ ‖γ 0‖ ^ 2 :=
      hanti (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    have hle_init : ‖γ t₁‖ ≤ ‖X₀‖ := by
      rw [hγ_zero] at hsq_le
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
    have hr_le : r ≤ ‖γ t₁‖ := ht₁_mem.2
    dsimp [r] at hr_le
    linarith
  have hγ_deriv_pos : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (-∇ (simplexPotential n κ) (γ t)) t := by
    intro t ht
    have hmem_ball : γ t ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hγ_bound t ht).le.trans (by dsimp [R]; linarith)
    have hv_eq : v (γ t) = F (γ t) := by
      simp only [v, Function.comp_apply,
        TauCeti.centeredRadialRetraction_of_mem_closedBall hmem_ball]
    simpa [F, hv_eq] using hγ_deriv t
  have hγ_sol : IsSimplexFlowSolution n κ γ :=
    ⟨hγ_cont.continuousOn, fun t ht ↦ hγ_deriv_pos t ht.le⟩
  have hγ_norm : ∀ t : ℝ, 0 ≤ t → ‖γ t‖ ≤ ‖X₀‖ := by
    intro t ht
    simpa [hγ_zero] using norm_antitoneOn_of_isSimplexFlowSolution hκ hγ_sol self_mem_Ici ht ht
  refine ⟨γ, hγ_zero, hγ_sol, hγ_deriv_pos, hγ_norm, ?_⟩
  intro Y hY0 hY
  have hY_v : ∀ t ∈ Set.Ioi 0, HasDerivAt Y (v (Y t)) t := by
    intro t ht
    have hnormY : ‖Y t‖ ≤ ‖X₀‖ := by
      simpa [hY0] using norm_antitoneOn_of_isSimplexFlowSolution hκ hY self_mem_Ici ht.le ht.le
    have hmem_ball : Y t ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnormY.trans (by dsimp [R]; linarith)
    have hv_eq : v (Y t) = F (Y t) := by
      simp only [v, Function.comp_apply,
        TauCeti.centeredRadialRetraction_of_mem_closedBall hmem_ball]
    simpa [F, hv_eq] using hY.2 t ht
  exact ode_unique_Ici_zero hv hY.1 hY_v hγ_cont.continuousOn (fun t _ ↦ hγ_deriv t)
    (hY0.trans hγ_zero.symm)

end SimplexPotential

end Papers.arxiv_2211_13001
