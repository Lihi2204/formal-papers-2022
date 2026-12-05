module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v1), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09656.ChainFramework
public import Papers.arxiv_2201_09656.QuotientGeometry
public import Papers.arxiv_2201_09656.SmoothLayer

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Embedding-Plus-Submersion Counterexample (`nonSubmersionSoftplusNet`)

This module formalizes a full-rank $1 \to 2 \to 1$ smooth softplus neural network refuting the
Section 4 claims of Alessandro Benfenati and Alessio Marta, *A singular Riemannian geometry
approach to Deep Neural Networks I. Theoretical foundations* (`arXiv:2201.09656v1`), that
Assumption 2 (`\label{as_2}`) alone makes the composite network map $\mathcal{N}$ a submersion,
that $\dim \ker g^{(0)}$ is constant, or that an embedding layer reflects metric equivalence
$\sim_1$ back to $\sim_0$.

## Main declarations

* `Papers.«arxiv-2201.09656».feedforwardSoftplusLayer`: softplus feedforward layer with zero bias
  into $(0, \infty)^{d_{\mathrm{out}}}$.
* `Papers.«arxiv-2201.09656».nonSubmersionSoftplusNet`: full-rank $1 \to 2 \to 1$ softplus network.
* `Papers.«arxiv-2201.09656».nonSubmersionSoftplusNet_hasFullRank`,
  `Papers.«arxiv-2201.09656».nonSubmersionSoftplusNet_satisfiesAssumption2`: Assumption 2
  verification.
* `Papers.«arxiv-2201.09656».nonSubmersionSoftplusNet_not_isSubmersion_networkMap`: refutation that
  Assumption 2 guarantees $\mathcal{N}_0$ is a submersion.
* `Papers.«arxiv-2201.09656».nonSubmersionSoftplusNet_nullSubspace_finrank_nonconstant`: proof that
  $\dim \ker g^{(0)}_0 = 1$ while $\dim \ker g^{(0)}_1 = 0$.
* `Papers.«arxiv-2201.09656».nonSubmersionSoftplusNet_layer_indistinguishable_not_iff`: refutation
  that an embedding layer $\Lambda_1$ reflects $\sim_1$ back to $\sim_0$.

## Source correspondence

* Section 4 prose (`Manuscript.tex` lines 689–713): `nonSubmersionSoftplusNet`,
  `nonSubmersionSoftplusNet_satisfiesAssumption2`,
  `nonSubmersionSoftplusNet_not_isSubmersion_networkMap`,
  `nonSubmersionSoftplusNet_nullSubspace_finrank_nonconstant`,
  `nonSubmersionSoftplusNet_layer_indistinguishable_not_iff`.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2201_09656

private def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)
private theorem clamp01_mem (s : ℝ) : clamp01 s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private theorem clamp01_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp01 s = s := by
  simp [clamp01, min_eq_right hs.2, max_eq_right hs.1]

/-- Feedforward softplus layer with zero bias and target $(0, \infty)^{d_{\mathrm{out}}}$. -/
@[expose] def feedforwardSoftplusLayer {d_in d_out : ℕ} (A : Matrix (Fin d_out) (Fin d_in) ℝ) :
    SmoothLayer d_in d_out :=
  { weights := A, bias := 0, targetOpen := openPositiveOrthant d_out
    targetNonempty := instNonemptyOpenPositiveOrthant d_out
    targetConnected := instConnectedOpenPositiveOrthant d_out
    activation := piSoftplusDiffeomorph d_out }

/-- Weight matrix of `feedforwardSoftplusLayer A`. -/
@[simp] theorem feedforwardSoftplusLayer_weights {d_in d_out : ℕ}
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) :
    (feedforwardSoftplusLayer A).weights = A := by
  rfl

/-- Bias vector of `feedforwardSoftplusLayer A`. -/
@[simp] theorem feedforwardSoftplusLayer_bias {d_in d_out : ℕ}
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) :
    (feedforwardSoftplusLayer A).bias = 0 := by
  rfl

/-- Open target manifold of `feedforwardSoftplusLayer A`. -/
theorem feedforwardSoftplusLayer_targetOpen {d_in d_out : ℕ}
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) :
    (feedforwardSoftplusLayer A).targetOpen = openPositiveOrthant d_out := by
  rfl

/-- Activation diffeomorphism of `feedforwardSoftplusLayer A`. -/
@[simp] theorem feedforwardSoftplusLayer_activation {d_in d_out : ℕ}
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) :
    (feedforwardSoftplusLayer A).activation = piSoftplusDiffeomorph d_out := by
  rfl

/-- Coordinate evaluation formula for `feedforwardSoftplusLayer A`. -/
theorem feedforwardSoftplusLayer_eval_coord {d_in d_out : ℕ}
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) (x : EuclideanSpace ℝ (Fin d_in)) (i : Fin d_out) :
    ((feedforwardSoftplusLayer A).eval x).1 i = softplus (∑ j : Fin d_in, A i j * x j) := by
  rw [SmoothLayer.eval_apply]
  change ((piSoftplusDiffeomorph d_out ((feedforwardSoftplusLayer A).affineMap x) :
    EuclideanSpace ℝ (Fin d_out)) i) = _
  rw [piSoftplusDiffeomorph_apply_coord, SmoothLayer.affineMap_apply_coord,
    feedforwardSoftplusLayer_weights, feedforwardSoftplusLayer_bias]
  simp

/-- Full-rank $1 \to 2 \to 1$ softplus network whose first layer is a smooth embedding and whose
second layer is a smooth submersion, yet whose composite network map fails to be a submersion and
has nonconstant nullity. -/
@[expose] def nonSubmersionSoftplusNet : SmoothNeuralNetwork 2 where
  two_le := le_rfl
  dim i := match i.1 with | 0 => 1 | 1 => 2 | _ => 1
  inputOpen := univOpen 1
  inputNonempty := instNonemptyUnivOpen 1
  inputConnected := instConnectedUnivOpen 1
  layer
    | ⟨0, _⟩ => feedforwardSoftplusLayer (Matrix.of ![![(1 : ℝ)], ![-1]])
    | ⟨1, _⟩ => feedforwardSoftplusLayer (Matrix.of ![![(1 : ℝ), 1]])

/-- `nonSubmersionSoftplusNet` has full-rank weight matrices at every layer. -/
theorem nonSubmersionSoftplusNet_hasFullRank : nonSubmersionSoftplusNet.HasFullRank := by
  rw [SmoothNeuralNetwork.hasFullRank_iff]; intro i; fin_cases i
  · change (feedforwardSoftplusLayer (Matrix.of ![![(1 : ℝ)], ![-1]])).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_injective _ (by decide), feedforwardSoftplusLayer_weights]
    intro u v huv; ext j; fin_cases j
    simpa [Matrix.mulVec, dotProduct] using congrFun huv 0
  · change (feedforwardSoftplusLayer (Matrix.of ![![(1 : ℝ), 1]])).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_surjective _ (by decide), feedforwardSoftplusLayer_weights]
    refine fun y ↦ ⟨![y 0, 0], ?_⟩
    ext k; fin_cases k; simp [Matrix.mulVec, dotProduct]

/-- `nonSubmersionSoftplusNet` satisfies the general rank-dichotomy assumption on layer maps. -/
theorem nonSubmersionSoftplusNet_satisfiesAssumption2 :
    nonSubmersionSoftplusNet.toManifoldChain.SatisfiesAssumption2 :=
  nonSubmersionSoftplusNet.satisfiesAssumption2_of_hasFullRank nonSubmersionSoftplusNet_hasFullRank

private def spIn1 (x : nonSubmersionSoftplusNet.toManifoldChain.manifold 0) : univOpen 1 := x
private def spHid2 (q : nonSubmersionSoftplusNet.toManifoldChain.manifold 1) :
    openPositiveOrthant 2 := q
private def spOut1 (z : nonSubmersionSoftplusNet.toManifoldChain.manifold (Fin.last 2)) :
    openPositiveOrthant 1 := z
private def softplusInputOpen (t : ℝ) : univOpen 1 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), trivial⟩
private def softplusInput (t : ℝ) : nonSubmersionSoftplusNet.toManifoldChain.manifold 0 :=
  softplusInputOpen t
private def softplusInputProjOpen (x : univOpen 1) : ℝ := x.1 0
private def softplusInputProj (x : nonSubmersionSoftplusNet.toManifoldChain.manifold 0) : ℝ :=
  softplusInputProjOpen (spIn1 x)
private def softplusOutputCoordOpen (z : openPositiveOrthant 1) : ℝ := z.1 0
private def softplusOutputCoord
    (z : nonSubmersionSoftplusNet.toManifoldChain.manifold (Fin.last 2)) : ℝ :=
  softplusOutputCoordOpen (spOut1 z)
private def softplusNetScalar (t : ℝ) : ℝ := softplus (softplus t + softplus (-t))

private theorem softplusInput_proj (x : nonSubmersionSoftplusNet.toManifoldChain.manifold 0) :
    softplusInput (softplusInputProj x) = x := by
  change softplusInputOpen (softplusInputProjOpen (spIn1 x)) = spIn1 x
  exact Subtype.ext (by ext i; fin_cases i; rfl)

private theorem contMDiff_softplusInput :
    ContMDiff 𝓘(ℝ) (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim 0)) ∞ softplusInput := by
  change ContMDiff 𝓘(ℝ) (eucModel 1) ∞ softplusInputOpen
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (univOpen 1)]
  exact contMDiff_iff_contDiff.mpr (by rw [contDiff_piLp]; exact fun _ ↦ contDiff_id)

private theorem contMDiff_softplusInputProj :
    ContMDiff (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim 0)) 𝓘(ℝ) ∞
      softplusInputProj := by
  change ContMDiff (eucModel 1) 𝓘(ℝ) ∞ softplusInputProjOpen
  exact (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).contMDiff.comp contMDiff_subtype_val

private def softplusInputDiffeomorph :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim 0)⟯
      nonSubmersionSoftplusNet.toManifoldChain.manifold 0 where
  toFun := softplusInput; invFun := softplusInputProj
  left_inv _ := rfl; right_inv := softplusInput_proj
  contMDiff_toFun := contMDiff_softplusInput; contMDiff_invFun := contMDiff_softplusInputProj

private theorem surjective_mfderiv_softplusInput (t : ℝ) :
    Surjective (mfderiv 𝓘(ℝ) (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim 0))
      softplusInput t) := by
  change Surjective (mfderiv 𝓘(ℝ) (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim 0))
    softplusInputDiffeomorph t)
  rw [← softplusInputDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (softplusInputDiffeomorph.mfderivToContinuousLinearEquiv (by simp) t).surjective

private theorem contMDiff_softplusOutputCoord :
    ContMDiff (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim (Fin.last 2))) 𝓘(ℝ) ∞
      softplusOutputCoord := by
  change ContMDiff (eucModel 1) 𝓘(ℝ) ∞ softplusOutputCoordOpen
  exact (contDiff_piLp_apply (p := 2) (i := (0 : Fin 1))).contMDiff.comp contMDiff_subtype_val

private theorem injective_mvfderiv_softplusOutputCoord
    (z : nonSubmersionSoftplusNet.toManifoldChain.manifold (Fin.last 2)) :
    Injective (mvfderiv (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim (Fin.last 2)))
      softplusOutputCoord z) := by
  let z1 : openPositiveOrthant 1 := spOut1 z
  change Injective (mvfderiv (eucModel 1) softplusOutputCoordOpen z1)
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hproj_inj : Injective proj0 := fun u v huv ↦ by ext i; fin_cases i; exact huv
  have heq : softplusOutputCoordOpen = proj0 ∘ Subtype.val := rfl
  intro u v huv
  have h1 : mvfderiv (eucModel 1) (proj0 ∘ Subtype.val) z1 u =
      mvfderiv (eucModel 1) (proj0 ∘ Subtype.val) z1 v := by rw [← heq]; exact huv
  have hsub_mdiff : MDifferentiableAt (eucModel 1) (eucModel 1) Subtype.val z1 :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  rw [proj0.mvfderiv_comp_apply hsub_mdiff, proj0.mvfderiv_comp_apply hsub_mdiff,
    mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at h1
  exact (Manifold.IsImmersion.of_opens (openPositiveOrthant 1)).mfderiv_injective
    (n := ∞) (by simp) z1 (hproj_inj h1)

private theorem nonSubmersionSoftplusNet_layer0_coord (t : ℝ) :
    (spHid2 (nonSubmersionSoftplusNet.toManifoldChain.layer 0 (softplusInput t))).1 0 = softplus t ∧
      (spHid2 (nonSubmersionSoftplusNet.toManifoldChain.layer 0 (softplusInput t))).1 1 =
        softplus (-t) := by
  have hev : spHid2 (nonSubmersionSoftplusNet.toManifoldChain.layer 0 (softplusInput t)) =
      (feedforwardSoftplusLayer (Matrix.of ![![(1 : ℝ)], ![-1]])).eval (softplusInputOpen t).1 :=
    (nonSubmersionSoftplusNet.layerMap_apply 0 _).trans
      ((nonSubmersionSoftplusNet.layer 0).evalOn_apply _ _)
  rw [hev]
  exact ⟨by rw [feedforwardSoftplusLayer_eval_coord]; simp [softplusInputOpen],
    by rw [feedforwardSoftplusLayer_eval_coord]; simp [softplusInputOpen]⟩

private theorem nonSubmersionSoftplusNet_networkMap_scalar (t : ℝ) :
    softplusOutputCoord (nonSubmersionSoftplusNet.toManifoldChain.networkMap (softplusInput t)) =
      softplusNetScalar t := by
  let C := nonSubmersionSoftplusNet.toManifoldChain
  have hnet : C.networkMap (softplusInput t) = C.layer 1 (C.layer 0 (softplusInput t)) := by
    rw [ManifoldChain.networkMap_def]
    change C.transitionMap (0 : Fin 3) (2 : Fin 3) (by decide) (softplusInput t) = _
    rw [← C.transitionMap_comp_apply (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
      (by decide) (by decide)]
    exact (congrArg _ (congrFun (C.transitionMap_succ 0) (softplusInput t))).trans
      (congrFun (C.transitionMap_succ 1) (C.layer 0 (softplusInput t)))
  obtain ⟨h0, h1⟩ := nonSubmersionSoftplusNet_layer0_coord t
  have hev : spOut1 (C.layer 1 (C.layer 0 (softplusInput t))) =
      (feedforwardSoftplusLayer (Matrix.of ![![(1 : ℝ), 1]])).eval
        (spHid2 (C.layer 0 (softplusInput t))).1 :=
    (nonSubmersionSoftplusNet.layerMap_apply 1 _).trans
      ((nonSubmersionSoftplusNet.layer 1).evalOn_apply _ _)
  change (spOut1 (C.networkMap (softplusInput t))).1 0 = softplus (softplus t + softplus (-t))
  rw [hnet, hev, feedforwardSoftplusLayer_eval_coord]
  simp [Fin.sum_univ_two, C, h0, h1]

private theorem hasDerivAt_softplusNetScalar (t : ℝ) :
    HasDerivAt softplusNetScalar
      (Real.sigmoid (softplus t + softplus (-t)) * (Real.sigmoid t - Real.sigmoid (-t))) t := by
  have hneg : HasDerivAt (fun s : ℝ ↦ softplus (-s)) (-Real.sigmoid (-t)) t :=
    ((hasDerivAt_softplus (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
  have hsum : HasDerivAt (fun s : ℝ ↦ softplus s + softplus (-s))
      (Real.sigmoid t - Real.sigmoid (-t)) t :=
    ((hasDerivAt_softplus t).add hneg).congr_deriv (by ring)
  exact (hasDerivAt_softplus (softplus t + softplus (-t))).comp t hsum

private theorem mvfderiv_softplusNet_chain (t : ℝ) (c : TangentSpace 𝓘(ℝ, ℝ) t) :
    let C := nonSubmersionSoftplusNet.toManifoldChain
    mvfderiv (eucModel (C.dim (Fin.last 2))) softplusOutputCoord
        (C.networkMap (softplusInput t))
        (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap
          (softplusInput t) (mfderiv 𝓘(ℝ) (eucModel (C.dim 0)) softplusInput t c)) =
      (NormedSpace.fromTangentSpace t c) * deriv softplusNetScalar t := by
  intro C
  let w₁ := mfderiv 𝓘(ℝ) (eucModel (C.dim 0)) softplusInput t c
  let w₂ := mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap
    (softplusInput t) w₁
  have hc : mfderiv 𝓘(ℝ) 𝓘(ℝ) ((softplusOutputCoord ∘ C.networkMap) ∘ softplusInput) t c =
      mfderiv (eucModel (C.dim (Fin.last 2))) 𝓘(ℝ) softplusOutputCoord
        (C.networkMap (softplusInput t)) w₂ := by
    rw [mfderiv_comp_apply t
      ((contMDiff_softplusOutputCoord.comp C.contMDiff_networkMap).mdifferentiableAt (by simp))
      (contMDiff_softplusInput.mdifferentiableAt (by simp)) c,
      mfderiv_comp_apply (softplusInput t)
      (contMDiff_softplusOutputCoord.mdifferentiableAt (by simp))
      (C.contMDiff_networkMap.mdifferentiableAt (by simp)) w₁]
  have hmv : mvfderiv 𝓘(ℝ) ((softplusOutputCoord ∘ C.networkMap) ∘ softplusInput) t c =
      mvfderiv (eucModel (C.dim (Fin.last 2))) softplusOutputCoord
        (C.networkMap (softplusInput t)) w₂ :=
    congrArg (NormedSpace.fromTangentSpace (((softplusOutputCoord ∘ C.networkMap) ∘
      softplusInput) t)) hc
  have hfun : (softplusOutputCoord ∘ C.networkMap) ∘ softplusInput = softplusNetScalar :=
    funext nonSubmersionSoftplusNet_networkMap_scalar
  rw [← hmv, hfun, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, (hasDerivAt_softplusNetScalar t).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, ← (hasDerivAt_softplusNetScalar t).deriv,
    smul_eq_mul]

private theorem mfderiv_nonSubmersionSoftplusNet_zero :
    let C := nonSubmersionSoftplusNet.toManifoldChain
    mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap
      (softplusInput 0) = 0 := by
  intro C; ext v; obtain ⟨c, rfl⟩ := surjective_mfderiv_softplusInput 0 v
  apply injective_mvfderiv_softplusOutputCoord (C.networkMap (softplusInput 0))
  have hd0 : deriv softplusNetScalar 0 = 0 := by simpa using (hasDerivAt_softplusNetScalar 0).deriv
  rw [zero_apply, map_zero, mvfderiv_softplusNet_chain 0 c, hd0, mul_zero]

/-- An embedding layer followed by a submersion layer need not yield a submersion: the network map
of `nonSubmersionSoftplusNet` is not a smooth submersion. -/
theorem nonSubmersionSoftplusNet_not_isSubmersion_networkMap :
    ¬ Manifold.IsSubmersion
      (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim 0))
      (eucModel (nonSubmersionSoftplusNet.toManifoldChain.dim (Fin.last 2))) ∞
      nonSubmersionSoftplusNet.toManifoldChain.networkMap := by
  let C := nonSubmersionSoftplusNet.toManifoldChain
  intro hsub
  have hsurj := hsub.surjective_mfderiv (by simp) (softplusInput 0)
  rw [mfderiv_nonSubmersionSoftplusNet_zero] at hsurj
  obtain ⟨v, hv⟩ := hsurj (WithLp.toLp 2 (fun _ : Fin (C.dim (Fin.last 2)) ↦ (1 : ℝ)) :
    EuclideanSpace ℝ (Fin (C.dim (Fin.last 2))))
  have hv' : (0 : EuclideanSpace ℝ (Fin (C.dim (Fin.last 2)))) =
      WithLp.toLp 2 (fun _ : Fin (C.dim (Fin.last 2)) ↦ (1 : ℝ)) := hv
  have h0 : (0 : ℝ) = 1 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin (C.dim (Fin.last 2))) ↦ w ⟨0, by decide⟩) hv'
  exact zero_ne_one h0

/-- The null subspace $\ker g^{(0)}_x$ of `nonSubmersionSoftplusNet` has dimension $1$ at $0$ and
dimension $0$ at $1$, so $\dim \ker g^{(0)}$ is not constant on $M_0$. -/
theorem nonSubmersionSoftplusNet_nullSubspace_finrank_nonconstant :
    ∃ x₀ x₁ : nonSubmersionSoftplusNet.toManifoldChain.manifold 0,
      Module.finrank ℝ
          ((nonSubmersionSoftplusNet.toManifoldChain.pullbackMetric 0).nullSubspace x₀) = 1 ∧
        Module.finrank ℝ
          ((nonSubmersionSoftplusNet.toManifoldChain.pullbackMetric 0).nullSubspace x₁) = 0 := by
  let C := nonSubmersionSoftplusNet.toManifoldChain
  refine ⟨softplusInput 0, softplusInput 1, ?_, ?_⟩
  · have htop : (C.pullbackMetric 0).nullSubspace (softplusInput 0) = ⊤ := by
      rw [Submodule.eq_top_iff']; intro v
      rw [C.mem_nullSubspace_pullbackMetric_iff, C.tailMap_zero,
        mfderiv_nonSubmersionSoftplusNet_zero, zero_apply]
    rw [htop, finrank_top]; exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := C.dim 0)
  · have hbot : (C.pullbackMetric 0).nullSubspace (softplusInput 1) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv
      rw [C.mem_nullSubspace_pullbackMetric_iff, C.tailMap_zero] at hv
      obtain ⟨c, rfl⟩ := surjective_mfderiv_softplusInput 1 v
      have hzero : (NormedSpace.fromTangentSpace 1 c) * deriv softplusNetScalar 1 = 0 := by
        have hch := (mvfderiv_softplusNet_chain 1 c).symm
        change _ = mvfderiv (eucModel (C.dim (Fin.last 2))) softplusOutputCoord
          (C.networkMap (softplusInput 1))
          (mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap
            (softplusInput 1) (mfderiv 𝓘(ℝ) (eucModel (C.dim 0)) softplusInput 1 c)) at hch
        have hv' : mfderiv (eucModel (C.dim 0)) (eucModel (C.dim (Fin.last 2))) C.networkMap
            (softplusInput 1) (mfderiv 𝓘(ℝ) (eucModel (C.dim 0)) softplusInput 1 c) = 0 := hv
        rw [hv', map_zero] at hch; exact hch
      have hd_pos : 0 < deriv softplusNetScalar 1 := by
        rw [(hasDerivAt_softplusNetScalar 1).deriv]
        exact mul_pos (Real.sigmoid_pos _)
          (sub_pos.mpr (Real.sigmoid_strictMono (by norm_num : (-1 : ℝ) < 1)))
      have hc0 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) 1).injective
        (((mul_eq_zero.mp hzero).resolve_right hd_pos.ne').trans (map_zero _).symm)
      rw [hc0, map_zero]
    rw [hbot, finrank_bot]

/-- An embedding layer $\Lambda_1$ does not reflect metric equivalence $\sim_1$ back to $\sim_0$:
in `nonSubmersionSoftplusNet`, the inputs $-1$ and $1$ satisfy $\Lambda_1(-1) \sim_1 \Lambda_1(1)$
in $M_1$, yet $-1 \not\sim_0 1$ in $M_0$. -/
theorem nonSubmersionSoftplusNet_layer_indistinguishable_not_iff :
    ∃ x y : nonSubmersionSoftplusNet.toManifoldChain.manifold 0,
      nonSubmersionSoftplusNet.toManifoldChain.indistinguishable 1
          (nonSubmersionSoftplusNet.toManifoldChain.layer 0 x)
          (nonSubmersionSoftplusNet.toManifoldChain.layer 0 y) ∧
        ¬ nonSubmersionSoftplusNet.toManifoldChain.indistinguishable 0 x y := by
  let C := nonSubmersionSoftplusNet.toManifoldChain
  let xm := softplusInput (-1); let xp := softplusInput 1; refine ⟨xm, xp, ?_, ?_⟩
  · let qm : openPositiveOrthant 2 := spHid2 (C.layer 0 xm)
    let qp : openPositiveOrthant 2 := spHid2 (C.layer 0 xp)
    let η_raw : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (1 - s) • qm.1 + s • qp.1
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, η_raw s ∈ openPositiveOrthant 2 := fun s hs i ↦ by
      change 0 < (1 - s) * qm.1 i + s * qp.1 i
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · have hqi : (0 : ℝ) < qm.1 i := qm.2 i
        simpa using hqi
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (qm.2 i).le)
          (mul_pos hs0 (qp.2 i))
    let η_open : ℝ → openPositiveOrthant 2 :=
      fun s ↦ ⟨η_raw (clamp01 s), hmem (clamp01 s) (clamp01_mem s)⟩
    let η : ℝ → C.manifold 1 := η_open
    have hη_smooth : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim 1)) 1 η (Icc 0 1) := by
      change ContMDiffOn 𝓘(ℝ) (eucModel 2) 1 η_open (Icc 0 1)
      rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (openPositiveOrthant 2)]
      have hraw : ContDiff ℝ ∞ η_raw :=
        ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
      exact (hraw.contMDiff.contMDiffOn.of_le (by simp)).congr fun s hs ↦ by
        simp [η_open, clamp01_of_mem hs]
    have hη0 : η 0 = C.layer 0 xm :=
      Subtype.ext (by change η_raw (clamp01 0) = qm.1; simp [clamp01, η_raw])
    have hη1 : η 1 = C.layer 0 xp := Subtype.ext (by
      change η_raw (clamp01 1) = qp.1; rw [clamp01_of_mem ⟨zero_le_one, le_rfl⟩]; simp [η_raw])
    refine C.indistinguishable_of_contMDiffOn_tailMap_const 1 hη_smooth hη0 hη1 fun s hs ↦ ?_
    obtain ⟨hm0, hm1⟩ := nonSubmersionSoftplusNet_layer0_coord (-1)
    obtain ⟨hp0, hp1⟩ := nonSubmersionSoftplusNet_layer0_coord 1
    have htail : ∀ q : C.manifold 1, C.tailMap 1 q = C.layer 1 q := fun q ↦ by
      rw [C.tailMap_def]; exact congrFun (C.transitionMap_succ 1) q
    have hev : ∀ q : C.manifold 1, spOut1 (C.layer 1 q) =
        (feedforwardSoftplusLayer (Matrix.of ![![(1 : ℝ), 1]])).eval (spHid2 q).1 := fun q ↦
      (nonSubmersionSoftplusNet.layerMap_apply 1 q).trans
        ((nonSubmersionSoftplusNet.layer 1).evalOn_apply _ q)
    rw [htail, htail]; apply Subtype.ext; ext k; fin_cases k
    change (spOut1 (C.layer 1 (η s))).1 0 = (spOut1 (C.layer 1 (C.layer 0 xm))).1 0
    rw [hev, hev, feedforwardSoftplusLayer_eval_coord, feedforwardSoftplusLayer_eval_coord]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    congr 1; change η_raw (clamp01 s) 0 + η_raw (clamp01 s) 1 = qm.1 0 + qm.1 1
    rw [clamp01_of_mem hs]
    simp only [η_raw, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qm, qp, xm, xp, C,
      hm0, hm1, hp0, hp1, neg_neg]
    ring
  · intro hind; rw [C.indistinguishable_iff] at hind; let x0 := softplusInput 0
    have hne : C.tailMap 0 x0 ≠ C.tailMap 0 xm := by
      intro heq; rw [C.tailMap_zero] at heq
      have hsc : softplusNetScalar 0 = softplusNetScalar (-1) := by
        rw [← nonSubmersionSoftplusNet_networkMap_scalar,
          ← nonSubmersionSoftplusNet_networkMap_scalar, heq]
      have hexp1 : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr zero_lt_one
      have hprod : 4 < (1 + Real.exp (-1 : ℝ)) * (1 + Real.exp (1 : ℝ)) := by
        nlinarith [show Real.exp (-1 : ℝ) * Real.exp 1 = 1 by rw [← Real.exp_add]; norm_num,
          mul_pos (Real.exp_pos (-1 : ℝ)) (sq_pos_of_pos (sub_pos.mpr hexp1))]
      have hsum : softplus 0 + softplus (-0 : ℝ) < softplus (-1) + softplus (- -1) := by
        rw [neg_zero, neg_neg, softplus_def, softplus_def, softplus_def,
          ← Real.log_mul (by positivity) (by positivity),
          ← Real.log_mul (by positivity) (by positivity), Real.exp_zero]
        exact Real.log_lt_log (by norm_num) (by linarith)
      have hlt : softplusNetScalar 0 < softplusNetScalar (-1) := by
        dsimp only [softplusNetScalar]
        rw [softplus_def (softplus 0 + softplus (-0)),
          softplus_def (softplus (-1) + softplus (- -1))]
        exact Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr hsum])
      exact hlt.ne hsc
    have hd_pos : 0 < C.pseudoDist (Fin.last 2) (C.tailMap 0 x0) (C.tailMap 0 xm) :=
      lt_of_le_of_ne (C.pseudoDist_nonneg _ _ _)
        (Ne.symm ((C.pseudoDist_last_eq_zero_iff _ _).not.mpr hne))
    obtain ⟨γ₀, hγ₀, hγ₀0, hγ₀1⟩ := Manifold.exists_isPiecewiseContMDiffOn_of_connectedSpace
      (I := eucModel (C.dim 0)) xm xp
    have hxm_p : softplusInputProj xm = -1 := rfl
    have hxp_p : softplusInputProj xp = 1 := rfl
    have hle : C.pseudoDist (Fin.last 2) (C.tailMap 0 x0) (C.tailMap 0 xm) ≤
        C.pseudoDist 0 xm xp := by
      rw [C.pseudoDist_def 0, Manifold.SingularRiemannianMetric.pseudoDist_def]
      refine le_csInf ⟨(C.pullbackMetric 0).pseudoLength γ₀ 0 1, γ₀, hγ₀, hγ₀0, hγ₀1, rfl⟩ ?_
      rintro L ⟨γ, hγ, h0, h1, rfl⟩
      have hivt : (0 : ℝ) ∈ (softplusInputProj ∘ γ) '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one
          (contMDiff_softplusInputProj.continuous.comp_continuousOn hγ.continuousOn)
          ⟨by simp [h0, hxm_p], by simp [h1, hxp_p]⟩
      rcases hivt with ⟨s₀, hs₀, hs₀_proj⟩
      have hγs₀ : γ s₀ = x0 := by rw [← softplusInput_proj (γ s₀)]; exact congrArg _ hs₀_proj
      have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ by
        rw [← h, Function.comp_apply, h0, hxm_p] at hs₀_proj; norm_num at hs₀_proj
      have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h ↦ by
        rw [h, Function.comp_apply, h1, hxp_p] at hs₀_proj; norm_num at hs₀_proj
      have hγ_left := hγ.mono le_rfl hs₀_pos hs₀_lt.le
      rw [← (C.pullbackMetric 0).pseudoLength_add hγ_left (hγ.mono hs₀_pos.le hs₀_lt le_rfl)]
      have hright_nn := (C.pullbackMetric 0).pseudoLength_nonneg γ s₀ 1
      have hdist_left : C.pseudoDist 0 xm x0 ≤ (C.pullbackMetric 0).pseudoLength γ 0 s₀ := by
        rw [← (C.pullbackMetric 0).pseudoLength_comp_affine γ hs₀_pos.le, C.pseudoDist_def]
        exact (C.pullbackMetric 0).pseudoDist_le_pseudoLength
          (Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_affine hγ_left)
          (by simpa using h0) (by simpa using hγs₀)
      have htail_le := C.le_pseudoDist_tailMap 0 x0 xm
      rw [C.pseudoDist_comm 0 x0 xm] at htail_le; linarith
    linarith

end Papers.arxiv_2201_09656
