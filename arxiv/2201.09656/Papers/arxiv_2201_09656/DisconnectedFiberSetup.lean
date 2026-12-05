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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Disconnected-Fiber Submersion Network Setup and Fiber-Inequivalence Counterexample

This module defines `disconnectedFiberSigmoidNet`, a full-rank $3 \to 2 \to 1$ sigmoid neural
network on $(0, 1)^3$ with strictly decreasing layer dimensions, and proves that its network map
is a smooth submersion whose metric quotient nevertheless collapses distinct fiber-path components
(refuting Proposition 4 `\label{prop:same_quotient}`, Corollary 2, and equivalence-class
connectedness in Proposition 7 of Alessandro Benfenati and Alessio Marta, *A singular Riemannian
geometry approach to Deep Neural Networks I. Theoretical foundations*, `arXiv:2201.09656v1`).

## Main declarations

* `Papers.«arxiv-2201.09656».biasedSigmoidLayer`: feedforward sigmoid layer with explicit bias into
  $(0, 1)^{d_{\mathrm{out}}}$.
* `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet`: full-rank $3 \to 2 \to 1$ sigmoid
  network with strictly decreasing dimensions.
* `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet_hasFullRank`,
  `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet_satisfiesAssumption2`,
  `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet_strictlyDecreasingDim`,
  `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet_isSubmersion_networkMap`: verification
  that $\mathcal{N}$ is a $C^\infty$ submersion on a full-rank neural network.
* `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet_indistinguishable_not_fiberPathEquiv`,
  `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet_not_injective_fiberPathToMetricQuotient`:
  refutation of $p \sim_0 q \implies p \sim_{\mathcal{N}} q$, injectivity of
  $M_0 / {\sim_{\mathcal{N}}} \to M_0 / {\sim_0}$, and preconnectedness/path-connectedness of
  $[p]$.

## Source correspondence

* `\label{prop:same_quotient}` (Proposition 4), Corollary 2, and
  `\label{prop:equivalence_characterization}` (Proposition 7) counterexample:
  `disconnectedFiberSigmoidNet`, `disconnectedFiberSigmoidNet_isSubmersion_networkMap`,
  `disconnectedFiberSigmoidNet_indistinguishable_not_fiberPathEquiv`,
  `disconnectedFiberSigmoidNet_not_injective_fiberPathToMetricQuotient`.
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

/-- Feedforward sigmoid layer with explicit bias and target $(0, 1)^{d_{\mathrm{out}}}$. -/
@[expose] def biasedSigmoidLayer {d_in d_out : ℕ} (A : Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : EuclideanSpace ℝ (Fin d_out)) : SmoothLayer d_in d_out :=
  { weights := A, bias := b, targetOpen := openUnitCube d_out
    targetNonempty := instNonemptyOpenUnitCube d_out
    targetConnected := instConnectedOpenUnitCube d_out
    activation := piSigmoidDiffeomorph d_out }

/-- Coordinatewise evaluation formula for a biased sigmoid layer. -/
theorem biasedSigmoidLayer_eval_coord {d_in d_out : ℕ}
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) (b : EuclideanSpace ℝ (Fin d_out))
    (x : EuclideanSpace ℝ (Fin d_in)) (i : Fin d_out) :
    ((biasedSigmoidLayer A b).eval x).1 i = Real.sigmoid ((∑ j : Fin d_in, A i j * x j) + b i) := by
  rw [SmoothLayer.eval_apply]
  change ((piSigmoidDiffeomorph d_out ((biasedSigmoidLayer A b).affineMap x) :
    EuclideanSpace ℝ (Fin d_out)) i) = _
  rw [piSigmoidDiffeomorph_apply_coord, SmoothLayer.affineMap_apply_coord]; rfl

/-- Full-rank $3 \to 2 \to 1$ sigmoid network on $(0, 1)^3$ with strictly decreasing layer
dimensions ($3 > 2 > 1$), whose composite map $\mathcal{N} : M_0 \to M_2$ is a smooth submersion
with a disconnected fiber containing metrically indistinguishable points. -/
@[expose] def disconnectedFiberSigmoidNet : SmoothNeuralNetwork 2 where
  two_le := le_rfl
  dim i := match i.1 with | 0 => 3 | 1 => 2 | _ => 1
  inputOpen := openUnitCube 3
  inputNonempty := instNonemptyOpenUnitCube 3
  inputConnected := instConnectedOpenUnitCube 3
  layer
    | ⟨0, _⟩ => biasedSigmoidLayer (Matrix.of ![![(8 : ℝ), -1, 0], ![-8, 0, -1]])
        (WithLp.toLp 2 ![(-6 : ℝ), 2])
    | ⟨1, _⟩ => biasedSigmoidLayer (Matrix.of ![![(1 : ℝ), 1]]) 0

/-- `disconnectedFiberSigmoidNet` has full-rank weight matrices at every layer. -/
theorem disconnectedFiberSigmoidNet_hasFullRank : disconnectedFiberSigmoidNet.HasFullRank := by
  rw [SmoothNeuralNetwork.hasFullRank_iff]; intro i; fin_cases i
  · change (biasedSigmoidLayer (Matrix.of ![![(8 : ℝ), -1, 0], ![-8, 0, -1]])
      (WithLp.toLp 2 ![(-6 : ℝ), 2])).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_surjective _ (by decide)]
    refine fun y ↦ ⟨![0, -y 0, -y 1], ?_⟩
    ext k; fin_cases k <;> simp [biasedSigmoidLayer, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (biasedSigmoidLayer (Matrix.of ![![(1 : ℝ), 1]]) 0).HasFullRank
    rw [SmoothLayer.hasFullRank_iff_surjective _ (by decide)]
    refine fun y ↦ ⟨![y 0, 0], ?_⟩
    ext k; fin_cases k; simp [biasedSigmoidLayer, Matrix.mulVec, dotProduct]

/-- `disconnectedFiberSigmoidNet` satisfies the general rank-dichotomy assumption. -/
theorem disconnectedFiberSigmoidNet_satisfiesAssumption2 :
    disconnectedFiberSigmoidNet.toManifoldChain.SatisfiesAssumption2 :=
  disconnectedFiberSigmoidNet.satisfiesAssumption2_of_hasFullRank
    disconnectedFiberSigmoidNet_hasFullRank

/-- Every layer of `disconnectedFiberSigmoidNet` strictly reduces manifold dimension. -/
theorem disconnectedFiberSigmoidNet_strictlyDecreasingDim :
    ∀ m : Fin 2, disconnectedFiberSigmoidNet.toManifoldChain.dim m.succ <
      disconnectedFiberSigmoidNet.toManifoldChain.dim m.castSucc := fun m ↦ by
  fin_cases m <;> decide

/-- Because every layer strictly reduces dimension and has full rank, the composite network map of
`disconnectedFiberSigmoidNet` is a $C^\infty$ submersion. -/
theorem disconnectedFiberSigmoidNet_isSubmersion_networkMap :
    Manifold.IsSubmersion
      (eucModel (disconnectedFiberSigmoidNet.toManifoldChain.dim 0))
      (eucModel (disconnectedFiberSigmoidNet.toManifoldChain.dim (Fin.last 2))) ∞
      disconnectedFiberSigmoidNet.toManifoldChain.networkMap :=
  disconnectedFiberSigmoidNet.toManifoldChain.isSubmersion_networkMap
    disconnectedFiberSigmoidNet_satisfiesAssumption2
    disconnectedFiberSigmoidNet_strictlyDecreasingDim

/-- Canonical view of a stage-0 point of `disconnectedFiberSigmoidNet` in $(0, 1)^3$. -/
@[expose] def sigIn3 (p : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) :
    openUnitCube 3 := p

private def sigHid2 (q : disconnectedFiberSigmoidNet.toManifoldChain.manifold 1) :
    openUnitCube 2 := q

/-- Canonical view of a stage-2 point of `disconnectedFiberSigmoidNet` in $(0, 1)^1$. -/
@[expose] def sigOut1 (z : disconnectedFiberSigmoidNet.toManifoldChain.manifold (Fin.last 2)) :
    openUnitCube 1 := z

/-- Pre-activation hidden sum $y \mapsto \sigma(8 y_0 - y_1 - 6) + \sigma(-8 y_0 - y_2 + 2)$ for
`disconnectedFiberSigmoidNet`. -/
def sigmoidHiddenSum (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sigmoid (8 * y 0 - y 1 - 6) + Real.sigmoid (-8 * y 0 - y 2 + 2)

theorem sigmoidHiddenSum_def (y : EuclideanSpace ℝ (Fin 3)) :
    sigmoidHiddenSum y = Real.sigmoid (8 * y 0 - y 1 - 6) + Real.sigmoid (-8 * y 0 - y 2 + 2) := by
  unfold sigmoidHiddenSum; rfl

/-- Explicit scalar formula for the output coordinate of
`disconnectedFiberSigmoidNet.networkMap`. -/
theorem disconnectedFiberSigmoidNet_networkMap_coord
    (p : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) :
    (sigOut1 (disconnectedFiberSigmoidNet.toManifoldChain.networkMap p)).1 0 =
      Real.sigmoid (sigmoidHiddenSum (sigIn3 p).1) := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  have hnet : C.networkMap p = C.layer 1 (C.layer 0 p) := by
    rw [ManifoldChain.networkMap_def]
    change C.transitionMap (0 : Fin 3) (2 : Fin 3) (by decide) p = _
    rw [← C.transitionMap_comp_apply (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
      (by decide) (by decide)]
    exact (congrArg _ (congrFun (C.transitionMap_succ 0) p)).trans
      (congrFun (C.transitionMap_succ 1) (C.layer 0 p))
  have hev0 : sigHid2 (C.layer 0 p) =
      (biasedSigmoidLayer (Matrix.of ![![(8 : ℝ), -1, 0], ![-8, 0, -1]])
        (WithLp.toLp 2 ![(-6 : ℝ), 2])).eval (sigIn3 p).1 :=
    (disconnectedFiberSigmoidNet.layerMap_apply 0 p).trans
      ((disconnectedFiberSigmoidNet.layer 0).evalOn_apply _ p)
  have h0 : (sigHid2 (C.layer 0 p)).1 0 =
      Real.sigmoid (8 * (sigIn3 p).1 0 - (sigIn3 p).1 1 - 6) := by
    rw [hev0, biasedSigmoidLayer_eval_coord]; simp [Fin.sum_univ_three]; ring_nf
  have h1 : (sigHid2 (C.layer 0 p)).1 1 =
      Real.sigmoid (-8 * (sigIn3 p).1 0 - (sigIn3 p).1 2 + 2) := by
    rw [hev0, biasedSigmoidLayer_eval_coord]; simp [Fin.sum_univ_three]; ring_nf
  have hev1 : sigOut1 (C.layer 1 (C.layer 0 p)) =
      (biasedSigmoidLayer (Matrix.of ![![(1 : ℝ), 1]]) 0).eval (sigHid2 (C.layer 0 p)).1 :=
    (disconnectedFiberSigmoidNet.layerMap_apply 1 (C.layer 0 p)).trans
      ((disconnectedFiberSigmoidNet.layer 1).evalOn_apply _ (C.layer 0 p))
  rw [hnet, hev1, biasedSigmoidLayer_eval_coord, sigmoidHiddenSum]; simp [Fin.sum_univ_two, h0, h1]

/-- On the hyperplane $y_0 = 1 / 2$ inside $(0, 1)^3$, `sigmoidHiddenSum` is strictly below
$2 \sigma(-2)$. -/
theorem sigmoidHiddenSum_lt_at_half (p : openUnitCube 3) (hp : p.1 0 = 1 / 2) :
    sigmoidHiddenSum p.1 < 2 * Real.sigmoid (-2) := by
  rw [sigmoidHiddenSum]
  linarith [Real.sigmoid_strictMono (by linarith [(p.2 1).1] : 8 * p.1 0 - p.1 1 - 6 < -2),
    Real.sigmoid_strictMono (by linarith [(p.2 2).1] : -8 * p.1 0 - p.1 2 + 2 < -2)]

private theorem sigmoid_eq_exp_div' (x : ℝ) : Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring

private theorem sigmoid_sub_le (a δ : ℝ) (hδ : 0 ≤ δ) :
    Real.sigmoid a - Real.sigmoid (a - δ) ≤ δ := by
  have hsub : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hmul : Real.exp a * (1 - δ) ≤ Real.exp (a - δ) :=
    (mul_le_mul_of_nonneg_left hsub (Real.exp_pos a).le).trans_eq
      (by rw [← Real.exp_add, sub_eq_add_neg])
  have hident : Real.sigmoid a - Real.sigmoid (a - δ) =
      (Real.exp a - Real.exp (a - δ)) / ((1 + Real.exp a) * (1 + Real.exp (a - δ))) := by
    rw [sigmoid_eq_exp_div', sigmoid_eq_exp_div']; field_simp; ring
  rw [hident, div_le_iff₀ (by positivity)]
  have hden : 1 + Real.exp a ≤ (1 + Real.exp a) * (1 + Real.exp (a - δ)) :=
    le_mul_of_one_le_right (by positivity) (by linarith [Real.exp_pos (a - δ)])
  linarith [mul_le_mul_of_nonneg_left hden hδ, Real.exp_pos a]

private theorem sigmoid_pair_gap {u : ℝ} (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    u ^ 2 / 4000 ≤ Real.sigmoid (u - 2) + Real.sigmoid (-u - 2) - 2 * Real.sigmoid (-2) := by
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hp : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hone : Real.exp (1 : ℝ) ≤ 4 := by
    have heq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [(Real.exp_pos (1 / 2 : ℝ)).le]
  have hE_lo : 3 ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hE_hi : Real.exp (2 : ℝ) ≤ 16 := by
    have heq : Real.exp (2 : ℝ) = Real.exp (1 : ℝ) * Real.exp (1 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [(Real.exp_pos (1 : ℝ)).le]
  have hE_pos : 0 < Real.exp (2 : ℝ) := Real.exp_pos 2
  have hX_pos : 0 < Real.exp u := Real.exp_pos u
  have hX_lo : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hX_hi : Real.exp u ≤ 4 := (Real.exp_le_exp.mpr (by linarith : u ≤ 1)).trans hone
  have hident : Real.sigmoid (u - 2) + Real.sigmoid (-u - 2) - 2 * Real.sigmoid (-2) =
      Real.exp 2 * (Real.exp 2 - 1) * (Real.exp u - 1) ^ 2 /
        ((Real.exp u + Real.exp 2) * (1 + Real.exp 2 * Real.exp u) * (1 + Real.exp 2)) := by
    rw [sigmoid_eq_exp_div', sigmoid_eq_exp_div', sigmoid_eq_exp_div', Real.exp_sub u 2,
      show -u - 2 = -(2 + u) by ring, Real.exp_neg (2 + u), Real.exp_add, Real.exp_neg 2]
    field_simp; ring
  rw [hident, le_div_iff₀ (by positivity)]
  have hnum : 6 * u ^ 2 ≤ Real.exp 2 * (Real.exp 2 - 1) * (Real.exp u - 1) ^ 2 := by
    nlinarith [show 6 ≤ Real.exp 2 * (Real.exp 2 - 1) by nlinarith,
      show u ^ 2 ≤ (Real.exp u - 1) ^ 2 by nlinarith]
  have hprod : (Real.exp u + Real.exp 2) * (1 + Real.exp 2 * Real.exp u) ≤ 20 * 65 :=
    mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  nlinarith [mul_le_mul hprod (by linarith : 1 + Real.exp (2 : ℝ) ≤ 17)
    (by positivity) (by norm_num)]

private def branchWeight (u : ℝ) : ℝ :=
  2 * Real.sigmoid (-2) - Real.sigmoid (-u - 2 - u ^ 2 / 8000)
private def branchCoord (u : ℝ) : ℝ :=
  (u - 2) - Real.log (branchWeight u / (1 - branchWeight u))

private theorem branchWeight_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    Real.sigmoid (u - 3) < branchWeight u ∧ branchWeight u < Real.sigmoid (u - 2) :=
  ⟨by rw [branchWeight]; linarith [Real.sigmoid_strictMono (by linarith : u - 3 < -2),
        Real.sigmoid_strictMono (by nlinarith : -u - 2 - u ^ 2 / 8000 < -2)],
   by rw [branchWeight]; linarith [sigmoid_pair_gap hu0 hu1,
        sigmoid_sub_le (-u - 2) (u ^ 2 / 8000) (by positivity), show 0 < u ^ 2 / 8000 by
          positivity]⟩

private theorem branchWeight_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    branchWeight u ∈ Ioo (0 : ℝ) 1 :=
  ⟨(Real.sigmoid_pos _).trans (branchWeight_bounds hu0 hu1).1,
   (branchWeight_bounds hu0 hu1).2.trans (Real.sigmoid_lt_one _)⟩

private theorem sigmoid_branchCoord {u : ℝ} (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    Real.sigmoid (u - 2 - branchCoord u) = branchWeight u := by
  have hw := branchWeight_mem_Ioo hu0 hu1
  have harg : u - 2 - branchCoord u = sigmoidDiffeomorph.symm ⟨branchWeight u, hw⟩ := by
    rw [sigmoidDiffeomorph_symm_apply, branchCoord]; ring
  rw [harg]; simpa only [sigmoidDiffeomorph_apply_coe] using
    congrArg Subtype.val (sigmoidDiffeomorph.apply_symm_apply ⟨branchWeight u, hw⟩)

private theorem branchCoord_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    branchCoord u ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := branchWeight_bounds hu0 hu1
  rw [← sigmoid_branchCoord hu0 hu1] at hlo hhi
  exact ⟨by linarith [Real.sigmoid_strictMono.lt_iff_lt.mp hhi],
    by linarith [Real.sigmoid_strictMono.lt_iff_lt.mp hlo]⟩

private def rightArmRaw (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2 + u / 8, branchCoord u, u ^ 2 / 8000]
private def mirrorVec (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 - y 0, y 2, y 1]

private theorem contDiff_mirrorVec : ContDiff ℝ ∞ mirrorVec := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact contDiff_const.sub (contDiff_piLp_apply (p := 2) (i := 0))
  · exact contDiff_piLp_apply (p := 2) (i := 2)
  · exact contDiff_piLp_apply (p := 2) (i := 1)

private theorem mirrorVec_mem_openUnitCube {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ openUnitCube 3) : mirrorVec y ∈ openUnitCube 3 := fun i ↦ by
  fin_cases i
  · exact ⟨by change (0 : ℝ) < 1 - y 0; linarith [(hy 0).2],
      by change 1 - y 0 < (1 : ℝ); linarith [(hy 0).1]⟩
  · exact hy 2
  · exact hy 1

private theorem sigmoidHiddenSum_mirrorVec (y : EuclideanSpace ℝ (Fin 3)) :
    sigmoidHiddenSum (mirrorVec y) = sigmoidHiddenSum y := by
  simp only [sigmoidHiddenSum]
  have h1 : 8 * (mirrorVec y) 0 - (mirrorVec y) 1 - 6 = -8 * y 0 - y 2 + 2 := by
    change 8 * (1 - y 0) - y 2 - 6 = -8 * y 0 - y 2 + 2; ring
  have h2 : -8 * (mirrorVec y) 0 - (mirrorVec y) 2 + 2 = 8 * y 0 - y 1 - 6 := by
    change -8 * (1 - y 0) - y 1 + 2 = 8 * y 0 - y 1 - 6; ring
  rw [h1, h2, add_comm]

private theorem rightArmRaw_mem {u : ℝ} (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    rightArmRaw u ∈ openUnitCube 3 := fun i ↦ by
  fin_cases i
  · exact ⟨by change (0 : ℝ) < 1 / 2 + u / 8; linarith, by change 1 / 2 + u / 8 < (1 : ℝ); linarith⟩
  · exact branchCoord_mem_Ioo hu0 hu1
  · exact ⟨by change (0 : ℝ) < u ^ 2 / 8000; positivity,
      by change u ^ 2 / 8000 < (1 : ℝ); nlinarith⟩

private theorem sigmoidHiddenSum_rightArmRaw {u : ℝ} (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    sigmoidHiddenSum (rightArmRaw u) = 2 * Real.sigmoid (-2) := by
  have h1 : 8 * (rightArmRaw u) 0 - (rightArmRaw u) 1 - 6 = u - 2 - branchCoord u := by
    change 8 * (1 / 2 + u / 8) - branchCoord u - 6 = u - 2 - branchCoord u; ring
  have h2 : -8 * (rightArmRaw u) 0 - (rightArmRaw u) 2 + 2 = -u - 2 - u ^ 2 / 8000 := by
    change -8 * (1 / 2 + u / 8) - u ^ 2 / 8000 + 2 = -u - 2 - u ^ 2 / 8000; ring
  rw [sigmoidHiddenSum, h1, h2, sigmoid_branchCoord hu0 hu1, branchWeight]; ring

private def mirrorOpen (p : openUnitCube 3) : openUnitCube 3 :=
  ⟨mirrorVec p.1, mirrorVec_mem_openUnitCube p.2⟩

/-- Involution $(y_0, y_1, y_2) \mapsto (1 - y_0, y_2, y_1)$ on stage $0$ of
`disconnectedFiberSigmoidNet`, preserving the network output. -/
def mirrorPt (p : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) :
    disconnectedFiberSigmoidNet.toManifoldChain.manifold 0 := mirrorOpen (sigIn3 p)

private def rightArmOpen (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) : openUnitCube 3 :=
  ⟨rightArmRaw u, rightArmRaw_mem hu0 hu1⟩

private def leftArmOpen (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) : openUnitCube 3 :=
  mirrorOpen (rightArmOpen u hu0 hu1)

/-- Parametrized point on the right ($y_0 > 1/2$) branch of the $2 \sigma(-2)$ level fiber. -/
def rightArmPt (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    disconnectedFiberSigmoidNet.toManifoldChain.manifold 0 := rightArmOpen u hu0 hu1

/-- Parametrized point on the left ($y_0 < 1/2$) branch of the $2 \sigma(-2)$ level fiber. -/
def leftArmPt (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    disconnectedFiberSigmoidNet.toManifoldChain.manifold 0 := mirrorPt (rightArmPt u hu0 hu1)

theorem mirrorPt_coord0 (q : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) :
    (sigIn3 (mirrorPt q)).1 0 = 1 - (sigIn3 q).1 0 := by
  unfold mirrorPt mirrorOpen mirrorVec; rfl

theorem mirrorPt_involutive (q : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) :
    mirrorPt (sigIn3 (mirrorPt q)) = q := by
  apply Subtype.ext; ext i; fin_cases i
  · change 1 - (1 - (sigIn3 q).1 0) = (sigIn3 q).1 0; ring
  · rfl
  · rfl

theorem sigmoidHiddenSum_mirrorPt (q : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) :
    sigmoidHiddenSum (sigIn3 (mirrorPt q)).1 = sigmoidHiddenSum (sigIn3 q).1 :=
  sigmoidHiddenSum_mirrorVec (sigIn3 q).1

theorem rightArmPt_coord0 (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    (sigIn3 (rightArmPt u hu0 hu1)).1 0 = 1 / 2 + u / 8 := by
  unfold rightArmPt rightArmOpen rightArmRaw; rfl

theorem leftArmPt_coord0 (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    (sigIn3 (leftArmPt u hu0 hu1)).1 0 = 1 - (1 / 2 + u / 8) := by
  unfold leftArmPt mirrorPt mirrorOpen mirrorVec rightArmPt rightArmOpen rightArmRaw; rfl

theorem leftArmPt_def (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    leftArmPt u hu0 hu1 = mirrorPt (rightArmPt u hu0 hu1) := by
  unfold leftArmPt; rfl

theorem sigmoidHiddenSum_rightArmPt (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    sigmoidHiddenSum (sigIn3 (rightArmPt u hu0 hu1)).1 = 2 * Real.sigmoid (-2) :=
  sigmoidHiddenSum_rightArmRaw hu0 hu1

theorem sigmoidHiddenSum_leftArmPt (u : ℝ) (hu0 : 0 < u) (hu1 : u < 3 / 4) :
    sigmoidHiddenSum (sigIn3 (leftArmPt u hu0 hu1)).1 = 2 * Real.sigmoid (-2) :=
  (sigmoidHiddenSum_mirrorVec (rightArmRaw u)).trans (sigmoidHiddenSum_rightArmRaw hu0 hu1)

private theorem contDiffOn_branchCoord : ContDiffOn ℝ ∞ branchCoord (Ioo 0 (3 / 4)) := by
  have hw_smooth : ContDiff ℝ ∞ branchWeight :=
    contDiff_const.sub ((contDiff_sigmoid.of_le le_top).comp
      ((contDiff_id.neg.sub contDiff_const).sub ((contDiff_id.pow 2).div_const 8000)))
  have hdiv : ContDiffOn ℝ ∞ (fun u ↦ branchWeight u / (1 - branchWeight u)) (Ioo 0 (3 / 4)) :=
    hw_smooth.contDiffOn.div (contDiffOn_const.sub hw_smooth.contDiffOn) fun u hu ↦
      (sub_pos.mpr (branchWeight_mem_Ioo hu.1 hu.2).2).ne'
  refine (contDiffOn_id.sub contDiffOn_const).sub fun u hu ↦ ?_
  have hw := branchWeight_mem_Ioo hu.1 hu.2
  exact (Real.contDiffAt_log.mpr (div_pos hw.1 (sub_pos.mpr hw.2)).ne').comp_contDiffWithinAt u
    (hdiv u hu)

private theorem fiberPathEquiv_rightArm {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    disconnectedFiberSigmoidNet.toManifoldChain.FiberPathEquiv 0
      (rightArmPt ε hε0 (by linarith)) (rightArmPt (1 / 2) (by norm_num) (by norm_num)) := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  have hparam_in : ∀ t ∈ Icc (0 : ℝ) 1, ε + t * (1 / 2 - ε) ∈ Ioo (0 : ℝ) (3 / 4) := fun t ht ↦
    ⟨by linarith [mul_nonneg ht.1 (by linarith : 0 ≤ 1 / 2 - ε)],
     by linarith [mul_le_mul_of_nonneg_right ht.2 (by linarith : 0 ≤ 1 / 2 - ε)]⟩
  let γ_open : ℝ → openUnitCube 3 := fun s ↦ rightArmOpen (ε + clamp01 s * (1 / 2 - ε))
    (hparam_in (clamp01 s) (clamp01_mem s)).1 (hparam_in (clamp01 s) (clamp01_mem s)).2
  let γ : ℝ → C.manifold 0 := γ_open
  have hγ_smooth : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim 0)) 1 γ (Icc 0 1) := by
    change ContMDiffOn 𝓘(ℝ) (eucModel 3) 1 γ_open (Icc 0 1)
    rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (openUnitCube 3)]
    have hraw_on : ContDiffOn ℝ ∞ rightArmRaw (Ioo 0 (3 / 4)) := by
      rw [contDiffOn_piLp]; intro i; fin_cases i
      · exact contDiffOn_const.add (contDiffOn_id.div_const 8)
      · exact contDiffOn_branchCoord
      · exact (contDiffOn_id.pow 2).div_const 8000
    have hcomp := hraw_on.comp
      (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn hparam_in
    exact (contMDiffOn_iff_contDiffOn.mpr (hcomp.of_le (by simp))).congr fun s hs ↦ by
      simp [γ_open, rightArmOpen, clamp01_of_mem hs]
  have hγ0 : γ 0 = rightArmPt ε hε0 (by linarith) := Subtype.ext (by
    change rightArmRaw (ε + clamp01 0 * (1 / 2 - ε)) = rightArmRaw ε; simp [clamp01])
  have hγ1 : γ 1 = rightArmPt (1 / 2) (by norm_num) (by norm_num) := Subtype.ext (by
    change rightArmRaw (ε + clamp01 1 * (1 / 2 - ε)) = rightArmRaw (1 / 2)
    rw [clamp01_of_mem ⟨zero_le_one, le_rfl⟩]; ring_nf)
  rw [C.fiberPathEquiv_def]
  refine ⟨γ, TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hγ_smooth,
    hγ0, hγ1, fun s _ ↦ ?_⟩
  obtain ⟨hu0, hu1⟩ := hparam_in (clamp01 s) (clamp01_mem s); rw [C.tailMap_zero]
  apply Subtype.ext; ext k; fin_cases k
  change (sigOut1 (C.networkMap (γ s))).1 0 = (sigOut1 (C.networkMap (rightArmPt ε hε0 _))).1 0
  rw [disconnectedFiberSigmoidNet_networkMap_coord, disconnectedFiberSigmoidNet_networkMap_coord]
  change Real.sigmoid (sigmoidHiddenSum (rightArmRaw (ε + clamp01 s * (1 / 2 - ε)))) =
    Real.sigmoid (sigmoidHiddenSum (rightArmRaw ε))
  rw [sigmoidHiddenSum_rightArmRaw hu0 hu1, sigmoidHiddenSum_rightArmRaw hε0 (by linarith)]

/-- Applying `mirrorPt` preserves `FiberPathEquiv` at stage $0$ of
`disconnectedFiberSigmoidNet`. -/
theorem fiberPathEquiv_mirrorPt
    {x y : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0}
    (h : disconnectedFiberSigmoidNet.toManifoldChain.FiberPathEquiv 0 x y) :
    disconnectedFiberSigmoidNet.toManifoldChain.FiberPathEquiv 0 (mirrorPt x) (mirrorPt y) := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  have hmir_smooth : ContMDiff (eucModel (C.dim 0)) (eucModel (C.dim 0)) ∞ mirrorPt := by
    change ContMDiff (eucModel 3) (eucModel 3) ∞ mirrorOpen
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (openUnitCube 3)]
    exact contDiff_mirrorVec.contMDiff.comp contMDiff_subtype_val
  have hmir_out : ∀ q : C.manifold 0, C.tailMap 0 (mirrorPt q) = C.tailMap 0 q := fun q ↦ by
    rw [C.tailMap_zero]; apply Subtype.ext; ext k; fin_cases k
    change (sigOut1 (C.networkMap (mirrorPt q))).1 0 = (sigOut1 (C.networkMap q)).1 0
    rw [disconnectedFiberSigmoidNet_networkMap_coord, disconnectedFiberSigmoidNet_networkMap_coord]
    exact congrArg Real.sigmoid (sigmoidHiddenSum_mirrorVec (sigIn3 q).1)
  rw [C.fiberPathEquiv_def] at h ⊢
  rcases h with ⟨γ, hγ, h0, h1, hconst⟩
  refine ⟨mirrorPt ∘ γ, Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff
    hγ (hmir_smooth.of_le (by simp)), congrArg mirrorPt h0, congrArg mirrorPt h1, fun s hs ↦ ?_⟩
  rw [Function.comp_apply, hmir_out, hconst s hs, ← hmir_out]

private theorem fiberPathEquiv_leftArm {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    disconnectedFiberSigmoidNet.toManifoldChain.FiberPathEquiv 0
      (leftArmPt (1 / 2) (by norm_num) (by norm_num)) (leftArmPt ε hε0 (by linarith)) :=
  disconnectedFiberSigmoidNet.toManifoldChain.fiberPathEquiv_symm 0
    (fiberPathEquiv_mirrorPt (fiberPathEquiv_rightArm hε0 hε1))

private theorem pseudoDist_bridge_le (q₁ q₂ : openUnitCube 3) :
    disconnectedFiberSigmoidNet.toManifoldChain.pseudoDist 0 q₁ q₂ ≤
      |8 * (q₂.1 0 - q₁.1 0) - (q₂.1 1 - q₁.1 1)| +
        |-8 * (q₂.1 0 - q₁.1 0) - (q₂.1 2 - q₁.1 2)| := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (1 - s) • q₁.1 + s • q₂.1
  have hz_mem : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ openUnitCube 3 := fun s hs i ↦ by
    change (1 - s) * q₁.1 i + s * q₂.1 i ∈ Ioo (0 : ℝ) 1
    obtain ⟨hq1_lo, hq1_hi⟩ := q₁.2 i; obtain ⟨hq2_lo, hq2_hi⟩ := q₂.2 i
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact ⟨by simpa using hq1_lo, by simpa using hq1_hi⟩
    · exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hs.2) hq1_lo.le, mul_pos hs0 hq2_lo],
        by linarith [mul_le_mul_of_nonneg_left hq1_hi.le (sub_nonneg.mpr hs.2),
          mul_lt_mul_of_pos_left hq2_hi hs0]⟩
  let seg_open : ℝ → openUnitCube 3 := fun s ↦ ⟨z (clamp01 s), hz_mem (clamp01 s) (clamp01_mem s)⟩
  let seg : ℝ → C.manifold 0 := seg_open
  have hseg_smooth_open : ContMDiffOn 𝓘(ℝ) (eucModel 3) 1 seg_open (Icc 0 1) := by
    rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (openUnitCube 3)]
    have hz_smooth : ContDiff ℝ ∞ z :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
    exact (hz_smooth.contMDiff.contMDiffOn.of_le (by simp)).congr fun s hs ↦ by
      simp [seg_open, clamp01_of_mem hs]
  have hseg_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim 0)) 1 seg 0 1 :=
    TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hseg_smooth_open
  have hseg0 : seg 0 = (q₁ : C.manifold 0) :=
    Subtype.ext (by change z (clamp01 0) = q₁.1; simp [clamp01, z])
  have hseg1 : seg 1 = (q₂ : C.manifold 0) := Subtype.ext (by
    change z (clamp01 1) = q₂.1; rw [clamp01_of_mem ⟨zero_le_one, le_rfl⟩]; simp [z])
  refine (C.pseudoDist_le_pseudoLength 0 hseg_pw hseg0 hseg1).trans ?_
  rw [C.pseudoLength_eq_outputCurveLength_tailMap 0 hseg_pw, C.outputCurveLength_def,
    Manifold.SingularRiemannianMetric.pseudoLength_def,
    ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  let a₁ : ℝ := 8 * (q₂.1 0 - q₁.1 0) - (q₂.1 1 - q₁.1 1)
  let a₂ : ℝ := -8 * (q₂.1 0 - q₁.1 0) - (q₂.1 2 - q₁.1 2)
  let b₁ : ℝ := 8 * q₁.1 0 - q₁.1 1 - 6; let b₂ : ℝ := -8 * q₁.1 0 - q₁.1 2 + 2
  let M : ℝ := |a₁| + |a₂|
  let Γ : ℝ → C.manifold (Fin.last 2) := C.tailMap 0 ∘ seg
  let Γ_open : ℝ → openUnitCube 1 := fun s ↦ sigOut1 (Γ s)
  have hΓ_pw : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel (C.dim (Fin.last 2))) 1 Γ 0 1 :=
    Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hseg_pw
      ((C.contMDiff_tailMap 0).of_le (by simp))
  have hint : IntegrableOn (fun t ↦ C.outputSingularMetric.seminorm (Γ t)
      (mfderiv 𝓘(ℝ) (eucModel (C.dim (Fin.last 2))) Γ t 1)) (Ioo 0 1) :=
    (C.outputSingularMetric.integrableOn_seminorm_of_isPiecewiseContMDiffOn hΓ_pw).mono_set
      Ioo_subset_Icc_self
  let φ : ℝ → ℝ := fun s ↦ Real.sigmoid (sigmoidHiddenSum (z s))
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, C.outputSingularMetric.seminorm (Γ t)
      (mfderiv 𝓘(ℝ) (eucModel (C.dim (Fin.last 2))) Γ t 1) ≤ M := fun t ht ↦ by
    have hφ_eq : φ = fun s ↦ Real.sigmoid (Real.sigmoid (a₁ * s + b₁) +
        Real.sigmoid (a₂ * s + b₂)) := by
      ext s; simp only [φ, sigmoidHiddenSum, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        a₁, b₁, a₂, b₂]
      exact congrArg Real.sigmoid (congrArg₂ (· + ·) (congrArg Real.sigmoid (by ring))
        (congrArg Real.sigmoid (by ring)))
    let d₁ := Real.sigmoid (a₁ * t + b₁) * (1 - Real.sigmoid (a₁ * t + b₁)) * a₁
    let d₂ := Real.sigmoid (a₂ * t + b₂) * (1 - Real.sigmoid (a₂ * t + b₂)) * a₂
    let dφ := Real.sigmoid (Real.sigmoid (a₁ * t + b₁) + Real.sigmoid (a₂ * t + b₂)) *
      (1 - Real.sigmoid (Real.sigmoid (a₁ * t + b₁) + Real.sigmoid (a₂ * t + b₂))) * (d₁ + d₂)
    have hdφ : HasDerivAt φ dφ t := by
      rw [hφ_eq]
      have hl1 : HasDerivAt (fun s : ℝ ↦ a₁ * s + b₁) a₁ t := by
        simpa using ((hasDerivAt_id t).const_mul a₁).add_const b₁
      have hl2 : HasDerivAt (fun s : ℝ ↦ a₂ * s + b₂) a₂ t := by
        simpa using ((hasDerivAt_id t).const_mul a₂).add_const b₂
      exact (Real.hasDerivAt_sigmoid _).comp t
        (((Real.hasDerivAt_sigmoid _).comp t hl1).add ((Real.hasDerivAt_sigmoid _).comp t hl2))
    have hdφ_le : |dφ| ≤ M := by
      have hs_bound : ∀ x : ℝ, |Real.sigmoid x * (1 - Real.sigmoid x)| ≤ 1 := fun x ↦ by
        rw [abs_of_pos (mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x)))]
        nlinarith [Real.sigmoid_pos x, Real.sigmoid_lt_one x]
      have hd1 : |d₁| ≤ |a₁| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs_bound _)
      have hd2 : |d₂| ≤ |a₂| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs_bound _)
      calc |dφ| = |Real.sigmoid (Real.sigmoid (a₁ * t + b₁) + Real.sigmoid (a₂ * t + b₂)) *
            (1 - Real.sigmoid (Real.sigmoid (a₁ * t + b₁) + Real.sigmoid (a₂ * t + b₂)))| *
            |d₁ + d₂| := abs_mul _ _
        _ ≤ 1 * |d₁ + d₂| := mul_le_mul_of_nonneg_right (hs_bound _) (abs_nonneg _)
        _ ≤ |d₁| + |d₂| := by linarith [abs_add_le d₁ d₂]
        _ ≤ M := add_le_add hd1 hd2
    have h_ev : (Subtype.val ∘ Γ_open) =ᶠ[𝓝 t] (fun s ↦ φ s • e₀) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      ext k; fin_cases k; change (sigOut1 (Γ s)).1 0 = φ s * 1
      have hΓs : Γ s = C.networkMap (seg s) := by simp [Γ, C.tailMap_zero]
      rw [mul_one, hΓs, disconnectedFiberSigmoidNet_networkMap_coord]
      dsimp only [φ, seg, seg_open, sigIn3]; rw [clamp01_of_mem hs]
    have hseg_diff : MDifferentiableAt 𝓘(ℝ) (eucModel (C.dim 0)) seg t :=
      ((hseg_smooth_open.mdifferentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)
        ).mdifferentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hΓ_diff : MDifferentiableAt 𝓘(ℝ) (eucModel 1) Γ_open t :=
      ((C.contMDiff_tailMap 0).mdifferentiableAt (by simp)).comp t hseg_diff
    let oneT : TangentSpace 𝓘(ℝ, ℝ) t := 1
    have hmf_vec : NormedSpace.fromTangentSpace (Γ_open t).1
        (mfderiv (eucModel 1) (eucModel 1) Subtype.val (Γ_open t)
          (mfderiv 𝓘(ℝ) (eucModel 1) Γ_open t oneT)) = dφ • e₀ := by
      rw [← mfderiv_comp_apply t
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hΓ_diff oneT]
      change mvfderiv 𝓘(ℝ) (Subtype.val ∘ Γ_open) t oneT = dφ • e₀
      rw [Filter.EventuallyEq.mvfderiv_eq h_ev, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, (hdφ.smul_const e₀).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply]
      change (1 : ℝ) • (dφ • e₀) = dφ • e₀; exact one_smul _ _
    rw [Manifold.SingularRiemannianMetric.seminorm_def, C.outputSingularMetric_form]
    change Real.sqrt ((opensEuclideanMetric (openUnitCube 1)).inner (Γ_open t)
      (mfderiv 𝓘(ℝ) (eucModel 1) Γ_open t oneT) (mfderiv 𝓘(ℝ) (eucModel 1) Γ_open t oneT)) ≤ M
    rw [opensEuclideanMetric_inner, euclideanRiemannianMetric_inner, hmf_vec,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      he₀_norm, mul_one]
    exact hdφ_le
  exact (setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo hbound).trans_eq
    (by simp [M, a₁, a₂])

private theorem tendsto_branchCoord_zero : Tendsto branchCoord (𝓝[>] 0) (𝓝 0) := by
  have hw_cont : Continuous branchWeight :=
    continuous_const.sub (contDiff_sigmoid.continuous.comp
      ((continuous_id.neg.sub continuous_const).sub ((continuous_id.pow 2).div_const 8000)))
  have hw0 : branchWeight 0 = Real.sigmoid (-2) := by
    simp only [branchWeight, neg_zero, zero_sub, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero]
    ring
  have hs0 : Real.sigmoid (-2) ∈ Ioo (0 : ℝ) 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hlog_at : ContinuousAt (fun w : ℝ ↦ Real.log (w / (1 - w))) (Real.sigmoid (-2)) :=
    ContinuousAt.comp (g := Real.log) (f := fun w : ℝ ↦ w / (1 - w))
      (Real.continuousAt_log (div_pos hs0.1 (sub_pos.mpr hs0.2)).ne')
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hs0.2).ne')
  have hlog_val : Real.log (Real.sigmoid (-2) / (1 - Real.sigmoid (-2))) = -2 := by
    have h := sigmoidDiffeomorph.symm_apply_apply (-2)
    rw [sigmoidDiffeomorph_symm_apply] at h; simpa only [sigmoidDiffeomorph_apply_coe] using h
  have hlim_log : Tendsto (fun u ↦ Real.log (branchWeight u / (1 - branchWeight u)))
      (𝓝 0) (𝓝 (-2)) := hlog_val ▸ hlog_at.tendsto.comp (hw0 ▸ hw_cont.tendsto 0)
  have hsub : Tendsto (fun u : ℝ ↦ u - 2) (𝓝 0) (𝓝 (-2)) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).sub (tendsto_const_nhds (x := (2 : ℝ)))
  have hres := (hsub.sub hlim_log).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [show (-2 : ℝ) - (-2) = 0 by ring] at hres; exact hres

/-- The two arm basepoints `leftArmPt (1 / 2)` and `rightArmPt (1 / 2)` have zero
`pseudoDist` at stage $0$ of `disconnectedFiberSigmoidNet`. -/
theorem indistinguishable_leftArm_rightArm :
    disconnectedFiberSigmoidNet.toManifoldChain.indistinguishable 0
      (leftArmPt (1 / 2) (by norm_num) (by norm_num))
      (rightArmPt (1 / 2) (by norm_num) (by norm_num)) := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let pm := leftArmPt (1 / 2) (by norm_num) (by norm_num)
  let pp := rightArmPt (1 / 2) (by norm_num) (by norm_num)
  rw [C.indistinguishable_iff]; refine le_antisymm ?_ (C.pseudoDist_nonneg 0 pm pp)
  let B : ℝ → ℝ := fun ε ↦ 4 * ε + 2 * |branchCoord ε - ε ^ 2 / 8000|
  have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 4 * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.const_mul (4 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / 8000) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_id.pow 2).div_const (8000 : ℝ)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h3 : Tendsto (fun ε : ℝ ↦ 2 * |branchCoord ε - ε ^ 2 / 8000|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_branchCoord_zero.sub h2).abs.const_mul 2
    simpa [B] using h1.add h3
  have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.pseudoDist 0 pm pp ≤ B ε := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    let lm_open := leftArmOpen ε hε.1 (by linarith [hε.2])
    let rm_open := rightArmOpen ε hε.1 (by linarith [hε.2])
    let lm : C.manifold 0 := lm_open; let rm : C.manifold 0 := rm_open
    have hd_left : C.pseudoDist 0 pm lm = 0 := (C.indistinguishable_iff 0 _ _).mp
      (C.indistinguishable_of_fiberPathEquiv 0 (fiberPathEquiv_leftArm hε.1 hε.2))
    have hd_right : C.pseudoDist 0 rm pp = 0 := (C.indistinguishable_iff 0 _ _).mp
      (C.indistinguishable_of_fiberPathEquiv 0 (fiberPathEquiv_rightArm hε.1 hε.2))
    have htri : C.pseudoDist 0 pm pp ≤ C.pseudoDist 0 lm rm := by
      linarith [C.pseudoDist_triangle 0 pm lm pp, C.pseudoDist_triangle 0 lm rm pp]
    have hbr := pseudoDist_bridge_le lm_open rm_open
    have h0_diff : rm_open.1 0 - lm_open.1 0 = ε / 4 := by
      change (1 / 2 + ε / 8) - (1 - (1 / 2 + ε / 8)) = ε / 4; ring
    have h1_diff : rm_open.1 1 - lm_open.1 1 = branchCoord ε - ε ^ 2 / 8000 := rfl
    have h2_diff : rm_open.1 2 - lm_open.1 2 = ε ^ 2 / 8000 - branchCoord ε := rfl
    rw [h0_diff, h1_diff, h2_diff] at hbr
    have habs1 : |8 * (ε / 4) - (branchCoord ε - ε ^ 2 / 8000)| ≤
        2 * ε + |branchCoord ε - ε ^ 2 / 8000| := by
      calc |8 * (ε / 4) - (branchCoord ε - ε ^ 2 / 8000)|
          = |2 * ε + -(branchCoord ε - ε ^ 2 / 8000)| := by ring_nf
        _ ≤ |2 * ε| + |-(branchCoord ε - ε ^ 2 / 8000)| := abs_add_le _ _
        _ = 2 * ε + |branchCoord ε - ε ^ 2 / 8000| := by
            rw [abs_of_pos (by linarith [hε.1]), abs_neg]
    have habs2 : |-8 * (ε / 4) - (ε ^ 2 / 8000 - branchCoord ε)| ≤
        2 * ε + |branchCoord ε - ε ^ 2 / 8000| := by
      calc |-8 * (ε / 4) - (ε ^ 2 / 8000 - branchCoord ε)|
          = |-(2 * ε) + (branchCoord ε - ε ^ 2 / 8000)| := by ring_nf
        _ ≤ |-(2 * ε)| + |branchCoord ε - ε ^ 2 / 8000| := abs_add_le _ _
        _ = 2 * ε + |branchCoord ε - ε ^ 2 / 8000| := by
            rw [abs_neg, abs_of_pos (by linarith [hε.1])]
    exact htri.trans (hbr.trans (by dsimp only [B]; linarith))
  exact ge_of_tendsto hB_lim h_ev

/-- Even in a full-rank smooth neural network whose layers all strictly decrease dimension,
metrically indistinguishable points ($\delta_0(p, q) = 0$) need not be fiber-path equivalent
($p \not\sim_{\mathcal{N}} q$), and metric equivalence classes $[p]$ need not be preconnected or
path-connected. -/
theorem disconnectedFiberSigmoidNet_indistinguishable_not_fiberPathEquiv :
    ∃ p q : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0,
      disconnectedFiberSigmoidNet.toManifoldChain.indistinguishable 0 p q ∧
        ¬ disconnectedFiberSigmoidNet.toManifoldChain.FiberPathEquiv 0 p q ∧
        ¬ IsPreconnected (disconnectedFiberSigmoidNet.toManifoldChain.equivClass 0 p) ∧
        ¬ IsPathConnected (disconnectedFiberSigmoidNet.toManifoldChain.equivClass 0 p) := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let pm := leftArmPt (1 / 2) (by norm_num) (by norm_num)
  let pp := rightArmPt (1 / 2) (by norm_num) (by norm_num)
  have hind : C.indistinguishable 0 pm pp := indistinguishable_leftArm_rightArm
  let coord0 : C.manifold 0 → ℝ := fun q ↦ (sigIn3 q).1 0
  have hcoord0_cont : Continuous coord0 :=
    (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val
  have hpm_sum : sigmoidHiddenSum (sigIn3 pm).1 = 2 * Real.sigmoid (-2) :=
    sigmoidHiddenSum_leftArmPt (1 / 2) (by norm_num) (by norm_num)
  have hnot_fib : ¬ C.FiberPathEquiv 0 pm pp := by
    rw [C.fiberPathEquiv_def]
    rintro ⟨γ, hγ, h0, h1, hconst⟩
    have hivt : (1 / 2 : ℝ) ∈ (coord0 ∘ γ) '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one (hcoord0_cont.comp_continuousOn hγ.continuousOn)
        ⟨?_, ?_⟩
      · simp only [Function.comp_apply, h0]
        change (1 - (1 / 2 + (1 / 2 : ℝ) / 8)) ≤ 1 / 2; norm_num
      · simp only [Function.comp_apply, h1]; change (1 / 2 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) / 8; norm_num
    rcases hivt with ⟨s₀, hs₀, hs₀_half⟩
    have heq := hconst s₀ hs₀; rw [C.tailMap_zero] at heq
    have hcoord := congrArg (fun z : C.manifold (Fin.last 2) ↦ (sigOut1 z).1 0) heq
    rw [disconnectedFiberSigmoidNet_networkMap_coord,
      disconnectedFiberSigmoidNet_networkMap_coord] at hcoord
    exact (sigmoidHiddenSum_lt_at_half (sigIn3 (γ s₀)) hs₀_half).ne
      ((Real.sigmoid_strictMono.injective hcoord).trans hpm_sum)
  have hnot_preconn : ¬ IsPreconnected (C.equivClass 0 pm) := by
    intro hpre
    let U₁ : Set (C.manifold 0) := {q | coord0 q < 1 / 2}
    let U₂ : Set (C.manifold 0) := {q | 1 / 2 < coord0 q}
    have hcov : C.equivClass 0 pm ⊆ U₁ ∪ U₂ := fun q hq ↦ by
      have hnet := C.networkMap_eq_of_indistinguishable ((C.mem_equivClass_iff 0 pm q).mp hq)
      have hcoord := congrArg (fun z : C.manifold (Fin.last 2) ↦ (sigOut1 z).1 0) hnet
      rw [disconnectedFiberSigmoidNet_networkMap_coord,
        disconnectedFiberSigmoidNet_networkMap_coord] at hcoord
      have hsum_eq := (Real.sigmoid_strictMono.injective hcoord).symm.trans hpm_sum
      rcases lt_trichotomy (coord0 q) (1 / 2) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact False.elim ((sigmoidHiddenSum_lt_at_half (sigIn3 q) heq).ne hsum_eq)
      · exact Or.inr hgt
    have hne₁ : (C.equivClass 0 pm ∩ U₁).Nonempty := ⟨pm, C.self_mem_equivClass 0 pm,
      show coord0 pm < 1 / 2 by change 1 - (1 / 2 + (1 / 2 : ℝ) / 8) < 1 / 2; norm_num⟩
    have hne₂ : (C.equivClass 0 pm ∩ U₂).Nonempty := ⟨pp, (C.mem_equivClass_iff 0 pm pp).mpr hind,
      show 1 / 2 < coord0 pp by change (1 / 2 : ℝ) < 1 / 2 + (1 / 2 : ℝ) / 8; norm_num⟩
    obtain ⟨q, _, hq₁, hq₂⟩ := hpre U₁ U₂ (isOpen_lt hcoord0_cont continuous_const)
      (isOpen_lt continuous_const hcoord0_cont) hcov hne₁ hne₂
    change coord0 q < 1 / 2 at hq₁; change 1 / 2 < coord0 q at hq₂; linarith
  exact ⟨pm, pp, hind, hnot_fib, hnot_preconn,
    fun hpath ↦ hnot_preconn hpath.isConnected.isPreconnected⟩

/-- Without fiber connectedness, the canonical quotient map $M_0 / {\sim_{\mathcal{N}}} \to
M_0 / {\sim_0}$ need not be injective even when every layer strictly decreases dimension. -/
theorem disconnectedFiberSigmoidNet_not_injective_fiberPathToMetricQuotient :
    ¬ Injective (disconnectedFiberSigmoidNet.toManifoldChain.fiberPathToMetricQuotient 0) := by
  intro hinj
  obtain ⟨p, q, hind, hnot_fib, _, _⟩ :=
    disconnectedFiberSigmoidNet_indistinguishable_not_fiberPathEquiv
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  have heq : C.fiberPathToMetricQuotient 0 (C.fiberPathQuotientMk 0 p) =
      C.fiberPathToMetricQuotient 0 (C.fiberPathQuotientMk 0 q) := by
    rw [C.fiberPathToMetricQuotient_mk, C.fiberPathToMetricQuotient_mk, C.metricQuotientMk_eq_iff]
    exact hind
  exact hnot_fib ((C.fiberPathQuotientMk_eq_iff 0 p q).mp (hinj heq))

end Papers.arxiv_2201_09656
