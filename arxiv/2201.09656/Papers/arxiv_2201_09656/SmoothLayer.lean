module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v2), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2201_09656.ChainFramework
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Smooth Feedforward Layers, Activation Diffeomorphisms, and Neural Networks

Formalizes Section 3.2 (*A geometric framework for neural networks*) of Alessandro Benfenati and
Alessio Marta, *A singular Riemannian geometry approach to Deep Neural Networks I. Theoretical
foundations* (`arXiv:2201.09656v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09656».SmoothLayer`: smooth layer $\Lambda(x) = F(Ax + b)$ into a nonempty
  connected open target $M_{\mathrm{out}} \subseteq \mathbb{R}^{d_{\mathrm{out}}}$ diffeomorphic
  to $\mathbb{R}^{d_{\mathrm{out}}}$, with `SmoothLayer.HasFullRank`, smooth embedding/submersion
  theorems, and `SmoothLayer.isOpenMap_evalOn_of_le_of_hasFullRank`.
* `Papers.«arxiv-2201.09656».minorDetSumSq`, `minorDetSumSqPoly`, `volume_rank_lt_min_eq_zero`,
  `measure_rank_lt_min_eq_zero_of_absolutelyContinuous`: sum-of-squared-minors polynomial and
  nullity of rank-deficient $m \times n$ real matrices.
* `Papers.«arxiv-2201.09656».softplusDiffeomorph`, `sigmoidDiffeomorph`, `iooDiffeomorph`,
  `piSoftplusDiffeomorph`, `piSigmoidDiffeomorph`, `piCubeDiffeomorph`, `softmax`, `relu`:
  activation diffeomorphisms, softmax simplex/shift properties, and non-$C^1$ regularity of ReLU.
* `Papers.«arxiv-2201.09656».SmoothNeuralNetwork`: smooth neural network of depth $n \ge 2$,
  `SmoothNeuralNetwork.toManifoldChain`, `SmoothNeuralNetwork.satisfiesAssumption2_of_hasFullRank`,
  shallow/deep dichotomy, and concrete sigmoid network examples.

## Source correspondence

* `\label{Assumption_N1}`, `\label{def_layer}`, `\label{ex:fsl}`: `SmoothLayer`,
  `SmoothLayer.isOpenMap_evalOn_of_le_of_hasFullRank`, `feedforwardSigmoidLayer`,
  `feedforwardSigmoidMap`.
* `\label{Assumption_FR}` and random-matrix remark: `SmoothLayer.HasFullRank`,
  `minorDetSumSq`, `minorDetSumSq_eq_zero_iff`, `minorDetSumSqPoly`,
  `volume_mvPolynomial_eval_eq_zero`, `volume_rank_lt_min_eq_zero`,
  `measure_rank_lt_min_eq_zero_of_absolutelyContinuous`.
* Activation remark (`Manuscript.tex` lines 602–616): `sigmoidDiffeomorph`, `softplus`,
  `softplusDiffeomorph`, `softmax`, `contDiff_softmax`, `sum_softmax_eq_one`,
  `not_injective_softmax`, `relu`, `not_differentiableAt_relu_zero`, `not_contDiff_one_relu`.
* `\label{def:smooth_neural_network}` and examples (`Manuscript.tex` lines 619–657):
  `SmoothNeuralNetwork`, `SmoothNeuralNetwork.toManifoldChain`, `shallowSigmoidNetwork`,
  `deepSigmoidNetwork`, `threeNodeSigmoidMatrix`, `threeNodeSigmoidLayer`.
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2201_09656

/-! ### Smooth Feedforward Layers and Full-Rank Hypothesis -/

/-- A smooth feedforward layer $\Lambda(x) = F(Ax + b)$ into an open connected target manifold
$M_{\mathrm{out}} \subseteq \mathbb{R}^{d_{\mathrm{out}}}$ diffeomorphic to
$\mathbb{R}^{d_{\mathrm{out}}}$. -/
structure SmoothLayer (d_in d_out : ℕ) where
  /-- Matrix of weights $A \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
  weights : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Vector of biases $b \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
  bias : EuclideanSpace ℝ (Fin d_out)
  /-- Open target manifold $M_{\mathrm{out}} \subseteq \mathbb{R}^{d_{\mathrm{out}}}$. -/
  targetOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_out))
  [targetNonempty : Nonempty targetOpen]
  [targetConnected : ConnectedSpace targetOpen]
  /-- Activation diffeomorphism $F : \mathbb{R}^{d_{\mathrm{out}}} \simeq M_{\mathrm{out}}$. -/
  activation : EuclideanSpace ℝ (Fin d_out) ≃ₘ^∞⟮eucModel d_out, eucModel d_out⟯ targetOpen

namespace SmoothLayer

variable {d_in d_out : ℕ} (L : SmoothLayer d_in d_out)

instance instTargetNonempty : Nonempty L.targetOpen := L.targetNonempty
instance instTargetConnected : ConnectedSpace L.targetOpen := L.targetConnected

/-- Construct a smooth layer whose target manifold is $\mathbb{R}^{d_{\mathrm{out}}}$ (`⊤`). -/
def ofGlobalDiffeomorph (weights : Matrix (Fin d_out) (Fin d_in) ℝ)
    (bias : EuclideanSpace ℝ (Fin d_out))
    (F : EuclideanSpace ℝ (Fin d_out) ≃ₘ^∞⟮eucModel d_out, eucModel d_out⟯
      EuclideanSpace ℝ (Fin d_out)) : SmoothLayer d_in d_out where
  weights := weights
  bias := bias
  targetOpen := ⊤
  targetNonempty := ⟨⟨0, trivial⟩⟩
  targetConnected :=
    (Diffeomorph.ofTop (I := eucModel d_out) (n := ∞) ⊤ rfl).toHomeomorph.connectedSpace_iff.mpr
      inferInstance
  activation := F.trans (Diffeomorph.ofTop (I := eucModel d_out) (n := ∞) ⊤ rfl).symm

/-- The underlying linear map $x \mapsto A x$ on Euclidean spaces. -/
def linearMap : EuclideanSpace ℝ (Fin d_in) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_out) :=
  (WithLp.linearEquiv 2 ℝ (Fin d_out → ℝ)).symm.toLinearMap.comp
    (L.weights.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d_in → ℝ)).toLinearMap)

@[simp] theorem linearMap_apply (x : EuclideanSpace ℝ (Fin d_in)) :
    L.linearMap x = WithLp.toLp 2 (L.weights.mulVec (WithLp.ofLp x)) := by rfl
theorem linearMap_injective_iff :
    Function.Injective L.linearMap ↔ Function.Injective (Matrix.mulVecLin L.weights) := by
  simp only [linearMap, LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.injective_comp,
    EquivLike.comp_injective]
theorem linearMap_surjective_iff :
    Function.Surjective L.linearMap ↔ Function.Surjective (Matrix.mulVecLin L.weights) := by
  simp only [linearMap, LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.surjective_comp,
    EquivLike.comp_surjective]

/-- The affine pre-activation map $x \mapsto A x + b$. -/
def affineMap (x : EuclideanSpace ℝ (Fin d_in)) : EuclideanSpace ℝ (Fin d_out) :=
  WithLp.toLp 2 (L.weights.mulVec (WithLp.ofLp x)) + L.bias
theorem affineMap_def :
    L.affineMap = fun x ↦ WithLp.toLp 2 (L.weights.mulVec (WithLp.ofLp x)) + L.bias := by rfl
theorem affineMap_eq_linearMap_add (x : EuclideanSpace ℝ (Fin d_in)) :
    L.affineMap x = L.linearMap.toContinuousLinearMap x + L.bias := by rfl
@[simp] theorem affineMap_apply_coord (x : EuclideanSpace ℝ (Fin d_in)) (i : Fin d_out) :
    (L.affineMap x) i = (∑ j : Fin d_in, L.weights i j * x j) + L.bias i := by
  simp [affineMap, Matrix.mulVec, dotProduct]

/-- Evaluation of the smooth layer $\Lambda(x) = F(Ax + b) \in M_{\mathrm{out}}$. -/
def eval (x : EuclideanSpace ℝ (Fin d_in)) : L.targetOpen := L.activation (L.affineMap x)
theorem eval_def : L.eval = fun x ↦ L.activation (L.affineMap x) := by rfl
@[simp] theorem eval_apply (x : EuclideanSpace ℝ (Fin d_in)) :
    L.eval x = L.activation (L.affineMap x) := by rfl

/-- Restriction of the smooth layer to an open domain $U \subseteq \mathbb{R}^{d_{\mathrm{in}}}$. -/
def evalOn (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_in))) (x : U) : L.targetOpen :=
  L.eval x.1
theorem evalOn_def (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_in))) :
    L.evalOn U = fun x ↦ L.eval x.1 := by rfl
@[simp] theorem evalOn_apply (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_in))) (x : U) :
    L.evalOn U x = L.eval x.1 := by rfl

theorem contDiff_affineMap : ContDiff ℝ ω L.affineMap :=
  L.linearMap.toContinuousLinearMap.contDiff.add contDiff_const
theorem contMDiff_affineMap : ContMDiff (eucModel d_in) (eucModel d_out) ∞ L.affineMap :=
  (L.contDiff_affineMap.of_le le_top).contMDiff
theorem contMDiff_eval : ContMDiff (eucModel d_in) (eucModel d_out) ∞ L.eval :=
  L.activation.contMDiff.comp L.contMDiff_affineMap
theorem contMDiff_evalOn (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_in))) :
    ContMDiff (eucModel d_in) (eucModel d_out) ∞ (L.evalOn U) :=
  L.contMDiff_eval.comp contMDiff_subtype_val

/-- The full-rank hypothesis $\mathrm{rank}(A) = \min(d_{\mathrm{in}}, d_{\mathrm{out}})$. -/
def HasFullRank : Prop := L.weights.rank = min d_in d_out
@[simp] theorem hasFullRank_iff : L.HasFullRank ↔ L.weights.rank = min d_in d_out := by rfl
theorem hasFullRank_iff_injective (hd : d_in ≤ d_out) :
    L.HasFullRank ↔ Function.Injective (Matrix.mulVecLin L.weights) := by
  rw [hasFullRank_iff, min_eq_left hd]
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin L.weights)
  rw [Module.finrank_fin_fun ℝ] at hrk
  change L.weights.rank + Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin L.weights)) = d_in
    at hrk
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega
theorem hasFullRank_iff_surjective (hd : d_out ≤ d_in) :
    L.HasFullRank ↔ Function.Surjective (Matrix.mulVecLin L.weights) := by
  rw [hasFullRank_iff, min_eq_right hd, Matrix.coe_mulVecLin,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- A full-rank smooth layer with $d_{\mathrm{in}} \le d_{\mathrm{out}}$ is a smooth embedding. -/
theorem isSmoothEmbedding_of_hasFullRank (hd : d_in ≤ d_out) (hrank : L.HasFullRank) :
    Manifold.IsSmoothEmbedding (eucModel d_in) (eucModel d_out) ∞ L.eval := by
  have hinj : Function.Injective L.linearMap.toContinuousLinearMap :=
    L.linearMap_injective_iff.mpr ((L.hasFullRank_iff_injective hd).mp hrank)
  obtain ⟨B, hB⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  let g : EuclideanSpace ℝ (Fin d_out) → EuclideanSpace ℝ (Fin d_in) := fun y ↦ B (y - L.bias)
  have hgf : Function.LeftInverse g L.affineMap := fun x ↦ by
    dsimp only [g]; rw [affineMap_eq_linearMap_add, add_sub_cancel_right]; exact hB x
  have hg_cont : Continuous g := B.continuous.comp (continuous_id.sub continuous_const)
  have hg_mdiff : ∀ x, MDifferentiableAt (eucModel d_out) (eucModel d_in) g (L.affineMap x) :=
    fun _ ↦ ((B.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.mdifferentiableAt
      (n := ∞) (by simp))
  have haff_emb : Manifold.IsSmoothEmbedding (eucModel d_in) (eucModel d_out) ∞ L.affineMap :=
    ⟨L.contMDiff_affineMap.isImmersion_of_leftInverse (by simp) hg_mdiff hgf,
      (hgf.isClosedEmbedding hg_cont L.contMDiff_affineMap.continuous).isEmbedding⟩
  exact TauCeti.isSmoothEmbedding_diffeomorph_comp haff_emb L.activation

theorem isSmoothEmbedding_evalOn_of_hasFullRank
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_in)))
    (hd : d_in ≤ d_out) (hrank : L.HasFullRank) :
    Manifold.IsSmoothEmbedding (eucModel d_in) (eucModel d_out) ∞ (L.evalOn U) :=
  (L.isSmoothEmbedding_of_hasFullRank hd hrank).comp_subtypeVal U

/-- A full-rank smooth layer with $d_{\mathrm{out}} \le d_{\mathrm{in}}$ is a smooth submersion. -/
theorem isSubmersion_of_hasFullRank (hd : d_out ≤ d_in) (hrank : L.HasFullRank) :
    Manifold.IsSubmersion (eucModel d_in) (eucModel d_out) ∞ L.eval := by
  have hsurj : Function.Surjective L.linearMap.toContinuousLinearMap :=
    L.linearMap_surjective_iff.mpr ((L.hasFullRank_iff_surjective hd).mp hrank)
  rw [isSubmersion_eucModel_iff_surjective_mfderiv L.contMDiff_eval]; intro x
  change Function.Surjective
    (mfderiv (eucModel d_in) (eucModel d_out) (L.activation ∘ L.affineMap) x)
  rw [L.activation.mfderiv_diffeomorph_comp (by simp) L.affineMap x, ContinuousLinearMap.coe_comp]
  have haff : HasFDerivAt L.affineMap L.linearMap.toContinuousLinearMap x := by
    rw [funext L.affineMap_eq_linearMap_add]
    exact L.linearMap.toContinuousLinearMap.hasFDerivAt.add_const L.bias
  rw [mfderiv_eq_fderiv, haff.fderiv]
  exact (L.activation.isInvertible_mfderiv (by simp)).surjective.comp hsurj

theorem isSubmersion_evalOn_of_hasFullRank
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_in)))
    (hd : d_out ≤ d_in) (hrank : L.HasFullRank) :
    Manifold.IsSubmersion (eucModel d_in) (eucModel d_out) ∞ (L.evalOn U) :=
  isSubmersion_comp_subtypeVal (L.isSubmersion_of_hasFullRank hd hrank) U

/-- A full-rank smooth layer with $d_{\mathrm{out}} \le d_{\mathrm{in}}$ is an open map. -/
theorem isOpenMap_eval_of_le_of_hasFullRank (hd : d_out ≤ d_in) (hrank : L.HasFullRank) :
    IsOpenMap L.eval :=
  isOpenMap_of_isSubmersion_eucModel (L.isSubmersion_of_hasFullRank hd hrank)

theorem isOpenMap_evalOn_of_le_of_hasFullRank
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d_in)))
    (hd : d_out ≤ d_in) (hrank : L.HasFullRank) : IsOpenMap (L.evalOn U) :=
  isOpenMap_of_isSubmersion_eucModel (L.isSubmersion_evalOn_of_hasFullRank U hd hrank)

end SmoothLayer

/-! ### Sum of Squared Maximal Minors and Lebesgue Nullity of Rank-Deficient Matrices -/

/-- Sum of squared determinants of all $\min(m, n) \times \min(m, n)$ submatrices of $A$. -/
def minorDetSumSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ r : Fin (min m n) ↪o Fin m, ∑ c : Fin (min m n) ↪o Fin n, (A.submatrix r c).det ^ 2

theorem minorDetSumSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    minorDetSumSq A =
      ∑ r : Fin (min m n) ↪o Fin m, ∑ c : Fin (min m n) ↪o Fin n, (A.submatrix r c).det ^ 2 := by
  rfl

theorem minorDetSumSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ minorDetSumSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem exists_orderEmb_eq_comp_equiv {k m : ℕ} (r : Fin k ↪ Fin m) :
    ∃ (r' : Fin k ↪o Fin m) (σ : Fin k ≃ Fin k), ∀ i : Fin k, r' (σ i) = r i := by
  let s : Finset (Fin m) := Finset.univ.map r
  let e₀ : Fin k ≃ s := Equiv.ofBijective
    (fun i ↦ ⟨r i, Finset.mem_map_of_mem r (Finset.mem_univ i)⟩)
    ⟨fun i j hij ↦ r.injective (congrArg Subtype.val hij),
      fun ⟨y, hy⟩ ↦ by rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let iso : Fin k ≃o s := s.orderIsoOfFin (by simp [s])
  refine ⟨iso.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ s)),
    e₀.trans iso.toEquiv.symm, fun i ↦ ?_⟩
  change (iso (iso.symm (e₀ i)) : Fin m) = r i; rw [iso.apply_symm_apply]; rfl

/-- `minorDetSumSq A` vanishes if and only if $\mathrm{rank}(A) < \min(m, n)$. -/
theorem minorDetSumSq_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    minorDetSumSq A = 0 ↔ A.rank < min m n := by
  rw [minorDetSumSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff]
  refine ⟨fun hzero ↦ ?_, fun hlt r c ↦ ?_⟩
  · by_contra hge
    obtain ⟨r, c, hdet⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (Nat.le_of_not_lt hge)
    obtain ⟨r', σr, hr'⟩ := exists_orderEmb_eq_comp_equiv r
    obtain ⟨c', σc, hc'⟩ := exists_orderEmb_eq_comp_equiv c
    have hsub : A.submatrix r c = (A.submatrix r' c').submatrix σr σc := by
      ext i j; simp [hr', hc']
    have habs : |(A.submatrix r c).det| = |(A.submatrix r' c').det| := by
      rw [hsub]; exact Matrix.abs_det_submatrix_equiv_equiv σr σc (A.submatrix r' c')
    rw [hzero r' c', abs_zero, abs_eq_zero] at habs; exact hdet habs
  · by_contra hdet
    have hrk : (A.submatrix r c).rank = min m n := by simpa using Matrix.rank_of_det_ne_zero hdet
    exact (hlt.trans_le (hrk ▸ A.rank_submatrix_le r c)).false

/-- `minorDetSumSq A` is strictly positive if and only if $\mathrm{rank}(A) = \min(m, n)$. -/
theorem minorDetSumSq_pos_iff_rank_eq_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 < minorDetSumSq A ↔ A.rank = min m n := by
  rw [(minorDetSumSq_nonneg A).lt_iff_ne', ne_eq, minorDetSumSq_eq_zero_iff, not_lt]
  exact ⟨le_antisymm (le_min A.rank_le_height A.rank_le_width), fun h ↦ h.ge⟩

/-- Multivariate polynomial in the $m n$ matrix entries whose evaluation at $A$ equals
`minorDetSumSq A`. -/
def minorDetSumSqPoly (m n : ℕ) : MvPolynomial (Fin m × Fin n) ℝ :=
  ∑ r : Fin (min m n) ↪o Fin m, ∑ c : Fin (min m n) ↪o Fin n,
    ((Matrix.mvPolynomialX (Fin m) (Fin n) ℝ).submatrix r c).det ^ 2

theorem minorDetSumSqPoly_def (m n : ℕ) :
    minorDetSumSqPoly m n =
      ∑ r : Fin (min m n) ↪o Fin m, ∑ c : Fin (min m n) ↪o Fin n,
        ((Matrix.mvPolynomialX (Fin m) (Fin n) ℝ).submatrix r c).det ^ 2 := by rfl

theorem eval_minorDetSumSqPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    MvPolynomial.eval (Function.uncurry A) (minorDetSumSqPoly m n) = minorDetSumSq A := by
  rw [minorDetSumSqPoly_def, minorDetSumSq_def]; simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simpa only [MvPolynomial.aeval_eq_eval] using
    congrArg (· ^ 2) (Matrix.aeval_det_submatrix_mvPolynomialX (R := ℝ) A r c)

/-- The sum-of-squared-minors polynomial `minorDetSumSqPoly m n` is not identically zero. -/
theorem minorDetSumSqPoly_ne_zero (m n : ℕ) : minorDetSumSqPoly m n ≠ 0 := by
  intro hzero
  let I₀ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let r₀ : Fin (min m n) ↪o Fin m :=
    OrderEmbedding.ofStrictMono (Fin.castLE (Nat.min_le_left m n)) fun _ _ h ↦ h
  let c₀ : Fin (min m n) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (Fin.castLE (Nat.min_le_right m n)) fun _ _ h ↦ h
  have hsub : I₀.submatrix r₀ c₀ = 1 := by
    ext i j; simp only [I₀, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
    rfl
  have hrk : I₀.rank = min m n := le_antisymm (le_min I₀.rank_le_height I₀.rank_le_width) <| by
    have h1 : (I₀.submatrix r₀ c₀).rank = min m n := by rw [hsub, Matrix.rank_one, Fintype.card_fin]
    exact h1 ▸ I₀.rank_submatrix_le r₀ c₀
  have hpos : 0 < minorDetSumSq I₀ := (minorDetSumSq_pos_iff_rank_eq_min I₀).mpr hrk
  have heval := eval_minorDetSumSqPoly I₀; rw [hzero, map_zero] at heval; linarith

/-- The zero locus of any nonzero real multivariate polynomial has Lebesgue measure zero. -/
theorem volume_mvPolynomial_eval_eq_zero {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℝ}
    (hP : P ≠ 0) : MeasureTheory.volume { x : ι → ℝ | MvPolynomial.eval x P = 0 } = 0 :=
  MvPolynomial.volume_setOfPred_eval_eq_zero P hP

/-- Rank-deficient $m \times n$ real matrices form a set of Lebesgue measure zero. -/
theorem volume_rank_lt_min_eq_zero (m n : ℕ) :
    MeasureTheory.volume { A : Matrix (Fin m) (Fin n) ℝ | A.rank < min m n } = 0 := by
  let e : Fin m × Fin n ≃ (Σ _ : Fin m, Fin n) := (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm
  let er : (Fin m × Fin n → ℝ) ≃ᵐ ((_ : Fin m) × Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin m, Fin n ↦ ℝ) e
  have ho := Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin n) ℝ
  have hc : MeasurePreserving (MeasurableEquiv.piCurry (fun _ : Fin m ↦ fun _ : Fin n ↦ ℝ))
      volume volume := by
    simpa only [volume_pi] using
      TauCeti.measurePreserving_piCurry (fun _ : Fin m ↦ fun _ : Fin n ↦ (volume : Measure ℝ))
  have hr : MeasurePreserving er volume volume := by
    simpa only [volume_pi] using
      measurePreserving_piCongrLeft (fun _ : Σ _ : Fin m, Fin n ↦ (volume : Measure ℝ)) e
  rw [← ho.measure_preimage_equiv, ← hc.measure_preimage_equiv, ← hr.measure_preimage_equiv]
  convert volume_mvPolynomial_eval_eq_zero (minorDetSumSqPoly_ne_zero m n) using 2
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← minorDetSumSq_eq_zero_iff,
    ← eval_minorDetSumSqPoly]
  have hfun : Function.uncurry (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ
      (MeasurableEquiv.piCurry (fun _ : Fin m ↦ fun _ : Fin n ↦ ℝ) (er x))) = x := by
    ext ⟨i, j⟩
    simp [er, e, Function.uncurry, MeasurableEquiv.piCongrLeft, Sigma.curry,
      Equiv.piCongrLeft_apply_eq_cast]
  rw [hfun]

/-- Under any measure absolutely continuous with respect to Lebesgue measure on
$\mathbb{R}^{m \times n}$, rank-deficient matrices have measure zero. -/
theorem measure_rank_lt_min_eq_zero_of_absolutelyContinuous {m n : ℕ}
    {μ : MeasureTheory.Measure (Matrix (Fin m) (Fin n) ℝ)} (hμ : μ ≪ MeasureTheory.volume) :
    μ { A : Matrix (Fin m) (Fin n) ℝ | A.rank < min m n } = 0 :=
  hμ (volume_rank_lt_min_eq_zero m n)

/-! ### Activation Functions: Softplus, Sigmoid, Open Boxes, Softmax, and ReLU -/

/-- The whole Euclidean space $\mathbb{R}^d$ viewed as a nonempty connected open subset. -/
@[expose] def univOpen (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⊤

@[simp] theorem mem_univOpen {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : x ∈ univOpen d := trivial
instance instNonemptyUnivOpen (d : ℕ) : Nonempty (univOpen d) := ⟨⟨0, trivial⟩⟩
instance instConnectedUnivOpen (d : ℕ) : ConnectedSpace (univOpen d) :=
  (Diffeomorph.ofTop (I := eucModel d) (n := ∞) ⊤ rfl).toHomeomorph.connectedSpace_iff.mpr
    inferInstance

/-- The open ray $(0, \infty) \subseteq \mathbb{R}$ as an open submanifold. -/
@[expose] def posRealOpen : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ as an open submanifold. -/
@[expose] def unitIntervalOpen : TopologicalSpace.Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
/-- The open interval $(a, b) \subseteq \mathbb{R}$ as an open submanifold. -/
@[expose] def iooOpen (a b : ℝ) : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- The softplus activation function $\mathrm{softplus}(x) = \ln(1 + e^x)$. -/
def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

theorem softplus_def (x : ℝ) : softplus x = Real.log (1 + Real.exp x) := by rfl
theorem softplus_pos (x : ℝ) : 0 < softplus x := Real.log_pos (by linarith [Real.exp_pos x])
theorem contDiff_softplus : ContDiff ℝ ω softplus :=
  (contDiff_const.add Real.contDiff_exp).log (fun _ ↦ by positivity)

private theorem sigmoid_eq_exp_div (x : ℝ) : Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring

theorem hasDerivAt_softplus (x : ℝ) : HasDerivAt softplus (Real.sigmoid x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp x) x := by
    simpa using (Real.hasDerivAt_exp x).const_add (1 : ℝ)
  exact (h1.log (by positivity)).congr_deriv (sigmoid_eq_exp_div x).symm

theorem deriv_softplus (x : ℝ) : deriv softplus x = Real.sigmoid x := (hasDerivAt_softplus x).deriv

/-- The softplus function as a $C^\infty$ diffeomorphism $\mathbb{R} \simeq (0, \infty)$. -/
def softplusDiffeomorph : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ posRealOpen where
  toFun x := ⟨softplus x, softplus_pos x⟩
  invFun y := Real.log (Real.exp y.1 - 1)
  left_inv x := by
    simp only [softplus, Real.exp_log (by positivity : (0 : ℝ) < 1 + Real.exp x),
      add_sub_cancel_left, Real.log_exp]
  right_inv y := by
    ext; have hy : 0 < Real.exp y.1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr y.2)
    simp only [softplus, Real.exp_log hy, add_sub_cancel, Real.log_exp]
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff posRealOpen]
    exact (contDiff_softplus.of_le le_top).contMDiff
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : posRealOpen ↦ Real.log (Real.exp y.1 - 1))
    have hsub : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : posRealOpen ↦ Real.exp y.1 - 1) :=
      ((Real.contDiff_exp.of_le le_top).contMDiff.comp contMDiff_subtype_val).sub contMDiff_const
    exact fun y ↦ ((Real.contDiffAt_log.2
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr y.2)).ne').contMDiffAt).comp y (hsub y)

@[simp] theorem softplusDiffeomorph_apply_coe (x : ℝ) :
    (softplusDiffeomorph x : ℝ) = softplus x := by rfl
@[simp] theorem softplusDiffeomorph_symm_apply (y : posRealOpen) :
    softplusDiffeomorph.symm y = Real.log (Real.exp y.1 - 1) := by rfl

/-- The sigmoid function $\sigma(x) = \frac{e^x}{1 + e^x}$ as a $C^\infty$ diffeomorphism
$\mathbb{R} \simeq (0, 1)$. -/
def sigmoidDiffeomorph : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ unitIntervalOpen where
  toFun x := ⟨Real.sigmoid x, ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩⟩
  invFun y := Real.log (y.1 / (1 - y.1))
  left_inv x := by
    have h1 : 1 - Real.sigmoid x = (1 + Real.exp x)⁻¹ := by
      rw [sigmoid_eq_exp_div]; field_simp; ring
    have hdiv : Real.sigmoid x / (1 - Real.sigmoid x) = Real.exp x := by
      rw [h1, sigmoid_eq_exp_div]; field_simp
    simp only [hdiv, Real.log_exp]
  right_inv y := by
    ext; have hpos : 0 < y.1 / (1 - y.1) := div_pos y.2.1 (sub_pos.mpr y.2.2)
    have hne : 1 - y.1 ≠ 0 := (sub_pos.mpr y.2.2).ne'
    simp only [sigmoid_eq_exp_div, Real.exp_log hpos]; field_simp; ring
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff unitIntervalOpen]
    exact (contDiff_sigmoid.of_le le_top).contMDiff
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : unitIntervalOpen ↦ Real.log (y.1 / (1 - y.1)))
    have hrat : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t / (1 - t)) (Set.Ioo 0 1) :=
      contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) (fun _ ht ↦ (sub_pos.mpr ht.2).ne')
    exact fun y ↦ ((Real.contDiffAt_log.2
      (div_pos y.2.1 (sub_pos.mpr y.2.2)).ne').contMDiffAt).comp y
        ((hrat.contDiffAt (isOpen_Ioo.mem_nhds y.2)).contMDiffAt.comp y (contMDiff_subtype_val y))

@[simp] theorem sigmoidDiffeomorph_apply_coe (x : ℝ) :
    (sigmoidDiffeomorph x : ℝ) = Real.sigmoid x := by rfl
@[simp] theorem sigmoidDiffeomorph_symm_apply (y : unitIntervalOpen) :
    sigmoidDiffeomorph.symm y = Real.log (y.1 / (1 - y.1)) := by rfl

/-- Any nonempty open interval $(a, b) \subseteq \mathbb{R}$ ($a < b$) is $C^\infty$ diffeomorphic
to $\mathbb{R}$. -/
def iooDiffeomorph (a b : ℝ) (hab : a < b) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ iooOpen a b :=
  let aff : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := Diffeomorph.smulAdd ∞ (b - a) a (sub_pos.mpr hab).ne'
  sigmoidDiffeomorph.trans
    { toFun := fun t ↦ ⟨aff t.1, by
        rcases t.2 with ⟨ht0, ht1⟩; have hba : 0 < b - a := sub_pos.mpr hab
        change aff t.1 ∈ Set.Ioo a b
        simp only [aff, Diffeomorph.smulAdd_apply, smul_eq_mul, Set.mem_Ioo]
        exact ⟨by nlinarith, by nlinarith⟩⟩
      invFun := fun y ↦ ⟨aff.symm y.1, by
        rcases y.2 with ⟨hya, hyb⟩; have hba : 0 < b - a := sub_pos.mpr hab
        change aff.symm y.1 ∈ Set.Ioo (0 : ℝ) 1
        simp only [aff, Diffeomorph.smulAdd_symm_apply, smul_eq_mul, Set.mem_Ioo]
        exact ⟨mul_pos (inv_pos.mpr hba) (sub_pos.mpr hya),
          (inv_mul_lt_iff₀ hba).mpr (by linarith)⟩⟩
      left_inv := fun t ↦ Subtype.ext (aff.symm_apply_apply t.1)
      right_inv := fun y ↦ Subtype.ext (aff.apply_symm_apply y.1)
      contMDiff_toFun := by
        rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (iooOpen a b)]
        exact aff.contMDiff.comp contMDiff_subtype_val
      contMDiff_invFun := by
        rw [← TauCeti.ContMDiff.subtypeVal_comp_iff unitIntervalOpen]
        exact aff.symm.contMDiff.comp contMDiff_subtype_val }

/-- Open box $\prod_{i=1}^d U \subseteq \mathbb{R}^d$ formed from an open subset $U \subseteq
\mathbb{R}$. -/
@[expose] def openPiSet (d : ℕ) (U : TopologicalSpace.Opens ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ U}
  is_open' := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ U} =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' (U : Set ℝ) := by ext x; simp
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦ U.isOpen.preimage (PiLp.continuous_apply 2 _ i)

theorem mem_openPiSet_iff {d : ℕ} {U : TopologicalSpace.Opens ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ openPiSet d U ↔ ∀ i : Fin d, x i ∈ U := Iff.rfl

/-- Coordinatewise $C^\infty$ diffeomorphism $\mathbb{R}^d \simeq \prod_{i=1}^d U$ induced by a
one-dimensional diffeomorphism $\mathbb{R} \simeq U$. -/
def piOpenDiffeomorph (d : ℕ) (U : TopologicalSpace.Opens ℝ) (e : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ U) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮eucModel d, eucModel d⟯ openPiSet d U where
  toFun x := ⟨WithLp.toLp 2 (fun i : Fin d ↦ (e (x i) : ℝ)), fun i ↦ (e (x i)).2⟩
  invFun y := WithLp.toLp 2 (fun i : Fin d ↦ e.symm ⟨y.1 i, y.2 i⟩)
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (openPiSet d U), contMDiff_iff_contDiff,
      contDiff_piLp]
    exact fun i ↦ contMDiff_iff_contDiff.mp ((contMDiff_subtype_val.comp e.contMDiff).comp
      (contDiff_piLp_apply (p := 2) (i := i)).contMDiff)
  contMDiff_invFun := by
    have hpi : ContMDiff (eucModel d) 𝓘(ℝ, Fin d → ℝ) ∞
        (fun y : openPiSet d U ↦ fun i : Fin d ↦ e.symm ⟨y.1 i, y.2 i⟩) := by
      rw [contMDiff_pi_module_iff]; intro i
      have hy : ContMDiff (eucModel d) 𝓘(ℝ) ∞ (fun y : openPiSet d U ↦ (⟨y.1 i, y.2 i⟩ : U)) := by
        rw [← TauCeti.ContMDiff.subtypeVal_comp_iff U]
        exact ((contDiff_piLp_apply (p := 2) (i := i)).contMDiff).comp contMDiff_subtype_val
      exact e.symm.contMDiff.comp hy
    exact (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin d ↦ ℝ)
      (n := ∞)).contMDiff.comp hpi

@[simp] theorem piOpenDiffeomorph_apply_coord (d : ℕ) (U : TopologicalSpace.Opens ℝ)
    (e : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ U) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((piOpenDiffeomorph d U e x : EuclideanSpace ℝ (Fin d)) i) = (e (x i) : ℝ) := by rfl

private theorem connectedSpace_openPiSet (d : ℕ) (U : TopologicalSpace.Opens ℝ)
    (e : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ U) : ConnectedSpace (openPiSet d U) :=
  (piOpenDiffeomorph d U e).toHomeomorph.connectedSpace_iff.mp inferInstance

/-- The open positive orthant $(0, \infty)^d \subseteq \mathbb{R}^d$. -/
@[expose] def openPositiveOrthant (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  openPiSet d posRealOpen

/-- Coordinatewise softplus diffeomorphism $\mathbb{R}^d \simeq (0, \infty)^d$. -/
def piSoftplusDiffeomorph (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮eucModel d, eucModel d⟯ openPositiveOrthant d :=
  piOpenDiffeomorph d posRealOpen softplusDiffeomorph

@[simp] theorem piSoftplusDiffeomorph_apply_coord (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    ((piSoftplusDiffeomorph d x : EuclideanSpace ℝ (Fin d)) i) = softplus (x i) := by rfl

instance instNonemptyOpenPositiveOrthant (d : ℕ) : Nonempty (openPositiveOrthant d) :=
  ⟨piSoftplusDiffeomorph d 0⟩
instance instConnectedOpenPositiveOrthant (d : ℕ) : ConnectedSpace (openPositiveOrthant d) :=
  connectedSpace_openPiSet d posRealOpen softplusDiffeomorph

/-- The open unit hypercube $(0, 1)^d \subseteq \mathbb{R}^d$. -/
@[expose] def openUnitCube (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  openPiSet d unitIntervalOpen

/-- Coordinatewise sigmoid diffeomorphism $\mathbb{R}^d \simeq (0, 1)^d$. -/
def piSigmoidDiffeomorph (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮eucModel d, eucModel d⟯ openUnitCube d :=
  piOpenDiffeomorph d unitIntervalOpen sigmoidDiffeomorph

@[simp] theorem piSigmoidDiffeomorph_apply_coord (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    ((piSigmoidDiffeomorph d x : EuclideanSpace ℝ (Fin d)) i) = Real.sigmoid (x i) := by rfl

instance instNonemptyOpenUnitCube (d : ℕ) : Nonempty (openUnitCube d) := ⟨piSigmoidDiffeomorph d 0⟩
instance instConnectedOpenUnitCube (d : ℕ) : ConnectedSpace (openUnitCube d) :=
  connectedSpace_openPiSet d unitIntervalOpen sigmoidDiffeomorph

/-- The open hypercube $(a, b)^d \subseteq \mathbb{R}^d$. -/
@[expose] def openCube (d : ℕ) (a b : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  openPiSet d (iooOpen a b)

/-- Coordinatewise diffeomorphism $\mathbb{R}^d \simeq (a, b)^d$ for $a < b$. -/
def piCubeDiffeomorph (d : ℕ) (a b : ℝ) (hab : a < b) :
    EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮eucModel d, eucModel d⟯ openCube d a b :=
  piOpenDiffeomorph d (iooOpen a b) (iooDiffeomorph a b hab)

theorem nonempty_openCube (d : ℕ) (a b : ℝ) (hab : a < b) : Nonempty (openCube d a b) :=
  ⟨piCubeDiffeomorph d a b hab 0⟩
theorem connectedSpace_openCube (d : ℕ) (a b : ℝ) (hab : a < b) :
    ConnectedSpace (openCube d a b) :=
  connectedSpace_openPiSet d (iooOpen a b) (iooDiffeomorph a b hab)

/-- The softmax map $\mathrm{softmax}(x)_j = \frac{e^{x_j}}{\sum_{k=1}^d e^{x_k}}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def softmax {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ Real.exp (x j) / ∑ k : Fin d, Real.exp (x k))
theorem softmax_def {d : ℕ} :
    softmax (d := d) =
      fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ Real.exp (x j) / ∑ k : Fin d, Real.exp (x k)) := by
  rfl
@[simp] theorem softmax_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    softmax x j = Real.exp (x j) / ∑ k : Fin d, Real.exp (x k) := by rfl

/-- Real-analytic smoothness of the softmax map on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_softmax {d : ℕ} : ContDiff ℝ ω (softmax (d := d)) := by
  rw [softmax_def, contDiff_piLp]; intro j
  refine (Real.contDiff_exp.comp (contDiff_piLp_apply (p := 2) (i := j))).div
    (ContDiff.sum fun k _ ↦ Real.contDiff_exp.comp (contDiff_piLp_apply (p := 2) (i := k)))
    fun x ↦ (Finset.sum_pos (fun k _ ↦ Real.exp_pos (x k)) ⟨j, Finset.mem_univ j⟩).ne'
theorem softmax_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : 0 < softmax x j :=
  (softmax_apply x j).symm ▸ div_pos (Real.exp_pos (x j))
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos (x k)) ⟨j, Finset.mem_univ j⟩)

/-- For $d > 0$, the coordinates of `softmax x` sum to $1$. -/
theorem sum_softmax_eq_one {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, softmax x j = 1 := by
  simp only [softmax_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun k _ ↦ Real.exp_pos (x k)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩).ne'

/-- Shift invariance of `softmax` along constant vectors $(c, \dots, c)$. -/
theorem softmax_add_const {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    softmax (x + WithLp.toLp 2 (fun _ : Fin d ↦ c)) = softmax x := by
  ext j; simp only [softmax_apply, PiLp.add_apply, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right (Real.exp (x j)) (∑ k : Fin d, Real.exp (x k)) (Real.exp_pos c).ne'

/-- For $d > 0$, `softmax` is not injective on `EuclideanSpace ℝ (Fin d)`. -/
theorem not_injective_softmax {d : ℕ} (hd : 0 < d) : ¬ Function.Injective (softmax (d := d)) := by
  intro hinj
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have heq : softmax u = softmax (0 : EuclideanSpace ℝ (Fin d)) := by
    simpa [u] using softmax_add_const (0 : EuclideanSpace ℝ (Fin d)) 1
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) (hinj heq)
  norm_num [u] at hcoord

/-- The scalar rectified linear unit $\mathrm{ReLU}(x) = \max(0, x)$. -/
def relu (x : ℝ) : ℝ := max 0 x
theorem relu_def (x : ℝ) : relu x = max 0 x := by rfl
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := by rw [relu_def]; exact max_eq_left hx
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := by rw [relu_def]; exact max_eq_right hx

/-- The scalar ReLU function is not differentiable at $0$. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ relu 0 := by
  intro hd
  have hright : HasDerivWithinAt relu 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ relu_of_nonneg hx)
      (relu_of_nonneg le_rfl)
  have hleft : HasDerivWithinAt relu 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ relu_of_nonpos hx)
      (relu_of_nonpos le_rfl)
  have h1 := UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffWithinAt_Ici 0)
    hd.hasDerivAt.hasDerivWithinAt hright
  have h0 := UniqueDiffWithinAt.eq_deriv (Set.Iic 0) (uniqueDiffWithinAt_Iic 0)
    hd.hasDerivAt.hasDerivWithinAt hleft
  linarith

/-- The scalar ReLU function is not $C^1$ on $\mathbb{R}$. -/
theorem not_contDiff_one_relu : ¬ ContDiff ℝ 1 relu :=
  fun h ↦ not_differentiableAt_relu_zero (h.differentiable one_ne_zero 0)

/-! ### Smooth Neural Networks -/

/-- A smooth neural network of depth $n \ge 2$ consisting of an open connected input domain
$M_0 \subseteq \mathbb{R}^{d_0}$ and $n$ smooth layers $\Lambda_1, \dots, \Lambda_n$. -/
structure SmoothNeuralNetwork (n : ℕ) where
  /-- Depth bound $n \ge 2$. -/
  two_le : 2 ≤ n
  /-- Intrinsic dimension $d_k$ at each stage $k \in \{0, \dots, n\}$. -/
  dim : Fin (n + 1) → ℕ
  /-- Open input manifold $M_0 \subseteq \mathbb{R}^{d_0}$. -/
  inputOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (dim 0)))
  [inputNonempty : Nonempty inputOpen]
  [inputConnected : ConnectedSpace inputOpen]
  /-- The $n$ smooth layers $\Lambda_{i+1} : M_i \to M_{i+1}$. -/
  layer : (i : Fin n) → SmoothLayer (dim i.castSucc) (dim i.succ)

namespace SmoothNeuralNetwork

variable {n : ℕ} (NN : SmoothNeuralNetwork n)

/-- The open subset $M_k \subseteq \mathbb{R}^{d_k}$ at stage $k \in \{0, \dots, n\}$. -/
@[expose] def openSet :
    (k : Fin (n + 1)) → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (NN.dim k))) :=
  Fin.cases NN.inputOpen (fun i ↦ (NN.layer i).targetOpen)

@[simp] theorem openSet_zero : NN.openSet 0 = NN.inputOpen := rfl
@[simp] theorem openSet_succ (i : Fin n) : NN.openSet i.succ = (NN.layer i).targetOpen := rfl

instance instOpenSetNonempty (k : Fin (n + 1)) : Nonempty (NN.openSet k) :=
  Fin.cases NN.inputNonempty (fun i ↦ (NN.layer i).targetNonempty) k
instance instOpenSetConnected (k : Fin (n + 1)) : ConnectedSpace (NN.openSet k) :=
  Fin.cases NN.inputConnected (fun i ↦ (NN.layer i).targetConnected) k

/-- The $i$-th layer map $\Lambda_{i+1} : M_i \to M_{i+1}$ restricted to $M_i$. -/
def layerMap (i : Fin n) : NN.openSet i.castSucc → NN.openSet i.succ :=
  (NN.layer i).evalOn (NN.openSet i.castSucc)

theorem layerMap_def (i : Fin n) :
    NN.layerMap i = (NN.layer i).evalOn (NN.openSet i.castSucc) := by rfl
@[simp] theorem layerMap_apply (i : Fin n) (x : NN.openSet i.castSucc) :
    NN.layerMap i x = (NN.layer i).evalOn (NN.openSet i.castSucc) x := by rfl

theorem contMDiff_layerMap (i : Fin n) :
    ContMDiff (eucModel (NN.dim i.castSucc)) (eucModel (NN.dim i.succ)) ∞ (NN.layerMap i) :=
  (NN.layer i).contMDiff_evalOn (NN.openSet i.castSucc)

/-- Every layer of the network satisfies the full-rank hypothesis. -/
def HasFullRank : Prop := ∀ i : Fin n, (NN.layer i).HasFullRank
@[simp] theorem hasFullRank_iff : NN.HasFullRank ↔ ∀ i : Fin n, (NN.layer i).HasFullRank := by rfl

section WithMetric

variable (g : Bundle.ContMDiffRiemannianMetric (eucModel (NN.dim (Fin.last n))) ∞
  (EuclideanSpace ℝ (Fin (NN.dim (Fin.last n))))
  (fun x : NN.openSet (Fin.last n) ↦ TangentSpace (eucModel (NN.dim (Fin.last n))) x))

/-- Realize a smooth neural network as a `ManifoldChain` with a chosen metric on $M_n$. -/
@[expose] def toManifoldChainWithMetric : ManifoldChain n where
  dim := NN.dim
  manifold k := NN.openSet k
  layer := NN.layerMap
  contMDiff_layer := NN.contMDiff_layerMap
  outputMetric := g

@[simp] theorem toManifoldChainWithMetric_dim : (NN.toManifoldChainWithMetric g).dim = NN.dim := rfl
@[simp] theorem toManifoldChainWithMetric_manifold (k : Fin (n + 1)) :
    (NN.toManifoldChainWithMetric g).manifold k = NN.openSet k := rfl
@[simp] theorem toManifoldChainWithMetric_layer (i : Fin n) :
    (NN.toManifoldChainWithMetric g).layer i = NN.layerMap i := rfl
@[simp] theorem toManifoldChainWithMetric_outputMetric :
    (NN.toManifoldChainWithMetric g).outputMetric = g := rfl

end WithMetric

/-- Realize a smooth neural network as a `ManifoldChain` with the induced Euclidean metric on
$M_n$. -/
@[expose] def toManifoldChain : ManifoldChain n :=
  NN.toManifoldChainWithMetric (opensEuclideanMetric (NN.openSet (Fin.last n)))

theorem toManifoldChain_def :
    NN.toManifoldChain =
      NN.toManifoldChainWithMetric (opensEuclideanMetric (NN.openSet (Fin.last n))) := rfl

theorem satisfiesAssumption2_withMetric_of_hasFullRank (hrank : NN.HasFullRank)
    (g : Bundle.ContMDiffRiemannianMetric (eucModel (NN.dim (Fin.last n))) ∞
      (EuclideanSpace ℝ (Fin (NN.dim (Fin.last n))))
      (fun x : NN.openSet (Fin.last n) ↦ TangentSpace (eucModel (NN.dim (Fin.last n))) x)) :
    (NN.toManifoldChainWithMetric g).SatisfiesAssumption2 := by
  rw [ManifoldChain.satisfiesAssumption2_iff]
  refine fun i ↦ ⟨fun hle ↦ (NN.layer i).isSmoothEmbedding_evalOn_of_hasFullRank _ hle
    (NN.hasFullRank_iff.mp hrank i), fun hlt ↦ (NN.layer i).isSubmersion_evalOn_of_hasFullRank _
    hlt.le (NN.hasFullRank_iff.mp hrank i)⟩

/-- Every full-rank smooth neural network satisfies `SatisfiesAssumption2`. -/
theorem satisfiesAssumption2_of_hasFullRank (hrank : NN.HasFullRank) :
    NN.toManifoldChain.SatisfiesAssumption2 :=
  NN.satisfiesAssumption2_withMetric_of_hasFullRank hrank _

/-- A smooth neural network is shallow when $n = 2$. -/
def IsShallow (_ : SmoothNeuralNetwork n) : Prop := n = 2
@[simp] theorem isShallow_iff : NN.IsShallow ↔ n = 2 := by rfl

/-- A smooth neural network is deep when $n \ge 3$. -/
def IsDeep (_ : SmoothNeuralNetwork n) : Prop := 3 ≤ n
@[simp] theorem isDeep_iff : NN.IsDeep ↔ 3 ≤ n := by rfl

/-- Every smooth neural network ($n \ge 2$) is either shallow ($n = 2$) or deep ($n \ge 3$). -/
theorem isShallow_or_isDeep : NN.IsShallow ∨ NN.IsDeep := by
  have h := NN.two_le; rw [isShallow_iff, isDeep_iff]; omega

end SmoothNeuralNetwork

/-! ### Concrete Feedforward Sigmoid Layers and Network Examples -/

/-- Feedforward sigmoid layer with zero bias and target manifold $(0, 1)^{d_{\mathrm{out}}}$. -/
@[expose] def feedforwardSigmoidLayer {d_in d_out : ℕ} (A : Matrix (Fin d_out) (Fin d_in) ℝ) :
    SmoothLayer d_in d_out :=
  { weights := A, bias := 0, targetOpen := openUnitCube d_out,
    activation := piSigmoidDiffeomorph d_out }

/-- Feedforward sigmoid map $\Lambda : (a, b)^{d_{\mathrm{in}}} \to (0, 1)^{d_{\mathrm{out}}}$. -/
def feedforwardSigmoidMap {d_in d_out : ℕ} (a b : ℝ)
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) : openCube d_in a b → openUnitCube d_out :=
  (feedforwardSigmoidLayer A).evalOn (openCube d_in a b)

theorem feedforwardSigmoidMap_apply_coord {d_in d_out : ℕ} (a b : ℝ)
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) (p : openCube d_in a b) (i : Fin d_out) :
    ((feedforwardSigmoidMap a b A p : EuclideanSpace ℝ (Fin d_out)) i) =
      Real.sigmoid (∑ j : Fin d_in, A i j * p.1 j) := by
  change (((feedforwardSigmoidLayer A).evalOn (openCube d_in a b) p :
    EuclideanSpace ℝ (Fin d_out)) i) = _
  simp [feedforwardSigmoidLayer]

theorem feedforwardSigmoidMap_isSmoothEmbedding {d_in d_out : ℕ} (a b : ℝ)
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) (hd : d_in ≤ d_out) (hrank : A.rank = d_in) :
    Manifold.IsSmoothEmbedding (eucModel d_in) (eucModel d_out) ∞
      (feedforwardSigmoidMap a b A) :=
  (feedforwardSigmoidLayer A).isSmoothEmbedding_evalOn_of_hasFullRank
    (openCube d_in a b) hd (by simpa [feedforwardSigmoidLayer, min_eq_left hd] using hrank)

theorem feedforwardSigmoidMap_isSubmersion {d_in d_out : ℕ} (a b : ℝ)
    (A : Matrix (Fin d_out) (Fin d_in) ℝ) (hd : d_out ≤ d_in) (hrank : A.rank = d_out) :
    Manifold.IsSubmersion (eucModel d_in) (eucModel d_out) ∞
      (feedforwardSigmoidMap a b A) :=
  (feedforwardSigmoidLayer A).isSubmersion_evalOn_of_hasFullRank
    (openCube d_in a b) hd (by simpa [feedforwardSigmoidLayer, min_eq_right hd] using hrank)

private theorem feedforwardSigmoidLayer_rowOnes_hasFullRank :
    (feedforwardSigmoidLayer (Matrix.of ![![(1 : ℝ), 1]])).HasFullRank := by
  rw [(feedforwardSigmoidLayer (Matrix.of ![![(1 : ℝ), 1]])).hasFullRank_iff_surjective
    (by norm_num)]
  refine fun y ↦ ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
  ext k; fin_cases k; simp [feedforwardSigmoidLayer, Matrix.mulVec, dotProduct]

/-- A concrete shallow ($n = 2$) smooth neural network with dimensions $2 \to 2 \to 1$. -/
@[expose] def shallowSigmoidNetwork : SmoothNeuralNetwork 2 where
  two_le := le_rfl
  dim := ![2, 2, 1]
  inputOpen := univOpen (![2, 2, 1] 0)
  layer
    | ⟨0, _⟩ => feedforwardSigmoidLayer (1 : Matrix (Fin 2) (Fin 2) ℝ)
    | ⟨1, _⟩ => feedforwardSigmoidLayer (Matrix.of ![![(1 : ℝ), 1]])

theorem shallowSigmoidNetwork_isShallow : shallowSigmoidNetwork.IsShallow := by simp
theorem shallowSigmoidNetwork_hasFullRank : shallowSigmoidNetwork.HasFullRank := by
  rw [SmoothNeuralNetwork.hasFullRank_iff]; intro i; fin_cases i
  · change (feedforwardSigmoidLayer (1 : Matrix (Fin 2) (Fin 2) ℝ)).HasFullRank
    rw [SmoothLayer.hasFullRank_iff, min_self]; exact Matrix.rank_one.trans (Fintype.card_fin 2)
  · exact feedforwardSigmoidLayer_rowOnes_hasFullRank
theorem shallowSigmoidNetwork_satisfiesAssumption2 :
    shallowSigmoidNetwork.toManifoldChain.SatisfiesAssumption2 :=
  shallowSigmoidNetwork.satisfiesAssumption2_of_hasFullRank shallowSigmoidNetwork_hasFullRank

/-- A concrete deep ($n = 3$) smooth neural network with dimensions $3 \to 2 \to 2 \to 1$. -/
@[expose] def deepSigmoidNetwork : SmoothNeuralNetwork 3 where
  two_le := by norm_num
  dim := ![3, 2, 2, 1]
  inputOpen := univOpen (![3, 2, 2, 1] 0)
  layer
    | ⟨0, _⟩ => feedforwardSigmoidLayer (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]])
    | ⟨1, _⟩ => feedforwardSigmoidLayer (1 : Matrix (Fin 2) (Fin 2) ℝ)
    | ⟨2, _⟩ => feedforwardSigmoidLayer (Matrix.of ![![(1 : ℝ), 1]])

theorem deepSigmoidNetwork_isDeep : deepSigmoidNetwork.IsDeep := by simp
theorem deepSigmoidNetwork_hasFullRank : deepSigmoidNetwork.HasFullRank := by
  rw [SmoothNeuralNetwork.hasFullRank_iff]; intro i; fin_cases i
  · change (feedforwardSigmoidLayer (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]])).HasFullRank
    rw [(feedforwardSigmoidLayer
      (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]])).hasFullRank_iff_surjective (by norm_num)]
    refine fun y ↦ ⟨![y 0, y 1, 0], ?_⟩
    ext k; fin_cases k <;> simp [feedforwardSigmoidLayer, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · change (feedforwardSigmoidLayer (1 : Matrix (Fin 2) (Fin 2) ℝ)).HasFullRank
    rw [SmoothLayer.hasFullRank_iff, min_self]; exact Matrix.rank_one.trans (Fintype.card_fin 2)
  · exact feedforwardSigmoidLayer_rowOnes_hasFullRank
theorem deepSigmoidNetwork_satisfiesAssumption2 :
    deepSigmoidNetwork.toManifoldChain.SatisfiesAssumption2 :=
  deepSigmoidNetwork.satisfiesAssumption2_of_hasFullRank deepSigmoidNetwork_hasFullRank

/-- The $3 \times 2$ weight matrix $A_1 = \begin{pmatrix} 1 & 2 \\ 3 & 4 \\ 5 & 6 \end{pmatrix}$
from the three-node sigmoid embedding example. -/
@[expose] def threeNodeSigmoidMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 2], ![3, 4], ![5, 6]]

/-- Sigmoid layer $\Lambda_1 : \mathbb{R}^2 \to (0, 1)^3$ with weight `threeNodeSigmoidMatrix`. -/
@[expose] def threeNodeSigmoidLayer : SmoothLayer 2 3 :=
  feedforwardSigmoidLayer threeNodeSigmoidMatrix

theorem threeNodeSigmoidMatrix_rank : threeNodeSigmoidMatrix.rank = 2 := by
  apply le_antisymm threeNodeSigmoidMatrix.rank_le_width
  let sub : Matrix (Fin 2) (Fin 2) ℝ := threeNodeSigmoidMatrix.submatrix ![0, 1] id
  have hdet : sub.det ≠ 0 := by
    rw [Matrix.det_fin_two]; norm_num [sub, threeNodeSigmoidMatrix]
  have hsub_rank : sub.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
  calc 2 = sub.rank := hsub_rank.symm
    _ ≤ threeNodeSigmoidMatrix.rank := threeNodeSigmoidMatrix.rank_submatrix_le ![0, 1] id
theorem threeNodeSigmoidLayer_hasFullRank : threeNodeSigmoidLayer.HasFullRank := by
  simpa [threeNodeSigmoidLayer, feedforwardSigmoidLayer] using threeNodeSigmoidMatrix_rank
theorem threeNodeSigmoidLayer_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (eucModel 2) (eucModel 3) ∞ threeNodeSigmoidLayer.eval :=
  threeNodeSigmoidLayer.isSmoothEmbedding_of_hasFullRank (by omega)
    threeNodeSigmoidLayer_hasFullRank
theorem threeNodeSigmoidLayer_ambient_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (eucModel 2) (eucModel 3) ∞
      (fun x ↦ (threeNodeSigmoidLayer.eval x : EuclideanSpace ℝ (Fin 3))) :=
  TauCeti.isSmoothEmbedding_subtypeVal_comp_iff.mpr threeNodeSigmoidLayer_isSmoothEmbedding
theorem threeNodeSigmoidLayer_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (threeNodeSigmoidLayer.eval x : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![Real.sigmoid (x 0 + 2 * x 1), Real.sigmoid (3 * x 0 + 4 * x 1),
        Real.sigmoid (5 * x 0 + 6 * x 1)] := by
  ext i; fin_cases i <;>
    simp [threeNodeSigmoidLayer, feedforwardSigmoidLayer, threeNodeSigmoidMatrix, Fin.sum_univ_two]

end Papers.arxiv_2201_09656
