module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Pavel Gumenyuk, "Shearing
   maps and a Runge map of the unit ball which does not embed into a Loewner chain with range
   $\mathbb C^n$", arXiv:2202.00483, https://arxiv.org/abs/2202.00483. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2202_00483.Defs

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2202_00483.Osgood

/-!
# Shearing Maps on $\mathbb{B}^2$: Runge Property, Starlikeness, and Loewner Embedding

This module formalizes under standard Lean axioms the theory of holomorphic shearing maps
$(z_1, z_2) \mapsto (z_1 + g(z_2), z_2)$ on the two-dimensional Euclidean unit ball
$\mathbb{B}^2 \subset \mathbb{C}^2$ from the work of Filippo Bracci and Pavel Gumenyuk
(`arXiv:2202.00483v1`) on shearing maps and the Loewner range problem.

Specifically, we establish:
1. Univalence, normalization, differential formulas, and global automorphism properties of shearing
   maps, together with the Runge property $f \in S_R(\mathbb{B}^2)$ for every normalized shearing
   map.
2. Sufficient coefficient bounds $\sum_{k=2}^{\infty} (k - 1)|a_k| \le \frac{3\sqrt{3}}{2}$ for
   starlikeness $f \in S^*(\mathbb{B}^2) \subseteq S^0(\mathbb{B}^2)$, the necessary radial
   starlikeness inequality and boundedness of $g$ on $\mathbb{D}$ whenever
   $f \in S^*(\mathbb{B}^2)$, and sharpness of the constant $\frac{3\sqrt{3}}{2}$ witnessed by
   quadratic shearing maps.
3. Embedding into a Loewner chain with Loewner range $\mathbb{C}^2$ (so $f \in S^1(\mathbb{B}^2)$)
   and the starshapelike property whenever $\sum_{k=2}^{\infty} k|a_k| < \infty$.

## Main declarations

* `Papers.arxiv_2202_00483.shearingFun`, `Papers.arxiv_2202_00483.shearingMap`,
  `Papers.arxiv_2202_00483.shearingMap_mem_classS`,
  `Papers.arxiv_2202_00483.isHolomorphicAutomorphism_shearingFun`,
  `Papers.arxiv_2202_00483.shearingFun_mem_classA0`: ambient and bundled holomorphic shearing maps
  on $\mathbb{C}^2$ and $\mathbb{B}^2$, membership in $S(\mathbb{B}^2)$, and entire shearing
  automorphisms in $A_0(\mathbb{C}^2)$.
* `Papers.arxiv_2202_00483.shearingMap_mem_classSR`: every normalized shearing map on
  $\mathbb{B}^2$ maps $\mathbb{B}^2$ onto a Runge domain (`shearingMap g hg ∈ classSR 2`).
* `Papers.arxiv_2202_00483.differentiableOn_and_deriv_of_hasSum_Ici_two`,
  `Papers.arxiv_2202_00483.shearingMap_mem_classSStar_of_tsum_le`,
  `Papers.arxiv_2202_00483.shearingMap_mem_classS0_of_tsum_le`: term-by-term differentiation of
  power series indexed by `Set.Ici 2` and starlikeness under the sharp weighted $\ell^1$ bound
  $\sum_{k \ge 2} (k - 1)|a_k| \le \frac{3\sqrt{3}}{2}$.
* `Papers.arxiv_2202_00483.shearingMap_starlike_ineq`,
  `Papers.arxiv_2202_00483.isBounded_image_of_shearingMap_mem_classSStar`,
  `Papers.arxiv_2202_00483.norm_le_of_quadraticShearingMap_mem_classSStar`,
  `Papers.arxiv_2202_00483.not_quadraticShearingMap_mem_classSStar_of_gt`,
  `Papers.arxiv_2202_00483.exists_shearingMap_tsum_le_not_mem_classSStar`: necessary radial
  inequality and boundedness of $g$ for starlike shearing maps, and sharpness of
  $\frac{3\sqrt{3}}{2}$.
* `Papers.arxiv_2202_00483.exists_isLoewnerChain_loewnerRange_eq_univ_shearingMap`,
  `Papers.arxiv_2202_00483.shearingMap_mem_classS1_of_summable`,
  `Papers.arxiv_2202_00483.isStarshapelikeMap_shearingMap_of_summable`: Loewner-chain embedding
  with range $\mathbb{C}^2$ and starshapelike property under $\sum_{k \ge 2} k|a_k| < \infty$.

## Source correspondence

* Section 2, introductory properties (`main.tex`, lines 205–208, 239–242): `shearingFun`,
  `shearingMap`, `shearingMap_mem_classS`, `isHolomorphicAutomorphism_shearingFun`,
  `shearingFun_mem_classA0`.
* Proposition 2.1 (, `main.tex`, lines 210–225): `shearingMap_mem_classSR`.
* Proposition 2.2 (, `main.tex`, lines 228–250):
  `exists_isLoewnerChain_loewnerRange_eq_univ_shearingMap`, `shearingMap_mem_classS1_of_summable`.
* Proposition 2.3 (, `main.tex`, lines 257–279):
  `shearingMap_mem_classSStar_of_tsum_le`, `shearingMap_mem_classS0_of_tsum_le`,
  `norm_le_of_quadraticShearingMap_mem_classSStar`,
  `not_quadraticShearingMap_mem_classSStar_of_gt`,
  `exists_shearingMap_tsum_le_not_mem_classSStar`.
* Proposition 2.4 and Equation (2.1) (, , `main.tex`, lines 281–305):
  `shearingMap_starlike_ineq`, `isBounded_image_of_shearingMap_mem_classSStar`.
* Proposition 2.6 (, `main.tex`, lines 319–323):
  `isStarshapelikeMap_shearingMap_of_summable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00483

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace NNReal

/-! ### 1. Shearing Maps on $\mathbb{C}^2$ and $\mathbb{B}^2$ -/

/-- Ambient shearing map $(z_1, z_2) \mapsto (z_1 + g(z_2), z_2)$ on `EuclideanSpace ℂ (Fin 2)`
associated with a scalar function $g : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def shearingFun (g : ℂ → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  pair2 (z 0 + g (z 1)) (z 1)

/-- Definitional unfolding of `shearingFun`. -/
theorem shearingFun_def (g : ℂ → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    shearingFun g z = pair2 (z 0 + g (z 1)) (z 1) := by
  rfl

/-- First coordinate of `shearingFun g z`. -/
@[simp, grind =]
theorem shearingFun_apply_zero (g : ℂ → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    shearingFun g z 0 = z 0 + g (z 1) := by
  rw [shearingFun_def, pair2_apply_zero]

/-- Second coordinate of `shearingFun g z`. -/
@[simp, grind =]
theorem shearingFun_apply_one (g : ℂ → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    shearingFun g z 1 = z 1 := by
  rw [shearingFun_def, pair2_apply_one]

/-- Evaluation of `shearingFun g` on an explicit coordinate pair `pair2 z₁ z₂`. -/
@[simp, grind =]
theorem shearingFun_pair2 (g : ℂ → ℂ) (z₁ z₂ : ℂ) :
    shearingFun g (pair2 z₁ z₂) = pair2 (z₁ + g z₂) z₂ := by
  rw [shearingFun_def, pair2_apply_zero, pair2_apply_one]

/-- Composition of two ambient shearing maps adds their shearing functions. -/
theorem shearingFun_comp_apply (g₁ g₂ : ℂ → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    shearingFun g₁ (shearingFun g₂ z) = shearingFun (g₂ + g₁) z := by
  rw [shearingFun_def, shearingFun_apply_zero, shearingFun_apply_one, shearingFun_def,
    Pi.add_apply, add_assoc]

/-- `shearingFun (-g)` is a left inverse to `shearingFun g` for every `g : ℂ → ℂ`. -/
@[simp]
theorem shearingFun_neg_apply_shearingFun (g : ℂ → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    shearingFun (-g) (shearingFun g z) = z := by
  rw [shearingFun_comp_apply, add_neg_cancel, shearingFun_def, Pi.zero_apply, add_zero, pair2_eta]

/-- `shearingFun (-g)` is a right inverse to `shearingFun g` for every `g : ℂ → ℂ`. -/
@[simp]
theorem shearingFun_apply_shearingFun_neg (g : ℂ → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    shearingFun g (shearingFun (-g) z) = z := by
  rw [shearingFun_comp_apply, neg_add_cancel, shearingFun_def, Pi.zero_apply, add_zero, pair2_eta]

/-- Every ambient shearing map `shearingFun g` is bijective on `EuclideanSpace ℂ (Fin 2)`. -/
theorem bijective_shearingFun (g : ℂ → ℂ) : Function.Bijective (shearingFun g) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨shearingFun (-g), shearingFun_neg_apply_shearingFun g, shearingFun_apply_shearingFun_neg g⟩

/-- Every ambient shearing map `shearingFun g` is injective on `EuclideanSpace ℂ (Fin 2)`. -/
theorem injective_shearingFun (g : ℂ → ℂ) : Function.Injective (shearingFun g) :=
  (bijective_shearingFun g).injective

/-- Every ambient shearing map `shearingFun g` is surjective on `EuclideanSpace ℂ (Fin 2)`. -/
theorem surjective_shearingFun (g : ℂ → ℂ) : Function.Surjective (shearingFun g) :=
  (bijective_shearingFun g).surjective

/-- Explicit Fréchet derivative of `shearingFun g` at `z` when `g` has complex derivative `d` at
`z 1`. -/
theorem hasFDerivAt_shearingFun {g : ℂ → ℂ} {d : ℂ} {z : EuclideanSpace ℂ (Fin 2)}
    (hg : HasDerivAt g d (z 1)) :
    HasFDerivAt (shearingFun g)
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
        (d • proj2One).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) z := by
  have hg_proj : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ g (w 1)) (d • proj2One) z := by
    have hcomp := hg.hasFDerivAt.comp z proj2One.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_comm]
  have hf1 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0 + g (w 1))
      (proj2Zero + d • proj2One) z :=
    proj2Zero.hasFDerivAt.add hg_proj
  refine (hasFDerivAt_pair2 hf1 proj2One.hasFDerivAt).congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [EuclideanSpace.single, add_comm, mul_comm]

/-- `shearingFun g` is complex differentiable at `z` whenever `g` is complex differentiable at
`z 1`. -/
theorem differentiableAt_shearingFun {g : ℂ → ℂ} {z : EuclideanSpace ℂ (Fin 2)}
    (hg : DifferentiableAt ℂ g (z 1)) :
    DifferentiableAt ℂ (shearingFun g) z :=
  (hasFDerivAt_shearingFun hg.hasDerivAt).differentiableAt

/-- If `g : ℂ → ℂ` is entire, then `shearingFun g` is an entire map on $\mathbb{C}^2$. -/
theorem differentiable_shearingFun {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (shearingFun g) :=
  fun z ↦ differentiableAt_shearingFun (hg (z 1))

private lemma snd_mem_unitDisk_of_mem_unitBall {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ unitBall 2) : z 1 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (PiLp.norm_apply_le z 1).trans_lt (mem_unitBall_iff.mp hz)

/-- If `g` is complex differentiable on the unit disk $\mathbb{D}$, then `shearingFun g` is complex
differentiable on `unitBall 2`. -/
theorem differentiableOn_shearingFun {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (shearingFun g) (unitBall 2) := by
  intro z hz
  have hz1 : z 1 ∈ Metric.ball (0 : ℂ) 1 := snd_mem_unitDisk_of_mem_unitBall hz
  exact (differentiableAt_shearingFun
    (hg.differentiableAt (isOpen_ball.mem_nhds hz1))).differentiableWithinAt

/-- Bundled holomorphic shearing map $f(z_1, z_2) = (z_1 + g(z_2), z_2)$ in $H(\mathbb{B}^2)$
associated with a holomorphic function $g : \mathbb{D} \to \mathbb{C}$. -/
noncomputable def shearingMap (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    HolomorphicBallMap 2 :=
  HolomorphicBallMap.ofDifferentiableOn (shearingFun g) (differentiableOn_shearingFun hg)

/-- Definitional unfolding of `shearingMap`. -/
theorem shearingMap_def (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    shearingMap g hg =
      HolomorphicBallMap.ofDifferentiableOn (shearingFun g) (differentiableOn_shearingFun hg) := by
  rfl

/-- Pointwise evaluation of `shearingMap g hg` at `z : unitBall 2`. -/
@[simp, grind =]
theorem shearingMap_apply (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (z : unitBall 2) :
    shearingMap g hg z = shearingFun g z.1 := by
  rw [shearingMap_def, HolomorphicBallMap.ofDifferentiableOn_apply]

/-- Complex Fréchet differential of `shearingMap g hg` at any point `z ∈ unitBall 2`. -/
@[simp]
theorem differential_shearingMap {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ unitBall 2) :
    (shearingMap g hg).differential z =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
        (deriv g (z 1) • proj2One).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  rw [shearingMap_def, HolomorphicBallMap.differential_ofDifferentiableOn _ hz]
  have hz1 : z 1 ∈ Metric.ball (0 : ℂ) 1 := snd_mem_unitDisk_of_mem_unitBall hz
  exact (hasFDerivAt_shearingFun (hg.differentiableAt (isOpen_ball.mem_nhds hz1)).hasDerivAt).fderiv

/-- Every bundled shearing map `shearingMap g hg` is injective on `unitBall 2`. -/
theorem injective_shearingMap {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    Function.Injective (shearingMap g hg) := by
  intro z w hzw
  rw [shearingMap_apply, shearingMap_apply] at hzw
  exact Subtype.ext (injective_shearingFun g hzw)

/-- The image `Set.range (shearingMap g hg)` of $\mathbb{B}^2$ under any shearing map is open in
$\mathbb{C}^2$. -/
theorem isOpen_range_shearingMap {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    IsOpen (Set.range (shearingMap g hg)) := by
  rw [HolomorphicBallMap.range_eq_image_extend]
  exact isOpen_image_of_injOn (isOpen_unitBall 2) (shearingMap g hg).differentiableOn_extend'
    ((HolomorphicBallMap.injOn_extend_iff_injective _).mpr (injective_shearingMap hg))

/-- A holomorphic shearing map $f(z_1, z_2) = (z_1 + g(z_2), z_2)$ belongs to $S(\mathbb{B}^2)$
whenever $g(0) = 0$ and $g'(0) = 0$. -/
theorem shearingMap_mem_classS {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) :
    shearingMap g hg ∈ classS 2 := by
  rw [mem_classS_iff, isNormalized_iff]
  refine ⟨injective_shearingMap hg, ?_, ?_⟩
  · simp [shearingFun_def, hg0]
  · rw [differential_shearingMap hg (zero_mem_unitBall 2)]
    ext v i
    simp [hgd0]

/-- Characterization of membership of `shearingMap g hg` in $S(\mathbb{B}^2)$ by $g(0) = 0$ and
$g'(0) = 0$. -/
theorem shearingMap_mem_classS_iff {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    shearingMap g hg ∈ classS 2 ↔ g 0 = 0 ∧ deriv g 0 = 0 := by
  constructor
  · intro hf
    obtain ⟨-, hf_norm⟩ := mem_classS_iff.mp hf
    obtain ⟨hf0, hfd0⟩ := isNormalized_iff.mp hf_norm
    have hg0 : g 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hf0
      simpa using h0
    have hgd0 : deriv g 0 = 0 := by
      rw [differential_shearingMap hg (zero_mem_unitBall 2)] at hfd0
      have h1 := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        L (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0) hfd0
      simpa [EuclideanSpace.single] using h1
    exact ⟨hg0, hgd0⟩
  · rintro ⟨hg0, hgd0⟩
    exact shearingMap_mem_classS hg hg0 hgd0

/-- For every entire function $g : \mathbb{C} \to \mathbb{C}$, the ambient shearing map
`shearingFun g` is a holomorphic automorphism of $\mathbb{C}^2$. -/
theorem isHolomorphicAutomorphism_shearingFun {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    IsHolomorphicAutomorphism (shearingFun g) := by
  rw [isHolomorphicAutomorphism_iff, isBiholomorphicOn_univ_iff_differentiable_and_bijective]
  exact ⟨differentiable_shearingFun hg, bijective_shearingFun g⟩

/-- For every entire function $g : \mathbb{C} \to \mathbb{C}$ with $g(0) = 0$ and $g'(0) = 0$, the
ambient shearing map `shearingFun g` belongs to $A_0(\mathbb{C}^2)$. -/
theorem shearingFun_mem_classA0 {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) :
    shearingFun g ∈ classA0 2 := by
  rw [mem_classA0_iff, mem_classU0_iff]
  refine ⟨⟨differentiable_shearingFun hg, injective_shearingFun g, ?_, ?_⟩,
    surjective_shearingFun g⟩
  · simp [shearingFun_def, hg0]
  · rw [(hasFDerivAt_shearingFun (hg 0).hasDerivAt).fderiv]
    ext v i
    simp [hgd0]

/-! ### 2. Runge Property of Shearing Maps (Proposition 2.1) -/

private lemma continuous_mvPolynomial_eval_sub (Q : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : (ℂ × ℂ) × ℂ ↦ MvPolynomial.eval ![x.1.1 - x.2, x.1.2] Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    fin_cases i
    · dsimp; fun_prop
    · dsimp; fun_prop

private lemma exists_univariate_mvPolynomial_approx {r ε : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hε : 0 < ε) :
    ∃ q : MvPolynomial (Fin 2) ℂ, ∀ w : EuclideanSpace ℂ (Fin 2), w 1 ∈ Metric.closedBall 0 r →
      ‖MvPolynomial.eval (WithLp.ofLp w) q - g (w 1)‖ < ε := by
  let proj0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 1)
  have hmaps : MapsTo proj0 (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1)
      (Metric.ball (0 : ℂ) 1) := fun v hv ↦ by
    rw [mem_ball_zero_iff] at hv ⊢
    exact (PiLp.norm_apply_le v 0).trans_lt hv
  have hg1 : DifferentiableOn ℂ (g ∘ proj0) (Metric.ball 0 1) :=
    hg.comp proj0.differentiable.differentiableOn hmaps
  obtain ⟨P₁, hP₁⟩ := exists_mvPolynomial_approx_on_closedBall hr hr1 hg1 hε
  refine ⟨MvPolynomial.rename (fun _ : Fin 1 ↦ (1 : Fin 2)) P₁, fun w hw1 ↦ ?_⟩
  let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ w 1)
  have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 1)) r := by
    rw [mem_closedBall_zero_iff]
    have hnorm_sq : ‖v‖ ^ 2 = ‖w 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v]
    have hv_norm : ‖v‖ = ‖w 1‖ := by
      nlinarith [norm_nonneg v, norm_nonneg (w 1)]
    rw [hv_norm]
    exact mem_closedBall_zero_iff.mp hw1
  have happrox := hP₁ v hv_mem
  have heval : MvPolynomial.eval (WithLp.ofLp w)
      (MvPolynomial.rename (fun _ : Fin 1 ↦ (1 : Fin 2)) P₁) =
      MvPolynomial.eval (WithLp.ofLp v) P₁ := by
    rw [MvPolynomial.eval_rename]
    rfl
  simpa [heval, proj0, v] using happrox

/-- Every normalized holomorphic shearing map $f(z_1, z_2) = (z_1 + g(z_2), z_2)$ on $\mathbb{B}^2$
maps $\mathbb{B}^2$ onto a Runge domain, i.e., $f \in S_R(\mathbb{B}^2)$. -/
theorem shearingMap_mem_classSR {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) :
    shearingMap g hg ∈ classSR 2 := by
  let f := shearingMap g hg
  have hfS : f ∈ classS 2 := shearingMap_mem_classS hg hg0 hgd0
  rw [mem_classSR_iff]
  refine ⟨hfS, ?_⟩
  rw [isRungeDomain_iff]
  have hconn : IsPreconnected (Set.range f) := by
    rw [HolomorphicBallMap.range_eq_image_extend]
    exact (isPreconnected_unitBall 2).image f.extend f.differentiableOn_extend'.continuousOn
  refine ⟨isOpen_range_shearingMap hg, ⟨0, (mem_classS_iff.mp hfS).2.zero_mem_range⟩, hconn, ?_⟩
  intro h hh K hK_sub hK ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ hz ↦ hz.elim⟩
  have hmaps_snd : MapsTo proj2One (Set.range f) (Metric.ball (0 : ℂ) 1) := by
    rintro _ ⟨z, rfl⟩
    exact snd_mem_unitDisk_of_mem_unitBall z.2
  have hinv_cont : ContinuousOn (shearingFun (-g)) (Set.range f) := by
    intro w hw
    have hw1 : w 1 ∈ Metric.ball (0 : ℂ) 1 := hmaps_snd hw
    have hdiff_at : DifferentiableAt ℂ (shearingFun (-g)) w :=
      differentiableAt_shearingFun (hg.neg.differentiableAt (isOpen_ball.mem_nhds hw1))
    exact hdiff_at.continuousAt.continuousWithinAt
  have hinv_maps : MapsTo (shearingFun (-g)) (Set.range f) (unitBall 2) := by
    rintro _ ⟨z, rfl⟩
    rw [shearingMap_apply, shearingFun_neg_apply_shearingFun]
    exact z.2
  have hK'_cpt : IsCompact (shearingFun (-g) '' K) :=
    hK.image_of_continuousOn (hinv_cont.mono hK_sub)
  obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
    hK'_cpt.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
  have hz_max_lt : ‖z_max‖ < 1 :=
    mem_unitBall_iff.mp ((hinv_maps.mono_left hK_sub).image_subset hz_max_mem)
  let r : ℝ := (‖z_max‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hK_inv_cb : ∀ w ∈ K, shearingFun (-g) w ∈ Metric.closedBall 0 r := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have hle : ‖shearingFun (-g) w‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max _ ⟨w, hw, rfl⟩
    dsimp [r]; linarith
  have hK_snd_cb : ∀ w ∈ K, w 1 ∈ Metric.closedBall (0 : ℂ) r := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖w 1‖ = ‖(shearingFun (-g) w) 1‖ := by rw [shearingFun_apply_one]
    rw [h1]
    exact (PiLp.norm_apply_le (shearingFun (-g) w) 1).trans
      (mem_closedBall_zero_iff.mp (hK_inv_cb w hw))
  have hcomp_maps : MapsTo (shearingFun g) (Metric.ball 0 1) (Set.range f) :=
    fun z hz ↦ ⟨⟨z, hz⟩, shearingMap_apply g hg ⟨z, hz⟩⟩
  have hcomp_diff : DifferentiableOn ℂ (h ∘ shearingFun g) (Metric.ball 0 1) :=
    hh.comp (differentiableOn_shearingFun hg) hcomp_maps
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_approx_on_closedBall hr_pos hr_lt_one hcomp_diff
    (half_pos hε)
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M_g, hM_g⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball hr_lt_one))
  let B : ℝ := max (max R_K r) (max M_g 0) + 1
  let box : Set ((ℂ × ℂ) × ℂ) :=
    (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B) ×ˢ Metric.closedBall 0 B
  have hbox_cpt : IsCompact box :=
    ((isCompact_closedBall (0 : ℂ) B).prod (isCompact_closedBall (0 : ℂ) B)).prod
      (isCompact_closedBall (0 : ℂ) B)
  have huc : UniformContinuousOn
      (fun x : (ℂ × ℂ) × ℂ ↦ MvPolynomial.eval ![x.1.1 - x.2, x.1.2] Q) box :=
    hbox_cpt.uniformContinuousOn_of_continuous (continuous_mvPolynomial_eval_sub Q).continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨q, hq⟩ := exists_univariate_mvPolynomial_approx hr_pos hr_lt_one hg (lt_min hδ one_pos)
  let sub_vars : Fin 2 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0 - q, MvPolynomial.X 1]
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C sub_vars Q, fun w hw ↦ ?_⟩
  have heval_P : MvPolynomial.eval (WithLp.ofLp w) (MvPolynomial.eval₂ MvPolynomial.C sub_vars Q) =
      MvPolynomial.eval ![w 0 - MvPolynomial.eval (WithLp.ofLp w) q, w 1] Q := by
    rw [MvPolynomial.eval_eval₂]
    have hring : (MvPolynomial.eval (WithLp.ofLp w)).comp MvPolynomial.C = RingHom.id ℂ := by
      ext c; simp
    have hsub_eq : (fun s : Fin 2 ↦ MvPolynomial.eval (WithLp.ofLp w) (sub_vars s)) =
        ![w 0 - MvPolynomial.eval (WithLp.ofLp w) q, w 1] := by
      ext i; fin_cases i <;> simp [sub_vars]
    rw [hring, hsub_eq, MvPolynomial.eval₂_id]
  have hw0_B : w 0 ∈ Metric.closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff]
    have hw_R : ‖w‖ ≤ R_K := mem_closedBall_zero_iff.mp (hR_K hw)
    have hle : ‖w 0‖ ≤ R_K := (PiLp.norm_apply_le w 0).trans hw_R
    have hR_le : R_K ≤ max (max R_K r) (max M_g 0) :=
      (le_max_left R_K r).trans (le_max_left _ _)
    dsimp [B]; linarith
  have hw1_B : w 1 ∈ Metric.closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff]
    have hw1_r : ‖w 1‖ ≤ r := mem_closedBall_zero_iff.mp (hK_snd_cb w hw)
    have hr_le : r ≤ max (max R_K r) (max M_g 0) :=
      (le_max_right R_K r).trans (le_max_left _ _)
    dsimp [B]; linarith
  have hgw1_le : ‖g (w 1)‖ ≤ max M_g 0 :=
    (hM_g (w 1) (hK_snd_cb w hw)).trans (le_max_left M_g 0)
  have hgw1_B : g (w 1) ∈ Metric.closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff]
    have hM_le : max M_g 0 ≤ max (max R_K r) (max M_g 0) := le_max_right _ _
    dsimp [B]; linarith
  have hqw_diff : ‖MvPolynomial.eval (WithLp.ofLp w) q - g (w 1)‖ < min δ 1 :=
    hq w (hK_snd_cb w hw)
  have hqw_B : MvPolynomial.eval (WithLp.ofLp w) q ∈ Metric.closedBall (0 : ℂ) B := by
    rw [mem_closedBall_zero_iff]
    have hlt1 : ‖MvPolynomial.eval (WithLp.ofLp w) q - g (w 1)‖ < 1 :=
      hqw_diff.trans_le (min_le_right _ _)
    have htri : ‖MvPolynomial.eval (WithLp.ofLp w) q‖ ≤ ‖g (w 1)‖ + 1 := by
      linarith [norm_sub_norm_le (MvPolynomial.eval (WithLp.ofLp w) q) (g (w 1))]
    have hM_le : max M_g 0 ≤ max (max R_K r) (max M_g 0) := le_max_right _ _
    dsimp [B]; linarith
  have hdist_Q : ‖MvPolynomial.eval ![w 0 - MvPolynomial.eval (WithLp.ofLp w) q, w 1] Q -
      MvPolynomial.eval ![w 0 - g (w 1), w 1] Q‖ < ε / 2 := by
    have hd := hδ_uc ((w 0, w 1), g (w 1)) ⟨⟨hw0_B, hw1_B⟩, hgw1_B⟩
      ((w 0, w 1), MvPolynomial.eval (WithLp.ofLp w) q) ⟨⟨hw0_B, hw1_B⟩, hqw_B⟩ ?_
    · simpa [dist_eq_norm, norm_sub_rev] using hd
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
      exact hqw_diff.trans_le (min_le_left _ _)
  have hQ_gw : ‖MvPolynomial.eval ![w 0 - g (w 1), w 1] Q - h w‖ < ε / 2 := by
    have hz_approx := hQ (shearingFun (-g) w) (hK_inv_cb w hw)
    have hfun_eq : (h ∘ shearingFun g) (shearingFun (-g) w) = h w := by
      simp [Function.comp_apply]
    have hvec_eq : WithLp.ofLp (shearingFun (-g) w) = ![w 0 - g (w 1), w 1] := by
      ext i; fin_cases i <;> simp [shearingFun_def, pair2_def, sub_eq_add_neg]
    rwa [hfun_eq, hvec_eq] at hz_approx
  rw [heval_P]
  calc ‖MvPolynomial.eval ![w 0 - MvPolynomial.eval (WithLp.ofLp w) q, w 1] Q - h w‖
      = ‖(MvPolynomial.eval ![w 0 - MvPolynomial.eval (WithLp.ofLp w) q, w 1] Q -
          MvPolynomial.eval ![w 0 - g (w 1), w 1] Q) +
          (MvPolynomial.eval ![w 0 - g (w 1), w 1] Q - h w)‖ := by congr 1; abel
    _ ≤ ‖MvPolynomial.eval ![w 0 - MvPolynomial.eval (WithLp.ofLp w) q, w 1] Q -
          MvPolynomial.eval ![w 0 - g (w 1), w 1] Q‖ +
        ‖MvPolynomial.eval ![w 0 - g (w 1), w 1] Q - h w‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist_Q hQ_gw
    _ = ε := add_halves ε

/-! ### 3. Power Series on `Set.Ici 2` and Starlike Shearing Maps (Proposition 2.3) -/

private lemma summable_mul_norm_iff_sub_one {a : ℕ → ℂ} :
    Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖) ↔
      Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) h
    · have hk : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.2
      exact mul_nonneg (by linarith) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (h.mul_left 2)
    have hk : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.2
    nlinarith [norm_nonneg (a (k : ℕ))]

/-- Term-by-term differentiation on the unit disk $\mathbb{D}$ for a complex power series
$g(\zeta) = \sum_{k=2}^{\infty} a_k \zeta^k$ satisfying
$\sum_{k=2}^{\infty} (k - 1)|a_k| < \infty$. -/
theorem differentiableOn_and_deriv_of_hasSum_Ici_two {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖))
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ)) :
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℂ) * a (k : ℕ) * ζ ^ ((k : ℕ) - 1))
          (deriv g ζ) := by
  have hu : Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖) :=
    summable_mul_norm_iff_sub_one.mpr hsum
  have hterm_deriv : ∀ (k : Set.Ici 2) (y : ℂ), y ∈ Metric.ball (0 : ℂ) 1 →
      HasDerivAt (fun z : ℂ ↦ a (k : ℕ) * z ^ (k : ℕ))
        (((k : ℕ) : ℂ) * a (k : ℕ) * y ^ ((k : ℕ) - 1)) y := by
    intro k y _
    refine ((hasDerivAt_pow (k : ℕ) y).const_mul (a (k : ℕ))).congr_deriv ?_
    ring
  have hterm_bound : ∀ (k : Set.Ici 2) (y : ℂ), y ∈ Metric.ball (0 : ℂ) 1 →
      ‖((k : ℕ) : ℂ) * a (k : ℕ) * y ^ ((k : ℕ) - 1)‖ ≤ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖ := by
    intro k y hy
    have hy_le : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖ * ‖y‖ ^ ((k : ℕ) - 1)
        ≤ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg y) hy_le) (by positivity)
      _ = ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖ := mul_one _
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhasDeriv_g : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g
        (∑' k : Set.Ici 2, ((k : ℕ) : ℂ) * a (k : ℕ) * ζ ^ ((k : ℕ) - 1)) ζ := by
    intro ζ hζ
    have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected hterm_deriv hterm_bound h0_mem
      (hg_sum 0 h0_mem).summable hζ
    refine htsum_deriv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
    exact (hg_sum w hw).tsum_eq.symm
  have hderiv_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℂ) * a (k : ℕ) * ζ ^ ((k : ℕ) - 1))
        (deriv g ζ) := by
    intro ζ hζ
    have hsum_ζ : Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℂ) * a (k : ℕ) * ζ ^ ((k : ℕ) - 1)) :=
      Summable.of_norm_bounded hu fun k ↦ hterm_bound k ζ hζ
    rw [(hhasDeriv_g ζ hζ).deriv]
    exact hsum_ζ.hasSum
  have hg0 : g 0 = 0 := by
    have h0_zero : HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * (0 : ℂ) ^ (k : ℕ)) 0 := by
      have heq : (fun k : Set.Ici 2 ↦ a (k : ℕ) * (0 : ℂ) ^ (k : ℕ)) = 0 := by
        ext k
        have hk2 : 2 ≤ (k : ℕ) := Set.mem_Ici.mp k.2
        have hk_ne : (k : ℕ) ≠ 0 := by omega
        simp [zero_pow hk_ne]
      rw [heq]
      exact hasSum_zero
    exact (hg_sum 0 h0_mem).unique h0_zero
  have hgd0 : deriv g 0 = 0 := by
    have h0_dzero :
        HasSum (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℂ) * a (k : ℕ) * (0 : ℂ) ^ ((k : ℕ) - 1)) 0 := by
      have heq :
          (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℂ) * a (k : ℕ) * (0 : ℂ) ^ ((k : ℕ) - 1)) = 0 := by
        ext k
        have hk2 : 2 ≤ (k : ℕ) := Set.mem_Ici.mp k.2
        have hk_ne : (k : ℕ) - 1 ≠ 0 := by omega
        simp [zero_pow hk_ne]
      rw [heq]
      exact hasSum_zero
    exact (hderiv_sum 0 h0_mem).unique h0_dzero
  exact ⟨fun ζ hζ ↦ (hhasDeriv_g ζ hζ).differentiableAt.differentiableWithinAt,
    hg0, hgd0, hderiv_sum⟩

/-- Series expansion of $g(\zeta) - \zeta g'(\zeta)$ on the unit disk $\mathbb{D}$ for
$g(\zeta) = \sum_{k=2}^{\infty} a_k \zeta^k$ with $\sum_{k=2}^{\infty} (k - 1)|a_k| < \infty$. -/
theorem hasSum_sub_mul_deriv_of_hasSum_Ici_two {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖))
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : Set.Ici 2 ↦ (1 - ((k : ℕ) : ℂ)) * a (k : ℕ) * ζ ^ (k : ℕ))
      (g ζ - ζ * deriv g ζ) := by
  have hd := (differentiableOn_and_deriv_of_hasSum_Ici_two hsum hg_sum).2.2.2 ζ hζ
  refine ((hg_sum ζ hζ).sub (hd.mul_left ζ)).congr_fun fun k ↦ ?_
  have hk2 : 2 ≤ (k : ℕ) := Set.mem_Ici.mp k.2
  have hk_pow : ζ * ζ ^ ((k : ℕ) - 1) = ζ ^ (k : ℕ) := by
    conv_rhs => rw [show (k : ℕ) = 1 + ((k : ℕ) - 1) by omega]
    rw [pow_add, pow_one]
  symm
  calc a (k : ℕ) * ζ ^ (k : ℕ) - ζ * (((k : ℕ) : ℂ) * a (k : ℕ) * ζ ^ ((k : ℕ) - 1))
      = a (k : ℕ) * ζ ^ (k : ℕ) - ((k : ℕ) : ℂ) * a (k : ℕ) * (ζ * ζ ^ ((k : ℕ) - 1)) := by ring
    _ = a (k : ℕ) * ζ ^ (k : ℕ) - ((k : ℕ) : ℂ) * a (k : ℕ) * ζ ^ (k : ℕ) := by rw [hk_pow]
    _ = (1 - ((k : ℕ) : ℂ)) * a (k : ℕ) * ζ ^ (k : ℕ) := by ring

private lemma norm_mul_pow_le_two_div_three_sqrt_three {w₁ w₂ : ℂ}
    (hle_one : ‖pair2 w₁ w₂‖ ≤ 1) (k : Set.Ici 2) :
    ‖w₁‖ * ‖w₂‖ ^ (k : ℕ) ≤ 2 / (3 * Real.sqrt 3) * ‖pair2 w₁ w₂‖ ^ 2 := by
  let R : ℝ := ‖pair2 w₁ w₂‖
  have hR_nn : 0 ≤ R := norm_nonneg _
  have hR_sq : R ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := norm_pair2_sq w₁ w₂
  have hw₂_le_one : ‖w₂‖ ≤ 1 := by
    have h1 : ‖w₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w₁, hle_one]
    nlinarith [norm_nonneg w₂]
  have hpow_le : ‖w₁‖ * ‖w₂‖ ^ (k : ℕ) ≤ ‖w₁‖ * ‖w₂‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w₂) hw₂_le_one k.2)
      (norm_nonneg w₁)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < 3 * Real.sqrt 3 := by positivity
  have hpoly : (3 * Real.sqrt 3 * (‖w₁‖ * ‖w₂‖ ^ 2)) ^ 2 ≤ (2 * R ^ 3) ^ 2 := by
    have hid : 4 * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ^ 3 - 27 * ‖w₁‖ ^ 2 * (‖w₂‖ ^ 2) ^ 2 =
        (2 * ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2) ^ 2 * (‖w₁‖ ^ 2 + 4 * ‖w₂‖ ^ 2) := by ring
    have hnn : 0 ≤ (2 * ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2) ^ 2 * (‖w₁‖ ^ 2 + 4 * ‖w₂‖ ^ 2) := by positivity
    have h27 : (3 * Real.sqrt 3 * (‖w₁‖ * ‖w₂‖ ^ 2)) ^ 2 =
        27 * ‖w₁‖ ^ 2 * (‖w₂‖ ^ 2) ^ 2 := by
      calc (3 * Real.sqrt 3 * (‖w₁‖ * ‖w₂‖ ^ 2)) ^ 2
          = 9 * Real.sqrt 3 ^ 2 * ‖w₁‖ ^ 2 * (‖w₂‖ ^ 2) ^ 2 := by ring
        _ = 27 * ‖w₁‖ ^ 2 * (‖w₂‖ ^ 2) ^ 2 := by rw [hsq3]; ring
    have h4 : (2 * R ^ 3) ^ 2 = 4 * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ^ 3 := by
      calc (2 * R ^ 3) ^ 2 = 4 * (R ^ 2) ^ 3 := by ring
        _ = 4 * (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) ^ 3 := by rw [hR_sq]
    linarith
  have hprod_le_R3 : 3 * Real.sqrt 3 * (‖w₁‖ * ‖w₂‖ ^ 2) ≤ 2 * R ^ 3 := by
    have h_lhs_nn : 0 ≤ 3 * Real.sqrt 3 * (‖w₁‖ * ‖w₂‖ ^ 2) := by positivity
    have h_rhs_nn : 0 ≤ 2 * R ^ 3 := by positivity
    nlinarith
  have hR3_le_R2 : R ^ 3 ≤ R ^ 2 := by
    have : 0 ≤ R ^ 2 * (1 - R) := mul_nonneg (sq_nonneg R) (by linarith)
    nlinarith
  have hdiv : ‖w₁‖ * ‖w₂‖ ^ 2 ≤ 2 / (3 * Real.sqrt 3) * R ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hpos3]
    linarith
  exact hpow_le.trans hdiv

private lemma re_shearing_generator_nonneg {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    (hsum : Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖))
    (hle : (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) ≤ 3 * Real.sqrt 3 / 2)
    {w₁ w₂ : ℂ} (hw_ball : pair2 w₁ w₂ ∈ unitBall 2) :
    0 ≤ ‖pair2 w₁ w₂‖ ^ 2 + (conj w₁ * (g w₂ - w₂ * deriv g w₂)).re := by
  let R : ℝ := ‖pair2 w₁ w₂‖
  have hR_lt : R < 1 := mem_unitBall_iff.mp hw_ball
  have hw₂_ball : w₂ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using snd_mem_unitDisk_of_mem_unitBall hw_ball
  have hsub := hasSum_sub_mul_deriv_of_hasSum_Ici_two hsum hg_sum hw₂_ball
  have hre_sum : HasSum
      (fun k : Set.Ici 2 ↦ (conj w₁ * ((1 - ((k : ℕ) : ℂ)) * a (k : ℕ) * w₂ ^ (k : ℕ))).re)
      (conj w₁ * (g w₂ - w₂ * deriv g w₂)).re :=
    Complex.reCLM.hasSum (hsub.mul_left (conj w₁))
  let C : ℝ := 2 / (3 * Real.sqrt 3) * R ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hmaj_sum : HasSum
      (fun k : Set.Ici 2 ↦ -((((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖ * C))
      (-((∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) * C)) :=
    (hsum.hasSum.mul_right C).neg
  have hterm_ge : ∀ k : Set.Ici 2,
      -((((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖ * C) ≤
        (conj w₁ * ((1 - ((k : ℕ) : ℂ)) * a (k : ℕ) * w₂ ^ (k : ℕ))).re := by
    intro k
    have hnorm_eq : ‖(1 - ((k : ℕ) : ℂ))‖ = ((k : ℕ) : ℝ) - 1 := by
      have hk : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.2
      have hcast : (1 - ((k : ℕ) : ℂ)) = (((1 - ((k : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hnorm_le : ‖conj w₁ * ((1 - ((k : ℕ) : ℂ)) * a (k : ℕ) * w₂ ^ (k : ℕ))‖ ≤
        (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖ * C := by
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, hnorm_eq, norm_pow]
      have hk : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.2
      calc ‖w₁‖ * ((((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖ * ‖w₂‖ ^ (k : ℕ))
          = (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖ * (‖w₁‖ * ‖w₂‖ ^ (k : ℕ)) := by ring
        _ ≤ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖ * C :=
            mul_le_mul_of_nonneg_left
              (norm_mul_pow_le_two_div_three_sqrt_three hR_lt.le k)
              (mul_nonneg (by linarith) (norm_nonneg _))
    linarith [Complex.abs_re_le_norm (conj w₁ * ((1 - ((k : ℕ) : ℂ)) * a (k : ℕ) * w₂ ^ (k : ℕ))),
      neg_le_of_abs_le
        (Complex.abs_re_le_norm (conj w₁ * ((1 - ((k : ℕ) : ℂ)) * a (k : ℕ) * w₂ ^ (k : ℕ))))]
  have hsum_ge : -((∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) * C) ≤
      (conj w₁ * (g w₂ - w₂ * deriv g w₂)).re :=
    hasSum_le hterm_ge hmaj_sum hre_sum
  have hprod_le : (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) * C ≤ R ^ 2 := by
    have hpos3 : (3 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    calc (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) * C
        ≤ (3 * Real.sqrt 3 / 2) * (2 / (3 * Real.sqrt 3) * R ^ 2) :=
          mul_le_mul_of_nonneg_right hle hC_nn
      _ = R ^ 2 := by field_simp [hpos3]
  linarith

private lemma hasDerivAt_norm_complex_sq {w : ℝ → ℂ} {w' : ℂ} {t : ℝ}
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (2 * (conj (w t) * w').re) t := by
  have hre : HasDerivAt (fun s ↦ (w s).re) w'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have him : HasDerivAt (fun s ↦ (w s).im) w'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hsq : (fun s ↦ ‖w s‖ ^ 2) = fun s ↦ (w s).re ^ 2 + (w s).im ^ 2 := by
    ext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- If $g(\zeta) = \sum_{k=2}^{\infty} a_k \zeta^k$ on $\mathbb{D}$ satisfies
$\sum_{k=2}^{\infty} (k - 1)|a_k| \le \frac{3\sqrt{3}}{2}$, then the shearing map
$f(z_1, z_2) = (z_1 + g(z_2), z_2)$ is starlike on $\mathbb{B}^2$, i.e.,
$f \in S^*(\mathbb{B}^2)$. -/
theorem shearingMap_mem_classSStar_of_tsum_le {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {a : ℕ → ℂ}
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    (hsum : Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖))
    (hle : (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) ≤ 3 * Real.sqrt 3 / 2) :
    shearingMap g hg ∈ classSStar 2 := by
  obtain ⟨-, hg0, hgd0, -⟩ := differentiableOn_and_deriv_of_hasSum_Ici_two hsum hg_sum
  have hfS : shearingMap g hg ∈ classS 2 := shearingMap_mem_classS hg hg0 hgd0
  rw [mem_classSStar_iff]
  refine ⟨hfS, ?_⟩
  rintro _ ⟨z, rfl⟩ c₁ c₂ hc₁ hc₂ hc₁₂
  rw [smul_zero, zero_add]
  rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
  · rw [zero_smul]
    exact (mem_classS_iff.mp hfS).2.zero_mem_range
  have hc₂_le_one : c₂ ≤ 1 := by linarith
  let T : ℝ := -Real.log c₂
  have hT_nn : 0 ≤ T := neg_nonneg.mpr (Real.log_nonpos hc₂_pos.le hc₂_le_one)
  let γ₂ : ℝ → ℂ := fun t ↦ Real.exp (-t) • z.1 1
  let γ₁ : ℝ → ℂ := fun t ↦ Real.exp (-t) • (z.1 0 + g (z.1 1)) - g (γ₂ t)
  let γ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ pair2 (γ₁ t) (γ₂ t)
  have hγ₂_ball : ∀ t : ℝ, 0 ≤ t → γ₂ t ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, show γ₂ t = Real.exp (-t) • z.1 1 from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hz1_lt : ‖z.1 1‖ < 1 := mem_ball_zero_iff.mp (snd_mem_unitDisk_of_mem_unitBall z.2)
    calc Real.exp (-t) * ‖z.1 1‖ ≤ 1 * ‖z.1 1‖ :=
          mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ < 1 := by linarith
  let φ : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2
  have hφ_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt φ (-2 * (‖γ t‖ ^ 2 + (conj (γ₁ t) * (g (γ₂ t) - γ₂ t * deriv g (γ₂ t))).re))
        t := by
    intro t ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      (hasDerivAt_neg' t).exp.congr_deriv (by ring)
    have hγ₂_d : HasDerivAt γ₂ (-γ₂ t) t := by
      simpa [γ₂, neg_smul] using hexp.smul_const (z.1 1)
    have hg_at : HasDerivAt g (deriv g (γ₂ t)) (γ₂ t) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hγ₂_ball t ht))).hasDerivAt
    have hgγ₂_d : HasDerivAt (fun s : ℝ ↦ g (γ₂ s)) (-(γ₂ t * deriv g (γ₂ t))) t := by
      have hcomp := (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ₂_d
      refine hcomp.congr_deriv ?_
      simp [smul_eq_mul, mul_comm]
    have hγ₁_d : HasDerivAt γ₁ (-(γ₁ t + g (γ₂ t) - γ₂ t * deriv g (γ₂ t))) t := by
      have hterm1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • (z.1 0 + g (z.1 1)))
          (-(γ₁ t + g (γ₂ t))) t := by
        refine (hexp.smul_const (z.1 0 + g (z.1 1))).congr_deriv ?_
        change (-Real.exp (-t)) • (z.1 0 + g (z.1 1)) =
          -(Real.exp (-t) • (z.1 0 + g (z.1 1)) - g (γ₂ t) + g (γ₂ t))
        rw [neg_smul, sub_add_cancel]
      refine (hterm1.sub hgγ₂_d).congr_deriv ?_
      ring
    have hφ_eq : φ = fun s ↦ ‖γ₁ s‖ ^ 2 + ‖γ₂ s‖ ^ 2 := by
      ext s; exact norm_pair2_sq (γ₁ s) (γ₂ s)
    rw [hφ_eq]
    refine ((hasDerivAt_norm_complex_sq hγ₁_d).add
      (hasDerivAt_norm_complex_sq hγ₂_d)).congr_deriv ?_
    have h1 : (conj (γ₁ t) * -(γ₁ t + g (γ₂ t) - γ₂ t * deriv g (γ₂ t))).re =
        -(‖γ₁ t‖ ^ 2 + (conj (γ₁ t) * (g (γ₂ t) - γ₂ t * deriv g (γ₂ t))).re) := by
      have hsq1 : (conj (γ₁ t) * γ₁ t).re = ‖γ₁ t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have hlin : conj (γ₁ t) * -(γ₁ t + g (γ₂ t) - γ₂ t * deriv g (γ₂ t)) =
          -(conj (γ₁ t) * γ₁ t + conj (γ₁ t) * (g (γ₂ t) - γ₂ t * deriv g (γ₂ t))) := by ring
      rw [hlin, Complex.neg_re, Complex.add_re, hsq1]
    have h2 : (conj (γ₂ t) * -γ₂ t).re = -‖γ₂ t‖ ^ 2 := by
      have hsq2 : (conj (γ₂ t) * γ₂ t).re = ‖γ₂ t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [mul_neg, Complex.neg_re, hsq2]
    rw [h1, h2, norm_pair2_sq]
    ring
  have hγ0 : γ 0 = z.1 := by
    change pair2 (Real.exp (-0) • (z.1 0 + g (z.1 1)) - g (Real.exp (-0) • z.1 1))
      (Real.exp (-0) • z.1 1) = z.1
    rw [neg_zero, Real.exp_zero, one_smul, one_smul, add_sub_cancel_right, pair2_eta]
  have hγT_mem : γ T ∈ unitBall 2 := by
    rw [mem_unitBall_iff]
    by_contra h_ge
    push Not at h_ge
    have hz_lt : ‖z.1‖ < 1 := mem_unitBall_iff.mp z.2
    let r_exit : ℝ := (‖z.1‖ + 1) / 2
    have hr_gt_z : ‖z.1‖ < r_exit := by dsimp [r_exit]; linarith
    have hr_lt_one : r_exit < 1 := by dsimp [r_exit]; linarith
    let S_exit : Set ℝ := Set.Icc 0 T ∩ (fun t ↦ ‖γ t‖) ⁻¹' Set.Ici r_exit
    have hγ_norm_cont : ContinuousOn (fun t ↦ ‖γ t‖) (Set.Icc 0 T) := by
      have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
        fun t ht ↦ (hφ_deriv t ht.1).continuousAt.continuousWithinAt
      have heq_sqrt : Set.EqOn (fun t ↦ Real.sqrt (φ t)) (fun t ↦ ‖γ t‖) (Set.Icc 0 T) :=
        fun t _ ↦ Real.sqrt_sq (norm_nonneg (γ t))
      exact (Real.continuous_sqrt.comp_continuousOn hφ_cont).congr heq_sqrt.symm
    have hS_closed : IsClosed S_exit :=
      hγ_norm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S_exit.Nonempty :=
      ⟨T, ⟨hT_nn, le_rfl⟩, hr_lt_one.le.trans h_ge⟩
    have hS_bdd : BddBelow S_exit := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf S_exit
    have ht₁_mem : t₁ ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
    have hφ_anti : AntitoneOn φ (Set.Icc 0 t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁)
        (fun t ht ↦ (hφ_deriv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hφ_deriv t (interior_subset ht).1).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_not_S : t ∉ S_exit := notMem_of_lt_csInf ht.2 hS_bdd
      have ht_IccT : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩
      have ht_lt_r : ‖γ t‖ < r_exit := by
        by_contra hge_r
        push Not at hge_r
        exact ht_not_S ⟨ht_IccT, hge_r⟩
      have hγt_ball : pair2 (γ₁ t) (γ₂ t) ∈ unitBall 2 :=
        mem_unitBall_iff.mpr (ht_lt_r.trans hr_lt_one)
      have hgen_nn := re_shearing_generator_nonneg hg_sum hsum hle hγt_ball
      dsimp only [γ]
      linarith
    have hle_φ : φ t₁ ≤ φ 0 := hφ_anti ⟨le_rfl, ht₁_mem.1.1⟩ ⟨ht₁_mem.1.1, le_rfl⟩ ht₁_mem.1.1
    have hφ0 : φ 0 = ‖z.1‖ ^ 2 := by dsimp [φ]; rw [hγ0]
    have hge_r : r_exit ≤ ‖γ t₁‖ := ht₁_mem.2
    have hφt1_ge : r_exit ^ 2 ≤ φ t₁ := by
      dsimp [φ]
      nlinarith [norm_nonneg z.1]
    have hφ0_lt : φ 0 < r_exit ^ 2 := by
      rw [hφ0]
      nlinarith [norm_nonneg z.1]
    linarith
  refine ⟨⟨γ T, hγT_mem⟩, ?_⟩
  rw [shearingMap_apply, shearingMap_apply]
  have hexpT : Real.exp (-T) = c₂ := by
    dsimp [T]
    rw [neg_neg, Real.exp_log hc₂_pos]
  change shearingFun g
    (pair2 (Real.exp (-T) • (z.1 0 + g (z.1 1)) - g (Real.exp (-T) • z.1 1))
      (Real.exp (-T) • z.1 1)) = c₂ • shearingFun g z.1
  rw [hexpT, shearingFun_pair2, sub_add_cancel, pair2_smul, shearingFun_def]

/-- If $g(\zeta) = \sum_{k=2}^{\infty} a_k \zeta^k$ on $\mathbb{D}$ satisfies
$\sum_{k=2}^{\infty} (k - 1)|a_k| \le \frac{3\sqrt{3}}{2}$, then `shearingMap g hg` belongs to
$S^0(\mathbb{B}^2)$. -/
theorem shearingMap_mem_classS0_of_tsum_le {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {a : ℕ → ℂ}
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    (hsum : Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖))
    (hle : (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) ≤ 3 * Real.sqrt 3 / 2) :
    shearingMap g hg ∈ classS0 2 :=
  classSStar_subset_classS0 2 (shearingMap_mem_classSStar_of_tsum_le hg hg_sum hsum hle)

/-! ### 4. Radial Starlikeness Inequality, Boundedness, and Sharpness (Proposition 2.4) -/

/-- Necessary radial inequality for starlike shearing maps: if `shearingMap g hg ∈ classSStar 2`,
then for every $\alpha \in (0, 1]$ and $z = (z_1, z_2) \in \mathbb{B}^2$,
$\left|z_1 + g(z_2) - \alpha^{-1} g(\alpha z_2)\right|^2 + |z_2|^2 < \alpha^{-2}$. -/
theorem shearingMap_starlike_ineq {g : ℂ → ℂ}
    {hg : DifferentiableOn ℂ g (Metric.ball 0 1)}
    (hstar : shearingMap g hg ∈ classSStar 2)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ unitBall 2) :
    ‖z 0 + g (z 1) - (α : ℂ)⁻¹ * g ((α : ℂ) * z 1)‖ ^ 2 + ‖z 1‖ ^ 2 < 1 / α ^ 2 := by
  obtain ⟨-, hsc⟩ := mem_classSStar_iff.mp hstar
  have hα_pos : 0 < α := hα.1
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hmem : α • shearingMap g hg ⟨z, hz⟩ ∈ Set.range (shearingMap g hg) := by
    have h1 := hsc ⟨⟨z, hz⟩, rfl⟩ (sub_nonneg.mpr hα.2) hα_pos.le (sub_add_cancel 1 α)
    rwa [smul_zero, zero_add] at h1
  obtain ⟨z', hz'⟩ := hmem
  have hz'1 : z'.1 1 = (α : ℂ) * z 1 := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hz'
    simpa [Complex.real_smul] using h1
  have hz'0 : z'.1 0 = (α : ℂ) * (z 0 + g (z 1) - (α : ℂ)⁻¹ * g ((α : ℂ) * z 1)) := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hz'
    simp only [shearingMap_apply, shearingFun_apply_zero, PiLp.smul_apply,
      Complex.real_smul] at h0
    rw [hz'1] at h0
    have h0_sub : z'.1 0 = (α : ℂ) * (z 0 + g (z 1)) - g ((α : ℂ) * z 1) :=
      eq_sub_of_add_eq h0
    rw [h0_sub]
    field_simp [hα_ne]
  have hnorm_lt : ‖z'.1 0‖ ^ 2 + ‖z'.1 1‖ ^ 2 < 1 := by
    rw [← norm_pair2_sq, pair2_eta]
    have hz'_lt : ‖z'.1‖ < 1 := mem_unitBall_iff.mp z'.2
    nlinarith [norm_nonneg z'.1]
  have hnorm_α : ‖(α : ℂ)‖ = α := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
  rw [hz'0, hz'1, norm_mul, norm_mul, hnorm_α] at hnorm_lt
  rw [lt_div_iff₀ (sq_pos_of_pos hα_pos)]
  linarith

/-- If a shearing map $f(z_1, z_2) = (z_1 + g(z_2), z_2)$ belongs to $S^*(\mathbb{B}^2)$, then $g$
is bounded on the unit disk $\mathbb{D}$. -/
theorem isBounded_image_of_shearingMap_mem_classSStar {g : ℂ → ℂ}
    {hg : DifferentiableOn ℂ g (Metric.ball 0 1)}
    (hstar : shearingMap g hg ∈ classSStar 2) :
    Bornology.IsBounded (g '' Metric.ball (0 : ℂ) 1) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  refine Bornology.IsBounded.subset Metric.isBounded_closedBall
    (s := g '' Metric.ball (0 : ℂ) 1) (t := Metric.closedBall (0 : ℂ) (2 + 2 * max M 0)) ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hz_mem : pair2 0 ζ ∈ unitBall 2 := by
    rw [pair2_mem_unitBall_iff, norm_zero]
    nlinarith [norm_nonneg ζ]
  have hineq := shearingMap_starlike_ineq hstar
    (α := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ hz_mem
  simp only [pair2_apply_zero, pair2_apply_one, zero_add] at hineq
  have hinv : (((1 / 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ) := by push_cast; norm_num
  rw [hinv] at hineq
  have hdiff_lt : ‖g ζ - 2 * g (((1 / 2 : ℝ) : ℂ) * ζ)‖ < 2 := by
    nlinarith [norm_nonneg (g ζ - 2 * g (((1 / 2 : ℝ) : ℂ) * ζ)), sq_nonneg ‖ζ‖]
  have hhalf_mem : (((1 / 2 : ℝ) : ℂ) * ζ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hg_half : ‖g (((1 / 2 : ℝ) : ℂ) * ζ)‖ ≤ max M 0 :=
    (hM _ hhalf_mem).trans (le_max_left M 0)
  have htri : ‖g ζ‖ ≤ ‖g ζ - 2 * g (((1 / 2 : ℝ) : ℂ) * ζ)‖ +
      ‖(2 : ℂ) * g (((1 / 2 : ℝ) : ℂ) * ζ)‖ := by
    calc ‖g ζ‖ = ‖(g ζ - 2 * g (((1 / 2 : ℝ) : ℂ) * ζ)) + 2 * g (((1 / 2 : ℝ) : ℂ) * ζ)‖ := by
          congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
  linarith

/-- Necessary coefficient bound for quadratic starlike shearing maps: if
$(z_1, z_2) \mapsto (z_1 + a_2 z_2^2, z_2)$ belongs to $S^*(\mathbb{B}^2)$, then
$|a_2| \le \frac{3\sqrt{3}}{2}$. -/
theorem norm_le_of_quadraticShearingMap_mem_classSStar {a₂ : ℂ}
    {hg : DifferentiableOn ℂ (fun ζ : ℂ ↦ a₂ * ζ ^ 2) (Metric.ball 0 1)}
    (hstar : shearingMap (fun ζ : ℂ ↦ a₂ * ζ ^ 2) hg ∈ classSStar 2) :
    ‖a₂‖ ≤ 3 * Real.sqrt 3 / 2 := by
  by_cases ha₂0 : a₂ = 0
  · rw [ha₂0, norm_zero]; positivity
  let θ : ℝ := Complex.arg a₂
  let u : ℂ := Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (-(θ / 2))
  have ha₂_u : a₂ * u ^ 2 = (‖a₂‖ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I a₂
    have hu2 : u ^ 2 = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [u]
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    conv_lhs => rw [← hpolar]
    rw [hu2, mul_assoc, ← Complex.exp_add]
    have hzero : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one]
  have h1_cl : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (zero_ne_one' ℝ)]
    exact ⟨zero_le_one, le_rfl⟩
  have hne_nhds : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h1_cl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα_ineq : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      4 / (3 * Real.sqrt 3) * ‖a₂‖ ≤ (1 + α) / α ^ 2 := by
    intro α hα
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.1.ne'
    have hr_ineq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (r / Real.sqrt 3 + (1 - α) * (2 * r ^ 2 / 3 * ‖a₂‖)) ^ 2 + 2 * r ^ 2 / 3 ≤
          1 / α ^ 2 := by
      intro r hr
      have hr0 : 0 < r := hr.1
      let z₁ : ℂ := ((r / Real.sqrt 3 : ℝ) : ℂ)
      let z₂ : ℂ := ((r * Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * u
      have hz₁_norm : ‖z₁‖ = r / Real.sqrt 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr0 (by positivity))]
      have hz₂_norm : ‖z₂‖ = r * Real.sqrt 2 / Real.sqrt 3 := by
        rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos (mul_pos hr0 (by positivity)) (by positivity))]
      have hz_ball : pair2 z₁ z₂ ∈ unitBall 2 := by
        rw [pair2_mem_unitBall_iff, hz₁_norm, hz₂_norm]
        have hsum_r : (r / Real.sqrt 3) ^ 2 + (r * Real.sqrt 2 / Real.sqrt 3) ^ 2 = r ^ 2 := by
          calc (r / Real.sqrt 3) ^ 2 + (r * Real.sqrt 2 / Real.sqrt 3) ^ 2
              = (r ^ 2 + r ^ 2 * Real.sqrt 2 ^ 2) / Real.sqrt 3 ^ 2 := by ring
            _ = r ^ 2 := by rw [hsq2, hsq3]; ring
        rw [hsum_r]
        nlinarith [hr.1, hr.2]
      have hst := (shearingMap_starlike_ineq hstar ⟨hα.1, hα.2.le⟩ hz_ball).le
      simp only [pair2_apply_zero, pair2_apply_one] at hst
      have hz₂_sq : a₂ * z₂ ^ 2 = ((2 * r ^ 2 / 3 * ‖a₂‖ : ℝ) : ℂ) := by
        dsimp [z₂]
        have h1 : a₂ * (((r * Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * u) ^ 2 =
            (((r * Real.sqrt 2 / Real.sqrt 3 : ℝ) ^ 2 : ℝ) : ℂ) * (a₂ * u ^ 2) := by
          push_cast; ring
        have h2 : (r * Real.sqrt 2 / Real.sqrt 3) ^ 2 = 2 * r ^ 2 / 3 := by
          calc (r * Real.sqrt 2 / Real.sqrt 3) ^ 2
              = r ^ 2 * Real.sqrt 2 ^ 2 / Real.sqrt 3 ^ 2 := by ring
            _ = 2 * r ^ 2 / 3 := by rw [hsq2, hsq3]; ring
        rw [h1, h2, ha₂_u]
        push_cast; ring
      have hterm_eq : z₁ + a₂ * z₂ ^ 2 - (α : ℂ)⁻¹ * (a₂ * ((α : ℂ) * z₂) ^ 2) =
          ((r / Real.sqrt 3 + (1 - α) * (2 * r ^ 2 / 3 * ‖a₂‖) : ℝ) : ℂ) := by
        have hαz : (α : ℂ)⁻¹ * (a₂ * ((α : ℂ) * z₂) ^ 2) = (α : ℂ) * (a₂ * z₂ ^ 2) := by
          field_simp [hα_ne]
        rw [hαz, hz₂_sq]
        dsimp [z₁]
        push_cast
        ring
      have hpos_val : 0 ≤ r / Real.sqrt 3 + (1 - α) * (2 * r ^ 2 / 3 * ‖a₂‖) :=
        add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hα.2.le) (by positivity))
      rw [hterm_eq, Complex.norm_real, Real.norm_of_nonneg hpos_val, hz₂_norm] at hst
      have hz₂_sq_real : (r * Real.sqrt 2 / Real.sqrt 3) ^ 2 = 2 * r ^ 2 / 3 := by
        calc (r * Real.sqrt 2 / Real.sqrt 3) ^ 2
            = r ^ 2 * Real.sqrt 2 ^ 2 / Real.sqrt 3 ^ 2 := by ring
          _ = 2 * r ^ 2 / 3 := by rw [hsq2, hsq3]; ring
      rwa [hz₂_sq_real] at hst
    have hcont_r : Continuous (fun r : ℝ ↦
        (r / Real.sqrt 3 + (1 - α) * (2 * r ^ 2 / 3 * ‖a₂‖)) ^ 2 + 2 * r ^ 2 / 3) := by
      fun_prop
    have hr1 : (1 / Real.sqrt 3 + (1 - α) * (2 * 1 ^ 2 / 3 * ‖a₂‖)) ^ 2 + 2 * 1 ^ 2 / 3 ≤
        1 / α ^ 2 :=
      le_of_tendsto (hcont_r.tendsto 1 |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hr_ineq)
    have hexpand : (1 / Real.sqrt 3 + (1 - α) * (2 * 1 ^ 2 / 3 * ‖a₂‖)) ^ 2 + 2 * 1 ^ 2 / 3 =
        1 + 4 / (3 * Real.sqrt 3) * ‖a₂‖ * (1 - α) + (2 / 3 * ‖a₂‖ * (1 - α)) ^ 2 := by
      have h13 : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
        rw [div_pow, one_pow, hsq3]
      calc (1 / Real.sqrt 3 + (1 - α) * (2 * 1 ^ 2 / 3 * ‖a₂‖)) ^ 2 + 2 * 1 ^ 2 / 3
          = ((1 / Real.sqrt 3) ^ 2 + 2 / 3) +
              4 / (3 * Real.sqrt 3) * ‖a₂‖ * (1 - α) +
              (2 / 3 * ‖a₂‖ * (1 - α)) ^ 2 := by ring
        _ = 1 + 4 / (3 * Real.sqrt 3) * ‖a₂‖ * (1 - α) +
              (2 / 3 * ‖a₂‖ * (1 - α)) ^ 2 := by rw [h13]; ring
    have hlin_α : 4 / (3 * Real.sqrt 3) * ‖a₂‖ * (1 - α) ≤ (1 - α) * ((1 + α) / α ^ 2) := by
      have hrhs_eq : 1 / α ^ 2 - 1 = (1 - α) * ((1 + α) / α ^ 2) := by
        field_simp [hα.1.ne']; ring
      nlinarith [sq_nonneg (2 / 3 * ‖a₂‖ * (1 - α)), hexpand, hr1, hrhs_eq]
    exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hα.2)
  have hcont_α : ContinuousAt (fun α : ℝ ↦ (1 + α) / α ^ 2) 1 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hlim_α : 4 / (3 * Real.sqrt 3) * ‖a₂‖ ≤ (1 + 1) / (1 : ℝ) ^ 2 :=
    ge_of_tendsto (hcont_α.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hα_ineq)
  have hpos3 : 0 < 3 * Real.sqrt 3 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos3] at hlim_α
  linarith

/-- For every $a_2 \in \mathbb{C}$ with $|a_2| > \frac{3\sqrt{3}}{2}$, the quadratic shearing map
$(z_1, z_2) \mapsto (z_1 + a_2 z_2^2, z_2)$ does not belong to $S^*(\mathbb{B}^2)$. -/
theorem not_quadraticShearingMap_mem_classSStar_of_gt {a₂ : ℂ}
    (hg : DifferentiableOn ℂ (fun ζ : ℂ ↦ a₂ * ζ ^ 2) (Metric.ball 0 1))
    (ha₂ : 3 * Real.sqrt 3 / 2 < ‖a₂‖) :
    shearingMap (fun ζ : ℂ ↦ a₂ * ζ ^ 2) hg ∉ classSStar 2 :=
  fun hstar ↦ not_le_of_gt ha₂ (norm_le_of_quadraticShearingMap_mem_classSStar hstar)

/-- Sharpness of the constant $\frac{3\sqrt{3}}{2}$ for starlikeness of shearing maps: for every
$C > \frac{3\sqrt{3}}{2}$, there exists a holomorphic function
$g(\zeta) = \sum_{k=2}^{\infty} a_k \zeta^k$ on $\mathbb{D}$ with
$\sum_{k=2}^{\infty} (k - 1)|a_k| \le C$ whose shearing map is not in $S^*(\mathbb{B}^2)$. -/
theorem exists_shearingMap_tsum_le_not_mem_classSStar {C : ℝ}
    (hC : 3 * Real.sqrt 3 / 2 < C) :
    ∃ (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (a : ℕ → ℂ),
      (∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ)) ∧
      Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) ∧
      (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) ≤ C ∧
      shearingMap g hg ∉ classSStar 2 := by
  have hC_pos : 0 < C := (by positivity : (0 : ℝ) < 3 * Real.sqrt 3 / 2).trans hC
  let a₂ : ℂ := (C : ℂ)
  let g : ℂ → ℂ := fun ζ ↦ a₂ * ζ ^ 2
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((differentiable_const a₂).mul (differentiable_id.pow 2)).differentiableOn
  let a : ℕ → ℂ := fun n ↦ if n = 2 then a₂ else 0
  let k₂ : Set.Ici 2 := ⟨2, Set.mem_Ici.mpr le_rfl⟩
  have hfun_norm : (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a (k : ℕ)‖) =
      fun k : Set.Ici 2 ↦ if k = k₂ then C else 0 := by
    ext k
    by_cases hk : (k : ℕ) = 2
    · have hkeq : k = k₂ := Subtype.ext hk
      simp [hkeq, k₂, a, a₂, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
      ring
    · have hkne : k ≠ k₂ := fun heq ↦ hk (congrArg Subtype.val heq)
      simp [hk, hkne, a]
  refine ⟨g, hg, a, ?_, ?_, ?_, ?_⟩
  · intro ζ _
    have hfun : (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) =
        fun k : Set.Ici 2 ↦ if k = k₂ then g ζ else 0 := by
      ext k
      by_cases hk : (k : ℕ) = 2
      · have hkeq : k = k₂ := Subtype.ext hk
        simp [hkeq, k₂, a, g]
      · have hkne : k ≠ k₂ := fun heq ↦ hk (congrArg Subtype.val heq)
        simp [hk, hkne, a]
    rw [hfun]
    exact hasSum_ite_eq k₂ (g ζ)
  · rw [hfun_norm]
    exact (hasSum_ite_eq k₂ C).summable
  · rw [hfun_norm, tsum_ite_eq]
  · refine not_quadraticShearingMap_mem_classSStar_of_gt hg ?_
    simpa [a₂, Complex.norm_real, Real.norm_of_nonneg hC_pos.le] using hC

/-! ### 5. Loewner Embedding and Starshapelike Property (Propositions 2.2 and 2.6) -/

private lemma hasSum_ite_mem_finset {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    [TopologicalSpace M] (s : Finset α) (f : α → M) :
    HasSum (fun k ↦ if k ∈ s then f k else 0) (∑ k ∈ s, f k) := by
  rw [HasSum]
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_ge_atTop s] with t hst
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hst]

private lemma exists_entire_and_starlike_decomp_of_summable {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {a : ℕ → ℂ}
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    (hsum : Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖)) :
    ∃ (p r : ℂ → ℂ) (hp : Differentiable ℂ p) (hr : DifferentiableOn ℂ r (Metric.ball 0 1)),
      p 0 = 0 ∧ deriv p 0 = 0 ∧
      shearingMap r hr ∈ classSStar 2 ∧
      shearingMap g hg = HolomorphicBallMap.compEntire (shearingFun p)
        (differentiable_shearingFun hp) (shearingMap r hr) ∧
      shearingFun (-p) '' Set.range (shearingMap g hg) = Set.range (shearingMap r hr) := by
  classical
  let S_tot : ℝ := ∑' k : Set.Ici 2, ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖
  have hev : ∀ᶠ s : Finset (Set.Ici 2) in atTop,
      S_tot - 1 < ∑ k ∈ s, ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖ :=
    (tendsto_order.mp hsum.hasSum).1 (S_tot - 1) (by linarith)
  obtain ⟨s, hs⟩ := hev.exists
  let p : ℂ → ℂ := fun ζ ↦ ∑ k ∈ s, a (k : ℕ) * ζ ^ (k : ℕ)
  have hp_hasDeriv : ∀ ζ : ℂ,
      HasDerivAt p (∑ k ∈ s, ((k : ℕ) : ℂ) * a (k : ℕ) * ζ ^ ((k : ℕ) - 1)) ζ := by
    intro ζ
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact ((hasDerivAt_pow (k : ℕ) ζ).const_mul (a (k : ℕ))).congr_deriv (by ring)
  have hp : Differentiable ℂ p := fun ζ ↦ (hp_hasDeriv ζ).differentiableAt
  have hp0 : p 0 = 0 := by
    dsimp [p]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk2 : 2 ≤ (k : ℕ) := Set.mem_Ici.mp k.2
    have hk_ne : (k : ℕ) ≠ 0 := by omega
    simp [zero_pow hk_ne]
  have hpd0 : deriv p 0 = 0 := by
    rw [(hp_hasDeriv 0).deriv]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk2 : 2 ≤ (k : ℕ) := Set.mem_Ici.mp k.2
    have hk_ne : (k : ℕ) - 1 ≠ 0 := by omega
    simp [zero_pow hk_ne]
  let r : ℂ → ℂ := fun ζ ↦ g ζ - p ζ
  have hr : DifferentiableOn ℂ r (Metric.ball 0 1) := hg.sub hp.differentiableOn
  let a_rem : ℕ → ℂ := fun n ↦
    if hn : 2 ≤ n then (if (⟨n, hn⟩ : Set.Ici 2) ∈ s then 0 else a n) else 0
  have ha_rem_Ici : ∀ k : Set.Ici 2, a_rem (k : ℕ) = if k ∈ s then 0 else a (k : ℕ) := fun k ↦ by
    have hk2 : 2 ≤ (k : ℕ) := Set.mem_Ici.mp k.2
    simp only [a_rem, hk2, ↓reduceDIte]
  have hr_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a_rem (k : ℕ) * ζ ^ (k : ℕ)) (r ζ) := by
    intro ζ hζ
    have hp_sum : HasSum (fun k : Set.Ici 2 ↦ if k ∈ s then a (k : ℕ) * ζ ^ (k : ℕ) else 0)
        (p ζ) := hasSum_ite_mem_finset s _
    refine ((hg_sum ζ hζ).sub hp_sum).congr_fun fun k ↦ ?_
    rw [ha_rem_Ici k]
    by_cases hk : k ∈ s <;> simp [hk]
  have htail_hasSum : HasSum
      (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a_rem (k : ℕ)‖)
      (S_tot - ∑ k ∈ s, ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖) := by
    have hp_norm_sum : HasSum
        (fun k : Set.Ici 2 ↦ if k ∈ s then ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖ else 0)
        (∑ k ∈ s, ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖) := hasSum_ite_mem_finset s _
    refine (hsum.hasSum.sub hp_norm_sum).congr_fun fun k ↦ ?_
    rw [ha_rem_Ici k]
    by_cases hk : k ∈ s <;> simp [hk]
  have hsum_rem : Summable (fun k : Set.Ici 2 ↦ (((k : ℕ) : ℝ) - 1) * ‖a_rem (k : ℕ)‖) :=
    summable_mul_norm_iff_sub_one.mp htail_hasSum.summable
  have hle_rem :
      (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a_rem (k : ℕ)‖) ≤ 3 * Real.sqrt 3 / 2 := by
    have hle_k : (∑' k : Set.Ici 2, (((k : ℕ) : ℝ) - 1) * ‖a_rem (k : ℕ)‖) ≤
        ∑' k : Set.Ici 2, ((k : ℕ) : ℝ) * ‖a_rem (k : ℕ)‖ :=
      hsum_rem.tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        htail_hasSum.summable
    have h1_le : (1 : ℝ) ≤ 3 * Real.sqrt 3 / 2 := by
      have hsq : (2 : ℝ) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h2_le : (2 : ℝ) ≤ 3 * Real.sqrt 3 := by
        nlinarith [Real.sqrt_nonneg 3]
      linarith
    rw [htail_hasSum.tsum_eq] at hle_k
    linarith
  have hr_star : shearingMap r hr ∈ classSStar 2 :=
    shearingMap_mem_classSStar_of_tsum_le hr hr_sum hsum_rem hle_rem
  have hcomp_eq : shearingMap g hg = HolomorphicBallMap.compEntire (shearingFun p)
      (differentiable_shearingFun hp) (shearingMap r hr) := by
    ext z
    rw [HolomorphicBallMap.compEntire_apply, shearingMap_apply, shearingMap_apply,
      shearingFun_comp_apply]
    have hadd : r + p = g := by ext ζ; dsimp [r]; ring
    rw [hadd]
  have himg_eq :
      shearingFun (-p) '' Set.range (shearingMap g hg) = Set.range (shearingMap r hr) := by
    rw [hcomp_eq, HolomorphicBallMap.range_compEntire, ← Set.image_comp]
    have hid : shearingFun (-p) ∘ shearingFun p = _root_.id :=
      funext (shearingFun_neg_apply_shearingFun p)
    rw [hid, Set.image_id]
  exact ⟨p, r, hp, hr, hp0, hpd0, hr_star, hcomp_eq, himg_eq⟩

private lemma isLoewnerChain_and_loewnerRange_eq_univ_exp_smul {n : ℕ}
    {h₀ : HolomorphicBallMap n} (hh₀ : h₀ ∈ classSStar n) :
    IsLoewnerChain (fun t : ℝ≥0 ↦ Real.exp (t : ℝ) • h₀) ∧
      loewnerRange (fun t : ℝ≥0 ↦ Real.exp (t : ℝ) • h₀) = Set.univ := by
  obtain ⟨hh₀_S, hstar⟩ := mem_classSStar_iff.mp hh₀
  have hchain : IsLoewnerChain (fun t : ℝ≥0 ↦ Real.exp (t : ℝ) • h₀) := by
    rw [isLoewnerChain_iff]
    refine ⟨fun t ↦ ?_, fun s t hst w hw ↦ ?_⟩
    · have hcancel : Real.exp (-(t : ℝ)) • (Real.exp (t : ℝ) • h₀) = h₀ :=
        HolomorphicBallMap.ext fun z ↦ by
          rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply, smul_smul,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      rwa [hcancel]
    · rcases hw with ⟨z, rfl⟩
      have hnn : 0 ≤ Real.exp ((s : ℝ) - (t : ℝ)) := (Real.exp_pos _).le
      have hle1 : Real.exp ((s : ℝ) - (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))
      have hmem : Real.exp ((s : ℝ) - (t : ℝ)) • h₀ z ∈ Set.range h₀ := by
        have h1 := hstar ⟨z, rfl⟩ (sub_nonneg.mpr hle1) hnn (sub_add_cancel 1 _)
        rwa [smul_zero, zero_add] at h1
      obtain ⟨z', hz'⟩ := hmem
      refine ⟨z', ?_⟩
      rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply, hz', smul_smul,
        ← Real.exp_add]
      congr 2
      ring
  refine ⟨hchain, Set.eq_univ_of_forall fun w ↦ ?_⟩
  rw [mem_loewnerRange_iff]
  have hopen : IsOpen (Set.range h₀) := by
    rw [HolomorphicBallMap.range_eq_image_extend]
    exact isOpen_image_of_injOn (isOpen_unitBall n) h₀.differentiableOn_extend'
      ((HolomorphicBallMap.injOn_extend_iff_injective h₀).mpr (mem_classS_iff.mp hh₀_S).1)
  obtain ⟨δ, hδ, hball_sub⟩ :=
    Metric.isOpen_iff.mp hopen 0 (mem_classS_iff.mp hh₀_S).2.zero_mem_range
  let M : ℝ := (‖w‖ + 1) / δ
  have hM_pos : 0 < M := div_pos (by positivity) hδ
  let t : ℝ≥0 := ⟨max (Real.log M) 0, le_max_right _ _⟩
  have hexp_ge : M ≤ Real.exp (t : ℝ) := by
    rw [← Real.exp_log hM_pos]
    exact Real.exp_le_exp.mpr (le_max_left (Real.log M) 0)
  have hscaled_mem : Real.exp (-(t : ℝ)) • w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      inv_mul_eq_div, div_lt_iff₀' (Real.exp_pos _)]
    have hM_mul : ‖w‖ + 1 ≤ Real.exp (t : ℝ) * δ := (div_le_iff₀ hδ).mp hexp_ge
    linarith
  obtain ⟨z, hz⟩ := hball_sub hscaled_mem
  refine ⟨t, z, ?_⟩
  rw [HolomorphicBallMap.smul_real_apply, hz, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]

/-- If $g(\zeta) = \sum_{k=2}^{\infty} a_k \zeta^k$ on $\mathbb{D}$ satisfies
$\sum_{k=2}^{\infty} k|a_k| < \infty$, then the shearing map
$f(z_1, z_2) = (z_1 + g(z_2), z_2)$ embeds into a Loewner chain whose Loewner range is
$\mathbb{C}^2$. -/
theorem exists_isLoewnerChain_loewnerRange_eq_univ_shearingMap {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {a : ℕ → ℂ}
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    (hsum : Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖)) :
    ∃ c : ℝ≥0 → HolomorphicBallMap 2,
      EmbedsIntoLoewnerChain (shearingMap g hg) c ∧ loewnerRange c = Set.univ := by
  obtain ⟨p, r, hp, hr, hp0, hpd0, hr_star, hcomp_eq, -⟩ :=
    exists_entire_and_starlike_decomp_of_summable hg hg_sum hsum
  have hp_A0 : shearingFun p ∈ classA0 2 := shearingFun_mem_classA0 hp hp0 hpd0
  have hp_U0 : shearingFun p ∈ classU0 2 := classA0_subset_classU0 2 hp_A0
  let c₀ : ℝ≥0 → HolomorphicBallMap 2 := fun t ↦ Real.exp (t : ℝ) • shearingMap r hr
  obtain ⟨hc₀_chain, hc₀_range⟩ := isLoewnerChain_and_loewnerRange_eq_univ_exp_smul hr_star
  let c : ℝ≥0 → HolomorphicBallMap 2 := fun t ↦
    HolomorphicBallMap.compEntire (shearingFun p) (mem_classU0_iff.mp hp_U0).1 (c₀ t)
  refine ⟨c, ?_, ?_⟩
  · rw [embedsIntoLoewnerChain_iff]
    refine ⟨entireCompSet_classU0_isLoewnerChain hp_U0 hc₀_chain, ?_⟩
    rw [hcomp_eq]
    ext z
    simp [c, c₀]
  · apply Set.eq_univ_of_forall
    intro w
    obtain ⟨u, rfl⟩ := surjective_shearingFun p w
    have hu_mem : u ∈ loewnerRange c₀ := by rw [hc₀_range]; trivial
    obtain ⟨t, z, rfl⟩ := mem_loewnerRange_iff.mp hu_mem
    rw [mem_loewnerRange_iff]
    exact ⟨t, z, HolomorphicBallMap.compEntire_apply _ _ _ z⟩

/-- Under the summability hypothesis $\sum_{k=2}^{\infty} k|a_k| < \infty$, the shearing map
`shearingMap g hg` belongs to $S^1(\mathbb{B}^2)$. -/
theorem shearingMap_mem_classS1_of_summable {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {a : ℕ → ℂ}
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    (hsum : Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖)) :
    shearingMap g hg ∈ classS1 2 := by
  obtain ⟨c, hc_emb, -⟩ := exists_isLoewnerChain_loewnerRange_eq_univ_shearingMap hg hg_sum hsum
  obtain ⟨hc_chain, hc0⟩ := embedsIntoLoewnerChain_iff.mp hc_emb
  rw [mem_classS1_iff]
  exact ⟨hc0 ▸ hc_chain.zero_mem_classS, c, hc_chain, hc0⟩

/-- If $g(\zeta) = \sum_{k=2}^{\infty} a_k \zeta^k$ on $\mathbb{D}$ satisfies
$\sum_{k=2}^{\infty} k|a_k| < \infty$, then the shearing map
$f(z_1, z_2) = (z_1 + g(z_2), z_2)$ is starshapelike on $\mathbb{B}^2$. -/
theorem isStarshapelikeMap_shearingMap_of_summable {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {a : ℕ → ℂ}
    (hg_sum : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : Set.Ici 2 ↦ a (k : ℕ) * ζ ^ (k : ℕ)) (g ζ))
    (hsum : Summable (fun k : Set.Ici 2 ↦ ((k : ℕ) : ℝ) * ‖a (k : ℕ)‖)) :
    IsStarshapelikeMap (shearingMap g hg) := by
  obtain ⟨p, r, hp, hr, -, -, hr_star, -, himg_eq⟩ :=
    exists_entire_and_starlike_decomp_of_summable hg hg_sum hsum
  obtain ⟨-, hg0, hgd0, -⟩ :=
    differentiableOn_and_deriv_of_hasSum_Ici_two (summable_mul_norm_iff_sub_one.mp hsum) hg_sum
  have hfS : shearingMap g hg ∈ classS 2 := shearingMap_mem_classS hg hg0 hgd0
  have hconn : IsPreconnected (Set.range (shearingMap g hg)) := by
    rw [HolomorphicBallMap.range_eq_image_extend]
    exact (isPreconnected_unitBall 2).image (shearingMap g hg).extend
      (shearingMap g hg).differentiableOn_extend'.continuousOn
  rw [isStarshapelikeMap_iff, isStarshapelikeDomain_iff]
  refine ⟨hfS, isOpen_range_shearingMap hg,
    ⟨0, (mem_classS_iff.mp hfS).2.zero_mem_range⟩, hconn,
    shearingFun (-p), isHolomorphicAutomorphism_shearingFun hp.neg, ?_⟩
  rw [himg_eq]
  exact (mem_classSStar_iff.mp hr_star).2

end Papers.arxiv_2202_00483
