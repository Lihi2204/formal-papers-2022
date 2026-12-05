module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Minkowski 3-Space and Quadrics

This module formalizes the geometric foundations of Minkowski 3-space $\mathbb{R}^3_1$ from
Section 2 and equation `\ref{eq:Ri}` of Section 3 of Marco Antônio do Couto Fernandes,
"Möbius inversion of surfaces in the Minkowski 3-space" (`arXiv:2211.10323`).

1. **Minkowski 3-space on `EuclideanSpace ℝ (Fin 3)`**: `minkowski3Sign`, `minkowskiBilin`,
   `minkowskiInner`, `minkowskiNorm` (with `minkowskiNorm_le_norm`), causal classification
   (`IsSpacelike`, `IsTimelike`, `IsLightlike`, bridged to `TauCeti.Manifold`), and Minkowski
   cross product `minkowskiCross` (bilinearity, antisymmetry, orthogonality, Lagrange identity,
   and Euclidean cross-product bridge).
2. **Quadrics and open regions**: `lightCone`, `deSitterSphere`, `hyperbolicPlane` (bridged to
   `PseudoEuclidean.pseudoSphere` and `PseudoEuclidean.pseudoHyperbolicSphere`), and the three
   disjoint open regions `regionR1`, `regionR2`, `regionR3` partitioning `lightConeᶜ`.

## Main declarations

- `Papers.arxiv_2211_10323.minkowski3Sign`, `Papers.arxiv_2211_10323.minkowski3Sign_eq`,
  `Papers.arxiv_2211_10323.minkowskiBilin`, `Papers.arxiv_2211_10323.minkowskiInner`,
  `Papers.arxiv_2211_10323.minkowskiBilinCLM`,
  `Papers.arxiv_2211_10323.hasDerivAt_minkowskiInner`,
  `Papers.arxiv_2211_10323.hasFDerivAt_minkowskiInner`,
  `Papers.arxiv_2211_10323.minkowskiNorm`, `Papers.arxiv_2211_10323.minkowskiNorm_le_norm`
- `Papers.arxiv_2211_10323.IsSpacelike`, `Papers.arxiv_2211_10323.IsTimelike`,
  `Papers.arxiv_2211_10323.IsLightlike`, `Papers.arxiv_2211_10323.minkowskiCross`,
  `Papers.arxiv_2211_10323.minkowskiCrossBilinCLM`,
  `Papers.arxiv_2211_10323.minkowskiInner_minkowskiCross`,
  `Papers.arxiv_2211_10323.minkowskiInner_minkowskiCross_self`,
  `Papers.arxiv_2211_10323.minkowskiInner_minkowskiCross_eq_inner_crossProduct`
- `Papers.arxiv_2211_10323.lightCone`, `Papers.arxiv_2211_10323.deSitterSphere`,
  `Papers.arxiv_2211_10323.hyperbolicPlane`, `Papers.arxiv_2211_10323.regionR1`,
  `Papers.arxiv_2211_10323.regionR2`, `Papers.arxiv_2211_10323.regionR3`,
  `Papers.arxiv_2211_10323.regionR1_union_regionR2_union_regionR3`

## Source correspondence

- `arXiv:2211.10323`, Section 2: `minkowski3Sign`, `minkowskiBilin`,
  `minkowskiInner`, `minkowskiNorm`, `IsSpacelike`, `IsTimelike`, `IsLightlike`,
  `minkowskiCross`, `lightCone`, `deSitterSphere`, `hyperbolicPlane`.
- `arXiv:2211.10323v1`, Section 3: `regionR1`, `regionR2`, `regionR3`.
-/

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

/-! ### 1. Minkowski 3-Space on `EuclideanSpace ℝ (Fin 3)` -/

section Minkowski3Inner

/-- Causal signature vector `![1, 1, -1]` of Minkowski 3-space $\mathbb{R}^3_1$. -/
def minkowski3Sign : Fin 3 → ℝ := PseudoEuclidean.pseudoEuclideanSign 3 1

/-- Definitional unfolding of `minkowski3Sign`. -/
theorem minkowski3Sign_def :
    minkowski3Sign = PseudoEuclidean.pseudoEuclideanSign 3 1 := rfl

/-- Explicit coordinate formula `minkowski3Sign = ![1, 1, -1]`. -/
theorem minkowski3Sign_eq : minkowski3Sign = ![1, 1, -1] := by
  ext i
  fin_cases i <;> simp [minkowski3Sign_def, PseudoEuclidean.pseudoEuclideanSign_apply]

/-- Coordinate `0` of `minkowski3Sign` equals `1`. -/
@[simp, grind =] theorem minkowski3Sign_zero : minkowski3Sign 0 = 1 := by
  rw [minkowski3Sign_eq]; rfl

/-- Coordinate `1` of `minkowski3Sign` equals `1`. -/
@[simp, grind =] theorem minkowski3Sign_one : minkowski3Sign 1 = 1 := by
  rw [minkowski3Sign_eq]; rfl

/-- Coordinate `2` of `minkowski3Sign` equals `-1`. -/
@[simp, grind =] theorem minkowski3Sign_two : minkowski3Sign 2 = -1 := by
  rw [minkowski3Sign_eq]; rfl

/-- `minkowski3Sign` is a causal sign vector (`ε i ^ 2 = 1`). -/
theorem isCausalSignVec_minkowski3Sign :
    PseudoEuclidean.IsCausalSignVec minkowski3Sign :=
  PseudoEuclidean.isCausalSignVec_pseudoEuclideanSign 3 1

/-- Product of all three entries of `minkowski3Sign` equals `-1`. -/
theorem prod_minkowski3Sign : ∏ i : Fin 3, minkowski3Sign i = -1 := by
  rw [Fin.prod_univ_three]; norm_num

/-- Minkowski bilinear form on `EuclideanSpace ℝ (Fin 3)` of signature `(+, +, -)`, pulled back
from `PseudoEuclidean.signedBilinForm minkowski3Sign` along `WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)`. -/
def minkowskiBilin : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (PseudoEuclidean.signedBilinForm minkowski3Sign).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap

/-- Definitional unfolding of `minkowskiBilin`. -/
theorem minkowskiBilin_def :
    minkowskiBilin =
      (PseudoEuclidean.signedBilinForm minkowski3Sign).comp
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap := rfl

/-- Coordinate evaluation formula for `minkowskiBilin`. -/
@[simp, grind =] theorem minkowskiBilin_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiBilin u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [minkowskiBilin_def, LinearMap.BilinForm.comp_apply,
    PseudoEuclidean.signedBilinForm_apply, Fin.sum_univ_three]
  simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two]
  change 1 * u 0 * v 0 + 1 * u 1 * v 1 + (-1) * u 2 * v 2 = u 0 * v 0 + u 1 * v 1 - u 2 * v 2
  ring

/-- Symmetry of `minkowskiBilin`. -/
theorem isSymm_minkowskiBilin : minkowskiBilin.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [minkowskiBilin_def, LinearMap.BilinForm.comp_apply, LinearMap.BilinForm.comp_apply]
  exact (PseudoEuclidean.isSymm_signedBilinForm minkowski3Sign).eq _ _

/-- Nondegeneracy of `minkowskiBilin`. -/
theorem nondegenerate_minkowskiBilin : minkowskiBilin.Nondegenerate := by
  have hnd := PseudoEuclidean.nondegenerate_signedBilinForm isCausalSignVec_minkowski3Sign
  have hsurj : Function.Surjective (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).surjective
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    rw [map_zero]
    refine hnd.1 _ fun y ↦ ?_
    obtain ⟨w, rfl⟩ := hsurj y
    simpa [minkowskiBilin_def] using hu w
  · apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    rw [map_zero]
    refine hnd.2 _ fun x ↦ ?_
    obtain ⟨u, rfl⟩ := hsurj x
    simpa [minkowskiBilin_def] using hv u

/-- Minkowski pseudo-scalar product `u 0 * v 0 + u 1 * v 1 - u 2 * v 2` on
`EuclideanSpace ℝ (Fin 3)`. -/
def minkowskiInner (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  PseudoEuclidean.signedInner minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v)

/-- Definitional unfolding of `minkowskiInner`. -/
theorem minkowskiInner_def (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u v =
      PseudoEuclidean.signedInner minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v) := rfl

/-- Explicit coordinate formula `u 0 * v 0 + u 1 * v 1 - u 2 * v 2` for `minkowskiInner`. -/
@[simp, grind =] theorem minkowskiInner_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [minkowskiInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two]
  ring

/-- Coincidence between `minkowskiInner` and `minkowskiBilin`. -/
theorem minkowskiInner_eq_minkowskiBilin (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u v = minkowskiBilin u v := by simp

/-- Symmetry `minkowskiInner u v = minkowskiInner v u`. -/
theorem minkowskiInner_comm (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u v = minkowskiInner v u :=
  PseudoEuclidean.signedInner_comm minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v)

/-- Left zero vanishing of `minkowskiInner`. -/
theorem minkowskiInner_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner 0 v = 0 := by simp

/-- Right zero vanishing of `minkowskiInner`. -/
theorem minkowskiInner_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u 0 = 0 := by simp

/-- Left additivity of `minkowskiInner`. -/
theorem minkowskiInner_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (u₁ + u₂) v = minkowskiInner u₁ v + minkowskiInner u₂ v :=
  PseudoEuclidean.signedInner_add_left minkowski3Sign _ _ _

/-- Right additivity of `minkowskiInner`. -/
theorem minkowskiInner_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u (v₁ + v₂) = minkowskiInner u v₁ + minkowskiInner u v₂ :=
  PseudoEuclidean.signedInner_add_right minkowski3Sign _ _ _

/-- Left subtractivity of `minkowskiInner`. -/
theorem minkowskiInner_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (u₁ - u₂) v = minkowskiInner u₁ v - minkowskiInner u₂ v :=
  PseudoEuclidean.signedInner_sub_left minkowski3Sign _ _ _

/-- Right subtractivity of `minkowskiInner`. -/
theorem minkowskiInner_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u (v₁ - v₂) = minkowskiInner u v₁ - minkowskiInner u v₂ :=
  PseudoEuclidean.signedInner_sub_right minkowski3Sign _ _ _

/-- Left negation compatibility of `minkowskiInner`. -/
theorem minkowskiInner_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (-u) v = -minkowskiInner u v :=
  PseudoEuclidean.signedInner_neg_left minkowski3Sign _ _

/-- Right negation compatibility of `minkowskiInner`. -/
theorem minkowskiInner_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u (-v) = -minkowskiInner u v :=
  PseudoEuclidean.signedInner_neg_right minkowski3Sign _ _

/-- Left scalar homogeneity of `minkowskiInner`. -/
theorem minkowskiInner_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (c • u) v = c * minkowskiInner u v :=
  PseudoEuclidean.signedInner_smul_left minkowski3Sign c _ _

/-- Right scalar homogeneity of `minkowskiInner`. -/
theorem minkowskiInner_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner u (c • v) = c * minkowskiInner u v :=
  PseudoEuclidean.signedInner_smul_right minkowski3Sign c _ _

/-- Continuous bilinear form realizing `minkowskiInner`. -/
noncomputable def minkowskiBilinCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (minkowskiBilin u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', map_add]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
          map_smul, smul_eq_mul, RingHom.id_apply] }

/-- Evaluation formula `minkowskiBilinCLM u v = minkowskiInner u v`. -/
@[simp, grind =] theorem minkowskiBilinCLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiBilinCLM u v = minkowskiInner u v := by
  change (minkowskiBilin u).toContinuousLinearMap v = minkowskiInner u v
  exact (minkowskiInner_eq_minkowskiBilin u v).symm

private def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 3) (u : EuclideanSpace ℝ (Fin 3)) :
    coordCLM i u = u i := rfl

/-- Product rule for differentiating `minkowskiInner` along curves
`ℝ → EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivAt_minkowskiInner {u v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u' v' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ minkowskiInner (u s) (v s))
      (minkowskiInner u' (v t) + minkowskiInner (u t) v') t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  exact PseudoEuclidean.hasDerivAt_signedInner minkowski3Sign
    (L.hasFDerivAt.comp_hasDerivAt t hu) (L.hasFDerivAt.comp_hasDerivAt t hv)

/-- Fréchet derivative product rule for `y ↦ minkowskiInner (f y) (g y)`. -/
theorem hasFDerivAt_minkowskiInner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} {f' g' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ minkowskiInner (f y) (g y))
      ((minkowskiBilinCLM (g x)).comp f' + (minkowskiBilinCLM (f x)).comp g') x := by
  have hc : ∀ i : Fin 3,
      HasFDerivAt (fun y ↦ f y i * g y i)
        (f x i • ((coordCLM i).comp g') + g x i • ((coordCLM i).comp f')) x := fun i ↦
    ((coordCLM i).hasFDerivAt.comp x hf).mul ((coordCLM i).hasFDerivAt.comp x hg)
  have htot := ((hc 0).add (hc 1)).sub (hc 2)
  have hfn : (fun y ↦ minkowskiInner (f y) (g y)) =
      fun y ↦ f y 0 * g y 0 + f y 1 * g y 1 - f y 2 * g y 2 :=
    funext fun y ↦ minkowskiInner_apply (f y) (g y)
  rw [hfn]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    minkowskiBilinCLM_apply, minkowskiInner_apply, coordCLM_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of the Minkowski quadratic form `p ↦ minkowskiInner p p`. -/
theorem hasFDerivAt_minkowskiInner_self (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ minkowskiInner q q)
      ((2 : ℝ) • minkowskiBilinCLM p) p := by
  refine (hasFDerivAt_minkowskiInner (hasFDerivAt_id p) (hasFDerivAt_id p)).congr_fderiv ?_
  ext v
  simp [two_mul]

/-- Smoothness (`C^n`) of the Minkowski quadratic form `p ↦ minkowskiInner p p`. -/
theorem contDiff_minkowskiInner_self (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 3) ↦ minkowskiInner p p) := by
  have hfn : (fun p : EuclideanSpace ℝ (Fin 3) ↦ minkowskiInner p p) =
      fun p ↦ coordCLM 0 p * coordCLM 0 p + coordCLM 1 p * coordCLM 1 p -
        coordCLM 2 p * coordCLM 2 p :=
    funext fun p ↦ minkowskiInner_apply p p
  rw [hfn]
  exact (((coordCLM 0).contDiff.mul (coordCLM 0).contDiff).add
    ((coordCLM 1).contDiff.mul (coordCLM 1).contDiff)).sub
    ((coordCLM 2).contDiff.mul (coordCLM 2).contDiff)

/-- Continuity of `p ↦ minkowskiInner p p`. -/
theorem continuous_minkowskiInner_self :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ minkowskiInner p p) :=
  (contDiff_minkowskiInner_self 1).continuous

end Minkowski3Inner

section Minkowski3NormAndCausal

/-- Minkowski norm `‖u‖_M = √|minkowskiInner u u|` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def minkowskiNorm (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  PseudoEuclidean.signedNorm minkowski3Sign (WithLp.ofLp u)

/-- Definitional unfolding of `minkowskiNorm`. -/
theorem minkowskiNorm_def (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiNorm u = PseudoEuclidean.signedNorm minkowski3Sign (WithLp.ofLp u) := rfl

/-- Coordinate formula `√|u 0 * u 0 + u 1 * u 1 - u 2 * u 2|` for `minkowskiNorm`. -/
@[simp, grind =] theorem minkowskiNorm_apply (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiNorm u = Real.sqrt |u 0 * u 0 + u 1 * u 1 - u 2 * u 2| := by
  rw [minkowskiNorm_def, PseudoEuclidean.signedNorm_def, ← minkowskiInner_def,
    minkowskiInner_apply]

/-- Nonnegativity of `minkowskiNorm`. -/
theorem minkowskiNorm_nonneg (u : EuclideanSpace ℝ (Fin 3)) : 0 ≤ minkowskiNorm u :=
  PseudoEuclidean.signedNorm_nonneg minkowski3Sign (WithLp.ofLp u)

/-- Squared identity `minkowskiNorm u ^ 2 = |minkowskiInner u u|`. -/
theorem sq_minkowskiNorm (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiNorm u ^ 2 = |minkowskiInner u u| :=
  PseudoEuclidean.sq_signedNorm minkowski3Sign (WithLp.ofLp u)

/-- Positive homogeneity `minkowskiNorm (c • u) = |c| * minkowskiNorm u`. -/
theorem minkowskiNorm_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiNorm (c • u) = |c| * minkowskiNorm u :=
  PseudoEuclidean.signedNorm_smul minkowski3Sign (WithLp.ofLp u) c

/-- Negation invariance of `minkowskiNorm`. -/
theorem minkowskiNorm_neg (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiNorm (-u) = minkowskiNorm u :=
  PseudoEuclidean.signedNorm_neg minkowski3Sign (WithLp.ofLp u)

/-- Vanishing of `minkowskiNorm` at `0`. -/
theorem minkowskiNorm_zero : minkowskiNorm 0 = 0 :=
  PseudoEuclidean.signedNorm_zero minkowski3Sign

/-- Upper bound `|minkowskiInner u u| ≤ ‖u‖ ^ 2` by the squared Euclidean norm. -/
theorem abs_minkowskiInner_self_le_norm_sq (u : EuclideanSpace ℝ (Fin 3)) :
    |minkowskiInner u u| ≤ ‖u‖ ^ 2 := by
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [minkowskiInner_apply, hsq, abs_le]
  constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

/-- Key norm comparison bridge: the Minkowski norm never exceeds the Euclidean norm,
`minkowskiNorm u ≤ ‖u‖`. -/
theorem minkowskiNorm_le_norm (u : EuclideanSpace ℝ (Fin 3)) : minkowskiNorm u ≤ ‖u‖ := by
  have h1 : Real.sqrt |minkowskiInner u u| ≤ Real.sqrt (‖u‖ ^ 2) :=
    Real.sqrt_le_sqrt (abs_minkowskiInner_self_le_norm_sq u)
  rw [Real.sqrt_sq (norm_nonneg u)] at h1
  simpa [minkowskiNorm_def, PseudoEuclidean.signedNorm_def, minkowskiInner_def] using h1

/-- A vector `u ∈ ℝ^3_1` is *spacelike* if `u ≠ 0` and `0 < minkowskiInner u u`. -/
def IsSpacelike (u : EuclideanSpace ℝ (Fin 3)) : Prop := u ≠ 0 ∧ 0 < minkowskiInner u u

/-- Definitional unfolding of `IsSpacelike`. -/
theorem isSpacelike_def (u : EuclideanSpace ℝ (Fin 3)) :
    IsSpacelike u = (u ≠ 0 ∧ 0 < minkowskiInner u u) := rfl

/-- Equivalence unfolding `IsSpacelike`. -/
@[simp, grind =] theorem isSpacelike_iff {u : EuclideanSpace ℝ (Fin 3)} :
    IsSpacelike u ↔ u ≠ 0 ∧ 0 < minkowskiInner u u := Iff.rfl

/-- A vector `u ∈ ℝ^3_1` is *timelike* if `u ≠ 0` and `minkowskiInner u u < 0`. -/
def IsTimelike (u : EuclideanSpace ℝ (Fin 3)) : Prop := u ≠ 0 ∧ minkowskiInner u u < 0

/-- Definitional unfolding of `IsTimelike`. -/
theorem isTimelike_def (u : EuclideanSpace ℝ (Fin 3)) :
    IsTimelike u = (u ≠ 0 ∧ minkowskiInner u u < 0) := rfl

/-- Equivalence unfolding `IsTimelike`. -/
@[simp, grind =] theorem isTimelike_iff {u : EuclideanSpace ℝ (Fin 3)} :
    IsTimelike u ↔ u ≠ 0 ∧ minkowskiInner u u < 0 := Iff.rfl

/-- A vector `u ∈ ℝ^3_1` is *lightlike* if `u ≠ 0` and `minkowskiInner u u = 0`. -/
def IsLightlike (u : EuclideanSpace ℝ (Fin 3)) : Prop := u ≠ 0 ∧ minkowskiInner u u = 0

/-- Definitional unfolding of `IsLightlike`. -/
theorem isLightlike_def (u : EuclideanSpace ℝ (Fin 3)) :
    IsLightlike u = (u ≠ 0 ∧ minkowskiInner u u = 0) := rfl

/-- Equivalence unfolding `IsLightlike`. -/
@[simp, grind =] theorem isLightlike_iff {u : EuclideanSpace ℝ (Fin 3)} :
    IsLightlike u ↔ u ≠ 0 ∧ minkowskiInner u u = 0 := Iff.rfl

/-- Bridge from `IsSpacelike` to `TauCeti.Manifold.IsSpacelikeVec`. -/
theorem isSpacelike_iff_isSpacelikeVec (u : EuclideanSpace ℝ (Fin 3)) :
    IsSpacelike u ↔ TauCeti.Manifold.IsSpacelikeVec minkowskiBilin u := by
  rw [isSpacelike_iff, TauCeti.Manifold.isSpacelikeVec_iff, ← minkowskiInner_eq_minkowskiBilin]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; simp at h

/-- Bridge from `IsTimelike` to `TauCeti.Manifold.IsTimelikeVec`. -/
theorem isTimelike_iff_isTimelikeVec (u : EuclideanSpace ℝ (Fin 3)) :
    IsTimelike u ↔ TauCeti.Manifold.IsTimelikeVec minkowskiBilin u := by
  rw [isTimelike_iff, TauCeti.Manifold.isTimelikeVec_iff, ← minkowskiInner_eq_minkowskiBilin]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; simp at h

/-- Bridge from `IsLightlike` to `TauCeti.Manifold.IsNullVec`. -/
theorem isLightlike_iff_isNullVec (u : EuclideanSpace ℝ (Fin 3)) :
    IsLightlike u ↔ u ≠ 0 ∧ TauCeti.Manifold.IsNullVec minkowskiBilin u := by
  rw [isLightlike_iff, TauCeti.Manifold.isNullVec_iff, ← minkowskiInner_eq_minkowskiBilin]

/-- Causal trichotomy for nonzero vectors in $\mathbb{R}^3_1$. -/
theorem isSpacelike_or_isTimelike_or_isLightlike {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    IsSpacelike u ∨ IsTimelike u ∨ IsLightlike u := by
  rcases lt_trichotomy (minkowskiInner u u) 0 with h | h | h
  · exact Or.inr (Or.inl ⟨hu, h⟩)
  · exact Or.inr (Or.inr ⟨hu, h⟩)
  · exact Or.inl ⟨hu, h⟩

end Minkowski3NormAndCausal

section MinkowskiCross

/-- Minkowski cross product on `EuclideanSpace ℝ (Fin 3)`, normalized so that
`minkowskiInner (minkowskiCross u v) w` equals
`Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w]`. -/
def minkowskiCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (-PseudoEuclidean.signedCross3 minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v))

/-- Definitional unfolding of `minkowskiCross`. -/
theorem minkowskiCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u v =
      WithLp.toLp 2
        (-PseudoEuclidean.signedCross3 minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v)) := rfl

/-- Coordinate `0` of `minkowskiCross u v`. -/
@[simp, grind =] theorem minkowskiCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u v 0 = u 1 * v 2 - u 2 * v 1 := by
  change (-PseudoEuclidean.signedCross3 minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v)) 0 = _
  rw [Pi.neg_apply, PseudoEuclidean.signedCross3_apply_zero]
  simp only [minkowski3Sign_zero]; ring

/-- Coordinate `1` of `minkowskiCross u v`. -/
@[simp, grind =] theorem minkowskiCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u v 1 = u 2 * v 0 - u 0 * v 2 := by
  change (-PseudoEuclidean.signedCross3 minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v)) 1 = _
  rw [Pi.neg_apply, PseudoEuclidean.signedCross3_apply_one]
  simp only [minkowski3Sign_one]; ring

/-- Coordinate `2` of `minkowskiCross u v`. -/
@[simp, grind =] theorem minkowskiCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u v 2 = -(u 0 * v 1 - u 1 * v 0) := by
  change (-PseudoEuclidean.signedCross3 minkowski3Sign (WithLp.ofLp u) (WithLp.ofLp v)) 2 = _
  rw [Pi.neg_apply, PseudoEuclidean.signedCross3_apply_two]
  simp only [minkowski3Sign_two]; ring

/-- Antisymmetry `minkowskiCross u v = -minkowskiCross v u`. -/
theorem minkowskiCross_antisymm (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u v = -minkowskiCross v u := by
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.neg_apply,
    minkowskiCross_apply_zero, minkowskiCross_apply_one, minkowskiCross_apply_two] <;> ring

/-- Alternating vanishing `minkowskiCross u u = 0`. -/
@[simp, grind =] theorem minkowskiCross_self (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u u = 0 := by
  rw [minkowskiCross_def, PseudoEuclidean.signedCross3_self, neg_zero]; rfl

/-- Left zero vanishing of `minkowskiCross`. -/
@[simp, grind =] theorem minkowskiCross_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross 0 v = 0 := by
  rw [minkowskiCross_def, WithLp.ofLp_zero, PseudoEuclidean.signedCross3_zero_left, neg_zero]; rfl

/-- Right zero vanishing of `minkowskiCross`. -/
@[simp, grind =] theorem minkowskiCross_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u 0 = 0 := by
  rw [minkowskiCross_def, WithLp.ofLp_zero, PseudoEuclidean.signedCross3_zero_right, neg_zero]; rfl

/-- Left additivity of `minkowskiCross`. -/
theorem minkowskiCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross (u₁ + u₂) v = minkowskiCross u₁ v + minkowskiCross u₂ v := by
  rw [minkowskiCross_def, minkowskiCross_def, minkowskiCross_def, WithLp.ofLp_add,
    PseudoEuclidean.signedCross3_add_left, neg_add]; rfl

/-- Right additivity of `minkowskiCross`. -/
theorem minkowskiCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u (v₁ + v₂) = minkowskiCross u v₁ + minkowskiCross u v₂ := by
  rw [minkowskiCross_def, minkowskiCross_def, minkowskiCross_def, WithLp.ofLp_add,
    PseudoEuclidean.signedCross3_add_right, neg_add]; rfl

/-- Left scalar homogeneity of `minkowskiCross`. -/
theorem minkowskiCross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross (c • u) v = c • minkowskiCross u v := by
  rw [minkowskiCross_def, minkowskiCross_def, WithLp.ofLp_smul,
    PseudoEuclidean.signedCross3_smul_left, ← smul_neg]; rfl

/-- Right scalar homogeneity of `minkowskiCross`. -/
theorem minkowskiCross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u (c • v) = c • minkowskiCross u v := by
  rw [minkowskiCross_def, minkowskiCross_def, WithLp.ofLp_smul,
    PseudoEuclidean.signedCross3_smul_right, ← smul_neg]; rfl

/-- Left negation compatibility of `minkowskiCross`. -/
theorem minkowskiCross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross (-u) v = -minkowskiCross u v := by
  simpa using minkowskiCross_smul_left (-1) u v

/-- Right negation compatibility of `minkowskiCross`. -/
theorem minkowskiCross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCross u (-v) = -minkowskiCross u v := by
  simpa using minkowskiCross_smul_right (-1) u v

/-- Continuous bilinear map realizing `minkowskiCross`. -/
noncomputable def minkowskiCrossBilinCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let raw : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.mk₂ ℝ minkowskiCross minkowskiCross_add_left minkowskiCross_smul_left
      minkowskiCross_add_right minkowskiCross_smul_right
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (raw u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', map_add]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
          map_smul, RingHom.id_apply] }

/-- Evaluation formula `minkowskiCrossBilinCLM u v = minkowskiCross u v`. -/
@[simp, grind =] theorem minkowskiCrossBilinCLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiCrossBilinCLM u v = minkowskiCross u v := rfl

/-- Mixed triple product determinant identity:
`minkowskiInner (minkowskiCross u v) w` equals
`Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w]`. -/
theorem minkowskiInner_minkowskiCross (u v w : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (minkowskiCross u v) w =
      Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w] := by
  rw [minkowskiInner_def, minkowskiCross_def, WithLp.ofLp_toLp,
    PseudoEuclidean.signedInner_neg_left, ← PseudoEuclidean.signedMixed3_def,
    PseudoEuclidean.signedMixed3_eq_neg_det isCausalSignVec_minkowski3Sign, neg_neg]

/-- Left orthogonality `minkowskiInner (minkowskiCross u v) u = 0`. -/
theorem minkowskiInner_minkowskiCross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (minkowskiCross u v) u = 0 := by
  rw [minkowskiInner_def, minkowskiCross_def, WithLp.ofLp_toLp,
    PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_left isCausalSignVec_minkowski3Sign, neg_zero]

/-- Right orthogonality `minkowskiInner (minkowskiCross u v) v = 0`. -/
theorem minkowskiInner_minkowskiCross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (minkowskiCross u v) v = 0 := by
  rw [minkowskiInner_def, minkowskiCross_def, WithLp.ofLp_toLp,
    PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_right isCausalSignVec_minkowski3Sign, neg_zero]

/-- Minkowski Lagrange identity:
`minkowskiInner (minkowskiCross u v) (minkowskiCross u v) =
  minkowskiInner u v ^ 2 - minkowskiInner u u * minkowskiInner v v`. -/
theorem minkowskiInner_minkowskiCross_self (u v : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (minkowskiCross u v) (minkowskiCross u v) =
      minkowskiInner u v ^ 2 - minkowskiInner u u * minkowskiInner v v := by
  rw [minkowskiInner_def, minkowskiCross_def, WithLp.ofLp_toLp,
    PseudoEuclidean.signedInner_neg_left, PseudoEuclidean.signedInner_neg_right, neg_neg,
    PseudoEuclidean.signedInner_signedCross3_self isCausalSignVec_minkowski3Sign]
  have hprod : minkowski3Sign 0 * minkowski3Sign 1 * minkowski3Sign 2 = -1 := by norm_num
  rw [hprod, ← minkowskiInner_def, ← minkowskiInner_def, ← minkowskiInner_def]
  ring

/-- Bridge between the Minkowski cross product and the Euclidean cross product `⨯₃`:
`minkowskiInner (minkowskiCross u v) w = ⟪WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v), w⟫_ℝ`. -/
theorem minkowskiInner_minkowskiCross_eq_inner_crossProduct
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    minkowskiInner (minkowskiCross u v) w =
      ⟪WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v), w⟫_ℝ := by
  rw [minkowskiInner_minkowskiCross, real_inner_comm, PiLp.inner_apply]
  have hdot :
      ∑ i : Fin 3, ⟪w i, (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) i⟫_ℝ =
        WithLp.ofLp w ⬝ᵥ (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
    simp [dotProduct, mul_comm]
  rw [hdot, triple_product_permutation, triple_product_eq_det]

end MinkowskiCross

/-! ### 2. Quadrics and Open Regions in `ℝ^3_1` -/

section QuadricsAndRegions

/-- Light cone `LC = {p ∈ ℝ^3_1 | minkowskiInner p p = 0}`. -/
def lightCone : Set (EuclideanSpace ℝ (Fin 3)) := {p | minkowskiInner p p = 0}

/-- Definitional unfolding of `lightCone`. -/
theorem lightCone_def : lightCone = {p | minkowskiInner p p = 0} := rfl

/-- Membership characterization for `lightCone`. -/
@[simp, grind =] theorem mem_lightCone_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ lightCone ↔ minkowskiInner p p = 0 := Iff.rfl

/-- The light cone is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_lightCone : IsClosed lightCone :=
  isClosed_eq continuous_minkowskiInner_self continuous_const

/-- The origin belongs to the light cone. -/
theorem zero_mem_lightCone : (0 : EuclideanSpace ℝ (Fin 3)) ∈ lightCone := by simp

/-- The light cone is stable under scalar multiplication. -/
theorem smul_mem_lightCone {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ lightCone) (c : ℝ) :
    c • p ∈ lightCone := by
  rw [mem_lightCone_iff, minkowskiInner_smul_left, minkowskiInner_smul_right,
    mem_lightCone_iff.mp hp, mul_zero, mul_zero]

/-- de Sitter sphere `𝕊²₁ = {q ∈ ℝ^3_1 | minkowskiInner q q = 1}`. -/
def deSitterSphere : Set (EuclideanSpace ℝ (Fin 3)) := {q | minkowskiInner q q = 1}

/-- Definitional unfolding of `deSitterSphere`. -/
theorem deSitterSphere_def : deSitterSphere = {q | minkowskiInner q q = 1} := rfl

/-- Membership characterization for `deSitterSphere`. -/
@[simp, grind =] theorem mem_deSitterSphere_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ deSitterSphere ↔ minkowskiInner q q = 1 := Iff.rfl

/-- The de Sitter sphere is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_deSitterSphere : IsClosed deSitterSphere :=
  isClosed_eq continuous_minkowskiInner_self continuous_const

/-- Bridge identifying `deSitterSphere` with `PseudoEuclidean.pseudoSphere minkowski3Sign 0 1`. -/
theorem mem_deSitterSphere_iff_mem_pseudoSphere (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ deSitterSphere ↔ WithLp.ofLp q ∈ PseudoEuclidean.pseudoSphere minkowski3Sign 0 1 := by
  rw [mem_deSitterSphere_iff, PseudoEuclidean.mem_pseudoSphere_iff, sub_zero, one_pow,
    minkowskiInner_def]

/-- Hyperbolic plane `ℍ² = {q ∈ ℝ^3_1 | minkowskiInner q q = -1}`. -/
def hyperbolicPlane : Set (EuclideanSpace ℝ (Fin 3)) := {q | minkowskiInner q q = -1}

/-- Definitional unfolding of `hyperbolicPlane`. -/
theorem hyperbolicPlane_def : hyperbolicPlane = {q | minkowskiInner q q = -1} := rfl

/-- Membership characterization for `hyperbolicPlane`. -/
@[simp, grind =] theorem mem_hyperbolicPlane_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ hyperbolicPlane ↔ minkowskiInner q q = -1 := Iff.rfl

/-- The hyperbolic plane is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_hyperbolicPlane : IsClosed hyperbolicPlane :=
  isClosed_eq continuous_minkowskiInner_self continuous_const

/-- Bridge identifying `hyperbolicPlane` with
`PseudoEuclidean.pseudoHyperbolicSphere minkowski3Sign 0 1`. -/
theorem mem_hyperbolicPlane_iff_mem_pseudoHyperbolicSphere (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ hyperbolicPlane ↔
      WithLp.ofLp q ∈ PseudoEuclidean.pseudoHyperbolicSphere minkowski3Sign 0 1 := by
  rw [mem_hyperbolicPlane_iff, PseudoEuclidean.mem_pseudoHyperbolicSphere_iff, sub_zero, one_pow,
    minkowskiInner_def]

/-- Region `R₁ = {p ∈ ℝ^3_1 | 0 < minkowskiInner p p}` of spacelike points. -/
def regionR1 : Set (EuclideanSpace ℝ (Fin 3)) := {p | 0 < minkowskiInner p p}

/-- Definitional unfolding of `regionR1`. -/
theorem regionR1_def : regionR1 = {p | 0 < minkowskiInner p p} := rfl

/-- Membership characterization for `regionR1`. -/
@[simp, grind =] theorem mem_regionR1_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ regionR1 ↔ 0 < minkowskiInner p p := Iff.rfl

/-- Future timelike region `R₂ = {p ∈ ℝ^3_1 | minkowskiInner p p < 0 ∧ 0 < p 2}`. -/
def regionR2 : Set (EuclideanSpace ℝ (Fin 3)) := {p | minkowskiInner p p < 0 ∧ 0 < p 2}

/-- Definitional unfolding of `regionR2`. -/
theorem regionR2_def : regionR2 = {p | minkowskiInner p p < 0 ∧ 0 < p 2} := rfl

/-- Membership characterization for `regionR2`. -/
@[simp, grind =] theorem mem_regionR2_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ regionR2 ↔ minkowskiInner p p < 0 ∧ 0 < p 2 := Iff.rfl

/-- Past timelike region `R₃ = {p ∈ ℝ^3_1 | minkowskiInner p p < 0 ∧ p 2 < 0}`. -/
def regionR3 : Set (EuclideanSpace ℝ (Fin 3)) := {p | minkowskiInner p p < 0 ∧ p 2 < 0}

/-- Definitional unfolding of `regionR3`. -/
theorem regionR3_def : regionR3 = {p | minkowskiInner p p < 0 ∧ p 2 < 0} := rfl

/-- Membership characterization for `regionR3`. -/
@[simp, grind =] theorem mem_regionR3_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ regionR3 ↔ minkowskiInner p p < 0 ∧ p 2 < 0 := Iff.rfl

/-- `regionR1` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_regionR1 : IsOpen regionR1 :=
  isOpen_lt continuous_const continuous_minkowskiInner_self

/-- `regionR2` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_regionR2 : IsOpen regionR2 :=
  (isOpen_lt continuous_minkowskiInner_self continuous_const).inter
    (isOpen_lt continuous_const (coordCLM 2).continuous)

/-- `regionR3` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_regionR3 : IsOpen regionR3 :=
  (isOpen_lt continuous_minkowskiInner_self continuous_const).inter
    (isOpen_lt (coordCLM 2).continuous continuous_const)

/-- `regionR1` and `regionR2` are disjoint. -/
theorem disjoint_regionR1_regionR2 : Disjoint regionR1 regionR2 :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    by linarith [mem_regionR1_iff.mp h1, (mem_regionR2_iff.mp h2).1]

/-- `regionR1` and `regionR3` are disjoint. -/
theorem disjoint_regionR1_regionR3 : Disjoint regionR1 regionR3 :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦
    by linarith [mem_regionR1_iff.mp h1, (mem_regionR3_iff.mp h3).1]

/-- `regionR2` and `regionR3` are disjoint. -/
theorem disjoint_regionR2_regionR3 : Disjoint regionR2 regionR3 :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦
    by linarith [(mem_regionR2_iff.mp h2).2, (mem_regionR3_iff.mp h3).2]

/-- The three regions `regionR1`, `regionR2`, `regionR3` are pairwise disjoint. -/
theorem pairwiseDisjoint_regions :
    Pairwise (Function.onFun Disjoint ![regionR1, regionR2, regionR3]) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact disjoint_regionR1_regionR2
    | exact disjoint_regionR1_regionR3
    | exact disjoint_regionR1_regionR2.symm
    | exact disjoint_regionR2_regionR3
    | exact disjoint_regionR1_regionR3.symm
    | exact disjoint_regionR2_regionR3.symm

/-- The regions `R₁`, `R₂`, `R₃` partition the complement of the light cone:
`regionR1 ∪ regionR2 ∪ regionR3 = lightConeᶜ`. -/
theorem regionR1_union_regionR2_union_regionR3 :
    regionR1 ∪ regionR2 ∪ regionR3 = lightConeᶜ := by
  ext p
  simp only [Set.mem_union, mem_regionR1_iff, mem_regionR2_iff, mem_regionR3_iff,
    Set.mem_compl_iff, mem_lightCone_iff]
  constructor
  · rintro ((h | ⟨h, _⟩) | ⟨h, _⟩) <;> linarith
  · intro hp
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · have hp2 : p 2 ≠ 0 := by
        intro h0
        rw [minkowskiInner_apply, h0] at hneg
        nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      rcases lt_or_gt_of_ne hp2 with hp2n | hp2p
      · exact Or.inr ⟨hneg, hp2n⟩
      · exact Or.inl (Or.inr ⟨hneg, hp2p⟩)
    · exact Or.inl (Or.inl hpos)

/-- The de Sitter sphere lies in `regionR1`. -/
theorem deSitterSphere_subset_regionR1 : deSitterSphere ⊆ regionR1 := fun _ hq ↦ by
  rw [mem_regionR1_iff, mem_deSitterSphere_iff.mp hq]; norm_num

/-- The hyperbolic plane lies in `regionR2 ∪ regionR3`. -/
theorem hyperbolicPlane_subset_regionR2_union_regionR3 :
    hyperbolicPlane ⊆ regionR2 ∪ regionR3 := fun p hp ↦ by
  have hneg : minkowskiInner p p < 0 := by rw [mem_hyperbolicPlane_iff.mp hp]; norm_num
  have hp2 : p 2 ≠ 0 := by
    intro h0
    rw [minkowskiInner_apply, h0] at hneg
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  rcases lt_or_gt_of_ne hp2 with h | h
  · exact Or.inr ⟨hneg, h⟩
  · exact Or.inl ⟨hneg, h⟩

end QuadricsAndRegions

end Papers.arxiv_2211_10323
