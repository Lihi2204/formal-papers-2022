module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.MultipleComposition
public import Papers.arxiv_2207_11141.CubeDiffeos
public import Papers.arxiv_2207_11141.CurveInterpolation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Shape Optimization Losses, Surface Interpolation, and End-to-End Deep Network `C^k` Bounds

Final integration module for `arXiv:2207.11141v2`, proving under standard Lean axioms:

* **Antipodal SRVT non-convexity (`main.tex`, §2.2, lines 322–323)**: spatial reflection
  `CurveImmersion.neg` reverses `srvt` (`srvt c.neg = -srvt c`), and no convex subset of
  `Set.range srvt` can contain an antipodal pair `srvt c` and `-srvt c`.
* **Discrete MSE optimization objectives (`main.tex`, §5.1 eq. (5.2), §5.2 eq. (5.7))**: finite
  collocation losses `curveDiscreteLoss` and `surfaceDiscreteLoss`, nonnegativity, exact zero-loss
  equivalence for `0 < K`, invariance at reparametrizations, and specializations to deep projected
  residual networks `curveDeepProjectedDiffPlus` and `surfaceDeepProjectedDiffPlus`.
* **Convex surface shape interpolation (`main.tex`, §5.3 eq. (5.13))**: direct and reparametrized
  interpolation `surfaceLinearInterp` and `surfaceReparamLinearInterp` with `paraboloidSurface`
  non-vacuity.
* **End-to-end deep neural-network `C^k` bounds (§4 Prop. 4.1, Remark 4.4, Remark 4.5)**: direct
  identifications of `kappa` on `curveDeepProjectedDiffPlus` and `surfaceDeepProjectedDiffeo` with
  `compPerturbFin`, delivering quantitative `M_k` bounds and unconditional `C^0` / `C^1` chains.
* **Appendix B practical `C^k` estimator & `CurveDiffPlus` witness**: finite-grid derivative lower
  bound (`main.tex`, Appendix B, eq. (B.2)) and lifted `CurveDiffPlus` realization of
  `twoLayerCurveWitness`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`):
  * §2.2 lines 322–323.
  * §4 Prop. 4.1, Remarks 4.4–4.5.
  * §5.1 eq. (5.2) (, lines 985–988); §5.2 eq. (5.7)
    (, lines 1021–1025); §5.3 eq. (5.13)
    (, lines 1075–1084).
  * Appendix B (, eq. (B.2)
    , lines 1385–1391 and 1407–1417).

## Formalization notes

None.
-/

public noncomputable section

open Combinatorics Filter Function LocallyConvex LocallyConvex.CompactContDiffMap
open LocallyConvex.CompactDiffeomorph Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

/-! ### 1. Antipodal SRVT Non-Convexity (`main.tex`, §2.2, lines 322–323) -/

section AntipodalSrvt

variable {d : ℕ}

/-- Spatial reflection `-c` of a smooth curve immersion `c : CurveImmersion d`. -/
def CurveImmersion.neg (c : CurveImmersion d) : CurveImmersion d where
  toCompactContDiffMap := -c.toCompactContDiffMap
  deriv_ne_zero t ht := by
    have hEq : EqOn (-c.toCompactContDiffMap).extend (-c.extend) unitIntervalSet :=
      fun z _ ↦ by
        rw [CompactContDiffMap.extend_neg, c.extend_def]
    have hd : HasDerivWithinAt (-c.toCompactContDiffMap).extend
        (-derivWithin c.extend unitIntervalSet t) unitIntervalSet t :=
      ((c.hasDerivWithinAt_extend ht).neg).congr hEq (hEq ht)
    rw [hd.derivWithin (uniqueDiffOn_unitIntervalSet t ht)]
    exact neg_ne_zero.mpr (c.extend_deriv_ne_zero ht)

@[simp, grind =]
theorem CurveImmersion.neg_apply (c : CurveImmersion d) (t : unitIntervalSet) :
    c.neg t = -c t := by rfl

/-- Velocity vector of `c.neg`: `(c.neg)'(t) = -c'(t)`. -/
theorem CurveImmersion.derivAt_neg (c : CurveImmersion d) (t : unitIntervalSet) :
    c.neg.derivAt t = -c.derivAt t := by
  have hEq : EqOn (-c.toCompactContDiffMap).extend (-c.extend) unitIntervalSet :=
    fun z _ ↦ by
      rw [CompactContDiffMap.extend_neg, c.extend_def]
  have hd : HasDerivWithinAt (-c.toCompactContDiffMap).extend
      (-derivWithin c.extend unitIntervalSet t.1) unitIntervalSet t.1 :=
    ((c.hasDerivWithinAt_extend t.2).neg).congr hEq (hEq t.2)
  rw [CurveImmersion.derivAt_def, CurveImmersion.extend_def,
    show c.neg.toCompactContDiffMap = -c.toCompactContDiffMap from rfl,
    hd.derivWithin (uniqueDiffOn_unitIntervalSet t.1 t.2),
    c.derivAt_def]

/-- The SRVT reverses sign under spatial reflection: `R(-c) = -R(c)`. -/
@[simp, grind =]
theorem srvt_neg (c : CurveImmersion d) : srvt c.neg = -srvt c := by
  apply CompactContDiffMap.ext; intro t
  change srvt c.neg t = -(srvt c t)
  rw [srvt_apply, srvt_apply, c.derivAt_neg t, norm_neg, smul_neg]

/-- Midpoint between `srvt c` and `-srvt c` vanishes identically. -/
theorem srvt_antipodal_midpoint_eq_zero (c : CurveImmersion d) :
    (1 / 2 : ℝ) • srvt c + (1 / 2 : ℝ) • (-srvt c) = 0 := by
  rw [smul_neg, add_neg_cancel]

/-- No smooth curve immersion has SRVT equal to the antipodal midpoint `(q₁ + (-q₁)) / 2`. -/
theorem not_exists_curveImmersion_srvt_midpoint (c : CurveImmersion d) :
    ¬ ∃ c₀ : CurveImmersion d, srvt c₀ = (1 / 2 : ℝ) • srvt c + (1 / 2 : ℝ) • (-srvt c) := by
  rintro ⟨c₀, hc₀⟩
  rw [srvt_antipodal_midpoint_eq_zero] at hc₀
  exact srvt_map_ne_zero c₀ hc₀

/-- No convex subset of `Set.range srvt` can contain an antipodal pair `srvt c` and `-srvt c`
(`main.tex`, §2.2, lines 322–323). -/
theorem not_convex_of_antipodal_srvt
    {S : Set (CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))}
    (hS : S ⊆ Set.range (srvt (d := d))) (c : CurveImmersion d)
    (hc : srvt c ∈ S) (hcneg : -srvt c ∈ S) : ¬ Convex ℝ S := by
  intro hconv
  have hmid : (1 / 2 : ℝ) • srvt c + (1 / 2 : ℝ) • (-srvt c) ∈ S :=
    hconv hc hcneg (by norm_num) (by norm_num) (by norm_num)
  exact not_exists_curveImmersion_srvt_midpoint c (hS hmid)

/-- Concrete non-convexity witness in `ℝ²`: both `srvt lissajousCurve` and
`-srvt lissajousCurve = srvt lissajousCurve.neg` lie in `Set.range srvt`, so `Set.range srvt` is
not convex (`main.tex`, §2.2, lines 322–323). -/
theorem lissajousCurve_srvt_neg_nonconvex :
    srvt lissajousCurve ∈ Set.range (srvt (d := 2)) ∧
      -srvt lissajousCurve ∈ Set.range (srvt (d := 2)) ∧
      ¬ Convex ℝ (Set.range (srvt (d := 2))) :=
  ⟨⟨lissajousCurve, rfl⟩, ⟨lissajousCurve.neg, srvt_neg lissajousCurve⟩,
    not_convex_of_antipodal_srvt Subset.rfl lissajousCurve ⟨lissajousCurve, rfl⟩
      ⟨lissajousCurve.neg, srvt_neg lissajousCurve⟩⟩

end AntipodalSrvt

/-! ### 2. Discrete Curve and Surface MSE Loss Functionals (`main.tex` §§5.1–5.2) -/

section DiscreteLosses

/-- Derivative of the identity diffeomorphism `1 : CurveDiffPlus` is identically `1`. -/
@[simp, grind =]
theorem CurveDiffPlus.derivAt_one (t : unitIntervalSet) : (1 : CurveDiffPlus).derivAt t = 1 := by
  rw [CurveDiffPlus.derivAt_def]
  have hEq : EqOn (1 : CurveDiffPlus).extend id unitIntervalSet :=
    fun z hz ↦ by rw [(1 : CurveDiffPlus).extend_of_mem hz, CurveDiffPlus.one_apply, id_eq]
  rw [derivWithin_congr hEq (hEq t.2), derivWithin_id t.1 unitIntervalSet
    (uniqueDiffOn_unitIntervalSet t.1 t.2)]

/-- Jacobian determinant of the identity diffeomorphism `1 : SurfaceDiffPlus` is identically `1`.
-/
@[simp, grind =]
theorem SurfaceDiffPlus.jacDet_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    jacDet (1 : SurfaceDiffPlus).extend x = 1 := by
  have hEq : EqOn (1 : SurfaceDiffPlus).extend id unitSquareSet :=
    fun z hz ↦ by rw [(1 : SurfaceDiffPlus).extend_of_mem hz, SurfaceDiffPlus.one_eval, id_eq]
  rw [jacDet_def, ((hasFDerivWithinAt_id (𝕜 := ℝ) x unitSquareSet).congr hEq (hEq hx)).fderivWithin
    (uniqueDiffOn_unitSquareSet x hx), ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
    LinearMap.det_id]

/-- Equidistant sample grid `X = {i / N | i = 0, ..., N}` on `[0, 1]` for `0 < N`
(`main.tex`, Appendix B, line 1391). -/
def unitIntervalGrid (N : ℕ) (hN : 0 < N) (i : Fin (N + 1)) : unitIntervalSet :=
  ⟨(i.1 : ℝ) / (N : ℝ), mem_unitIntervalSet_iff.mpr
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp i.2)
      (Nat.cast_nonneg N)⟩⟩

@[simp, grind =]
theorem unitIntervalGrid_apply (N : ℕ) (hN : 0 < N) (i : Fin (N + 1)) :
    (unitIntervalGrid N hN i : ℝ) = (i.1 : ℝ) / (N : ℝ) := by rfl

/-- Discrete curve MSE registration loss (`main.tex`, §5.1, eq. (5.2)
, lines 985–988):
`E(φ; X) = (1 / K) ∑ k, ‖q₁(x_k) - √(φ'(x_k)) q₂(φ(x_k))‖²`. -/
def curveDiscreteLoss {d K : ℕ}
    (q₁ q₂ : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (X : Fin K → unitIntervalSet) (φ : CurveDiffPlus) : ℝ :=
  (1 / (K : ℝ)) *
    ∑ k : Fin K, ‖q₁ (X k) - Real.sqrt (φ.derivAt (X k)) • q₂ (φ.eval (X k))‖ ^ 2

theorem curveDiscreteLoss_def {d K : ℕ}
    (q₁ q₂ : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (X : Fin K → unitIntervalSet) (φ : CurveDiffPlus) :
    curveDiscreteLoss q₁ q₂ X φ = (1 / (K : ℝ)) *
      ∑ k : Fin K, ‖q₁ (X k) - Real.sqrt (φ.derivAt (X k)) • q₂ (φ.eval (X k))‖ ^ 2 := by rfl

/-- Nonnegativity of `curveDiscreteLoss`. -/
theorem curveDiscreteLoss_nonneg {d K : ℕ}
    (q₁ q₂ : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (X : Fin K → unitIntervalSet) (φ : CurveDiffPlus) :
    0 ≤ curveDiscreteLoss q₁ q₂ X φ := by
  rw [curveDiscreteLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-loss characterization for `curveDiscreteLoss` when `0 < K`. -/
theorem curveDiscreteLoss_eq_zero_iff {d K : ℕ} (hK : 0 < K)
    (q₁ q₂ : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (X : Fin K → unitIntervalSet) (φ : CurveDiffPlus) :
    curveDiscreteLoss q₁ q₂ X φ = 0 ↔
      ∀ k : Fin K, q₁ (X k) = Real.sqrt (φ.derivAt (X k)) • q₂ (φ.eval (X k)) := by
  have hinv : (0 : ℝ) < 1 / (K : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hK)
  rw [curveDiscreteLoss_def, mul_eq_zero, or_iff_right hinv.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Identity-diffeomorphism discrete curve loss `curveDiscreteLoss q q X 1 = 0`. -/
@[simp, grind =]
theorem curveDiscreteLoss_self_one {d K : ℕ}
    (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (X : Fin K → unitIntervalSet) :
    curveDiscreteLoss q q X 1 = 0 := by
  rw [curveDiscreteLoss_def]
  simp only [CurveDiffPlus.derivAt_one, Real.sqrt_one, one_smul, CurveDiffPlus.one_eval,
    sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero]

/-- Exact vanishing of `curveDiscreteLoss` on reparametrized SRVT maps `srvt (c.reparam φ)` and
`srvt c` at `φ`. -/
@[simp, grind =]
theorem curveDiscreteLoss_srvt_reparam {d K : ℕ} (c : CurveImmersion d)
    (X : Fin K → unitIntervalSet) (φ : CurveDiffPlus) :
    curveDiscreteLoss (srvt (c.reparam φ)) (srvt c) X φ = 0 := by
  rw [curveDiscreteLoss_def]
  simp only [srvt_reparam, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero]

/-- Exact vanishing of `curveDiscreteLoss` on reparametrized curve `Q`-transforms
`curveQTransform (c.reparam φ)` and `curveQTransform c` at `φ`. -/
@[simp, grind =]
theorem curveDiscreteLoss_curveQTransform_reparam {d K : ℕ} (c : CurveImmersion d)
    (X : Fin K → unitIntervalSet) (φ : CurveDiffPlus) :
    curveDiscreteLoss (curveQTransform (c.reparam φ)) (curveQTransform c) X φ = 0 := by
  rw [curveDiscreteLoss_def]
  simp only [curveQTransform_reparam, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

/-- Exact vanishing of `curveDiscreteLoss` for `curveDeepProjectedDiffPlus` on matched SRVT pairs.
-/
theorem curveDiscreteLoss_srvt_reparam_deepProjected {d K L M : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (W : Fin L → Fin M → ℝ) (c : CurveImmersion d)
    (X : Fin K → unitIntervalSet) :
    curveDiscreteLoss (srvt (c.reparam (curveDeepProjectedDiffPlus hε hε1 W))) (srvt c) X
      (curveDeepProjectedDiffPlus hε hε1 W) = 0 :=
  curveDiscreteLoss_srvt_reparam c X _

/-- Concrete zero-loss witness for `lissajousCurve` and `section51CurveDiff` on `unitIntervalGrid`.
-/
theorem curveDiscreteLoss_srvt_lissajous_section51 (N : ℕ) (hN : 0 < N) :
    curveDiscreteLoss (srvt (lissajousCurve.reparam section51CurveDiff)) (srvt lissajousCurve)
      (unitIntervalGrid N hN) section51CurveDiff = 0 :=
  curveDiscreteLoss_srvt_reparam lissajousCurve (unitIntervalGrid N hN) section51CurveDiff

/-- Discrete surface MSE registration loss (`main.tex`, §5.2, eq. (5.7)
, lines 1021–1025):
`E(φ; X) = (1 / K²) ∑ i, ∑ j, ‖q₁(x_{i,j}) - √(J_φ(x_{i,j})) q₂(φ(x_{i,j}))‖²`. -/
def surfaceDiscreteLoss {K : ℕ}
    (q₁ q₂ : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)))
    (X : Fin K → Fin K → unitSquareSet) (φ : SurfaceDiffPlus) : ℝ :=
  (1 / ((K : ℝ) ^ 2)) * ∑ i : Fin K, ∑ j : Fin K,
    ‖q₁ (X i j) - Real.sqrt (jacDet φ.extend (X i j).1) • q₂ (φ.eval (X i j))‖ ^ 2

theorem surfaceDiscreteLoss_def {K : ℕ}
    (q₁ q₂ : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)))
    (X : Fin K → Fin K → unitSquareSet) (φ : SurfaceDiffPlus) :
    surfaceDiscreteLoss q₁ q₂ X φ = (1 / ((K : ℝ) ^ 2)) * ∑ i : Fin K, ∑ j : Fin K,
      ‖q₁ (X i j) - Real.sqrt (jacDet φ.extend (X i j).1) • q₂ (φ.eval (X i j))‖ ^ 2 := by
  rfl

/-- Nonnegativity of `surfaceDiscreteLoss`. -/
theorem surfaceDiscreteLoss_nonneg {K : ℕ}
    (q₁ q₂ : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)))
    (X : Fin K → Fin K → unitSquareSet) (φ : SurfaceDiffPlus) :
    0 ≤ surfaceDiscreteLoss q₁ q₂ X φ := by
  rw [surfaceDiscreteLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-loss characterization for `surfaceDiscreteLoss` when `0 < K`. -/
theorem surfaceDiscreteLoss_eq_zero_iff {K : ℕ} (hK : 0 < K)
    (q₁ q₂ : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)))
    (X : Fin K → Fin K → unitSquareSet) (φ : SurfaceDiffPlus) :
    surfaceDiscreteLoss q₁ q₂ X φ = 0 ↔
      ∀ i j : Fin K,
        q₁ (X i j) = Real.sqrt (jacDet φ.extend (X i j).1) • q₂ (φ.eval (X i j)) := by
  have hinv : (0 : ℝ) < 1 / ((K : ℝ) ^ 2) := one_div_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hK))
  rw [surfaceDiscreteLoss_def, mul_eq_zero, or_iff_right hinv.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Identity-diffeomorphism discrete surface loss `surfaceDiscreteLoss q q X 1 = 0`. -/
@[simp, grind =]
theorem surfaceDiscreteLoss_self_one {K : ℕ}
    (q : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)))
    (X : Fin K → Fin K → unitSquareSet) :
    surfaceDiscreteLoss q q X 1 = 0 := by
  rw [surfaceDiscreteLoss_def]
  suffices h : ∀ i j : Fin K,
      ‖q (X i j) - Real.sqrt (jacDet (1 : SurfaceDiffPlus).extend (X i j).1) •
        q ((1 : SurfaceDiffPlus).eval (X i j))‖ ^ 2 = 0 by
    simp only [h, Finset.sum_const_zero, mul_zero]
  intro i j
  rw [SurfaceDiffPlus.jacDet_one (X i j).2, SurfaceDiffPlus.one_eval, Real.sqrt_one, one_smul,
    sub_self, norm_zero, sq, mul_zero]

/-- Exact vanishing of `surfaceDiscreteLoss` on reparametrized SRNF maps `srnf (f.reparam φ)` and
`srnf f` at `φ`. -/
@[simp, grind =]
theorem surfaceDiscreteLoss_srnf_reparam {K : ℕ} (f : SurfaceImmersion)
    (X : Fin K → Fin K → unitSquareSet) (φ : SurfaceDiffPlus) :
    surfaceDiscreteLoss (srnf (f.reparam φ)) (srnf f) X φ = 0 := by
  rw [surfaceDiscreteLoss_def]
  simp only [srnf_reparam, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, mul_zero]

/-- Exact vanishing of `surfaceDiscreteLoss` on reparametrized surface `Q`-transforms
`surfaceQTransform (f.reparam φ)` and `surfaceQTransform f` at `φ`. -/
@[simp, grind =]
theorem surfaceDiscreteLoss_surfaceQTransform_reparam {K : ℕ} (f : SurfaceImmersion)
    (X : Fin K → Fin K → unitSquareSet) (φ : SurfaceDiffPlus) :
    surfaceDiscreteLoss (surfaceQTransform (f.reparam φ)) (surfaceQTransform f) X φ = 0 := by
  rw [surfaceDiscreteLoss_def]
  simp only [surfaceQTransform_reparam, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

/-- Exact vanishing of `surfaceDiscreteLoss` for `surfaceDeepProjectedDiffPlus` on matched SRNF
pairs. -/
theorem surfaceDiscreteLoss_srnf_reparam_deepProjected {K L : ℕ} (N : ℕ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ)
    (f : SurfaceImmersion) (X : Fin K → Fin K → unitSquareSet) :
    surfaceDiscreteLoss (srnf (f.reparam (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W))) (srnf f) X
      (surfaceDeepProjectedDiffPlus N hε₀ hε₁ W) = 0 :=
  surfaceDiscreteLoss_srnf_reparam f X _

/-- Concrete zero-loss witness on `paraboloidSurface` reparametrized by `eta11LayerDiffPlus`. -/
theorem surfaceDiscreteLoss_srnf_paraboloid_eta11 {K : ℕ}
    (X : Fin K → Fin K → unitSquareSet) :
    surfaceDiscreteLoss (srnf (paraboloidSurface.reparam eta11LayerDiffPlus))
      (srnf paraboloidSurface) X eta11LayerDiffPlus = 0 :=
  surfaceDiscreteLoss_srnf_reparam paraboloidSurface X eta11LayerDiffPlus

end DiscreteLosses

/-! ### 3. Direct and Reparametrized Convex Surface Interpolation (`main.tex`, §5.3 eq. (5.13)) -/

section SurfaceInterpolation

/-- Direct convex interpolation `γ(f₁, f₂, τ) = τ f₁ + (1 - τ) f₂` of smooth surfaces
(`main.tex`, §5.3, lines 1075–1079). -/
def surfaceLinearInterp (f₁ f₂ : SurfaceImmersion) (τ : ℝ) :
    CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) :=
  τ • f₁.toCompactContDiffMap + (1 - τ) • f₂.toCompactContDiffMap

theorem surfaceLinearInterp_def (f₁ f₂ : SurfaceImmersion) (τ : ℝ) :
    surfaceLinearInterp f₁ f₂ τ =
      τ • f₁.toCompactContDiffMap + (1 - τ) • f₂.toCompactContDiffMap := by rfl

@[simp, grind =]
theorem surfaceLinearInterp_apply (f₁ f₂ : SurfaceImmersion) (τ : ℝ) (x : unitSquareSet) :
    surfaceLinearInterp f₁ f₂ τ x = τ • f₁ x + (1 - τ) • f₂ x := by rfl

@[simp, grind =]
theorem surfaceLinearInterp_zero (f₁ f₂ : SurfaceImmersion) :
    surfaceLinearInterp f₁ f₂ 0 = f₂.toCompactContDiffMap := by
  apply CompactContDiffMap.ext; intro x
  simp only [surfaceLinearInterp_apply, zero_smul, sub_zero, one_smul, zero_add]; rfl

@[simp, grind =]
theorem surfaceLinearInterp_one (f₁ f₂ : SurfaceImmersion) :
    surfaceLinearInterp f₁ f₂ 1 = f₁.toCompactContDiffMap := by
  apply CompactContDiffMap.ext; intro x
  simp only [surfaceLinearInterp_apply, one_smul, sub_self, zero_smul, add_zero]; rfl

/-- Reparametrized convex surface interpolation `τ ↦ γ(f₁, f₂ ∘ φ, τ)`
(`main.tex`, §5.3, eq. (5.13) , lines 1080–1084). -/
def surfaceReparamLinearInterp (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) (τ : ℝ) :
    CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) :=
  surfaceLinearInterp f₁ (f₂.reparam φ) τ

theorem surfaceReparamLinearInterp_def (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus)
    (τ : ℝ) :
    surfaceReparamLinearInterp f₁ f₂ φ τ = surfaceLinearInterp f₁ (f₂.reparam φ) τ := by rfl

@[simp, grind =]
theorem surfaceReparamLinearInterp_apply (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus)
    (τ : ℝ) (x : unitSquareSet) :
    surfaceReparamLinearInterp f₁ f₂ φ τ x = τ • f₁ x + (1 - τ) • f₂ (φ.eval x) := by
  simp only [surfaceReparamLinearInterp_def, surfaceLinearInterp_apply,
    SurfaceImmersion.reparam_apply]

@[simp, grind =]
theorem surfaceReparamLinearInterp_zero (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceReparamLinearInterp f₁ f₂ φ 0 = (f₂.reparam φ).toCompactContDiffMap :=
  surfaceLinearInterp_zero f₁ (f₂.reparam φ)

@[simp, grind =]
theorem surfaceReparamLinearInterp_one (f₁ f₂ : SurfaceImmersion) (φ : SurfaceDiffPlus) :
    surfaceReparamLinearInterp f₁ f₂ φ 1 = f₁.toCompactContDiffMap :=
  surfaceLinearInterp_one f₁ (f₂.reparam φ)

/-- Non-vacuity witness on `paraboloidSurface` and `bumpSurfaceDiff`: direct interpolation at
`τ = 1/2` introduces parametrization drift (`≠ f₁`), whereas reparametrized interpolation with
`φ = bumpSurfaceDiff` collapses to the exact constant representation `f₁`. -/
theorem paraboloid_reparam_linearInterp_witness :
    let f₁ := paraboloidSurface.reparam bumpSurfaceDiff
    let f₂ := paraboloidSurface
    surfaceLinearInterp f₁ f₂ (1 / 2) ≠ f₁.toCompactContDiffMap ∧
      ∀ τ : ℝ, surfaceReparamLinearInterp f₁ f₂ bumpSurfaceDiff τ = f₁.toCompactContDiffMap := by
  intro f₁ f₂
  refine ⟨fun heq ↦ ?_, fun τ ↦ ?_⟩
  · have hne : ∃ x : unitSquareSet, bumpSurfaceDiff.eval x ≠ x := by
      by_contra h
      push Not at h
      apply bumpSurfaceDiff_ne_one
      apply SurfaceDiffPlus.ext; intro x
      rw [← SurfaceDiffPlus.eval_def, ← SurfaceDiffPlus.eval_def, SurfaceDiffPlus.one_eval]
      exact h x
    rcases hne with ⟨x, hx⟩
    have h0 : (1 / 2 : ℝ) * (f₁ x) 0 + (1 - 1 / 2 : ℝ) * (f₂ x) 0 = (f₁ x) 0 := by
      have hp := congrArg (fun g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) ↦
        g x 0) heq
      rw [surfaceLinearInterp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul] at hp
      exact hp
    have h1 : (1 / 2 : ℝ) * (f₁ x) 1 + (1 - 1 / 2 : ℝ) * (f₂ x) 1 = (f₁ x) 1 := by
      have hp := congrArg (fun g : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 3)) ↦
        g x 1) heq
      rw [surfaceLinearInterp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul] at hp
      exact hp
    have hf0 : (f₁ x) 0 = (f₂ x) 0 := by linarith
    have hf1 : (f₁ x) 1 = (f₂ x) 1 := by linarith
    have hpar0 : ∀ y : unitSquareSet, (paraboloidSurface y) 0 = y.1 0 :=
      fun y ↦ by rw [paraboloidSurface_apply]; rfl
    have hpar1 : ∀ y : unitSquareSet, (paraboloidSurface y) 1 = y.1 1 :=
      fun y ↦ by rw [paraboloidSurface_apply]; rfl
    have he0 : (bumpSurfaceDiff.eval x).1 0 = x.1 0 := by
      simpa only [f₁, f₂, SurfaceImmersion.reparam_apply, hpar0] using hf0
    have he1 : (bumpSurfaceDiff.eval x).1 1 = x.1 1 := by
      simpa only [f₁, f₂, SurfaceImmersion.reparam_apply, hpar1] using hf1
    apply hx; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
    · exact he0
    · exact he1
  · apply CompactContDiffMap.ext; intro x
    rw [surfaceReparamLinearInterp_apply]
    have hreparam : f₂ (bumpSurfaceDiff.eval x) = f₁ x :=
      (SurfaceImmersion.reparam_apply paraboloidSurface bumpSurfaceDiff x).symm
    rw [hreparam, ← add_smul, add_sub_cancel, one_smul]
    rfl

end SurfaceInterpolation

/-! ### 4. End-to-End Deep Neural-Network `C^k` Bounds (`main.tex` Prop. 4.1 & Remarks 4.4–4.5) -/

section DeepNetworkBounds

/-- Displacement `κ` of a single feasible 1D residual layer `curveResidualLayerDiffeo`. -/
theorem kappa_curveResidualLayerDiffeo {M : ℕ} {ε : ℝ} (hε : 0 < ε) {w : Fin M → ℝ}
    (hw : w ∈ curveFeasibleSet M ε) :
    kappa (curveResidualLayerDiffeo hε hw).1 = curveResidual w := by
  rw [← coe_boundaryGlobalChartCm]
  change (boundaryGlobalChart unitIntervalSet (curveResidualLayerDiffeo hε hw) :
    CompactSmoothMap unitIntervalSet ℝ) = _
  rw [boundaryGlobalChart_curveResidualLayerDiffeo, curveResidualBoundaryMap_def]

/-- Under `boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm`, the deep projected 1D curve
network `curveDeepProjectedDiffPlus` agrees with `curveDeepResidualDiffeo`. -/
theorem boundaryFixing_curveDeepProjectedDiffPlus_eq_deepResidual {L M : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (W : Fin L → Fin M → ℝ) :
    boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm (curveDeepProjectedDiffPlus hε hε1 W) =
      curveDeepResidualDiffeo hε (fun ℓ ↦ curveProject_mem_feasibleSet hε1 (W ℓ)) := by
  rw [curveDeepProjectedDiffPlus_eq_deepResidual,
    ← boundaryFixingUnitIntervalMulEquivCurveDiffPlus_deepResidual]
  exact MulEquiv.symm_apply_apply _ _

/-- Displacement chart formula `κ(curveDeepProjectedDiffPlus) = compPerturbFin (curveResidual ∘ π)`
for every deep `L`-layer projected 1D curve network (`0 < ε ≤ 1`). -/
theorem kappa_curveDeepProjectedDiffPlus_eq_compPerturbFin {L M : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (W : Fin L → Fin M → ℝ) :
    let f : Fin L → CompactSmoothMap unitIntervalSet ℝ :=
      fun ℓ ↦ curveResidual (curveProject M ε (W ℓ))
    let hmaps : ∀ ℓ : Fin L,
        MapsTo (fun x ↦ x + (f ℓ).extend x) unitIntervalSet unitIntervalSet :=
      fun ℓ ↦ mapsTo_id_add_curveResidual_of_derivNorm_lt_one
        ((derivNorm_one_curveResidual_le _).trans_lt
          (lt_of_le_of_lt (mem_curveFeasibleSet_iff.mp (curveProject_mem_feasibleSet hε1 (W ℓ)))
            (sub_lt_self 1 hε)))
    kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      (curveDeepProjectedDiffPlus hε hε1 W)).1 = compPerturbFin f hmaps := by
  intro f hmaps
  rw [boundaryFixing_curveDeepProjectedDiffPlus_eq_deepResidual, curveDeepResidualDiffeo_def,
    SubmonoidClass.coe_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def,
    kappa_prod_eq_compPerturbFin]
  exact compPerturbFin_congr
    (funext fun ℓ ↦ kappa_curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 (W ℓ))) _ _

/-- End-to-end Proposition 4.1 `C^k` bound directly on the displacement of a deep `L`-layer
projected 1D curve network `curveDeepProjectedDiffPlus hε hε1 W` (`0 < ε ≤ 1`). -/
theorem curveDeepProjectedDiffPlus_ckNorm_le {L M : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (W : Fin L → Fin M → ℝ) (k : ℕ)
    (hsum : ∑ ℓ : Fin L, ckNorm k (curveResidual (curveProject M ε (W ℓ))) ≤ 1) :
    let S : ℝ := ∑ ℓ : Fin L, ckNorm k (curveResidual (curveProject M ε (W ℓ)))
    let g := kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      (curveDeepProjectedDiffPlus hε hε1 W)).1
    ckNorm k g ≤ (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S) * S ∧
      ckNorm k g ≤ (schroderFourth k : ℝ) * Real.exp (k : ℝ) * S := by
  intro S g
  let f : Fin L → CompactSmoothMap unitIntervalSet ℝ :=
    fun ℓ ↦ curveResidual (curveProject M ε (W ℓ))
  have hκ : ∀ ℓ : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet,
      kappa φ = f ℓ := fun ℓ ↦
    ⟨curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 (W ℓ)),
      (curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 (W ℓ))).2,
      kappa_curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 (W ℓ))⟩
  have hg : g =
      compPerturbFin f (fun ℓ ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hκ ℓ)) := by
    rw [show g = kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      (curveDeepProjectedDiffPlus hε hε1 W)).1 from rfl,
      kappa_curveDeepProjectedDiffPlus_eq_compPerturbFin hε hε1 W]
  rw [hg]
  exact ⟨multipleComposition_ckNorm_le isCompact_unitIntervalSet convex_unitIntervalSet
      denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 k f hκ hsum,
    multipleComposition_ckNorm_le_exp isCompact_unitIntervalSet convex_unitIntervalSet
      denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 k f hκ hsum⟩

/-- Unconditional `C^0` displacement bound directly on `curveDeepProjectedDiffPlus`. -/
theorem curveDeepProjectedDiffPlus_derivNorm_zero_le {L M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (W : Fin L → Fin M → ℝ) :
    derivNorm 0 (kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      (curveDeepProjectedDiffPlus hε hε1 W)).1) ≤
      ∑ ℓ : Fin L, derivNorm 0 (curveResidual (curveProject M ε (W ℓ))) := by
  rw [kappa_curveDeepProjectedDiffPlus_eq_compPerturbFin hε hε1 W]
  exact derivNorm_zero_compPerturbFin_le isCompact_unitIntervalSet _ _

/-- Unconditional `C^1` displacement inequality chain directly on `curveDeepProjectedDiffPlus`
(`main.tex`, Remark 4.4). -/
theorem curveDeepProjectedDiffPlus_ckNorm_one_chain {L M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (W : Fin L → Fin M → ℝ) :
    let f : Fin L → CompactSmoothMap unitIntervalSet ℝ :=
      fun ℓ ↦ curveResidual (curveProject M ε (W ℓ))
    let g := kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      (curveDeepProjectedDiffPlus hε hε1 W)).1
    ckNorm 1 g ≤ (∏ ℓ : Fin L, (1 + ckNorm 1 (f ℓ))) - 1 ∧
      (∏ ℓ : Fin L, (1 + ckNorm 1 (f ℓ))) - 1 ≤ Real.exp (∑ ℓ : Fin L, ckNorm 1 (f ℓ)) - 1 ∧
      Real.exp (∑ ℓ : Fin L, ckNorm 1 (f ℓ)) - 1 ≤
        Real.exp (∑ ℓ : Fin L, ckNorm 1 (f ℓ)) * ∑ ℓ : Fin L, ckNorm 1 (f ℓ) := by
  intro f g
  have hκ : ∀ ℓ : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet,
      kappa φ = f ℓ := fun ℓ ↦
    ⟨curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 (W ℓ)),
      (curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 (W ℓ))).2,
      kappa_curveResidualLayerDiffeo hε (curveProject_mem_feasibleSet hε1 (W ℓ))⟩
  have hg : g =
      compPerturbFin f (fun ℓ ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hκ ℓ)) := by
    rw [show g = kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      (curveDeepProjectedDiffPlus hε hε1 W)).1 from rfl,
      kappa_curveDeepProjectedDiffPlus_eq_compPerturbFin hε hε1 W]
  rw [hg]
  exact multipleComposition_ckNorm_one_chain isCompact_unitIntervalSet convex_unitIntervalSet
    denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 le_top f hκ

/-- Displacement `κ` of a single projected 2D surface residual layer
`surfaceProjectedLayerDiffeo`. -/
theorem kappa_surfaceProjectedLayerDiffeo (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) :
    kappa (surfaceProjectedLayerDiffeo N hε₀ hε₁ w) =
      surfaceResidualCubeSmooth N (surfaceProject N ε w) := by
  rw [surfaceProjectedLayerDiffeo_def, kappa_ofCubeStratifiedDerivNormLtOne]

/-- Displacement chart formula `κ(surfaceDeepProjectedDiffeo) = compPerturbFin` for every deep
`L`-layer projected 2D surface network (`0 < ε ≤ 1`). -/
theorem kappa_surfaceDeepProjectedDiffeo_eq_compPerturbFin {L : ℕ} (N : ℕ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ) :
    let f : Fin L → CompactSmoothMap (unitCubeEuclid 2) (EuclideanSpace ℝ (Fin 2)) :=
      fun ℓ ↦ surfaceResidualCubeSmooth N (surfaceProject N ε (W ℓ))
    let hmaps : ∀ ℓ : Fin L,
        MapsTo (fun x ↦ x + (f ℓ).extend x) (unitCubeEuclid 2) (unitCubeEuclid 2) :=
      fun ℓ ↦ mapsTo_id_add_of_mem_kappa_cubeConnected
        ⟨surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ),
          surfaceProjectedLayerDiffeo_mem_connectedComponent N hε₀ hε₁ (W ℓ),
          kappa_surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ)⟩
    kappa (surfaceDeepProjectedDiffeo N hε₀ hε₁ W) = compPerturbFin f hmaps := by
  intro f hmaps
  rw [surfaceDeepProjectedDiffeo_def, kappa_prod_eq_compPerturbFin]
  exact compPerturbFin_congr
    (funext fun ℓ ↦ kappa_surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ)) _ _

/-- End-to-end Proposition 4.1 / Remark 4.5 `C^k` bound directly on the displacement of a deep
`L`-layer projected 2D surface network `surfaceDeepProjectedDiffeo N hε₀ hε₁ W`. -/
theorem surfaceDeepProjectedDiffeo_ckNorm_le {L : ℕ} (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (W : Fin L → SurfaceBasisIndex N → ℝ) (k : ℕ)
    (hsum : ∑ ℓ : Fin L,
      ckNorm k (surfaceResidualCubeSmooth N (surfaceProject N ε (W ℓ))) ≤ 1) :
    let S : ℝ := ∑ ℓ : Fin L, ckNorm k (surfaceResidualCubeSmooth N (surfaceProject N ε (W ℓ)))
    let g := kappa (surfaceDeepProjectedDiffeo N hε₀ hε₁ W)
    ckNorm k g ≤ (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S) * S ∧
      ckNorm k g ≤ (schroderFourth k : ℝ) * Real.exp (k : ℝ) * S := by
  intro S g
  let f : Fin L → CompactSmoothMap (unitCubeEuclid 2) (EuclideanSpace ℝ (Fin 2)) :=
    fun ℓ ↦ surfaceResidualCubeSmooth N (surfaceProject N ε (W ℓ))
  have hκ : ∀ ℓ : Fin L, ∃ φ ∈ cubeConnectedComponentEuclid 2, kappa φ = f ℓ := fun ℓ ↦
    ⟨surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ),
      surfaceProjectedLayerDiffeo_mem_connectedComponent N hε₀ hε₁ (W ℓ),
      kappa_surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ)⟩
  have hg : g = compPerturbFin f (fun ℓ ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hκ ℓ)) := by
    rw [show g = kappa (surfaceDeepProjectedDiffeo N hε₀ hε₁ W) from rfl,
      kappa_surfaceDeepProjectedDiffeo_eq_compPerturbFin N hε₀ hε₁ W]
  rw [hg]
  exact ⟨cubeMultipleComposition_ckNorm_le (EuclideanSpace.equiv (Fin 2) ℝ) k f hκ hsum,
    cubeMultipleComposition_ckNorm_le_exp (EuclideanSpace.equiv (Fin 2) ℝ) k f hκ hsum⟩

/-- Unconditional `C^0` displacement bound directly on `surfaceDeepProjectedDiffeo`. -/
theorem surfaceDeepProjectedDiffeo_derivNorm_zero_le {L : ℕ} (N : ℕ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ) :
    derivNorm 0 (kappa (surfaceDeepProjectedDiffeo N hε₀ hε₁ W)) ≤
      ∑ ℓ : Fin L, derivNorm 0 (surfaceResidualCubeSmooth N (surfaceProject N ε (W ℓ))) := by
  rw [kappa_surfaceDeepProjectedDiffeo_eq_compPerturbFin N hε₀ hε₁ W]
  exact derivNorm_zero_compPerturbFin_le (isCompact_cubeSet (EuclideanSpace.equiv (Fin 2) ℝ)) _ _

/-- Unconditional `C^1` displacement inequality chain directly on `surfaceDeepProjectedDiffeo`
(`main.tex`, Remarks 4.4 and 4.5). -/
theorem surfaceDeepProjectedDiffeo_ckNorm_one_chain {L : ℕ} (N : ℕ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (W : Fin L → SurfaceBasisIndex N → ℝ) :
    let f : Fin L → CompactSmoothMap (unitCubeEuclid 2) (EuclideanSpace ℝ (Fin 2)) :=
      fun ℓ ↦ surfaceResidualCubeSmooth N (surfaceProject N ε (W ℓ))
    let g := kappa (surfaceDeepProjectedDiffeo N hε₀ hε₁ W)
    ckNorm 1 g ≤ (∏ ℓ : Fin L, (1 + ckNorm 1 (f ℓ))) - 1 ∧
      (∏ ℓ : Fin L, (1 + ckNorm 1 (f ℓ))) - 1 ≤ Real.exp (∑ ℓ : Fin L, ckNorm 1 (f ℓ)) - 1 ∧
      Real.exp (∑ ℓ : Fin L, ckNorm 1 (f ℓ)) - 1 ≤
        Real.exp (∑ ℓ : Fin L, ckNorm 1 (f ℓ)) * ∑ ℓ : Fin L, ckNorm 1 (f ℓ) := by
  intro f g
  have hκ : ∀ ℓ : Fin L, ∃ φ ∈ cubeConnectedComponentEuclid 2, kappa φ = f ℓ := fun ℓ ↦
    ⟨surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ),
      surfaceProjectedLayerDiffeo_mem_connectedComponent N hε₀ hε₁ (W ℓ),
      kappa_surfaceProjectedLayerDiffeo N hε₀ hε₁ (W ℓ)⟩
  have hg : g = compPerturbFin f (fun ℓ ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hκ ℓ)) := by
    rw [show g = kappa (surfaceDeepProjectedDiffeo N hε₀ hε₁ W) from rfl,
      kappa_surfaceDeepProjectedDiffeo_eq_compPerturbFin N hε₀ hε₁ W]
  rw [hg]
  exact cubeMultipleComposition_ckNorm_one_chain (EuclideanSpace.equiv (Fin 2) ℝ) le_top f hκ

end DeepNetworkBounds

/-! ### 5. Appendix B Grid Estimator and `CurveDiffPlus` Witness -/

section AppendixBEndToEnd

/-- Any finite-set maximum of `|d^k f / dx^k|` on `unitIntervalSet` is a lower bound for
`derivNorm k f` (`main.tex`, Appendix B, eq. (B.2) ,
line 1388). -/
theorem finset_sup'_iteratedDerivWithin_le_derivNorm (X : Finset unitIntervalSet)
    (hX : X.Nonempty) (k : ℕ) (f : CompactSmoothMap unitIntervalSet ℝ) :
    X.sup' hX (fun t ↦ |iteratedDerivWithin k f.extend unitIntervalSet t.1|) ≤ derivNorm k f := by
  refine Finset.sup'_le hX _ fun t _ ↦ ?_
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact norm_iteratedFDerivWithin_le_derivNorm isCompact_unitIntervalSet
    uniqueDiffOn_unitIntervalSet le_top f t.2

/-- Any finite-set maximum of `|d^k f / dx^k|` on `unitIntervalSet` is bounded above by
`ckNorm k f`. -/
theorem finset_sup'_iteratedDerivWithin_le_ckNorm (X : Finset unitIntervalSet)
    (hX : X.Nonempty) (k : ℕ) (f : CompactSmoothMap unitIntervalSet ℝ) :
    X.sup' hX (fun t ↦ |iteratedDerivWithin k f.extend unitIntervalSet t.1|) ≤ ckNorm k f :=
  (finset_sup'_iteratedDerivWithin_le_derivNorm X hX k f).trans (derivNorm_le_ckNorm le_rfl f)

/-- Equidistant grid `C^k` estimator bound on `{i / N | i = 0, ..., N}` (`0 < N`,
`main.tex`, Appendix B, eq. (B.2) ,
lines 1387–1391). -/
theorem unitIntervalGrid_sup'_iteratedDerivWithin_le_ckNorm (N : ℕ) (hN : 0 < N) (k : ℕ)
    (f : CompactSmoothMap unitIntervalSet ℝ) :
    (Finset.univ : Finset (Fin (N + 1))).sup' Finset.univ_nonempty
      (fun i ↦ |iteratedDerivWithin k f.extend unitIntervalSet (unitIntervalGrid N hN i).1|) ≤
      ckNorm k f := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact (norm_iteratedFDerivWithin_le_derivNorm isCompact_unitIntervalSet
    uniqueDiffOn_unitIntervalSet le_top f (unitIntervalGrid N hN i).2).trans
    (derivNorm_le_ckNorm le_rfl f)

/-- Concrete weight matrices `![ ![1/16, 0], ![0, 1/32] ]` for lifting `twoLayerCurveWitness`
into `CurveDiffPlus`. -/
def twoLayerCurveWeights : Fin 2 → Fin 2 → ℝ :=
  ![ ![(1 / 16 : ℝ), 0], ![0, (1 / 32 : ℝ)] ]

theorem twoLayerCurveWeights_def :
    twoLayerCurveWeights = ![ ![(1 / 16 : ℝ), 0], ![0, (1 / 32 : ℝ)] ] := by rfl

@[simp, grind =]
theorem twoLayerCurveWeights_zero : twoLayerCurveWeights 0 = ![(1 / 16 : ℝ), 0] := by rfl

@[simp, grind =]
theorem twoLayerCurveWeights_one : twoLayerCurveWeights 1 = ![0, (1 / 32 : ℝ)] := by rfl

/-- Both layer weight vectors of `twoLayerCurveWeights` lie in `curveFeasibleSet 2 (1 / 2)`. -/
theorem twoLayerCurveWeights_mem_feasibleSet (ℓ : Fin 2) :
    twoLayerCurveWeights ℓ ∈ curveFeasibleSet 2 (1 / 2) := by
  rw [mem_curveFeasibleSet_iff, Fin.sum_univ_two]
  fin_cases ℓ
  · dsimp only
    change |twoLayerCurveWeights 0 0| + |twoLayerCurveWeights 0 1| ≤ 1 - 1 / 2
    rw [twoLayerCurveWeights_zero]; norm_num
  · dsimp only
    change |twoLayerCurveWeights 1 0| + |twoLayerCurveWeights 1 1| ≤ 1 - 1 / 2
    rw [twoLayerCurveWeights_one]; norm_num

/-- Projected two-layer weights coincide with `twoLayerCurveWeights`. -/
theorem curveProject_twoLayerCurveWeights (ℓ : Fin 2) :
    curveProject 2 (1 / 2) (twoLayerCurveWeights ℓ) = twoLayerCurveWeights ℓ :=
  curveProject_eq_self_of_mem (by norm_num) (twoLayerCurveWeights_mem_feasibleSet ℓ)

/-- Concrete non-identity two-layer network `twoLayerCurveWitnessDiffPlus : CurveDiffPlus` lifting
`twoLayerCurveWitness` into `Diff⁺([0, 1])`. -/
def twoLayerCurveWitnessDiffPlus : CurveDiffPlus :=
  curveDeepProjectedDiffPlus (ε := 1 / 2) (by norm_num) (by norm_num) twoLayerCurveWeights

theorem twoLayerCurveWitnessDiffPlus_def :
    twoLayerCurveWitnessDiffPlus =
      curveDeepProjectedDiffPlus (ε := 1 / 2) (by norm_num) (by norm_num) twoLayerCurveWeights := by
  rfl

/-- Agreement of the displacement of `twoLayerCurveWitnessDiffPlus` with
`compPerturbFin twoLayerCurveWitness twoLayerCurveWitness_mapsTo`. -/
theorem kappa_twoLayerCurveWitnessDiffPlus_eq :
    kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm twoLayerCurveWitnessDiffPlus).1 =
      compPerturbFin twoLayerCurveWitness twoLayerCurveWitness_mapsTo := by
  rw [twoLayerCurveWitnessDiffPlus_def,
    kappa_curveDeepProjectedDiffPlus_eq_compPerturbFin (by norm_num) (by norm_num)
      twoLayerCurveWeights]
  refine compPerturbFin_congr (funext fun ℓ ↦ ?_) _ _
  fin_cases ℓ
  · dsimp only
    change curveResidual (curveProject 2 (1 / 2) (twoLayerCurveWeights 0)) = twoLayerCurveWitness 0
    rw [curveProject_twoLayerCurveWeights 0, twoLayerCurveWeights_zero, twoLayerCurveWitness_zero]
  · dsimp only
    change curveResidual (curveProject 2 (1 / 2) (twoLayerCurveWeights 1)) = twoLayerCurveWitness 1
    rw [curveProject_twoLayerCurveWeights 1, twoLayerCurveWeights_one, twoLayerCurveWitness_one]

/-- Complete `CurveDiffPlus` verification for `twoLayerCurveWitnessDiffPlus`: distinct from `1`,
realizes `curveDeepResidualDiffPlus`, preserves discrete SRVT losses, and satisfies the quantitative
`C^2` and Appendix B normalized-ratio bounds. -/
theorem twoLayerCurveWitnessDiffPlus_appendixB :
    let S : ℝ := ∑ j : Fin 2, ckNorm 2 (twoLayerCurveWitness j)
    let g := kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      twoLayerCurveWitnessDiffPlus).1
    twoLayerCurveWitnessDiffPlus ≠ 1 ∧
      twoLayerCurveWitnessDiffPlus =
        curveDeepResidualDiffPlus (ε := 1 / 2) (by norm_num) twoLayerCurveWeights_mem_feasibleSet ∧
      0 < S ∧ S ≤ 1 / 2 ∧
      ckNorm 2 g ≤ Real.exp (2 * S) * S ∧
      ckNorm 2 g ≤ Real.exp 2 * S ∧
      ckNorm 2 g / (S * Real.exp (2 * S)) ≤ 1 := by
  intro S g
  obtain ⟨_, _, _, hS_pos, hS_le, hcomp_ne, hb1, hb2, hrat⟩ :=
    twoLayerCurveWitness_multipleComposition
  have hg_eq : g = compPerturbFin twoLayerCurveWitness twoLayerCurveWitness_mapsTo :=
    kappa_twoLayerCurveWitnessDiffPlus_eq
  have hne : twoLayerCurveWitnessDiffPlus ≠ 1 := by
    intro h1
    apply hcomp_ne; rw [← hg_eq]
    change kappa (boundaryFixingUnitIntervalMulEquivCurveDiffPlus.symm
      twoLayerCurveWitnessDiffPlus).1 = 0
    rw [h1, map_one]
    change kappa (1 : CompactSmoothDiffeomorph unitIntervalSet) = 0
    simp only [CompactDiffeomorph.kappa_one]
  have heq_res : twoLayerCurveWitnessDiffPlus =
      curveDeepResidualDiffPlus (ε := 1 / 2) (by norm_num)
        twoLayerCurveWeights_mem_feasibleSet := by
    rw [twoLayerCurveWitnessDiffPlus_def, curveDeepProjectedDiffPlus_def,
      curveDeepResidualDiffPlus_def]
    congr 1; congr 1
    exact List.ofFn_inj.mpr <| funext fun ℓ ↦ by
      apply CurveDiffPlus.ext; intro t
      rw [curveProjectedLayerDiffPlus_apply, curveResidualLayerDiffPlus_apply,
        curveProject_twoLayerCurveWeights]
  refine ⟨hne, heq_res, hS_pos, hS_le, ?_, ?_, ?_⟩
  · rw [hg_eq]; exact hb1
  · rw [hg_eq]; exact hb2
  · rw [hg_eq]; exact hrat

end AppendixBEndToEnd

end Papers.arxiv_2207_11141
