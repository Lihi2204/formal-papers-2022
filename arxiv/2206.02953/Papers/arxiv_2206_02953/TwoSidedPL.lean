module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.Defs
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Properties of Two-Sided Polyak–Łojasiewicz Functions

Structural properties of smooth one-sided and two-sided Polyak–Łojasiewicz (2PL) functions used in
the convergence analysis of AGDA-RR and AGDA-AS in `arXiv:2206.02953` (`supplement.tex`, Sections
E.1 and E.4): quadratic growth (`as:pl-quad-growth`), Lipschitz regularity of `Y*(x)`
(`app-lem:2pl-argmax-lip`), differentiability, smoothness, and one-sided PL of the best response
`Φ(x) = sup_y F(x, y)` (`app-lem:agda-phi-prop`), equivalence of global minimax, saddle, and
stationary points (`app-lem:2pl-eq-optimal`), closedness of `Y*(x)`, `X*`, and `Z*`
(`app-lem:2pl-saddle-closed`), the Lyapunov-to-saddle-distance bound
(`app-lem:2pl-lyapunov-dist`), and the four-dimensional unbounded 2PL example.

## Main declarations

- **PL quadratic growth**: `grad_eq_zero_of_isMinOn`, `grad_eq_zero_of_isMaxOn`,
  `pl_quadraticGrowth`, `pl_quadraticGrowth_exists_proj`.
- **Partial differentiability and `Y*(x)` Lipschitzness**: `hasFDerivAt_fst_of_hasLipschitzGrad`,
  `hasFDerivAt_snd_of_hasLipschitzGrad`, `isPolyakLojasiewicz_neg_snd`,
  `mem_argmaxSet_iff_gy_eq_zero`, `isClosed_argmaxSet`, `argmaxSet_infDist_le`,
  `exists_mem_argmaxSet_dist_le`.
- **Best response regularity**: `hasFDerivAt_bestResponse`, `gx_eq_of_mem_argmaxSet`,
  `hasLipschitzGrad_bestResponse`, `isPolyakLojasiewicz_bestResponse`,
  `argminBestResponse_nonempty`.
- **Optimality equivalence, closedness, and Lyapunov bound**: `isMinimaxPoint_iff_isSaddlePoint`,
  `isSaddlePoint_iff_isStationaryPoint`, `isMinimaxPoint_iff_isStationaryPoint`,
  `saddleSet_nonempty`, `isClosed_argminBestResponse`, `isClosed_saddleSet`,
  `continuous_infDist_saddleSet`, `exists_saddlePoint_dist_eq_infDist`,
  `infDist_saddleSet_sq_le_lyapunov`.
- **Unbounded 2PL witness**: `unbounded2PLObj`, `unbounded2PLGradX`, `unbounded2PLGradY`,
  `hasLipschitzGrad_unbounded2PLObj`, `isTwoSidedPL_unbounded2PLObj`,
  `mem_saddleSet_unbounded2PLObj_iff`, `not_isBounded_saddleSet_unbounded2PLObj`,
  `saddleSet_unbounded2PLObj_ne_univ`.

## Source correspondence

From `arXiv:2206.02953` (`supplement.tex`, Sections E.1 and E.4):

- : `pl_quadraticGrowth`, `pl_quadraticGrowth_exists_proj`.
- : `argmaxSet_infDist_le`, `exists_mem_argmaxSet_dist_le`.
- : `hasFDerivAt_bestResponse`, `hasLipschitzGrad_bestResponse`,
  `isPolyakLojasiewicz_bestResponse`, `argminBestResponse_nonempty`.
- : `isMinimaxPoint_iff_isSaddlePoint`,
  `isSaddlePoint_iff_isStationaryPoint`, `isMinimaxPoint_iff_isStationaryPoint`,
  `saddleSet_nonempty`.
- : `isClosed_argmaxSet`, `isClosed_argminBestResponse`,
  `isClosed_saddleSet`, `continuous_infDist_saddleSet`, `exists_saddlePoint_dist_eq_infDist`.
- : `infDist_saddleSet_sq_le_lyapunov`.
- Unbounded 2PL lemma (`supplement.tex:1009-1029`): `unbounded2PLObj`,
  `hasLipschitzGrad_unbounded2PLObj`, `isTwoSidedPL_unbounded2PLObj`,
  `mem_saddleSet_unbounded2PLObj_iff`, `not_isBounded_saddleSet_unbounded2PLObj`,
  `saddleSet_unbounded2PLObj_ne_univ`.

## Formalization Notes

In `arXiv:2206.02953` (`supplement.tex`, Section E.4),  states the
Lipschitz constant for `Y*(x)` as `l / (2 * μ₂)`; the sharp constant under Assumption
 is `l / μ₂`, formalized in `argmaxSet_infDist_le` and
`exists_mem_argmaxSet_dist_le`. Correspondingly, the `l² / (2 * μ₂²)` term in
 becomes `2 * l² / μ₂²` in `infDist_saddleSet_sq_le_lyapunov`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2206_02953

/-! ### Section 1: PL Quadratic Growth (`as:pl-quad-growth`) -/

section PLQuadraticGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fermat stationarity at a global minimizer: if `f` has Fréchet derivative `innerSL ℝ v` at a
global minimizer `xStar`, then `v = 0`. -/
theorem grad_eq_zero_of_isMinOn {f : E → ℝ} {v xStar : E}
    (hd : HasFDerivAt f (innerSL ℝ v) xStar) (hmin : IsMinOn f Set.univ xStar) : v = 0 := by
  have hloc : IsLocalMin f xStar := Eventually.of_forall fun y ↦ hmin (mem_univ y)
  exact innerSL_inj.mp ((hloc.hasFDerivAt_eq_zero hd).trans (map_zero (innerSL ℝ)).symm)

/-- Fermat stationarity at a global maximizer: if `f` has Fréchet derivative `innerSL ℝ v` at a
global maximizer `xStar`, then `v = 0`. -/
theorem grad_eq_zero_of_isMaxOn {f : E → ℝ} {v xStar : E}
    (hd : HasFDerivAt f (innerSL ℝ v) xStar) (hmax : IsMaxOn f Set.univ xStar) : v = 0 := by
  have hloc : IsLocalMax f xStar := Eventually.of_forall fun y ↦ hmax (mem_univ y)
  exact innerSL_inj.mp ((hloc.hasFDerivAt_eq_zero hd).trans (map_zero (innerSL ℝ)).symm)

private lemma descendingSlope_eq_ofReal_norm_of_hasFDerivAt {f : E → ℝ} {v x : E}
    (hd : HasFDerivAt f (innerSL ℝ v) x) :
    TauCeti.descendingSlope (fun y ↦ (f y : EReal)) x = ENNReal.ofReal ‖v‖ := by
  rw [hd.descendingSlope_eq, ← ofReal_norm, innerSL_apply_norm]

/-- **Quadratic growth of Polyak–Łojasiewicz functions**: on a
complete real inner product space, every everywhere Fréchet-differentiable function satisfying
`TauCeti.IsPolyakLojasiewicz μ fStar f g` attains its minimum value `fStar` and obeys
`(μ / 2) * Metric.infDist x {x' | IsMinOn f Set.univ x'} ^ 2 ≤ f x - fStar` for every `x : E`. -/
theorem pl_quadraticGrowth [CompleteSpace E] {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    {x' : E | IsMinOn f Set.univ x'}.Nonempty ∧
      ∀ x : E, (μ / 2) * Metric.infDist x {x' : E | IsMinOn f Set.univ x'} ^ 2 ≤ f x - fStar := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hbdd : BddBelow (range f) := ⟨fStar, by rintro _ ⟨x, rfl⟩; exact hpl.le_apply x⟩
  have hslope : ∀ x, fStar < f x →
      ENNReal.ofReal (Real.sqrt (2 * μ * (f x - fStar))) ≤
        TauCeti.descendingSlope (fun z ↦ (f z : EReal)) x := fun x _ ↦ by
    rw [descendingSlope_eq_ofReal_norm_of_hasFDerivAt (hd x)]
    exact ENNReal.ofReal_le_ofReal
      ((Real.sqrt_le_left (norm_nonneg _)).2 (hpl.two_mul_sub_le_norm_sq x))
  have herr := VariationalAnalysis.hasGlobalQuadraticErrorBound_of_sqrt_le_descendingSlope
    hf_cont.lowerSemicontinuous hbdd hpl.pos hslope
  have hset_eq : {x' : E | f x' ≤ fStar} = {x' : E | IsMinOn f Set.univ x'} := by
    ext x'
    exact ⟨fun hx' y _ ↦ hx'.trans (hpl.le_apply y),
      fun hmin ↦ let ⟨z₀, hz₀⟩ := herr.nonempty_sublevel; (hmin (mem_univ z₀)).trans hz₀⟩
  refine ⟨hset_eq ▸ herr.nonempty_sublevel, fun x ↦ ?_⟩
  have hx := herr.mul_infDist_sq_le x
  rwa [hset_eq, max_eq_left (hpl.sub_nonneg x)] at hx

/-- **Finite-dimensional PL quadratic growth with nearest-point projection**: on a
finite-dimensional real inner product space, the minimizer set
`{x' | IsMinOn f Set.univ x'}` is closed and every `x : E` admits a closest global minimizer
`xStar` satisfying `(μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - fStar`. -/
theorem pl_quadraticGrowth_exists_proj [FiniteDimensional ℝ E] {μ fStar : ℝ} {f : E → ℝ}
    {g : E → E} (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (x : E) :
    ∃ xStar ∈ {x' : E | IsMinOn f Set.univ x'},
      dist x xStar = Metric.infDist x {x' : E | IsMinOn f Set.univ x'} ∧
        (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - fStar := by
  obtain ⟨hne, hqg⟩ := pl_quadraticGrowth hd hpl
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun u ↦ (hd u).continuousAt
  have hset_eq : {x' : E | IsMinOn f Set.univ x'} = f ⁻¹' Iic fStar := by
    ext x'
    refine ⟨fun hmin ↦ ?_, fun hx' y _ ↦ le_trans hx' (hpl.le_apply y)⟩
    obtain ⟨z₀, hz₀⟩ := hne
    exact (hmin (mem_univ z₀)).trans
      (hpl.apply_eq_of_eq_zero (grad_eq_zero_of_isMinOn (hd z₀) hz₀)).le
  have hclosed : IsClosed {x' : E | IsMinOn f Set.univ x'} :=
    hset_eq ▸ isClosed_Iic.preimage hf_cont
  obtain ⟨xStar, hxStar, hdist⟩ := hclosed.exists_infDist_eq_dist hne x
  refine ⟨xStar, hxStar, hdist.symm, ?_⟩
  simpa only [← dist_eq_norm, ← hdist] using hqg x

end PLQuadraticGrowth

/-! ### Section 2: Partial Differentiability and Repaired `app-lem:2pl-argmax-lip` -/

section NormedTwoSidedPL

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

private lemma norm_fst_le_prod_L2 (a : E₁) (b : E₂) : ‖a‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  linarith [sq_nonneg ‖b‖]

private lemma norm_snd_le_prod_L2 (a : E₁) (b : E₂) : ‖b‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  linarith [sq_nonneg ‖a‖]

private lemma norm_prod_L2_le_add (a : E₁) (b : E₂) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- Under `IsTwoSidedPL μ₁ μ₂ F gx gy`, for every `x : E₁`, the negated inner slice
`y ↦ -F (x, y)` satisfies `TauCeti.IsPolyakLojasiewicz μ₂ (-bestResponse F x)` with gradient
`y ↦ -gy (x, y)`. -/
theorem isPolyakLojasiewicz_neg_snd {μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (x : E₁) :
    TauCeti.IsPolyakLojasiewicz μ₂ (-bestResponse F x)
      (fun y : E₂ ↦ -F (WithLp.toLp 2 (x, y)))
      (fun y : E₂ ↦ -gy (WithLp.toLp 2 (x, y))) := by
  refine ⟨h2pl.2.1, fun y ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨yStar, hyStar⟩ := h2pl.2.2.1 x
    rw [bestResponse_eq_of_mem_argmaxSet hyStar]
    exact neg_le_neg ((mem_argmaxSet_iff.1 hyStar) y)
  · have hpl := h2pl.2.2.2.2.2 x y
    rw [norm_neg]
    linarith

/-- **One-sided PL inequality for the best response**: for any
maximizer selector `ySel` with `∀ x, ySel x ∈ argmaxSet F x`, `bestResponse F` satisfies
`TauCeti.IsPolyakLojasiewicz μ₁ (bestResponseMin F)` with gradient
`fun x ↦ gx (WithLp.toLp 2 (x, ySel x))`. -/
theorem isPolyakLojasiewicz_bestResponse {μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {ySel : E₁ → E₂}
    (hySel : ∀ x : E₁, ySel x ∈ argmaxSet F x) :
    TauCeti.IsPolyakLojasiewicz μ₁ (bestResponseMin F) (bestResponse F)
      (fun x ↦ gx (WithLp.toLp 2 (x, ySel x))) := by
  refine ⟨h2pl.1, fun x ↦ ?_⟩
  obtain ⟨xMin, hxMin⟩ := h2pl.2.2.2.1 (ySel x)
  have hlower : ∀ x' : E₁, F (WithLp.toLp 2 (xMin, ySel x)) ≤ bestResponse F x' := fun x' ↦ by
    rw [bestResponse_eq_of_mem_argmaxSet (hySel x')]
    exact (hxMin (mem_univ x')).trans ((mem_argmaxSet_iff.1 (hySel x')) (ySel x))
  have hmin_le : bestResponseMin F ≤ bestResponse F x :=
    csInf_le ⟨F (WithLp.toLp 2 (xMin, ySel x)), by rintro _ ⟨x', -, rfl⟩; exact hlower x'⟩
      ⟨x, mem_univ x, rfl⟩
  have hfx_le_min : F (WithLp.toLp 2 (xMin, ySel x)) ≤ bestResponseMin F :=
    le_csInf ⟨bestResponse F x, x, mem_univ x, rfl⟩ (by rintro _ ⟨x', -, rfl⟩; exact hlower x')
  have hsInf_eq : sInf ((fun x' : E₁ ↦ F (WithLp.toLp 2 (x', ySel x))) '' Set.univ) =
      F (WithLp.toLp 2 (xMin, ySel x)) :=
    le_antisymm
      (csInf_le ⟨_, by rintro _ ⟨x', -, rfl⟩; exact hxMin (mem_univ x')⟩ ⟨xMin, mem_univ _, rfl⟩)
      (le_csInf ⟨_, xMin, mem_univ _, rfl⟩ (by rintro _ ⟨x', -, rfl⟩; exact hxMin (mem_univ x')))
  have hpl_x := h2pl.2.2.2.2.1 x (ySel x)
  rw [hsInf_eq, ← bestResponse_eq_of_mem_argmaxSet (hySel x)] at hpl_x
  exact ⟨hmin_le, (mul_le_mul_of_nonneg_left (by linarith) (by linarith [h2pl.1])).trans hpl_x⟩

private lemma isMinimaxPoint_of_isSaddlePoint {μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {z : WithLp 2 (E₁ × E₂)}
    (hz : IsSaddlePoint F z) : IsMinimaxPoint F z := by
  have hymax : (WithLp.ofLp z).2 ∈ argmaxSet F (WithLp.ofLp z).1 :=
    mem_argmaxSet_iff.2 fun y' ↦ (hz (WithLp.ofLp z).1 y').1
  refine ⟨mem_argminBestResponse_iff.2 fun x' ↦ ?_, hymax⟩
  obtain ⟨y', hy'⟩ := h2pl.2.2.1 x'
  rw [bestResponse_eq_of_mem_argmaxSet hymax, bestResponse_eq_of_mem_argmaxSet hy']
  exact (hz x' (WithLp.ofLp z).2).2.trans ((mem_argmaxSet_iff.1 hy') (WithLp.ofLp z).2)

private lemma isSaddlePoint_of_isStationaryPoint {μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {z : WithLp 2 (E₁ × E₂)}
    (hz : IsStationaryPoint gx gy z) : IsSaddlePoint F z := by
  have hz_eq : WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) = z := rfl
  intro x' y'
  refine ⟨?_, ?_⟩
  · have hpl_y := h2pl.2.2.2.2.2 (WithLp.ofLp z).1 (WithLp.ofLp z).2
    rw [hz_eq, hz.2, norm_zero, zero_pow two_ne_zero] at hpl_y
    have hphi_le : bestResponse F (WithLp.ofLp z).1 ≤ F z := by
      linarith [nonpos_of_mul_nonpos_right hpl_y (mul_pos two_pos h2pl.2.1)]
    obtain ⟨yMax, hyMax⟩ := h2pl.2.2.1 (WithLp.ofLp z).1
    rw [bestResponse_eq_of_mem_argmaxSet hyMax] at hphi_le
    exact ((mem_argmaxSet_iff.1 hyMax) y').trans hphi_le
  · have hpl_x := h2pl.2.2.2.2.1 (WithLp.ofLp z).1 (WithLp.ofLp z).2
    rw [hz_eq, hz.1, norm_zero, zero_pow two_ne_zero] at hpl_x
    have hfz_le : F z ≤
        sInf ((fun u : E₁ ↦ F (WithLp.toLp 2 (u, (WithLp.ofLp z).2))) '' Set.univ) := by
      linarith [nonpos_of_mul_nonpos_right hpl_x (mul_pos two_pos h2pl.1)]
    obtain ⟨xMin, hxMin⟩ := h2pl.2.2.2.1 (WithLp.ofLp z).2
    exact hfz_le.trans (csInf_le ⟨_, by rintro _ ⟨u, -, rfl⟩; exact hxMin (mem_univ u)⟩
      ⟨x', mem_univ x', rfl⟩)

/-- Continuity of the distance to the saddle set `z ↦ Metric.infDist z (saddleSet F)`. -/
theorem continuous_infDist_saddleSet (F : WithLp 2 (E₁ × E₂) → ℝ) :
    Continuous (fun z : WithLp 2 (E₁ × E₂) ↦ Metric.infDist z (saddleSet F)) :=
  Metric.continuous_infDist_pt (saddleSet F)

end NormedTwoSidedPL

section PartialDerivAndArgmaxLip

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Partial Fréchet differentiability in the first coordinate extracted from joint smoothness
`TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z))`. -/
theorem hasFDerivAt_fst_of_hasLipschitzGrad {l : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (x : E₁) (y : E₂) :
    HasFDerivAt (fun x' : E₁ ↦ F (WithLp.toLp 2 (x', y)))
      (innerSL ℝ (gx (WithLp.toLp 2 (x, y)))) x := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
  have hmap : HasFDerivAt (fun x' : E₁ ↦ WithLp.toLp 2 (x', y))
      (e.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂))) x :=
    e.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hcomp := (hF.hasFDerivAt (WithLp.toLp 2 (x, y))).comp x hmap
  have hder : (innerSL ℝ (WithLp.toLp 2 (gx (WithLp.toLp 2 (x, y)),
      gy (WithLp.toLp 2 (x, y))))).comp
      (e.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂))) =
      innerSL ℝ (gx (WithLp.toLp 2 (x, y))) := by
    ext v
    change ⟪WithLp.toLp 2 (gx (WithLp.toLp 2 (x, y)), gy (WithLp.toLp 2 (x, y))),
        WithLp.toLp 2 (v, (0 : E₂))⟫ = ⟪gx (WithLp.toLp 2 (x, y)), v⟫
    simp [WithLp.prod_inner_apply]
  exact hder ▸ hcomp

/-- Partial Fréchet differentiability in the second coordinate extracted from joint smoothness
`TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z))`. -/
theorem hasFDerivAt_snd_of_hasLipschitzGrad {l : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (x : E₁) (y : E₂) :
    HasFDerivAt (fun y' : E₂ ↦ F (WithLp.toLp 2 (x, y')))
      (innerSL ℝ (gy (WithLp.toLp 2 (x, y)))) y := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
  have hmap : HasFDerivAt (fun y' : E₂ ↦ WithLp.toLp 2 (x, y'))
      (e.toContinuousLinearMap.comp ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂))) y :=
    e.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have hcomp := (hF.hasFDerivAt (WithLp.toLp 2 (x, y))).comp y hmap
  have hder : (innerSL ℝ (WithLp.toLp 2 (gx (WithLp.toLp 2 (x, y)),
      gy (WithLp.toLp 2 (x, y))))).comp
      (e.toContinuousLinearMap.comp ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂))) =
      innerSL ℝ (gy (WithLp.toLp 2 (x, y))) := by
    ext v
    change ⟪WithLp.toLp 2 (gx (WithLp.toLp 2 (x, y)), gy (WithLp.toLp 2 (x, y))),
        WithLp.toLp 2 ((0 : E₁), v)⟫ = ⟪gy (WithLp.toLp 2 (x, y)), v⟫
    simp [WithLp.prod_inner_apply]
  exact hder ▸ hcomp

private lemma hasFDerivAt_neg_snd {l : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (x : E₁) (y : E₂) :
    HasFDerivAt (fun y' : E₂ ↦ -F (WithLp.toLp 2 (x, y')))
      (innerSL ℝ (-gy (WithLp.toLp 2 (x, y)))) y := by
  have h := (hasFDerivAt_snd_of_hasLipschitzGrad hF x y).neg
  have hder : -(innerSL ℝ (gy (WithLp.toLp 2 (x, y)))) =
      innerSL ℝ (-gy (WithLp.toLp 2 (x, y))) := (map_neg (innerSL ℝ) _).symm
  exact hder ▸ h

/-- Under joint smoothness and 2PL, `y ∈ argmaxSet F x` iff `gy (x, y) = 0`. -/
theorem mem_argmaxSet_iff_gy_eq_zero {l μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (x : E₁) (y : E₂) :
    y ∈ argmaxSet F x ↔ gy (WithLp.toLp 2 (x, y)) = 0 := by
  refine ⟨fun hy ↦ grad_eq_zero_of_isMaxOn (hasFDerivAt_snd_of_hasLipschitzGrad hF x y) hy,
    fun hgy ↦ ?_⟩
  have hpl := h2pl.2.2.2.2.2 x y
  rw [hgy, norm_zero, zero_pow two_ne_zero] at hpl
  have hge : bestResponse F x ≤ F (WithLp.toLp 2 (x, y)) := by
    linarith [nonpos_of_mul_nonpos_right hpl (mul_pos two_pos h2pl.2.1)]
  obtain ⟨yStar, hyStar⟩ := h2pl.2.2.1 x
  rw [bestResponse_eq_of_mem_argmaxSet hyStar] at hge
  exact mem_argmaxSet_iff.2 fun y' ↦ ((mem_argmaxSet_iff.1 hyStar) y').trans hge

/-- For every `x : E₁`, the inner maximizer set `argmaxSet F x` is closed. -/
theorem isClosed_argmaxSet {l μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (x : E₁) :
    IsClosed (argmaxSet F x) := by
  have heq : argmaxSet F x = (fun y : E₂ ↦ gy (WithLp.toLp 2 (x, y))) ⁻¹' {0} := by
    ext y
    simpa only [mem_preimage, mem_singleton_iff] using
      mem_argmaxSet_iff_gy_eq_zero hF h2pl x y
  rw [heq]
  have hcont_gy : Continuous (fun y : E₂ ↦ gy (WithLp.toLp 2 (x, y))) :=
    ((WithLp.sndL 2 ℝ E₁ E₂).continuous.comp hF.continuous_grad).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  exact isClosed_singleton.preimage hcont_gy

/-- **Repaired Lipschitz distance bound for `argmaxSet`** (,
sharp constant `l / μ₂`): on a complete space `E₂`, for any `x₁, x₂ : E₁` and
`y₁ ∈ argmaxSet F x₁`, `Metric.infDist y₁ (argmaxSet F x₂) ≤ (l / μ₂) * ‖x₁ - x₂‖`. -/
theorem argmaxSet_infDist_le [CompleteSpace E₂] {l μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {x₁ x₂ : E₁} {y₁ : E₂}
    (hy₁ : y₁ ∈ argmaxSet F x₁) :
    Metric.infDist y₁ (argmaxSet F x₂) ≤ (l / μ₂) * ‖x₁ - x₂‖ := by
  have hgy1 : gy (WithLp.toLp 2 (x₁, y₁)) = 0 :=
    (mem_argmaxSet_iff_gy_eq_zero hF h2pl x₁ y₁).1 hy₁
  have hgrad_bound : ‖gy (WithLp.toLp 2 (x₂, y₁))‖ ≤ l * ‖x₁ - x₂‖ := by
    rw [← sub_zero (gy (WithLp.toLp 2 (x₂, y₁))), ← hgy1]
    have hdiff : ‖WithLp.toLp 2 (x₂, y₁) - WithLp.toLp 2 (x₁, y₁)‖ = ‖x₁ - x₂‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [norm_sub_rev x₂ x₁]
    exact (norm_snd_le_prod_L2 _ _).trans <|
      hdiff ▸ hF.lipschitz (WithLp.toLp 2 (x₂, y₁)) (WithLp.toLp 2 (x₁, y₁))
  have hpl2 : 2 * μ₂ * (bestResponse F x₂ - F (WithLp.toLp 2 (x₂, y₁))) ≤
      (l * ‖x₁ - x₂‖) ^ 2 :=
    (h2pl.2.2.2.2.2 x₂ y₁).trans
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hF.nonneg (norm_nonneg _))).2 hgrad_bound)
  have hqg := (pl_quadraticGrowth (hasFDerivAt_neg_snd hF x₂)
    (isPolyakLojasiewicz_neg_snd h2pl x₂)).2 y₁
  have hset : {y' : E₂ | IsMinOn (fun u : E₂ ↦ -F (WithLp.toLp 2 (x₂, u))) Set.univ y'} =
      argmaxSet F x₂ := by
    ext y'
    rw [mem_ofPred_eq, mem_argmaxSet_iff]
    exact ⟨fun h u ↦ neg_le_neg_iff.1 (h (mem_univ u)), fun h u _ ↦ neg_le_neg (h u)⟩
  rw [hset] at hqg
  have hcomb : (μ₂ * Metric.infDist y₁ (argmaxSet F x₂)) ^ 2 ≤ (l * ‖x₁ - x₂‖) ^ 2 := by
    have hmul : 2 * μ₂ * ((μ₂ / 2) * Metric.infDist y₁ (argmaxSet F x₂) ^ 2) ≤
        2 * μ₂ * (bestResponse F x₂ - F (WithLp.toLp 2 (x₂, y₁))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [h2pl.2.1])
    nlinarith
  have hlin : μ₂ * Metric.infDist y₁ (argmaxSet F x₂) ≤ l * ‖x₁ - x₂‖ :=
    (sq_le_sq₀ (mul_nonneg h2pl.2.1.le Metric.infDist_nonneg)
      (mul_nonneg hF.nonneg (norm_nonneg _))).1 hcomb
  rw [div_mul_eq_mul_div, le_div_iff₀ h2pl.2.1]
  linarith

/-- **Finite-dimensional existence of a nearby inner maximizer**
(, sharp constant `l / μ₂`): for any `x₁, x₂ : E₁` and
`y₁ ∈ argmaxSet F x₁`, there exists `y₂ ∈ argmaxSet F x₂` with
`‖y₁ - y₂‖ ≤ (l / μ₂) * ‖x₁ - x₂‖`. -/
theorem exists_mem_argmaxSet_dist_le [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {x₁ x₂ : E₁} {y₁ : E₂}
    (hy₁ : y₁ ∈ argmaxSet F x₁) :
    ∃ y₂ ∈ argmaxSet F x₂, ‖y₁ - y₂‖ ≤ (l / μ₂) * ‖x₁ - x₂‖ := by
  obtain ⟨y₂, hy₂, hdist⟩ :=
    (isClosed_argmaxSet hF h2pl x₂).exists_infDist_eq_dist (h2pl.2.2.1 x₂) y₁
  exact ⟨y₂, hy₂, by rw [← dist_eq_norm, ← hdist]; exact argmaxSet_infDist_le hF h2pl hy₁⟩

end PartialDerivAndArgmaxLip

/-! ### Section 3: Properties of the Best Response (`app-lem:agda-phi-prop`) -/

section BestResponseProperties

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- **Danskin-type differentiability of `bestResponse F` under 2PL**: for any `x : E₁` and any
`yStar ∈ argmaxSet F x`,
`bestResponse F` has Fréchet derivative `innerSL ℝ (gx (WithLp.toLp 2 (x, yStar)))` at `x`. -/
theorem hasFDerivAt_bestResponse [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (x : E₁) {yStar : E₂} (hyStar : yStar ∈ argmaxSet F x) :
    HasFDerivAt (bestResponse F) (innerSL ℝ (gx (WithLp.toLp 2 (x, yStar)))) x := by
  have hgy0 : gy (WithLp.toLp 2 (x, yStar)) = 0 :=
    (mem_argmaxSet_iff_gy_eq_zero hF h2pl x yStar).1 hyStar
  let C : ℝ := (l / 2) * (1 + (l / μ₂) ^ 2)
  have hC_nonneg : 0 ≤ C := mul_nonneg (div_nonneg hF.nonneg zero_le_two) (by positivity)
  have hquad : ∀ x' : E₁,
      ‖bestResponse F x' - bestResponse F x -
        innerSL ℝ (gx (WithLp.toLp 2 (x, yStar))) (x' - x)‖ ≤ C * ‖x' - x‖ ^ 2 := by
    intro x'
    rw [Real.norm_eq_abs, abs_le, innerSL_apply_apply]
    have hphi_x : bestResponse F x = F (WithLp.toLp 2 (x, yStar)) :=
      bestResponse_eq_of_mem_argmaxSet hyStar
    refine ⟨?_, ?_⟩
    · obtain ⟨y', hy'⟩ := h2pl.2.2.1 x'
      have hphi_ge : F (WithLp.toLp 2 (x', yStar)) ≤ bestResponse F x' := by
        rw [bestResponse_eq_of_mem_argmaxSet hy']
        exact (mem_argmaxSet_iff.1 hy') yStar
      have hsand := hF.abs_sub_sub_inner_le (WithLp.toLp 2 (x, yStar)) (WithLp.toLp 2 (x', yStar))
      have hinner : ⟪WithLp.toLp 2 (gx (WithLp.toLp 2 (x, yStar)), gy (WithLp.toLp 2 (x, yStar))),
          WithLp.toLp 2 (x', yStar) - WithLp.toLp 2 (x, yStar)⟫ =
          ⟪gx (WithLp.toLp 2 (x, yStar)), x' - x⟫ := by simp [WithLp.prod_inner_apply]
      have hnsq : ‖WithLp.toLp 2 (x', yStar) - WithLp.toLp 2 (x, yStar)‖ ^ 2 = ‖x' - x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [hinner, hnsq] at hsand
      have hlow := (abs_le.1 hsand).1
      have hCle : l / 2 ≤ C := by dsimp only [C]; nlinarith [hF.nonneg, sq_nonneg (l / μ₂)]
      nlinarith [sq_nonneg ‖x' - x‖]
    · obtain ⟨y', hy', hdist_y⟩ := exists_mem_argmaxSet_dist_le hF h2pl (x₂ := x') hyStar
      have hphi_x' : bestResponse F x' = F (WithLp.toLp 2 (x', y')) :=
        bestResponse_eq_of_mem_argmaxSet hy'
      have hupp := hF.apply_le_add_inner_add_div_norm_sq
        (WithLp.toLp 2 (x, yStar)) (WithLp.toLp 2 (x', y'))
      have hinner : ⟪WithLp.toLp 2 (gx (WithLp.toLp 2 (x, yStar)), gy (WithLp.toLp 2 (x, yStar))),
          WithLp.toLp 2 (x', y') - WithLp.toLp 2 (x, yStar)⟫ =
          ⟪gx (WithLp.toLp 2 (x, yStar)), x' - x⟫ := by simp [WithLp.prod_inner_apply, hgy0]
      have hnsq : ‖WithLp.toLp 2 (x', y') - WithLp.toLp 2 (x, yStar)‖ ^ 2 ≤
          (1 + (l / μ₂) ^ 2) * ‖x' - x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
        rw [norm_sub_rev y' yStar]
        rw [norm_sub_rev x x'] at hdist_y
        have hysq : ‖yStar - y'‖ ^ 2 ≤ ((l / μ₂) * ‖x' - x‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _)
            (mul_nonneg (div_nonneg hF.nonneg h2pl.2.1.le) (norm_nonneg _))).2 hdist_y
        nlinarith
      rw [hinner] at hupp
      have hmul : l / 2 * ‖WithLp.toLp 2 (x', y') - WithLp.toLp 2 (x, yStar)‖ ^ 2 ≤
          C * ‖x' - x‖ ^ 2 := by
        calc l / 2 * ‖WithLp.toLp 2 (x', y') - WithLp.toLp 2 (x, yStar)‖ ^ 2
            ≤ l / 2 * ((1 + (l / μ₂) ^ 2) * ‖x' - x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hnsq (div_nonneg hF.nonneg zero_le_two)
          _ = C * ‖x' - x‖ ^ 2 := by ring
      linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := c / (C + 1)
  have hδ : 0 < δ := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
  have hdx : ‖x' - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
  have hCδ : C * ‖x' - x‖ ≤ c := by
    have h1 : C * ‖x' - x‖ ≤ C * δ := mul_le_mul_of_nonneg_left hdx.le hC_nonneg
    have h2 : C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have h3 : (C + 1) * δ = c := mul_div_cancel₀ c (by linarith)
    linarith
  calc ‖bestResponse F x' - bestResponse F x -
          innerSL ℝ (gx (WithLp.toLp 2 (x, yStar))) (x' - x)‖
      ≤ C * ‖x' - x‖ ^ 2 := hquad x'
    _ = (C * ‖x' - x‖) * ‖x' - x‖ := by ring
    _ ≤ c * ‖x' - x‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg _)

/-- Independence of the `x`-gradient along `argmaxSet F x`: any two inner maximizers
`y₁, y₂ ∈ argmaxSet F x` give the same partial gradient `gx (x, y₁) = gx (x, y₂)`. -/
theorem gx_eq_of_mem_argmaxSet [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {x : E₁} {y₁ y₂ : E₂}
    (hy₁ : y₁ ∈ argmaxSet F x) (hy₂ : y₂ ∈ argmaxSet F x) :
    gx (WithLp.toLp 2 (x, y₁)) = gx (WithLp.toLp 2 (x, y₂)) :=
  innerSL_inj.mp ((hasFDerivAt_bestResponse hF h2pl x hy₁).unique
    (hasFDerivAt_bestResponse hF h2pl x hy₂))

/-- **Smoothness of the best response**: for any maximizer
selector `ySel : E₁ → E₂` with `∀ x, ySel x ∈ argmaxSet F x`, `bestResponse F` is
`(l + l ^ 2 / μ₂)`-smooth with gradient `fun x ↦ gx (WithLp.toLp 2 (x, ySel x))`. -/
theorem hasLipschitzGrad_bestResponse [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {ySel : E₁ → E₂}
    (hySel : ∀ x : E₁, ySel x ∈ argmaxSet F x) :
    TauCeti.HasLipschitzGrad (l + l ^ 2 / μ₂) (bestResponse F)
      (fun x ↦ gx (WithLp.toLp 2 (x, ySel x))) := by
  refine ⟨by have := hF.nonneg; have := h2pl.2.1; positivity,
    fun x ↦ hasFDerivAt_bestResponse hF h2pl x (hySel x), fun x₁ x₂ ↦ ?_⟩
  dsimp only
  obtain ⟨y₂, hy₂, hdist_y⟩ := exists_mem_argmaxSet_dist_le hF h2pl (x₂ := x₂) (hySel x₁)
  rw [gx_eq_of_mem_argmaxSet hF h2pl (hySel x₂) hy₂]
  have h1 : ‖gx (WithLp.toLp 2 (x₁, ySel x₁)) - gx (WithLp.toLp 2 (x₂, y₂))‖ ≤
      l * ‖WithLp.toLp 2 (x₁, ySel x₁) - WithLp.toLp 2 (x₂, y₂)‖ :=
    (norm_fst_le_prod_L2 _ _).trans
      (hF.lipschitz (WithLp.toLp 2 (x₁, ySel x₁)) (WithLp.toLp 2 (x₂, y₂)))
  calc ‖gx (WithLp.toLp 2 (x₁, ySel x₁)) - gx (WithLp.toLp 2 (x₂, y₂))‖
      ≤ l * ‖WithLp.toLp 2 (x₁, ySel x₁) - WithLp.toLp 2 (x₂, y₂)‖ := h1
    _ ≤ l * (‖x₁ - x₂‖ + ‖ySel x₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left (norm_prod_L2_le_add (x₁ - x₂) (ySel x₁ - y₂)) hF.nonneg
    _ ≤ l * (‖x₁ - x₂‖ + (l / μ₂) * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hdist_y _) hF.nonneg
    _ = (l + l ^ 2 / μ₂) * ‖x₁ - x₂‖ := by ring

/-- Existence of a global minimizer of `bestResponse F` under smoothness and 2PL. -/
theorem argminBestResponse_nonempty [CompleteSpace E₁] [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) :
    (argminBestResponse F).Nonempty := by
  let ySel : E₁ → E₂ := fun x ↦ Classical.choose (h2pl.2.2.1 x)
  have hySel : ∀ x : E₁, ySel x ∈ argmaxSet F x := fun x ↦ Classical.choose_spec (h2pl.2.2.1 x)
  exact (pl_quadraticGrowth (fun x ↦ hasFDerivAt_bestResponse hF h2pl x (hySel x))
    (isPolyakLojasiewicz_bestResponse h2pl hySel)).1

end BestResponseProperties

/-! ### Section 4: Equivalent Optimality Conditions (`app-lem:2pl-eq-optimal`) -/

section OptimalityEquivalence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private lemma isStationaryPoint_of_isMinimaxPoint [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) {z : WithLp 2 (E₁ × E₂)}
    (hz : IsMinimaxPoint F z) : IsStationaryPoint gx gy z := by
  have hz_eq : WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) = z := rfl
  refine ⟨?_, ?_⟩
  · have hd := hasFDerivAt_bestResponse hF h2pl (WithLp.ofLp z).1 hz.2
    rw [hz_eq] at hd
    exact grad_eq_zero_of_isMinOn hd hz.1
  · have hgy := (mem_argmaxSet_iff_gy_eq_zero hF h2pl (WithLp.ofLp z).1 (WithLp.ofLp z).2).1 hz.2
    rwa [hz_eq] at hgy

/-- **Equivalence of global minimax points and saddle points under 2PL**. -/
theorem isMinimaxPoint_iff_isSaddlePoint [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (z : WithLp 2 (E₁ × E₂)) :
    IsMinimaxPoint F z ↔ IsSaddlePoint F z :=
  ⟨fun h ↦ isSaddlePoint_of_isStationaryPoint h2pl (isStationaryPoint_of_isMinimaxPoint hF h2pl h),
    isMinimaxPoint_of_isSaddlePoint h2pl⟩

/-- **Equivalence of saddle points and stationary points under 2PL**. -/
theorem isSaddlePoint_iff_isStationaryPoint [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (z : WithLp 2 (E₁ × E₂)) :
    IsSaddlePoint F z ↔ IsStationaryPoint gx gy z :=
  ⟨fun h ↦ isStationaryPoint_of_isMinimaxPoint hF h2pl (isMinimaxPoint_of_isSaddlePoint h2pl h),
    isSaddlePoint_of_isStationaryPoint h2pl⟩

/-- **Equivalence of global minimax points and stationary points under 2PL**. -/
theorem isMinimaxPoint_iff_isStationaryPoint [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (z : WithLp 2 (E₁ × E₂)) :
    IsMinimaxPoint F z ↔ IsStationaryPoint gx gy z :=
  (isMinimaxPoint_iff_isSaddlePoint hF h2pl z).trans
    (isSaddlePoint_iff_isStationaryPoint hF h2pl z)

/-- Existence of a saddle point under smoothness and 2PL. -/
theorem saddleSet_nonempty [CompleteSpace E₁] [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) :
    (saddleSet F).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := argminBestResponse_nonempty hF h2pl
  obtain ⟨yStar, hyStar⟩ := h2pl.2.2.1 xStar
  exact ⟨WithLp.toLp 2 (xStar, yStar),
    (isMinimaxPoint_iff_isSaddlePoint hF h2pl _).1 ⟨hxStar, hyStar⟩⟩

end OptimalityEquivalence

/-! ### Section 5: Closedness of Optimality Sets (`app-lem:2pl-saddle-closed`) -/

section SaddleClosed

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The minimizer set `argminBestResponse F` of the best response is closed. -/
theorem isClosed_argminBestResponse [CompleteSpace E₁] [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) :
    IsClosed (argminBestResponse F) := by
  obtain ⟨x₀, hx₀⟩ := argminBestResponse_nonempty hF h2pl
  have heq : argminBestResponse F = bestResponse F ⁻¹' Iic (bestResponseMin F) := by
    ext x
    rw [mem_argminBestResponse_iff, mem_preimage, mem_Iic,
      bestResponseMin_eq_of_mem_argminBestResponse hx₀]
    exact ⟨fun hx ↦ hx x₀, fun hx x' ↦ hx.trans ((mem_argminBestResponse_iff.1 hx₀) x')⟩
  have hcont : Continuous (bestResponse F) := continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨y, hy⟩ := h2pl.2.2.1 x
    exact (hasFDerivAt_bestResponse hF h2pl x hy).continuousAt
  exact heq ▸ isClosed_Iic.preimage hcont

/-- The saddle set `saddleSet F` is closed. -/
theorem isClosed_saddleSet [FiniteDimensional ℝ E₂] {l μ₁ μ₂ : ℝ}
    {F : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) :
    IsClosed (saddleSet F) := by
  have heq : saddleSet F = (fun z ↦ WithLp.toLp 2 (gx z, gy z)) ⁻¹' {0} := by
    ext z
    rw [mem_saddleSet_iff, isSaddlePoint_iff_isStationaryPoint hF h2pl z, isStationaryPoint_iff,
      mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hx, hy⟩ ↦ (WithLp.equiv 2 (E₁ × E₂)).injective (by ext <;> simp [hx, hy]),
      fun h0 ↦ ?_⟩
    have h0' := congrArg (WithLp.equiv 2 (E₁ × E₂)) h0
    exact ⟨congrArg Prod.fst h0', congrArg Prod.snd h0'⟩
  exact heq ▸ isClosed_singleton.preimage hF.continuous_grad

/-- Attainment of the distance to the saddle set in finite dimensions: for every `z`, there
exists `zStar ∈ saddleSet F` with
`dist z zStar = Metric.infDist z (saddleSet F)`. -/
theorem exists_saddlePoint_dist_eq_infDist [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {l μ₁ μ₂ : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (z : WithLp 2 (E₁ × E₂)) :
    ∃ zStar ∈ saddleSet F, dist z zStar = Metric.infDist z (saddleSet F) := by
  have : FiniteDimensional ℝ (WithLp 2 (E₁ × E₂)) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm
  obtain ⟨zStar, hzStar, hdist⟩ :=
    (isClosed_saddleSet hF h2pl).exists_infDist_eq_dist (saddleSet_nonempty hF h2pl) z
  exact ⟨zStar, hzStar, hdist.symm⟩

end SaddleClosed

/-! ### Section 6: Lyapunov Bound on Squared Distance (`app-lem:2pl-lyapunov-dist`) -/

section LyapunovDistBound

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- **Repaired Lyapunov upper bound on squared distance to the saddle set**
(, using the sharp `l / μ₂` maximizer Lipschitz constant):
for `lam > 0`, `Metric.infDist z (saddleSet F) ^ 2` is bounded by
`max ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) (4 / (lam * μ₂)) * lyapunov F lam z`. -/
theorem infDist_saddleSet_sq_le_lyapunov [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {l μ₁ μ₂ lam : ℝ} {F : WithLp 2 (E₁ × E₂) → ℝ}
    {gx : WithLp 2 (E₁ × E₂) → E₁} {gy : WithLp 2 (E₁ × E₂) → E₂}
    (hF : TauCeti.HasLipschitzGrad l F (fun z ↦ WithLp.toLp 2 (gx z, gy z)))
    (h2pl : IsTwoSidedPL μ₁ μ₂ F gx gy) (hlam : 0 < lam) (z : WithLp 2 (E₁ × E₂)) :
    Metric.infDist z (saddleSet F) ^ 2 ≤
      max ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) (4 / (lam * μ₂)) * lyapunov F lam z := by
  let x : E₁ := (WithLp.ofLp z).1
  let y : E₂ := (WithLp.ofLp z).2
  have hz_eq : WithLp.toLp 2 (x, y) = z := rfl
  let ySel : E₁ → E₂ := fun u ↦ Classical.choose (h2pl.2.2.1 u)
  have hySel : ∀ u : E₁, ySel u ∈ argmaxSet F u := fun u ↦ Classical.choose_spec (h2pl.2.2.1 u)
  have hpl_phi := isPolyakLojasiewicz_bestResponse h2pl hySel
  obtain ⟨xStar, hxStar, -, hqg_x⟩ := pl_quadraticGrowth_exists_proj
    (fun u ↦ hasFDerivAt_bestResponse hF h2pl u (hySel u)) hpl_phi x
  obtain ⟨yHat, hyHat_min, -, hqg_y⟩ :=
    pl_quadraticGrowth_exists_proj (hasFDerivAt_neg_snd hF x)
      (isPolyakLojasiewicz_neg_snd h2pl x) y
  have hyHat : yHat ∈ argmaxSet F x := mem_argmaxSet_iff.2 fun y' ↦ by
    have h : -F (WithLp.toLp 2 (x, yHat)) ≤ -F (WithLp.toLp 2 (x, y')) := hyHat_min (mem_univ y')
    linarith
  obtain ⟨yStar, hyStar, hdist_y⟩ := exists_mem_argmaxSet_dist_le hF h2pl (x₂ := xStar) hyHat
  let zStar : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (xStar, yStar)
  have hzStar : zStar ∈ saddleSet F :=
    (isMinimaxPoint_iff_isSaddlePoint hF h2pl zStar).1 ⟨hxStar, hyStar⟩
  have hμ₁ : 0 < μ₁ := h2pl.1
  have hμ₂ : 0 < μ₂ := h2pl.2.1
  have hx_bound : ‖x - xStar‖ ^ 2 ≤ (2 / μ₁) * (bestResponse F x - bestResponseMin F) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ₁]; linarith
  have hy_bound : ‖y - yHat‖ ^ 2 ≤ (2 / μ₂) * (bestResponse F x - F z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ₂, ← hz_eq]; linarith
  have htri : ‖y - yStar‖ ≤ ‖y - yHat‖ + (l / μ₂) * ‖x - xStar‖ :=
    calc ‖y - yStar‖ = ‖(y - yHat) + (yHat - yStar)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - yHat‖ + ‖yHat - yStar‖ := norm_add_le _ _
      _ ≤ ‖y - yHat‖ + (l / μ₂) * ‖x - xStar‖ := add_le_add_right hdist_y _
  have hyStar_sq : ‖y - yStar‖ ^ 2 ≤
      2 * ‖y - yHat‖ ^ 2 + (2 * l ^ 2 / μ₂ ^ 2) * ‖x - xStar‖ ^ 2 := by
    have h1 : ‖y - yStar‖ ^ 2 ≤ (‖y - yHat‖ + (l / μ₂) * ‖x - xStar‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _)
        (add_nonneg (norm_nonneg _)
          (mul_nonneg (div_nonneg hF.nonneg hμ₂.le) (norm_nonneg _)))).2 htri
    have h2 : 2 * ((l / μ₂) * ‖x - xStar‖) ^ 2 = (2 * l ^ 2 / μ₂ ^ 2) * ‖x - xStar‖ ^ 2 := by ring
    nlinarith [sq_nonneg (‖y - yHat‖ - (l / μ₂) * ‖x - xStar‖)]
  have hz_sq : ‖z - zStar‖ ^ 2 ≤
      (2 * l ^ 2 / μ₂ ^ 2 + 1) * ‖x - xStar‖ ^ 2 + 2 * ‖y - yHat‖ ^ 2 := by
    have hprod : ‖z - zStar‖ ^ 2 = ‖x - xStar‖ ^ 2 + ‖y - yStar‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    linarith
  have hphi_sub : 0 ≤ bestResponse F x - bestResponseMin F := hpl_phi.sub_nonneg x
  have hgap_sub : 0 ≤ bestResponse F x - F z := by
    rw [bestResponse_eq_of_mem_argmaxSet hyHat, ← hz_eq]
    linarith [(mem_argmaxSet_iff.1 hyHat) y]
  have hterm1 : (2 * l ^ 2 / μ₂ ^ 2 + 1) * ‖x - xStar‖ ^ 2 ≤
      ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) * (bestResponse F x - bestResponseMin F) := by
    calc (2 * l ^ 2 / μ₂ ^ 2 + 1) * ‖x - xStar‖ ^ 2
        ≤ (2 * l ^ 2 / μ₂ ^ 2 + 1) * ((2 / μ₁) * (bestResponse F x - bestResponseMin F)) :=
          mul_le_mul_of_nonneg_left hx_bound (by positivity)
      _ = ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) * (bestResponse F x - bestResponseMin F) := by ring
  have hterm2 : 2 * ‖y - yHat‖ ^ 2 ≤ (4 / (lam * μ₂)) * (lam * (bestResponse F x - F z)) := by
    have heq : (4 / (lam * μ₂)) * (lam * (bestResponse F x - F z)) =
        2 * ((2 / μ₂) * (bestResponse F x - F z)) := by field_simp [hlam.ne', hμ₂.ne']; ring
    linarith
  have hmax1 := mul_le_mul_of_nonneg_right
    (le_max_left ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) (4 / (lam * μ₂))) hphi_sub
  have hmax2 := mul_le_mul_of_nonneg_right
    (le_max_right ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) (4 / (lam * μ₂)))
    (mul_nonneg hlam.le hgap_sub)
  have hz_lyap : ‖z - zStar‖ ^ 2 ≤
      max ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) (4 / (lam * μ₂)) * lyapunov F lam z := by
    rw [lyapunov_apply]
    change ‖z - zStar‖ ^ 2 ≤ max ((2 / μ₁) * (2 * l ^ 2 / μ₂ ^ 2 + 1)) (4 / (lam * μ₂)) *
      ((bestResponse F x - bestResponseMin F) + lam * (bestResponse F x - F z))
    linarith
  have hinf_le : Metric.infDist z (saddleSet F) ^ 2 ≤ ‖z - zStar‖ ^ 2 :=
    (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).2
      (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hzStar)
  exact hinf_le.trans hz_lyap

end LyapunovDistBound

/-! ### Section 7: Four-Dimensional Unbounded 2PL Example (`supplement.tex:1009-1029`) -/

section Unbounded2PLExample

/-- Four-dimensional smooth two-sided PL objective
`f(x, y) = ((x₀ + x₁)^2 - (y₀ + y₁)^2) / 2` on `WithLp 2 (ℝ² × ℝ²)` whose saddle set is an
unbounded proper subset (`supplement.tex:1009-1029`). -/
noncomputable def unbounded2PLObj
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (((WithLp.ofLp z).1 0 + (WithLp.ofLp z).1 1) ^ 2 -
    ((WithLp.ofLp z).2 0 + (WithLp.ofLp z).2 1) ^ 2) / 2

/-- Definitional equality for `unbounded2PLObj`. -/
theorem unbounded2PLObj_def :
    unbounded2PLObj = fun z ↦
      (((WithLp.ofLp z).1 0 + (WithLp.ofLp z).1 1) ^ 2 -
        ((WithLp.ofLp z).2 0 + (WithLp.ofLp z).2 1) ^ 2) / 2 :=
  rfl

/-- Evaluation formula for `unbounded2PLObj`. -/
@[simp, grind =]
theorem unbounded2PLObj_apply
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    unbounded2PLObj z =
      (((WithLp.ofLp z).1 0 + (WithLp.ofLp z).1 1) ^ 2 -
        ((WithLp.ofLp z).2 0 + (WithLp.ofLp z).2 1) ^ 2) / 2 :=
  rfl

/-- Partial `x`-gradient of `unbounded2PLObj`: `∇_x f(x, y) = (x₀ + x₁, x₀ + x₁)`. -/
def unbounded2PLGradX
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (WithLp.ofLp z).1 0 + (WithLp.ofLp z).1 1)

/-- Partial `y`-gradient of `unbounded2PLObj`: `∇_y f(x, y) = -(y₀ + y₁, y₀ + y₁)`. -/
def unbounded2PLGradY
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ -((WithLp.ofLp z).2 0 + (WithLp.ofLp z).2 1))

private def onesVec2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

private lemma inner_onesVec2 (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪onesVec2, u⟫ = u 0 + u 1 := by
  simp [onesVec2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private lemma norm_sq_euclid2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The four-dimensional witness `unbounded2PLObj` is `2`-smooth with partial gradients
`(unbounded2PLGradX, unbounded2PLGradY)`. -/
theorem hasLipschitzGrad_unbounded2PLObj :
    TauCeti.HasLipschitzGrad 2 unbounded2PLObj
      (fun z ↦ WithLp.toLp 2 (unbounded2PLGradX z, unbounded2PLGradY z)) := by
  refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · let Lx : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (innerSL ℝ onesVec2).comp (WithLp.fstL 2 ℝ _ _)
    let Ly : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (innerSL ℝ onesVec2).comp (WithLp.sndL 2 ℝ _ _)
    have hLx : ∀ w, Lx w = (WithLp.ofLp w).1 0 + (WithLp.ofLp w).1 1 := fun w ↦ by
      simp [Lx, inner_onesVec2]
    have hLy : ∀ w, Ly w = (WithLp.ofLp w).2 0 + (WithLp.ofLp w).2 1 := fun w ↦ by
      simp [Ly, inner_onesVec2]
    have hdx : HasFDerivAt (fun w ↦ (Lx w) ^ 2) ((2 * Lx z) • Lx) z := by
      have hmul := (Lx.hasFDerivAt (x := z)).mul (Lx.hasFDerivAt (x := z))
      convert hmul using 1
      · funext w; simp [sq]
      · ext v; simp; ring
    have hdy : HasFDerivAt (fun w ↦ (Ly w) ^ 2) ((2 * Ly z) • Ly) z := by
      have hmul := (Ly.hasFDerivAt (x := z)).mul (Ly.hasFDerivAt (x := z))
      convert hmul using 1
      · funext w; simp [sq]
      · ext v; simp; ring
    have hsub := (hdx.sub hdy).const_mul (2⁻¹ : ℝ)
    convert hsub using 1
    · funext w
      change (((WithLp.ofLp w).1 0 + (WithLp.ofLp w).1 1) ^ 2 -
        ((WithLp.ofLp w).2 0 + (WithLp.ofLp w).2 1) ^ 2) / 2 = 2⁻¹ * (Lx w ^ 2 - Ly w ^ 2)
      rw [hLx, hLy]; ring
    · ext v
      simp only [innerSL_apply_apply, WithLp.prod_inner_apply, smul_apply, sub_apply,
        smul_eq_mul, hLx, hLy, unbounded2PLGradX, unbounded2PLGradY,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
      ring
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [norm_sq_euclid2, norm_sq_euclid2, norm_sq_euclid2, norm_sq_euclid2]
    simp only [unbounded2PLGradX, unbounded2PLGradY, PiLp.sub_apply]
    change ((z₁.ofLp.1 0 + z₁.ofLp.1 1) - (z₂.ofLp.1 0 + z₂.ofLp.1 1)) ^ 2 +
        ((z₁.ofLp.1 0 + z₁.ofLp.1 1) - (z₂.ofLp.1 0 + z₂.ofLp.1 1)) ^ 2 +
        ((-(z₁.ofLp.2 0 + z₁.ofLp.2 1) - -(z₂.ofLp.2 0 + z₂.ofLp.2 1)) ^ 2 +
        (-(z₁.ofLp.2 0 + z₁.ofLp.2 1) - -(z₂.ofLp.2 0 + z₂.ofLp.2 1)) ^ 2) ≤
      2 ^ 2 * (((z₁.ofLp.1 0 - z₂.ofLp.1 0) ^ 2 + (z₁.ofLp.1 1 - z₂.ofLp.1 1) ^ 2) +
        ((z₁.ofLp.2 0 - z₂.ofLp.2 0) ^ 2 + (z₁.ofLp.2 1 - z₂.ofLp.2 1) ^ 2))
    nlinarith [sq_nonneg ((z₁.ofLp.1 0 - z₂.ofLp.1 0) - (z₁.ofLp.1 1 - z₂.ofLp.1 1)),
      sq_nonneg ((z₁.ofLp.2 0 - z₂.ofLp.2 0) - (z₁.ofLp.2 1 - z₂.ofLp.2 1))]

/-- The four-dimensional witness `unbounded2PLObj` satisfies `IsTwoSidedPL 2 2`. -/
theorem isTwoSidedPL_unbounded2PLObj :
    IsTwoSidedPL 2 2 unbounded2PLObj unbounded2PLGradX unbounded2PLGradY := by
  have hmax0 : ∀ x : EuclideanSpace ℝ (Fin 2), (0 : EuclideanSpace ℝ (Fin 2)) ∈
      argmaxSet unbounded2PLObj x := fun x ↦ mem_argmaxSet_iff.2 fun y' ↦ by
    simp only [unbounded2PLObj_apply, PiLp.zero_apply, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    nlinarith [sq_nonneg (y' 0 + y' 1)]
  have hmin0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun x' ↦ unbounded2PLObj (WithLp.toLp 2 (x', y))) Set.univ 0 := fun y x' _ ↦ by
    change unbounded2PLObj (WithLp.toLp 2 (0, y)) ≤ unbounded2PLObj (WithLp.toLp 2 (x', y))
    simp only [unbounded2PLObj_apply, PiLp.zero_apply, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub]
    nlinarith [sq_nonneg (x' 0 + x' 1)]
  refine ⟨by norm_num, by norm_num, fun x ↦ ⟨0, hmax0 x⟩, fun y ↦ ⟨0, hmin0 y⟩, ?_, ?_⟩
  · intro x y
    have hsInf : sInf ((fun x' ↦ unbounded2PLObj (WithLp.toLp 2 (x', y))) '' Set.univ) =
        -((y 0 + y 1) ^ 2) / 2 :=
      le_antisymm
        (csInf_le ⟨-((y 0 + y 1) ^ 2) / 2, by
            rintro _ ⟨x', -, rfl⟩; simpa [unbounded2PLObj] using hmin0 y (mem_univ x')⟩
          ⟨0, mem_univ 0, by simp [unbounded2PLObj]⟩)
        (le_csInf ⟨-((y 0 + y 1) ^ 2) / 2, 0, mem_univ 0, by simp [unbounded2PLObj]⟩
          (by rintro _ ⟨x', -, rfl⟩; simpa [unbounded2PLObj] using hmin0 y (mem_univ x')))
    rw [hsInf, unbounded2PLObj_apply, norm_sq_euclid2]
    simp only [unbounded2PLGradX, WithLp.ofLp_toLp]
    linarith
  · intro x y
    rw [bestResponse_eq_of_mem_argmaxSet (hmax0 x), unbounded2PLObj_apply, unbounded2PLObj_apply,
      norm_sq_euclid2]
    simp only [unbounded2PLGradY, WithLp.ofLp_toLp, PiLp.zero_apply, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    linarith

/-- Exact characterization of the saddle set of `unbounded2PLObj`:
`z ∈ saddleSet unbounded2PLObj ↔ x₀ + x₁ = 0 ∧ y₀ + y₁ = 0`. -/
theorem mem_saddleSet_unbounded2PLObj_iff
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    z ∈ saddleSet unbounded2PLObj ↔
      (WithLp.ofLp z).1 0 + (WithLp.ofLp z).1 1 = 0 ∧
        (WithLp.ofLp z).2 0 + (WithLp.ofLp z).2 1 = 0 := by
  rw [mem_saddleSet_iff,
    isSaddlePoint_iff_isStationaryPoint hasLipschitzGrad_unbounded2PLObj
      isTwoSidedPL_unbounded2PLObj z, isStationaryPoint_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨?_, ?_⟩⟩
  · have hx0 : unbounded2PLGradX z 0 = 0 := by rw [hx]; rfl
    have hy0 : unbounded2PLGradY z 0 = 0 := by rw [hy]; rfl
    simp only [unbounded2PLGradX, unbounded2PLGradY, WithLp.ofLp_toLp, neg_eq_zero] at hx0 hy0
    exact ⟨hx0, hy0⟩
  · ext i
    change (WithLp.ofLp z).1 0 + (WithLp.ofLp z).1 1 = 0
    exact hx
  · ext i
    change -((WithLp.ofLp z).2 0 + (WithLp.ofLp z).2 1) = 0
    rw [hy, neg_zero]

/-- The saddle set of `unbounded2PLObj` is unbounded (`supplement.tex:1009-1029`). -/
theorem not_isBounded_saddleSet_unbounded2PLObj :
    ¬ Bornology.IsBounded (saddleSet unbounded2PLObj) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let t : ℝ := |R| + 1
  let zR : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![t, -t], 0)
  have hzR_mem : zR ∈ saddleSet unbounded2PLObj :=
    (mem_saddleSet_unbounded2PLObj_iff zR).2 (by simp [zR])
  have hnorm_le : ‖zR‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hzR_mem
  have hnorm_sq : ‖zR‖ ^ 2 = 2 * t ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [zR, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [norm_sq_euclid2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hR_nonneg : 0 ≤ R := (norm_nonneg zR).trans hnorm_le
  have hsq_le : ‖zR‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg zR) hR_nonneg).2 hnorm_le
  have ht_ge : R + 1 ≤ t := by dsimp only [t]; linarith [le_abs_self R]
  nlinarith

/-- The saddle set of `unbounded2PLObj` is a proper subset of the ambient space. -/
theorem saddleSet_unbounded2PLObj_ne_univ :
    saddleSet unbounded2PLObj ≠ Set.univ := by
  intro huniv
  let z₁ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![(1 : ℝ), 0], 0)
  have hmem : z₁ ∈ saddleSet unbounded2PLObj := huniv ▸ mem_univ z₁
  have h1 : (1 : ℝ) + 0 = 0 := by simpa [z₁] using ((mem_saddleSet_unbounded2PLObj_iff z₁).1 hmem).1
  norm_num at h1

end Unbounded2PLExample

end Papers.arxiv_2206_02953
