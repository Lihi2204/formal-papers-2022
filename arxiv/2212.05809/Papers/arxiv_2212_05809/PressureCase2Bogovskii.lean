/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.BogovskiiRect2D
public import Papers.arxiv_2212_05809.Cylindrical
public import Papers.arxiv_2212_05809.CylindricalBoxIntegrals
public import Papers.arxiv_2212_05809.CutoffEnergyPolar
public import Papers.arxiv_2212_05809.Poincare

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# 2D Rectilinear Bogovskii Potential and Box Integration Helpers for Case (ii)

Provides the `θ`-independent 2D Bogovskii potential `Ψ_R = (Ψ_R^r, Ψ_R^z)` on `(R - 1, R) × (0, 1)`
with weak-derivative `L²` bounds and integration-by-parts identities, together with cylindrical box
integration and weighted `L²` bounds used in the Case (ii) pressure flux estimate of
`arXiv:2212.05809`.

## Main declarations

* `Papers.arxiv_2212_05809.BogovskiiRect2DPair`,
  `Papers.arxiv_2212_05809.exists_bogovskii_rect2D_pair`:
  2D Bogovskii vector potential and weak partial derivatives on `(R - 1, R) × (0, 1)` with `L²`
  bounds and integration-by-parts identities.
* `Papers.arxiv_2212_05809.sqrt_boxIntP_sq_le_sqrt_div_r`,
  `Papers.arxiv_2212_05809.annulusDirichletEnergy_piecesP`,
  `Papers.arxiv_2212_05809.swap_r_theta_boxIntP`:
  weighted `L²` estimates and box integral Fubini helpers.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.2
(lines 482--501):
* `θ`-independent 2D Bogovskii representation `\eqref{eq: divV=rur_case2}`--`\eqref{eq: I3_case2}`:
  `BogovskiiRect2DPair`, `exists_bogovskii_rect2D_pair`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Real

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section Helpers

/-- Standard basis vector `e_i` in `ℝ³`. -/
abbrev e3P2 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

private abbrev W1pSqP := TauCeti.W1p volume unitSquareOpen 2

/-- Globally continuous radial reciprocal `(max 1 r)⁻¹` agreeing with `r⁻¹` for `r ≥ 1`. -/
def invR (r : ℝ) : ℝ := (max 1 r)⁻¹

/-- Continuity of `invR` in the radial coordinate `q.1.1`. -/
lemma continuous_invR : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ invR q.1.1) :=
  (continuous_const.max (continuous_fst.comp continuous_fst)).inv₀ fun q ↦ by
    dsimp; linarith [le_max_left (1 : ℝ) q.1.1]

/-- `invR r` equals `r⁻¹` whenever `1 ≤ r`. -/
lemma invR_eq_inv {r : ℝ} (hr : 1 ≤ r) : invR r = r⁻¹ := by
  dsimp only [invR]; rw [max_eq_right hr]

/-- Smoothness of the cylindrical components `(u^r, u^θ, u^z)` in `(r, θ, z)` for smooth `u`. -/
lemma contDiff_cylComps3
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylRadialComp u q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylSwirlComp u q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylAxialComp u q.1.1 q.1.2 q.2) :=
  ⟨contDiff_cylRadialCompP hu, contDiff_cylSwirlCompP hu, contDiff_cylAxialCompP hu⟩

/-- Smoothness of the 2D slice `(r, z) ↦ cylRadialComp u r 0 z` for smooth `u`. -/
lemma contDiff_cylRadialComp2D
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ cylRadialComp u q.1 0 q.2) :=
  (contDiff_cylRadialCompP hu).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)

/-- Smoothness of the cylindrical partial derivatives `(∂_r g, ∂_θ g, ∂_z g)` for smooth `g`. -/
lemma contDiff_cylPartials {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialR g q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta g q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialZ g q.1.1 q.1.2 q.2) :=
  ⟨contDiff_cylPartialR hg, contDiff_cylPartialTheta hg, contDiff_cylPartialZ hg⟩

/-- Integrability on the compact 3D box `boxDomP R` of any continuous function. -/
lemma integrableOn_box3D_of_continuous {R : ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2)) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2) (boxDomP R) volume :=
  integrableOn_box3DP_of_continuous hc

private lemma integrableOn_box3D_mul_r {R : ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2)) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2 * q.1.1) (boxDomP R) volume :=
  integrableOn_box3DP_of_continuous (h := fun r θ z ↦ h r θ z * r)
    (hc.mul (continuous_fst.comp continuous_fst))

/-- Pulls a leading minus sign out of `boxIntP R (fun r θ z ↦ -f r θ z * g r θ z)`. -/
lemma boxIntP_neg_left (R : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) :
    boxIntP R (fun r θ z ↦ -f r θ z * g r θ z) = -boxIntP R (fun r θ z ↦ f r θ z * g r θ z) := by
  simpa [neg_mul] using boxIntP_neg (R := R) (fun r θ z ↦ f r θ z * g r θ z)

/-- Converts the unweighted `L²` norm of `F` on `boxDomP R` into an `r`-weighted `L²` bound
with factor `√(2 / R)` when `R ≥ 2`. -/
lemma sqrt_boxIntP_sq_le_sqrt_div_r {R : ℝ} (hR : 2 ≤ R)
    {F : ℝ → ℝ → ℝ → ℝ} (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {E : ℝ} (hE : boxIntP R (fun r θ z ↦ F r θ z ^ 2 * r) ≤ E) :
    Real.sqrt (boxIntP R (fun r θ z ↦ F r θ z ^ 2)) ≤ Real.sqrt (2 / R) * Real.sqrt E := by
  have hR_pos : 0 < R := by linarith
  have hf_int : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2 ^ 2)
      (boxDomP R) volume :=
    integrableOn_box3DP_of_continuous (h := fun r θ z ↦ F r θ z ^ 2) (hFc.pow 2)
  have hg_int : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ (2 / R) * (F q.1.1 q.1.2 q.2 ^ 2 * q.1.1))
      (boxDomP R) volume :=
    (integrableOn_box3D_mul_r (R := R) (h := fun r θ z ↦ F r θ z ^ 2)
      (hFc.pow 2)).const_mul (2 / R)
  have hmono := boxIntP_mono hR
    (f := fun r θ z ↦ F r θ z ^ 2)
    (g := fun r θ z ↦ (2 / R) * (F r θ z ^ 2 * r))
    hf_int hg_int
    fun r hr θ _ z _ ↦ by
      have h1 : 1 ≤ (2 / R) * r :=
        (by field_simp [hR_pos.ne'] : (1 : ℝ) = (2 / R) * (R / 2)).le.trans
          (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity))
      calc F r θ z ^ 2
        _ = 1 * F r θ z ^ 2 := (one_mul _).symm
        _ ≤ ((2 / R) * r) * F r θ z ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (2 / R) * (F r θ z ^ 2 * r) := by ring
  simp_rw [boxIntP_def, intervalIntegral.integral_const_mul, ← boxIntP_def] at hmono
  exact (Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_left hE (by positivity)))).trans_eq
    (Real.sqrt_mul (by positivity) E)

/-- Bounds the individual `u` and `b` cylindrical Dirichlet energies on `boxDomP R` by
`annulusDirichletEnergy u b R`. -/
lemma annulusDirichletEnergy_piecesP
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 2 ≤ R) :
    Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) ≤
      Real.sqrt (annulusDirichletEnergy u b R) ∧
    Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)) ≤
      Real.sqrt (annulusDirichletEnergy u b R) := by
  have hpol : annulusDirichletEnergy u b R =
      boxIntP R (fun r θ z ↦
        gradNormSq3 u (cylPoint r θ z) * r + gradNormSq3 b (cylPoint r θ z) * r) := by
    rw [annulusDirichletEnergy_def,
      integral_slabAnnulus_eq_polar (F := fun x ↦ gradNormSq3 u x + gradNormSq3 b x)
        ((continuous_gradNormSq3P hu).add (continuous_gradNormSq3P hb)) hR]
    exact boxIntP_congr R fun r _ θ _ z _ ↦ by ring
  rw [hpol, boxIntP_add hR
    (f := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
    (g := fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)
    (integrableOn_box3D_mul_r (h := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z))
      ((continuous_gradNormSq3P hu).comp continuous_cylPoint3P))
    (integrableOn_box3D_mul_r (h := fun r θ z ↦ gradNormSq3 b (cylPoint r θ z))
      ((continuous_gradNormSq3P hb).comp continuous_cylPoint3P))]
  have hEu := boxIntP_nonneg (R := R) (f := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
    fun r hr _ _ _ _ ↦ mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hEb := boxIntP_nonneg (R := R) (f := fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)
    fun r hr _ _ _ _ ↦ mul_nonneg (gradNormSq3_nonneg b _) (by linarith [hr.1])
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩

end Helpers

section BogovskiiFullRect2D

private def bogovskiiOpSqP : Lp ℝ 2 μSqP →L[ℝ] TauCeti.PDE.SobolevH10Vec unitSquareOpen :=
  Classical.choose exists_bogovskii_unitSquare

private lemma bogovskiiOpSqP_div (g : Lp ℝ 2 μSqP)
    (hmean : ∫ x in (unitSquareOpen : Set Euclid2P), (g : Euclid2P → ℝ) x = 0) :
    TauCeti.PDE.sobolevDivH10L (bogovskiiOpSqP g) = g :=
  Classical.choose_spec exists_bogovskii_unitSquare g hmean

/-- Positive operator-norm constant `‖bogovskiiOpSqP‖ + 1` for the 2D unit-square Bogovskii
operator. -/
def bogovskiiFullConst : ℝ := ‖bogovskiiOpSqP‖ + 1

/-- Positivity of `bogovskiiFullConst`. -/
lemma bogovskiiFullConst_pos : 0 < bogovskiiFullConst := by
  unfold bogovskiiFullConst; positivity

private def evalRect2DP (R : ℝ) (u : Lp ℝ 2 μSqP) (r z : ℝ) : ℝ :=
  (u : Euclid2P → ℝ) (toEuclid2P (r - (R - 1), z))

private lemma toEuclid2P_eta' (x : Euclid2P) : toEuclid2P (x 0, x 1) = x := by
  ext i; fin_cases i <;> rfl

private lemma measurable_evalRect2DP (R : ℝ) (u : Lp ℝ 2 μSqP) :
    Measurable (fun q : ℝ × ℝ ↦ evalRect2DP R u q.1 q.2) :=
  (Lp.stronglyMeasurable u).measurable.comp (measurableEmbedding_toEuclid2P.measurable.comp
    ((measurable_fst.sub measurable_const).prodMk measurable_snd))

private lemma integrableOn_sq_evalRect2DP (R : ℝ) (u : Lp ℝ 2 μSqP) :
    IntegrableOn (fun q : ℝ × ℝ ↦ evalRect2DP R u q.1 q.2 ^ 2) (rectDomP R) volume := by
  rw [← integrableOn_shift_rect2D_iffP R (g := fun r z ↦ evalRect2DP R u r z ^ 2)]
  have heq : (fun p : ℝ × ℝ ↦ evalRect2DP R u (R - 1 + p.1) p.2 ^ 2) =
      fun p : ℝ × ℝ ↦ (u : Euclid2P → ℝ) (toEuclid2P p) ^ 2 :=
    funext fun p ↦ by simp [evalRect2DP]
  rw [heq, ← integrableOn_unitSquareOpen_iffP (h := fun x : Euclid2P ↦ (u : Euclid2P → ℝ) x ^ 2)]
  exact (Lp.memLp u).integrable_sq

private lemma integral_sq_evalRect2DP (R : ℝ) (u : Lp ℝ 2 μSqP) :
    rectIntP R (fun r z ↦ evalRect2DP R u r z ^ 2) = ‖u‖ ^ 2 := by
  rw [← integral_shift_rect2DP R]
  have heq : ∀ s z,
      evalRect2DP R u (R - 1 + s) z ^ 2 = (u : Euclid2P → ℝ) (toEuclid2P (s, z)) ^ 2 :=
    fun s z ↦ by simp [evalRect2DP]
  simp_rw [heq]
  rw [← integral_unitSquareOpen_eqP (Lp.memLp u).integrable_sq, norm_sq_lp2_sqP]

private lemma contDiff_shift2DP {k : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ k (fun q : ℝ × ℝ ↦ f q.1 q.2)) (R : ℝ) :
    ContDiff ℝ k (fun x : Euclid2P ↦ f (R - 1 + x 0) (x 1)) :=
  hf.comp ((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma deriv_line_eq_fderivP2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) :
    deriv (fun t : ℝ ↦ g (x + t • v)) 0 = fderiv ℝ g x v := by
  have h1 : HasFDerivAt (fun t : ℝ ↦ t • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const v
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    simpa using (h1.const_add x).hasDerivAt
  have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt (0 : ℝ) hp).deriv

private lemma deriv_add_const_eqP2 {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c θ : ℝ) :
    deriv (fun φ ↦ g (φ + c)) θ = deriv g (θ + c) := by
  have hc : HasDerivAt (fun φ : ℝ ↦ g (φ + c)) (deriv g (θ + c) * 1) θ :=
    (hg (θ + c)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const c)
  simpa using hc.deriv

private lemma deriv_zero_add_constP2 {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) :
    deriv (fun t : ℝ ↦ g (c + t)) 0 = deriv g c := by
  have heq : (fun t : ℝ ↦ g (c + t)) = fun t ↦ g (t + c) := funext fun t ↦ by rw [add_comm]
  rw [heq, deriv_add_const_eqP2 hg c 0, zero_add]

private lemma fderiv_shift2DP_single {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2)) (R : ℝ) (x : Euclid2P) (i : Fin 2) :
    fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i (1 : ℝ)) =
      if i = 0 then deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0)
      else deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1) := by
  rw [← deriv_line_eq_fderivP2 (((contDiff_shift2DP hG R).differentiable one_ne_zero) x)]
  fin_cases i
  · change deriv (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1)) 0 =
      deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0)
    have hd : Differentiable ℝ (fun ρ : ℝ ↦ G ρ (x 1)) :=
      (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1)) =
        fun t ↦ G (R - 1 + x 0 + t) (x 1) := by
      funext t; simp [EuclideanSpace.single, add_assoc]
    rw [heqfn, deriv_zero_add_constP2 hd]
  · change deriv (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1)) 0 =
      deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1)
    have hd : Differentiable ℝ (fun ζ : ℝ ↦ G (R - 1 + x 0) ζ) :=
      (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0)
          ((x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1)) =
        fun t ↦ G (R - 1 + x 0) (x 1 + t) := by
      funext t; simp [EuclideanSpace.single]
    rw [heqfn, deriv_zero_add_constP2 hd]

private lemma integrableOn_rectDomP_of_unitSquareOpen2 (R : ℝ) {g : ℝ → ℝ → ℝ}
    (hh : IntegrableOn (fun x : Euclid2P ↦ g (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (rectDomP R) volume :=
  (integrableOn_shift_rect2D_iffP R).mp (integrableOn_unitSquareOpen_iffP.mp hh)

private lemma integrableOn_mul_evalRect2DP2 (R : ℝ) {c : ℝ → ℝ → ℝ}
    (hc : Continuous (fun q : ℝ × ℝ ↦ c q.1 q.2)) (u : Lp ℝ 2 μSqP) :
    IntegrableOn (fun q : ℝ × ℝ ↦ c q.1 q.2 * evalRect2DP R u q.1 q.2) (rectDomP R) volume := by
  have : IsFiniteMeasure μSqP := isFiniteMeasure_μSqP
  refine integrableOn_rectDomP_of_unitSquareOpen2 R
    (g := fun r z ↦ c r z * evalRect2DP R u r z) ?_
  have hc' : Continuous (fun x : Euclid2P ↦ c (R - 1 + x 0) (x 1)) :=
    hc.comp ((continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hint := (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
    hc').integrable_mul (Lp.memLp u)
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [evalRect2DP, toEuclid2P_eta']

private lemma ibp_w1pPartialDeriv_rect2DP (R : ℝ) (w : TauCeti.W1p0 volume unitSquareOpen 2)
    (i : Fin 2) {H : ℝ → ℝ → ℝ} (hH : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q.1 q.2)) :
    rectIntP R
        (fun r z ↦ H r z * evalRect2DP R (TauCeti.PDE.w1pPartialDerivL i (w : W1pSqP)) r z) =
      -rectIntP R (fun r z ↦
        (if i = 0 then deriv (fun ρ ↦ H ρ z) r else deriv (fun ζ ↦ H r ζ) z) *
          evalRect2DP R (TauCeti.W1p.value (w : W1pSqP)) r z) := by
  have : IsFiniteMeasure μSqP := isFiniteMeasure_μSqP
  have hibp := integral_mul_w1pPartialDerivL_eq_neg_integral_fderiv_mul
    bornology_isBounded_unitSquareOpen (contDiff_shift2DP hH R) i w
  have hL : rectIntP R (fun r z ↦
      H r z * evalRect2DP R (TauCeti.PDE.w1pPartialDerivL i (w : W1pSqP)) r z) =
      ∫ x in (unitSquareOpen : Set Euclid2P),
        H (R - 1 + x 0) (x 1) *
          (TauCeti.PDE.w1pPartialDerivL i (w : W1pSqP) : Euclid2P → ℝ) x := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_mul_evalRect2DP2 R hH.continuous _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta']
  have hR_int_sq : IntegrableOn (fun x : Euclid2P ↦
      (if i = 0 then deriv (fun ρ ↦ H ρ (x 1)) (R - 1 + x 0)
        else deriv (fun ζ ↦ H (R - 1 + x 0) ζ) (x 1)) *
        evalRect2DP R (TauCeti.W1p.value (w : W1pSqP)) (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume := by
    have hfd_int : IntegrableOn (fun x : Euclid2P ↦
        fderiv ℝ (fun y : Euclid2P ↦ H (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i (1 : ℝ)) *
          TauCeti.W1p.value (w : W1pSqP) x) (unitSquareOpen : Set Euclid2P) volume :=
      (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
        (((contDiff_shift2DP hH R).continuous_fderiv one_ne_zero).clm_apply
          (continuous_const : Continuous fun _ : Euclid2P ↦
            EuclideanSpace.single i (1 : ℝ)))).integrable_mul
        (Lp.memLp (TauCeti.W1p.value (w : W1pSqP)))
    refine hfd_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta',
      fderiv_shift2DP_single hH R x i]
  have hR_eq : rectIntP R (fun r z ↦
      (if i = 0 then deriv (fun ρ ↦ H ρ z) r else deriv (fun ζ ↦ H r ζ) z) *
        evalRect2DP R (TauCeti.W1p.value (w : W1pSqP)) r z) =
      ∫ x in (unitSquareOpen : Set Euclid2P),
        fderiv ℝ (fun y : Euclid2P ↦ H (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i 1) *
          TauCeti.W1p.value (w : W1pSqP) x := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_rectDomP_of_unitSquareOpen2 R hR_int_sq)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta', fderiv_shift2DP_single hH R x i]
  rw [hL, hibp, hR_eq]

private lemma norm_sq_comp_le_sobolevH10Vec2D
    (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen) (k : Fin 2) :
    ‖TauCeti.W1p.value (V k : W1pSqP)‖ ^ 2 +
      ‖TauCeti.PDE.w1pPartialDerivL 0 (V k : W1pSqP)‖ ^ 2 +
      ‖TauCeti.PDE.w1pPartialDerivL 1 (V k : W1pSqP)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
  have hsum := TauCeti.PDE.sum_norm_sq_w1pPartialDerivL_eq (V k : W1pSqP)
  rw [Fin.sum_univ_two] at hsum
  have hnorm := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (V k : W1pSqP)
  have hcoe : ‖(V k : W1pSqP)‖ = ‖V k‖ := rfl
  rw [hcoe] at hnorm
  have hpi : ‖V‖ ^ 2 = ‖V 0‖ ^ 2 + ‖V 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hVk : ‖V k‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    fin_cases k
    · change ‖V 0‖ ^ 2 ≤ ‖V‖ ^ 2; linarith [sq_nonneg (‖V 1‖)]
    · change ‖V 1‖ ^ 2 ≤ ‖V‖ ^ 2; linarith [sq_nonneg (‖V 0‖)]
  linarith

private lemma ibp_rect2D_divP2 (R : ℝ) {f : ℝ → ℝ → ℝ}
    (V : TauCeti.PDE.SobolevH10Vec unitSquareOpen)
    (hdiv : (TauCeti.PDE.sobolevDivH10L V : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ f (R - 1 + x 0) (x 1))
    {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2)) :
    rectIntP R (fun r z ↦ G r z * f r z) =
      -(rectIntP R (fun r z ↦
        deriv (fun ρ ↦ G ρ z) r * evalRect2DP R (TauCeti.W1p.value (V 0 : W1pSqP)) r z +
        deriv (fun ζ ↦ G r ζ) z * evalRect2DP R (TauCeti.W1p.value (V 1 : W1pSqP)) r z)) := by
  have : IsFiniteMeasure μSqP := isFiniteMeasure_μSqP
  have hibp := integral_mul_sobolevDivH10L_unitSquare (contDiff_shift2DP hG R) V
  have hG_mem : MemLp (fun x : Euclid2P ↦ G (R - 1 + x 0) (x 1)) 2 μSqP :=
    memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      (contDiff_shift2DP hG R).continuous
  have hL_int : IntegrableOn (fun x : Euclid2P ↦ G (R - 1 + x 0) (x 1) * f (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume :=
    (hG_mem.integrable_mul (Lp.memLp (TauCeti.PDE.sobolevDivH10L V))).congr
      (hdiv.mono fun _ hx ↦ by simp only [Pi.mul_apply]; rw [hx])
  have hL : rectIntP R (fun r z ↦ G r z * f r z) =
      ∫ x in (unitSquareOpen : Set Euclid2P),
        G (R - 1 + x 0) (x 1) * (TauCeti.PDE.sobolevDivH10L V : Euclid2P → ℝ) x := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_rectDomP_of_unitSquareOpen2 R hL_int)]
    exact integral_congr_ae (hdiv.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hint (i : Fin 2) : IntegrableOn (fun x : Euclid2P ↦
      fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x (EuclideanSpace.single i (1 : ℝ)) *
        TauCeti.W1p.value (V i : W1pSqP) x) (unitSquareOpen : Set Euclid2P) volume :=
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitSquareOpen
      (((contDiff_shift2DP hG R).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_mul (Lp.memLp _)
  have hsum := integral_add (hint 0) (hint 1)
  dsimp only at hsum
  have hR_int : IntegrableOn (fun x : Euclid2P ↦
      deriv (fun ρ ↦ G ρ (x 1)) (R - 1 + x 0) *
        evalRect2DP R (TauCeti.W1p.value (V 0 : W1pSqP)) (R - 1 + x 0) (x 1) +
      deriv (fun ζ ↦ G (R - 1 + x 0) ζ) (x 1) *
        evalRect2DP R (TauCeti.W1p.value (V 1 : W1pSqP)) (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume := by
    refine ((hint 0).add (hint 1)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0' := fderiv_shift2DP_single hG R x 0
    have h1' := fderiv_shift2DP_single hG R x 1
    simp only [↓reduceIte, Fin.reduceEq] at h0' h1'
    simp only [Pi.add_apply, evalRect2DP, add_sub_cancel_left, toEuclid2P_eta']
    exact congrArg₂ (· + ·) (congrArg (· * _) h0') (congrArg (· * _) h1')
  have hR_eq : (∫ x in (unitSquareOpen : Set Euclid2P),
      ((fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x)
          (EuclideanSpace.single (0 : Fin 2) 1) *
        TauCeti.W1p.value (V 0 : W1pSqP) x +
      (fderiv ℝ (fun y : Euclid2P ↦ G (R - 1 + y 0) (y 1)) x)
          (EuclideanSpace.single (1 : Fin 2) 1) *
        TauCeti.W1p.value (V 1 : W1pSqP) x)) =
      rectIntP R (fun r z ↦
        deriv (fun ρ ↦ G ρ z) r * evalRect2DP R (TauCeti.W1p.value (V 0 : W1pSqP)) r z +
        deriv (fun ζ ↦ G r ζ) z * evalRect2DP R (TauCeti.W1p.value (V 1 : W1pSqP)) r z) := by
    rw [rectIntP_eq_unitSquareOpen R _ (integrableOn_rectDomP_of_unitSquareOpen2 R hR_int)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0' := fderiv_shift2DP_single hG R x 0
    have h1' := fderiv_shift2DP_single hG R x 1
    simp only [↓reduceIte, Fin.reduceEq] at h0' h1'
    simp only [evalRect2DP, add_sub_cancel_left, toEuclid2P_eta']
    exact congrArg₂ (· + ·) (congrArg (· * _) h0') (congrArg (· * _) h1')
  rw [hL, hibp, Fin.sum_univ_two, ← hsum, hR_eq]

/-- `L²` measurability, square-integrability, and energy estimate on `(R - 1, R) × (0, 1)` for a
component `g` controlled by `f`. -/
@[expose] def IsRect2DL2Bound (R : ℝ) (f g : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun q : ℝ × ℝ ↦ g q.1 q.2) ∧
  IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2 ^ 2) (rectDomP R) volume ∧
  rectIntP R (fun r z ↦ g r z ^ 2) ≤
    bogovskiiFullConst ^ 2 * rectIntP R (fun r z ↦ f r z ^ 2)

/-- Packaged 2D Bogovskii vector potential `(Ψr, Ψz)` and weak partial derivatives
`(dr_Ψr, dz_Ψr, dr_Ψz, dz_Ψz)` on `(R - 1, R) × (0, 1)`. -/
structure BogovskiiRect2DPair (R : ℝ) (f : ℝ → ℝ → ℝ) where
  /-- Radial component `Ψ_R^r(r, z)` of the 2D Bogovskii potential. -/
  Ψr : ℝ → ℝ → ℝ
  /-- Axial component `Ψ_R^z(r, z)` of the 2D Bogovskii potential. -/
  Ψz : ℝ → ℝ → ℝ
  /-- Weak `r`-derivative `∂_r Ψ_R^r(r, z)`. -/
  dr_Ψr : ℝ → ℝ → ℝ
  /-- Weak `z`-derivative `∂_z Ψ_R^r(r, z)`. -/
  dz_Ψr : ℝ → ℝ → ℝ
  /-- Weak `r`-derivative `∂_r Ψ_R^z(r, z)`. -/
  dr_Ψz : ℝ → ℝ → ℝ
  /-- Weak `z`-derivative `∂_z Ψ_R^z(r, z)`. -/
  dz_Ψz : ℝ → ℝ → ℝ
  l2_all : IsRect2DL2Bound R f Ψr ∧ IsRect2DL2Bound R f Ψz ∧
    IsRect2DL2Bound R f dr_Ψr ∧ IsRect2DL2Bound R f dz_Ψr ∧
    IsRect2DL2Bound R f dr_Ψz ∧ IsRect2DL2Bound R f dz_Ψz
  ibp_div : ∀ {G : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ G q.1 q.2) →
    rectIntP R (fun r z ↦ G r z * f r z) =
      -(rectIntP R (fun r z ↦
        deriv (fun ρ ↦ G ρ z) r * Ψr r z + deriv (fun ζ ↦ G r ζ) z * Ψz r z))
  ibp_deriv : ∀ (k i : Fin 2) {H : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q.1 q.2) →
    rectIntP R (fun r z ↦ H r z *
      (match k, i with
       | 0, 0 => dr_Ψr r z | 0, 1 => dz_Ψr r z | 1, 0 => dr_Ψz r z | 1, 1 => dz_Ψz r z)) =
      -rectIntP R (fun r z ↦
        (if i = 0 then deriv (fun ρ ↦ H ρ z) r else deriv (fun ζ ↦ H r ζ) z) *
          (if k = 0 then Ψr r z else Ψz r z))

/-- Existence of a 2D Bogovskii potential pair `(Ψr, Ψz)` on `(R - 1, R) × (0, 1)` for any smooth
source `f(r, z)` with vanishing `z`-mean for every `r ∈ [R - 1, R]`. -/
lemma exists_bogovskii_rect2D_pair {R : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ f q.1 q.2))
    (hmean : ∀ r ∈ Set.Icc (R - 1) R, ∫ z in (0 : ℝ)..1, f r z = 0) :
    Nonempty (BogovskiiRect2DPair R f) := by
  have : IsFiniteMeasure μSqP := isFiniteMeasure_μSqP
  let gf : Euclid2P → ℝ := fun x ↦ f (R - 1 + x 0) (x 1)
  have hgf_mem : MemLp gf 2 μSqP := memLp_two_of_continuous_of_isBounded
    bornology_isBounded_unitSquareOpen (contDiff_shift2DP hf R).continuous
  let γf : Lp ℝ 2 μSqP := hgf_mem.toLp gf
  have hγf_mean : ∫ x in (unitSquareOpen : Set Euclid2P), (γf : Euclid2P → ℝ) x = 0 := by
    rw [integral_congr_ae hgf_mem.coeFn_toLp,
      integral_unitSquareOpen_eqP (hgf_mem.integrable one_le_two)]
    have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∫ z in (0 : ℝ)..1, gf (toEuclid2P (s, z)) = 0 :=
      fun s hs ↦ by
        simpa [gf] using hmean (R - 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [intervalIntegral.integral_congr
        (fun s hs ↦ hzero s (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs)),
      intervalIntegral.integral_zero]
  let V : TauCeti.PDE.SobolevH10Vec unitSquareOpen := bogovskiiOpSqP γf
  have hdiv : (TauCeti.PDE.sobolevDivH10L V : Euclid2P → ℝ) =ᵐ[μSqP] gf := by
    rw [bogovskiiOpSqP_div γf hγf_mean]; exact hgf_mem.coeFn_toLp
  have hV_sq : ‖V‖ ^ 2 ≤ bogovskiiFullConst ^ 2 * rectIntP R (fun r z ↦ f r z ^ 2) := by
    have h2 : ‖γf‖ ^ 2 = rectIntP R (fun r z ↦ f r z ^ 2) := by
      rw [norm_sq_lp2_sqP,
        integral_congr_ae (hgf_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (· ^ 2) hx),
        integral_unitSquareOpen_eqP hgf_mem.integrable_sq, ← integral_shift_rect2DP R]
      refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
      simp [gf]
    have hcb : ‖bogovskiiOpSqP‖ ≤ bogovskiiFullConst := by
      unfold bogovskiiFullConst; linarith
    exact ((pow_le_pow_left₀ (norm_nonneg _) (bogovskiiOpSqP.le_opNorm γf) 2).trans_eq
      (mul_pow _ _ _)).trans (h2 ▸ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hcb 2) (sq_nonneg ‖γf‖))
  have h0 := norm_sq_comp_le_sobolevH10Vec2D V 0
  have h1 := norm_sq_comp_le_sobolevH10Vec2D V 1
  have mkL2 (w : Lp ℝ 2 μSqP) (hw : ‖w‖ ^ 2 ≤ ‖V‖ ^ 2) : IsRect2DL2Bound R f (evalRect2DP R w) :=
    ⟨measurable_evalRect2DP R w, integrableOn_sq_evalRect2DP R w, by
      rw [integral_sq_evalRect2DP R w]; exact hw.trans hV_sq⟩
  have h0v : ‖TauCeti.W1p.value (V 0 : W1pSqP)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    linarith [sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pSqP)‖),
      sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSqP)‖)]
  have h1v : ‖TauCeti.W1p.value (V 1 : W1pSqP)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    linarith [sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pSqP)‖),
      sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSqP)‖)]
  have h0d0 : ‖TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pSqP)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    linarith [sq_nonneg (‖TauCeti.W1p.value (V 0 : W1pSqP)‖),
      sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSqP)‖)]
  have h0d1 : ‖TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSqP)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    linarith [sq_nonneg (‖TauCeti.W1p.value (V 0 : W1pSqP)‖),
      sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pSqP)‖)]
  have h1d0 : ‖TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pSqP)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    linarith [sq_nonneg (‖TauCeti.W1p.value (V 1 : W1pSqP)‖),
      sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSqP)‖)]
  have h1d1 : ‖TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSqP)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    linarith [sq_nonneg (‖TauCeti.W1p.value (V 1 : W1pSqP)‖),
      sq_nonneg (‖TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pSqP)‖)]
  refine ⟨{
    Ψr := evalRect2DP R (TauCeti.W1p.value (V 0 : W1pSqP))
    Ψz := evalRect2DP R (TauCeti.W1p.value (V 1 : W1pSqP))
    dr_Ψr := evalRect2DP R (TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pSqP))
    dz_Ψr := evalRect2DP R (TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pSqP))
    dr_Ψz := evalRect2DP R (TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pSqP))
    dz_Ψz := evalRect2DP R (TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pSqP))
    l2_all := ⟨mkL2 _ h0v, mkL2 _ h1v, mkL2 _ h0d0, mkL2 _ h0d1, mkL2 _ h1d0, mkL2 _ h1d1⟩
    ibp_div := fun {G} hG ↦ ibp_rect2D_divP2 R V hdiv hG
    ibp_deriv := fun k i {H} hH ↦ by
      fin_cases k <;> fin_cases i
      · exact ibp_w1pPartialDeriv_rect2DP R (V 0) 0 hH
      · exact ibp_w1pPartialDeriv_rect2DP R (V 0) 1 hH
      · exact ibp_w1pPartialDeriv_rect2DP R (V 1) 0 hH
      · exact ibp_w1pPartialDeriv_rect2DP R (V 1) 1 hH
  }⟩

/-- Measurability of lifting a 2D measurable function `g(r, z)` to `((r, θ), z)`. -/
lemma lift2D_measurable {g : ℝ → ℝ → ℝ} (hm : Measurable (fun q : ℝ × ℝ ↦ g q.1 q.2)) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.2) :=
  hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- Square-integrability on `boxDomP R` of a 2D square-integrable function lifted constantly in
`θ`. -/
lemma lift2D_integrableOn_sq_box3D {R : ℝ} {g : ℝ → ℝ → ℝ}
    (hsq : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2 ^ 2) (rectDomP R) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.2 ^ 2) (boxDomP R) volume := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have he_apply (q : (ℝ × ℝ) × ℝ) : e q = ((q.1.1, q.2), q.1.2) := rfl
  have hpre : e ⁻¹' (rectDomP R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) = boxDomP R := by
    ext q; simp only [mem_preimage, he_apply, mem_prod, rectDomP_def, boxDomP_def]; tauto
  have hmp : MeasurePreserving e volume volume :=
    ((MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm.comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        MeasureTheory.Measure.measurePreserving_swap)).comp
      (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ))
  have hint_prod : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 ^ 2)
      (rectDomP R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) volume := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) (2 * Real.pi)) volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hmul : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 ^ 2 * (1 : ℝ))
        (volume.restrict (rectDomP R ×ˢ Icc (0 : ℝ) (2 * Real.pi))) := by
      simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hsq.mul_prod hconst
    exact hmul.congr (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  rw [← hpre]
  exact (hmp.integrableOn_comp_preimage e.measurableEmbedding
    (s := rectDomP R ×ˢ Icc (0 : ℝ) (2 * Real.pi))).mpr hint_prod

/-- Integrability on `boxDomP R` of the product of a continuous 3D factor `F(r, θ, z)` and an
`L²(rectDomP R)` factor `ψ(r, z)`. -/
lemma integrableOn_cont_mul_2d_box3D (R : ℝ)
    {F : ℝ → ℝ → ℝ → ℝ} (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {ψ : ℝ → ℝ → ℝ} (hψm : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2))
    (hψsq : IntegrableOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ 2) (rectDomP R) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2 * ψ q.1.1 q.2) (boxDomP R) volume :=
  integrableOn_cont_mul_meas_box3DP R (g₂ := fun r _ z ↦ ψ r z) hFc (lift2D_measurable hψm)
    (lift2D_integrableOn_sq_box3D hψsq)

/-- Evaluates `boxIntP R` of a `θ`-independent integrable function `g(r, z)` as
`2π * rectIntP R g`. -/
lemma boxIntP_lift2D {R : ℝ} (_hR : 2 ≤ R) {g : ℝ → ℝ → ℝ}
    (_hint : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (rectDomP R) volume) :
    boxIntP R (fun r _ z ↦ g r z) = 2 * Real.pi * rectIntP R g := by
  rw [boxIntP_def, rectIntP_def]
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul]

/-- Swaps the outer `r` and middle `θ` integrals in `boxIntP R h` for integrable `h`. -/
lemma swap_r_theta_boxIntP {R : ℝ} (_hR : 2 ≤ R) {h : ℝ → ℝ → ℝ → ℝ}
    (hint : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2) (boxDomP R) volume) :
    boxIntP R h =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, h r θ z :=
  boxIntP_swap_r_theta hint

end BogovskiiFullRect2D

end Papers.arxiv_2212_05809
