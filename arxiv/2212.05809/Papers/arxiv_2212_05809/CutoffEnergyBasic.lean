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

public import Papers.arxiv_2212_05809.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Axisymmetric Radial Cutoff and Weighted Dirichlet Energy `Y(R)`

Formalizes the axisymmetric cutoff `φ_R` (`\eqref{eq: |Du+Db|L2}`), the weighted Dirichlet energy
`Y(R) = ∫_{ℝ² × 𝕋} (|∇u|² + |∇b|²) φ_R dx` (`\eqref{eq: Y(R)}`), its radial derivative
`Y'(R) = ∫_{O_R} (|∇u|² + |∇b|²) dx`, comparison inequalities between `Y(R)`,
`localDirichletIntegral u b R`, and `annulusDirichletEnergy u b R`, and the implication
`Y(R) = 0` for all `R ≥ 2` `⇒ |∇u|² = |∇b|² = 0` everywhere on `ℝ² × 𝕋`.

## Main declarations

* `Papers.arxiv_2212_05809.radialCutoff`:
  the piecewise-linear radial cutoff `φ_R(r)` from Section 3 (`lines 268--276`).
* `Papers.arxiv_2212_05809.weightedDirichletEnergy`:
  the weighted Dirichlet integral `Y(R)` (`\eqref{eq: Y(R)}`).
* `Papers.arxiv_2212_05809.annulusDirichletEnergy`:
  the annular Dirichlet energy `∫_{O_R} (|∇u|² + |∇b|²) dx`.
* `Papers.arxiv_2212_05809.weightedDirichletEnergy_le_localDirichletIntegral`,
  `Papers.arxiv_2212_05809.annulusDirichletEnergy_le_weighted_add_two`:
  comparison inequalities `Y(R) ≤ ∫_{B_R × 𝕋} (|∇u|² + |∇b|²) dx` and
  `∫_{O_R} (|∇u|² + |∇b|²) dx ≤ Y(R + 2)`.
* `Papers.arxiv_2212_05809.hasDerivAt_weightedDirichletEnergy`:
  differentiation identity `Y'(R) = ∫_{O_R} (|∇u|² + |∇b|²) dx` (`lines 423--430`).
* `Papers.arxiv_2212_05809.gradNormSq3_eq_zero_of_weightedDirichletEnergy_eq_zero`:
  vanishing of `Y(R)` for all `R ≥ 2` implies `|∇u|² = |∇b|² = 0` everywhere on `ℝ² × 𝕋`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3:
* Radial cutoff `φ_R` (`lines 268--276`): `radialCutoff`.
* Weighted Dirichlet energy `Y(R)` (`\eqref{eq: Y(R)}`) and derivative `Y'(R)` (`lines 418--430`):
  `weightedDirichletEnergy`, `annulusDirichletEnergy`, `hasDerivAt_weightedDirichletEnergy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Real Topology

section CutoffEnergyBasic

/-- Axisymmetric radial cutoff function `φ_R(r)` from Section 3 of Hu--Zhang:
`1` for `r < R - 1`, `R - r` for `R - 1 ≤ r ≤ R`, and `0` for `r > R`. -/
def radialCutoff (R r : ℝ) : ℝ :=
  if r < R - 1 then 1 else if r ≤ R then R - r else 0

lemma radialCutoff_def (R r : ℝ) :
    radialCutoff R r = if r < R - 1 then 1 else if r ≤ R then R - r else 0 := rfl

lemma radialCutoff_eq_max_min (R r : ℝ) :
    radialCutoff R r = max 0 (min 1 (R - r)) := by
  dsimp [radialCutoff]
  split_ifs with h1 h2
  · have hlt : 1 < R - r := by linarith
    rw [min_eq_left (le_of_lt hlt), max_eq_right zero_le_one]
  · have hle1 : R - r ≤ 1 := by linarith
    have hge0 : 0 ≤ R - r := by linarith
    rw [min_eq_right hle1, max_eq_right hge0]
  · have hlt0 : R - r < 0 := by linarith
    rw [min_eq_right (by linarith : R - r ≤ 1), max_eq_left (le_of_lt hlt0)]

lemma continuous_radialCutoff (R : ℝ) : Continuous (radialCutoff R) := by
  have hfun : radialCutoff R = fun r ↦ max 0 (min 1 (R - r)) :=
    funext (radialCutoff_eq_max_min R)
  rw [hfun]; fun_prop

lemma radialCutoff_nonneg (R r : ℝ) : 0 ≤ radialCutoff R r := by
  rw [radialCutoff_eq_max_min]
  exact le_max_left _ _

lemma radialCutoff_le_one (R r : ℝ) : radialCutoff R r ≤ 1 := by
  rw [radialCutoff_eq_max_min]
  exact max_le zero_le_one (min_le_left _ _)

private lemma cont_add {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x + g x) :=
  hf.add hg

private lemma cont_coord (i : Fin 3) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.continuous

private lemma cont_r2 :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) :=
  cont_add ((cont_coord 0).pow 2) ((cont_coord 1).pow 2)

private lemma continuous_vec3' {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ vec3 (f a) (g a) (h a)) := by
  have hfun : (fun a ↦ vec3 (f a) (g a) (h a)) =
      (fun a ↦ f a • EuclideanSpace.single 0 1 + g a • EuclideanSpace.single 1 1 +
        h a • EuclideanSpace.single 2 1) := by
    ext a i
    fin_cases i <;> simp [vec3_apply, EuclideanSpace.single]
  rw [hfun]
  exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add (hh.smul continuous_const)

private lemma intervalIntegral_swap_of_continuous' {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuous_gradNormSq3 {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) : Continuous (gradNormSq3 u) := by
  have hterm : ∀ i j : Fin 3, Continuous (fun x ↦ (vecPartialDeriv i u x j) ^ 2) := fun i j ↦
    ((cont_coord j).comp ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)).pow 2
  have hrow : ∀ i : Fin 3, Continuous (fun x ↦
      (vecPartialDeriv i u x 0) ^ 2 + (vecPartialDeriv i u x 1) ^ 2 +
        (vecPartialDeriv i u x 2) ^ 2) := fun i ↦
    cont_add (cont_add (hterm i 0) (hterm i 1)) (hterm i 2)
  have heq : gradNormSq3 u = fun x ↦
      ((vecPartialDeriv 0 u x 0) ^ 2 + (vecPartialDeriv 0 u x 1) ^ 2 +
        (vecPartialDeriv 0 u x 2) ^ 2) +
      ((vecPartialDeriv 1 u x 0) ^ 2 + (vecPartialDeriv 1 u x 1) ^ 2 +
        (vecPartialDeriv 1 u x 2) ^ 2) +
      ((vecPartialDeriv 2 u x 0) ^ 2 + (vecPartialDeriv 2 u x 1) ^ 2 +
        (vecPartialDeriv 2 u x 2) ^ 2) := by
    funext x
    simp only [gradNormSq3_def, Fin.sum_univ_three]
  rw [heq]
  exact cont_add (cont_add (hrow 0) (hrow 1)) (hrow 2)

/-- Weighted Dirichlet energy `Y(R) = ∫_{ℝ² × 𝕋} (|∇u|² + |∇b|²) φ_R dx` (`\eqref{eq: Y(R)}`). -/
def weightedDirichletEnergy
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  ∫ x in slabDisk R,
    (gradNormSq3 u x + gradNormSq3 b x) * radialCutoff R (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))

lemma weightedDirichletEnergy_def
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    weightedDirichletEnergy u b R =
      ∫ x in slabDisk R,
        (gradNormSq3 u x + gradNormSq3 b x) * radialCutoff R (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) :=
  rfl

/-- Annular Dirichlet energy `∫_{O_R} (|∇u|² + |∇b|²) dx` on the shell
`O_R = (B_R \ B_{R-1}) × 𝕋`. -/
def annulusDirichletEnergy
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  ∫ x in slabAnnulus R, (gradNormSq3 u x + gradNormSq3 b x)

lemma annulusDirichletEnergy_def
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    annulusDirichletEnergy u b R =
      ∫ x in slabAnnulus R, (gradNormSq3 u x + gradNormSq3 b x) := rfl

private lemma isCompact_slabDisk (R : ℝ) : IsCompact (slabDisk R) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le cont_r2 continuous_const).inter (isClosed_Icc.preimage (cont_coord 2))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨|R| + 1, fun x hx ↦ ?_⟩
    have hx01 : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 := hx.1
    have hx2 : x 2 ∈ Icc (0 : ℝ) 1 := hx.2
    have hsq : ‖x‖ ^ 2 ≤ (|R| + 1) ^ 2 := by
      rw [← vec3_eta x, norm_sq_vec3]
      have hx2_sq : x 2 ^ 2 ≤ 1 := by nlinarith [hx2.1, hx2.2]
      have hR_sq : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
      nlinarith [abs_nonneg R]
    nlinarith [norm_nonneg x, abs_nonneg R]

private lemma isCompact_slabAnnulus (R : ℝ) : IsCompact (slabAnnulus R) := by
  refine (isCompact_slabDisk R).of_isClosed_subset ?_ (fun x hx ↦ ⟨hx.2.1, hx.2.2⟩)
  exact (isClosed_le continuous_const cont_r2).inter
    ((isClosed_le cont_r2 continuous_const).inter (isClosed_Icc.preimage (cont_coord 2)))

/-- Comparison `Y(R) ≤ ∫_{B_R × 𝕋} (|∇u|² + |∇b|²) dx` since `0 ≤ φ_R ≤ 1`. -/
theorem weightedDirichletEnergy_le_localDirichletIntegral
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (_hR : 1 ≤ R) :
    weightedDirichletEnergy u b R ≤ localDirichletIntegral u b R := by
  have hcont : Continuous (fun x ↦ gradNormSq3 u x + gradNormSq3 b x) :=
    cont_add (continuous_gradNormSq3 hu) (continuous_gradNormSq3 hb)
  have hcont_w : Continuous (fun x ↦
      (gradNormSq3 u x + gradNormSq3 b x) * radialCutoff R (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) :=
    hcont.mul ((continuous_radialCutoff R).comp (cont_r2.sqrt))
  refine setIntegral_mono_on (hcont_w.continuousOn.integrableOn_compact (isCompact_slabDisk R))
    (hcont.continuousOn.integrableOn_compact (isCompact_slabDisk R))
    (isCompact_slabDisk R).measurableSet fun x _ ↦ ?_
  have hgn : 0 ≤ gradNormSq3 u x + gradNormSq3 b x :=
    add_nonneg (gradNormSq3_nonneg u x) (gradNormSq3_nonneg b x)
  exact (mul_le_mul_of_nonneg_left (radialCutoff_le_one R _) hgn).trans (le_of_eq (mul_one _))

/-- Annular energy bound `∫_{O_R} (|∇u|² + |∇b|²) dx ≤ Y(R + 2)` for `R ≥ 1`. -/
theorem annulusDirichletEnergy_le_weighted_add_two
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 1 ≤ R) :
    annulusDirichletEnergy u b R ≤ weightedDirichletEnergy u b (R + 2) := by
  have hsub : slabAnnulus R ⊆ slabDisk (R + 2) := fun x hx ↦ ⟨by nlinarith [hx.2.1], hx.2.2⟩
  have hcont : Continuous (fun x ↦ gradNormSq3 u x + gradNormSq3 b x) :=
    cont_add (continuous_gradNormSq3 hu) (continuous_gradNormSq3 hb)
  have hcont_w : Continuous (fun x ↦
      (gradNormSq3 u x + gradNormSq3 b x) *
        radialCutoff (R + 2) (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) :=
    hcont.mul ((continuous_radialCutoff (R + 2)).comp (cont_r2.sqrt))
  have hint_disk : IntegrableOn (fun x ↦
      (gradNormSq3 u x + gradNormSq3 b x) *
        radialCutoff (R + 2) (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) (slabDisk (R + 2)) :=
    hcont_w.continuousOn.integrableOn_compact (isCompact_slabDisk (R + 2))
  have h_eq : annulusDirichletEnergy u b R = ∫ x in slabAnnulus R,
      (gradNormSq3 u x + gradNormSq3 b x) *
        radialCutoff (R + 2) (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) := by
    refine setIntegral_congr_fun (isCompact_slabAnnulus R).measurableSet fun x hx ↦ ?_
    have hr_le : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ R :=
      Real.sqrt_le_iff.mpr ⟨by linarith, hx.2.1⟩
    have hcut : radialCutoff (R + 2) (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) = 1 :=
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by linarith))
    rw [hcut, mul_one]
  rw [h_eq]
  exact setIntegral_mono_set hint_disk
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg
      (add_nonneg (gradNormSq3_nonneg u x) (gradNormSq3_nonneg b x)) (radialCutoff_nonneg _ _))
    (Filter.Eventually.of_forall hsub)

private lemma integral_slabRadial_eq_polar {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : Continuous F) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 3) |
        a ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ b ^ 2 ∧ x 2 ∈ Icc (0 : ℝ) 1}, F x) =
      ∫ z in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, ∫ r in a..b, r * F (cylPoint r θ z) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | a ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ b ^ 2 ∧ x 2 ∈ Icc (0 : ℝ) 1}
  have hS_comp : IsCompact S := by
    refine (isCompact_slabDisk b).of_isClosed_subset ?_ (fun x hx ↦ ⟨hx.2.1, hx.2.2⟩)
    exact (isClosed_le continuous_const cont_r2).inter
      ((isClosed_le cont_r2 continuous_const).inter (isClosed_Icc.preimage (cont_coord 2)))
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  rw [← integral_indicator hS_meas]
  let e1 : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  let e3 := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  let eΦ : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := e3.trans (e2.trans e1)
  have heΦ_apply : ∀ q : ℝ × (ℝ × ℝ), eΦ q = vec3 q.2.1 q.2.2 q.1 := by
    intro ⟨z, x₁, x₂⟩
    ext i
    fin_cases i <;> rfl
  have hΦ_mp : MeasurePreserving eΦ (volume.prod (volume.prod volume)) volume := by
    refine ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm).trans ?_
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
      (PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : Fin 3 ↦ ℝ)).symm
  rw [← hΦ_mp.integral_comp']
  let g3 : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    if a ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ b ^ 2 ∧ q.1 ∈ Icc (0 : ℝ) 1
    then F (vec3 q.2.1 q.2.2 q.1) else 0
  have hg3_eq : (fun q ↦ S.indicator F (eΦ q)) = g3 := by
    ext ⟨z, x₁, x₂⟩; rw [heΦ_apply]; simp [S, g3, Set.indicator]
  rw [hg3_eq]
  have hg3_int : Integrable g3 (volume.prod (volume.prod volume)) := by
    rw [← hg3_eq]
    exact (hΦ_mp.integrable_comp_emb eΦ.measurableEmbedding).mpr
      ((hF.continuousOn.integrableOn_compact hS_comp).integrable_indicator hS_meas)
  refine (MeasureTheory.integral_prod g3 hg3_int).trans ?_
  have hz_eq : (∫ z : ℝ, ∫ p : ℝ × ℝ, g3 (z, p)) =
      ∫ z in (0 : ℝ)..1, ∫ p : ℝ × ℝ,
        (if a ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ b ^ 2
         then F (vec3 p.1 p.2 z) else 0) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)),
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hz, g3, hz, and_true]
    · simp only [Set.indicator_of_notMem hz, g3, hz, and_false, ↓reduceIte, integral_zero]
  refine hz_eq.trans ?_
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [← integral_comp_polarCoord_symm]
  have hpol_eq : (∫ q in polarCoord.target, q.1 •
      (if a ^ 2 ≤ (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ∧
          (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 ≤ b ^ 2
       then F (vec3 (polarCoord.symm q).1 (polarCoord.symm q).2 z) else 0)) =
      ∫ q in polarCoord.target,
        (if q.1 ∈ Icc a b then q.1 * F (cylPoint q.1 q.2 z) else 0) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
    have hr_pos : 0 < q.1 := hq.1
    have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem : a ^ 2 ≤ q.1 ^ 2 ∧ q.1 ^ 2 ≤ b ^ 2 ↔ q.1 ∈ Icc a b :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨(sq_le_sq₀ ha (le_of_lt hr_pos)).mp h1,
          (sq_le_sq₀ (le_of_lt hr_pos) (le_trans ha hab)).mp h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨(sq_le_sq₀ ha (le_of_lt hr_pos)).mpr h1,
          (sq_le_sq₀ (le_of_lt hr_pos) (le_trans ha hab)).mpr h2⟩⟩
    simp only [polarCoord_symm_apply, hsq, hmem, smul_eq_mul, cylPoint_def]
    split_ifs <;> ring
  rw [hpol_eq, polarCoord_target]
  have hcont_pol : Continuous (fun q : ℝ × ℝ ↦ q.1 * F (cylPoint q.1 q.2 z)) :=
    continuous_fst.mul (hF.comp (continuous_vec3'
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)) continuous_const))
  have hint_pol : IntegrableOn
      (fun q : ℝ × ℝ ↦ if q.1 ∈ Icc a b then q.1 * F (cylPoint q.1 q.2 z) else 0)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have hind_int : Integrable (fun q : ℝ × ℝ ↦
        if q.1 ∈ Icc a b then q.1 * F (cylPoint q.1 q.2 z) else 0)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (-Real.pi) Real.pi)) := by
      refine (integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Icc)).mp ?_
      have hsub : (Ioi (0 : ℝ) ×ˢ Icc (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ if q.1 ∈ Icc a b then q.1 * F (cylPoint q.1 q.2 z) else 0) =
          (Icc a b ×ˢ Icc (-Real.pi) Real.pi).indicator
            (fun q : ℝ × ℝ ↦ q.1 * F (cylPoint q.1 q.2 z)) := by
        ext ⟨r, θ⟩
        simp only [Set.indicator, Set.mem_prod, Set.mem_Ioi, Set.mem_Icc]
        by_cases hθ : -Real.pi ≤ θ ∧ θ ≤ Real.pi
        · by_cases hr : 0 < r
          · simp [hθ, hr]
          · by_cases hab_r : a ≤ r ∧ r ≤ b
            · have hr0 : r = 0 := by linarith
              simp [hθ, hr0]
            · simp [hθ, hr, hab_r]
        · simp [hθ]
      rw [hsub, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
      exact hcont_pol.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact IntegrableOn.mono_set hind_int (Set.prod_mono le_rfl Ioo_subset_Icc_self)
  refine (setIntegral_prod _ hint_pol).trans ?_
  dsimp only
  simp_rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_set (Ioo_ae_eq_Ioc (a := -Real.pi) (b := Real.pi)),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have h_ind : (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi,
      if r ∈ Icc a b then r * F (cylPoint r θ z) else 0) =
      (Icc a b).indicator (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, r * F (cylPoint r θ z)) := by
    ext r; by_cases hr : r ∈ Icc a b <;> simp [Set.indicator, hr]
  rw [h_ind, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hinter : Icc a b ∩ Ioi (0 : ℝ) =ᵐ[volume] Ioc a b := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : Icc (0 : ℝ) b ∩ Ioi 0 = Ioc 0 b := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨le_of_lt h1, h2⟩, h1⟩⟩
      rw [this]
    · have hsub_ioi : Icc a b ∩ Ioi (0 : ℝ) = Icc a b :=
        inter_eq_left.mpr fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
      rw [hsub_ioi]
      exact Ioc_ae_eq_Icc.symm
  rw [setIntegral_congr_set hinter]
  simp_rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_swap_of_continuous' hab (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    (f := fun r θ ↦ r * F (cylPoint r θ z))
    (by change Continuous (fun q : ℝ × ℝ ↦ q.1 * F (cylPoint q.1 q.2 z)); exact hcont_pol)

/-- Differentiation of the weighted Dirichlet energy (`\eqref{eq: Y(R)}`):
`Y'(R) = ∫_{O_R} (|∇u|² + |∇b|²) dx` for smooth `u, b` and `R > 1`. -/
theorem hasDerivAt_weightedDirichletEnergy
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 1 < R) :
    HasDerivAt (weightedDirichletEnergy u b) (annulusDirichletEnergy u b R) R := by
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ gradNormSq3 u x + gradNormSq3 b x
  have hG_cont : Continuous G := cont_add (continuous_gradNormSq3 hu) (continuous_gradNormSq3 hb)
  let g : ℝ → ℝ := fun r ↦ ∫ z in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, r * G (cylPoint r θ z)
  have hg_cont : Continuous g := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r z ↦ ∫ θ in (-Real.pi)..Real.pi, r * G (cylPoint r θ z)) ?_ 0 1
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q : ℝ × ℝ ↦ fun θ ↦ q.1 * G (cylPoint q.1 θ q.2)) ?_ (-Real.pi) Real.pi
    exact continuous_fst.fst.mul (hG_cont.comp (continuous_vec3'
      (continuous_fst.fst.mul (Real.continuous_cos.comp continuous_snd))
      (continuous_fst.fst.mul (Real.continuous_sin.comp continuous_snd)) continuous_fst.snd))
  let F₁ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  let F₂ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, r * g r
  have hF₁_d : ∀ s : ℝ, HasDerivAt F₁ (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_cont.continuousAt
  have hF₂_d : ∀ s : ℝ, HasDerivAt F₂ (s * g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_id.mul hg_cont).intervalIntegrable 0 s)
      ((continuous_id.mul hg_cont).stronglyMeasurableAtFilter volume (𝓝 s))
      (continuous_id.mul hg_cont).continuousAt
  have hcyl_swap : ∀ (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ → ℝ → ℝ),
      Continuous (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) →
      (∫ z in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, ∫ r in a..b, f r θ z) =
        ∫ r in a..b, ∫ z in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi, f r θ z := by
    intro a b hab f hf
    have hinner : ∀ z : ℝ, (∫ θ in (-Real.pi)..Real.pi, ∫ r in a..b, f r θ z) =
        ∫ r in a..b, ∫ θ in (-Real.pi)..Real.pi, f r θ z := fun z ↦
      intervalIntegral_swap_of_continuous' (by linarith [Real.pi_pos]) hab
        (hf.comp (continuous_snd.prodMk (continuous_fst.prodMk (continuous_const (y := z)))))
    simp_rw [hinner]
    refine intervalIntegral_swap_of_continuous' zero_le_one hab ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q : ℝ × ℝ ↦ fun θ ↦ f q.2 θ q.1) ?_ (-Real.pi) Real.pi
    exact hf.comp (continuous_fst.snd.prodMk (continuous_snd.prodMk continuous_fst.fst))
  have hann_eq : ∀ s : ℝ, 1 ≤ s → annulusDirichletEnergy u b s = F₁ s - F₁ (s - 1) := by
    intro s hs
    have hpol := integral_slabRadial_eq_polar hG_cont (by linarith : 0 ≤ s - 1) (by linarith)
    have hcont3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.1 * G (cylPoint q.1 q.2.1 q.2.2)) :=
      continuous_fst.mul (hG_cont.comp (continuous_vec3'
        (continuous_fst.mul (Real.continuous_cos.comp continuous_snd.fst))
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd.fst)) continuous_snd.snd))
    rw [annulusDirichletEnergy_def, slabAnnulus_def]
    dsimp [G, F₁]
    rw [hpol, hcyl_swap (s - 1) s (by linarith) _ hcont3,
      ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s - 1) (c := s)
        (hg_cont.intervalIntegrable 0 (s - 1)) (hg_cont.intervalIntegrable (s - 1) s)]
    dsimp [g]; ring
  have hY_eq : ∀ s : ℝ, 1 < s →
      weightedDirichletEnergy u b s =
        F₁ (s - 1) + s * (F₁ s - F₁ (s - 1)) - (F₂ s - F₂ (s - 1)) := by
    intro s hs
    let H : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      G x * radialCutoff s (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
    have hH_cont : Continuous H := hG_cont.mul ((continuous_radialCutoff s).comp cont_r2.sqrt)
    have hdisk_eq : slabDisk s =
        {x | (0 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ s ^ 2 ∧ x 2 ∈ Icc 0 1} := by
      ext x; simp [slabDisk_def, add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))]
    have hpol := integral_slabRadial_eq_polar hH_cont le_rfl (by linarith)
    have hcont3 : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.1 * H (cylPoint q.1 q.2.1 q.2.2)) :=
      continuous_fst.mul (hH_cont.comp (continuous_vec3'
        (continuous_fst.mul (Real.continuous_cos.comp continuous_snd.fst))
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd.fst)) continuous_snd.snd))
    have hcut_r : (∫ r in (0 : ℝ)..s, ∫ z in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi,
        r * H (cylPoint r θ z)) = ∫ r in (0 : ℝ)..s, g r * radialCutoff s r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by linarith)] at hr
      have hpt : ∀ θ z, r * H (cylPoint r θ z) = (r * G (cylPoint r θ z)) * radialCutoff s r := by
        intro θ z
        have hsq : Real.sqrt ((cylPoint r θ z) 0 ^ 2 + (cylPoint r θ z) 1 ^ 2) = r := by
          simp only [cylPoint_def, vec3_zero, vec3_one]
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [this, Real.sqrt_sq hr.1]
        dsimp [H]; rw [hsq]; ring
      simp_rw [hpt, intervalIntegral.integral_mul_const]
      dsimp [g]
    have hsplit_r : (∫ r in (0 : ℝ)..s, g r * radialCutoff s r) =
        (∫ r in (0 : ℝ)..(s - 1), g r) + ∫ r in (s - 1)..s, (s - r) * g r := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s - 1) (c := s)
        (f := fun r ↦ g r * radialCutoff s r)
        ((hg_cont.mul (continuous_radialCutoff s)).intervalIntegrable 0 (s - 1))
        ((hg_cont.mul (continuous_radialCutoff s)).intervalIntegrable (s - 1) s)]
      congr 1
      · refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le (by linarith)] at hr
        have hcut : radialCutoff s r = 1 := by
          dsimp [radialCutoff]; split_ifs <;> linarith [hr.2]
        rw [hcut, mul_one]
      · refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le (by linarith)] at hr
        have hcut : radialCutoff s r = s - r := by
          dsimp [radialCutoff]; split_ifs <;> linarith [hr.1, hr.2]
        rw [hcut]; ring
    have hlin_r : (∫ r in (s - 1)..s, (s - r) * g r) =
        s * (F₁ s - F₁ (s - 1)) - (F₂ s - F₂ (s - 1)) := by
      have hid_g : Continuous (fun r ↦ r * g r) := continuous_id.mul hg_cont
      have hs_g : Continuous (fun r ↦ s * g r) := continuous_const.mul hg_cont
      dsimp [F₁, F₂]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 (s - 1)) (hg_cont.intervalIntegrable (s - 1) s),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hid_g.intervalIntegrable 0 (s - 1)) (hid_g.intervalIntegrable (s - 1) s),
        add_sub_cancel_left, add_sub_cancel_left,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hs_g.intervalIntegrable (s - 1) s)
          (hid_g.intervalIntegrable (s - 1) s)]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    dsimp [weightedDirichletEnergy, G]
    rw [hdisk_eq, hpol, hcyl_swap 0 s (by linarith) _ hcont3, hcut_r, hsplit_r, hlin_r]
    dsimp [F₁]; ring
  let Φ : ℝ → ℝ := fun s ↦ F₁ (s - 1) + s * (F₁ s - F₁ (s - 1)) - (F₂ s - F₂ (s - 1))
  have hΦ_d : HasDerivAt Φ (annulusDirichletEnergy u b R) R := by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 R := by
      simpa using (hasDerivAt_id R).sub_const 1
    have h1 : HasDerivAt (fun s ↦ F₁ (s - 1)) (g (R - 1)) R :=
      ((hF₁_d (R - 1)).comp R hd_sub :
        HasDerivAt (F₁ ∘ fun s ↦ s - 1) (g (R - 1) * 1) R).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun s ↦ s * (F₁ s - F₁ (s - 1)))
        (1 * (F₁ R - F₁ (R - 1)) + R * (g R - g (R - 1))) R :=
      (hasDerivAt_id R).mul ((hF₁_d R).sub h1)
    have h3 : HasDerivAt (fun s ↦ F₂ s - F₂ (s - 1))
        (R * g R - (R - 1) * g (R - 1)) R := by
      have h2b : HasDerivAt (fun s ↦ F₂ (s - 1)) ((R - 1) * g (R - 1)) R :=
        ((hF₂_d (R - 1)).comp R hd_sub :
          HasDerivAt (F₂ ∘ fun s ↦ s - 1) (((R - 1) * g (R - 1)) * 1) R).congr_deriv (mul_one _)
      exact (hF₂_d R).sub h2b
    have hcomb := (h1.add h2).sub h3
    convert hcomb using 1
    rw [hann_eq R (le_of_lt hR)]; ring
  refine hΦ_d.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hR] with s hs
  exact hY_eq s hs

private lemma isPeriodicInZ_vecPartialDeriv'
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_diff : Differentiable ℝ u) (hu : IsPeriodicInZ u) (i : Fin 3) :
    IsPeriodicInZ (vecPartialDeriv i u) := by
  let zShift : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ x + vec3 0 0 1
  have hz_eq : ∀ x, zShift x = vec3 (x 0) (x 1) (x 2 + 1) := fun x ↦ by
    conv_lhs => rw [← vec3_eta x]; simp [zShift, vec3_add]
  have hcomp : u ∘ zShift = u := by
    ext x; rw [Function.comp_apply, hz_eq, hu, vec3_eta]
  intro x₁ x₂ x₃
  calc vecPartialDeriv i u (vec3 x₁ x₂ (x₃ + 1))
      = vecPartialDeriv i u (zShift (vec3 x₁ x₂ x₃)) := by
        have : zShift (vec3 x₁ x₂ x₃) = vec3 x₁ x₂ (x₃ + 1) := by simp [zShift, vec3_add]
        rw [this]
    _ = fderiv ℝ u (zShift (vec3 x₁ x₂ x₃)) (EuclideanSpace.single i 1) := rfl
    _ = ((fderiv ℝ u (zShift (vec3 x₁ x₂ x₃))).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))
          (EuclideanSpace.single i 1) := by simp
    _ = fderiv ℝ (u ∘ zShift) (vec3 x₁ x₂ x₃) (EuclideanSpace.single i 1) := by
        have hz_fd : HasFDerivAt zShift
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (vec3 x₁ x₂ x₃) :=
          (hasFDerivAt_id (vec3 x₁ x₂ x₃)).add_const (vec3 0 0 1)
        rw [← ((hu_diff _).hasFDerivAt.comp (vec3 x₁ x₂ x₃) hz_fd).fderiv]
    _ = vecPartialDeriv i u (vec3 x₁ x₂ x₃) := by rw [hcomp]; rfl

/-- Vanishing of `Y(R)` for all `R ≥ 2` implies `|∇u|² = 0` and `|∇b|² = 0` everywhere on
`ℝ² × 𝕋`. -/
theorem gradNormSq3_eq_zero_of_weightedDirichletEnergy_eq_zero
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b)
    (hu_per : IsPeriodicInZ u) (hb_per : IsPeriodicInZ b)
    (hY : ∀ R : ℝ, 2 ≤ R → weightedDirichletEnergy u b R = 0) :
    ∀ x : EuclideanSpace ℝ (Fin 3), gradNormSq3 u x = 0 ∧ gradNormSq3 b x = 0 := by
  have hgn_per : ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ v → IsPeriodicInZ v → IsPeriodicInZ (gradNormSq3 v) := by
    intro v hv hv_per x₁ x₂ x₃
    simp only [gradNormSq3_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [isPeriodicInZ_vecPartialDeriv' (hv.differentiable (by simp)) hv_per i x₁ x₂ x₃]
  have hgn_z_int : ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ v → IsPeriodicInZ v → ∀ (x₁ x₂ x₃ : ℝ) (n : ℤ),
        gradNormSq3 v (vec3 x₁ x₂ (x₃ + n)) = gradNormSq3 v (vec3 x₁ x₂ x₃) := by
    intro v hv hv_per x₁ x₂ x₃ n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hcast : x₃ + (((n : ℤ) + 1 : ℤ) : ℝ) = (x₃ + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [hcast, hgn_per v hv hv_per]
      exact ih
    | pred n ih =>
      have hcast : x₃ + (((-↑n - 1 : ℤ)) : ℝ) = (x₃ + (((-↑n : ℤ)) : ℝ)) - 1 := by
        push_cast; ring
      rw [hcast, ← (hgn_per v hv hv_per x₁ x₂ (x₃ + (((-↑n : ℤ)) : ℝ) - 1)), sub_add_cancel]
      exact ih
  intro x
  let n : ℤ := ⌊x 2⌋
  let z₀ : ℝ := x 2 - n
  have hz₀_ge : 0 ≤ z₀ := sub_nonneg.mpr (Int.floor_le (x 2))
  have hz₀_lt : z₀ < 1 := by linarith [Int.lt_floor_add_one (x 2)]
  let y : EuclideanSpace ℝ (Fin 3) := vec3 (x 0) (x 1) z₀
  let r₀ : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let R : ℝ := max 2 (2 * r₀ + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hr₀_nonneg : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hx0_abs : |x 0| ≤ r₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hx1_abs : |x 1| ≤ r₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
    (gradNormSq3 u z + gradNormSq3 b z) * radialCutoff R (Real.sqrt (z 0 ^ 2 + z 1 ^ 2))
  have hf_cont : Continuous f :=
    ((continuous_gradNormSq3 hu).add (continuous_gradNormSq3 hb)).mul
      ((continuous_radialCutoff R).comp (by fun_prop))
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦
    mul_nonneg (add_nonneg (gradNormSq3_nonneg u z) (gradNormSq3_nonneg b z))
      (radialCutoff_nonneg _ _)
  have hae_zero : f =ᵐ[volume.restrict (slabDisk R)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
      (hf_cont.continuousOn.integrableOn_compact (isCompact_slabDisk R))).mp (hY R hR2)
  have hfy_zero : f y = 0 := by
    by_contra hne
    have hpos : 0 < f y := lt_of_le_of_ne (hf_nonneg y) (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f y / 2)
      (by linarith)
    let ε : ℝ := min ((1 - z₀) / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_le1 : ε ≤ (1 - z₀) / 2 := min_le_left _ _
    have hε_le2 : ε ≤ δ / 2 := min_le_right _ _
    let y' : EuclideanSpace ℝ (Fin 3) := vec3 (x 0) (x 1) (z₀ + ε / 2)
    let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball y' (ε / 4)
    have hU_sub : U ⊆ slabDisk R := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hc : ∀ i : Fin 3, |z i - y' i| ≤ ε / 4 := fun i ↦
        le_trans (PiLp.norm_apply_le (z - y') i) (le_of_lt hz)
      have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
      simp only [y', vec3_zero, vec3_one, vec3_two] at hc0 hc1 hc2
      rw [abs_le] at hc0 hc1 hc2
      refine ⟨?_, ⟨by linarith, by linarith⟩⟩
      have hz0 : |z 0| ≤ r₀ + 1 := abs_le.mpr ⟨by linarith [abs_le.mp hx0_abs],
        by linarith [abs_le.mp hx0_abs]⟩
      have hz1 : |z 1| ≤ r₀ + 1 := abs_le.mpr ⟨by linarith [abs_le.mp hx1_abs],
        by linarith [abs_le.mp hx1_abs]⟩
      have hR_ge : 2 * r₀ + 2 ≤ R := le_max_right _ _
      rw [← sq_abs (z 0), ← sq_abs (z 1)]
      nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    have hae_U : ∀ᵐ z ∂volume, z ∈ U → f z = 0 := by
      rw [EventuallyEq, ae_restrict_iff' (isCompact_slabDisk R).measurableSet] at hae_zero
      filter_upwards [hae_zero] with z hz hzU
      exact hz (hU_sub hzU)
    have hU_pos_meas : 0 < volume U := Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr (by positivity))
    have hnonempty_zero : (U ∩ {z | f z = 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_compl : U ⊆ {z | ¬(z ∈ U → f z = 0)} := fun z hzU h ↦ by
        have : z ∈ U ∩ {z | f z = 0} := ⟨hzU, h hzU⟩
        rw [hempty] at this; exact this
      exact ne_of_gt hU_pos_meas (measure_mono_null hsub_compl hae_U)
    rcases hnonempty_zero with ⟨z, hzU, hfz0⟩
    have hy'y : dist y' y < ε := by
      rw [dist_eq_norm]
      have hdiff : y' - y = vec3 0 0 (ε / 2) := by
        ext i; fin_cases i <;> simp [y', y, vec3_apply]
      have hsq : ‖y' - y‖ ^ 2 < ε ^ 2 := by
        rw [hdiff, norm_sq_vec3]; nlinarith
      nlinarith [norm_nonneg (y' - y)]
    have hdist : dist z y < δ :=
      lt_of_le_of_lt (dist_triangle z y' y) (by linarith [Metric.mem_ball.mp hzU])
    have hfb := hball hdist
    rw [hfz0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hfb
    linarith
  have hcut_y : radialCutoff R (Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) = 1 := by
    simp only [y, vec3_zero, vec3_one]
    have hR_ge : 2 * r₀ + 2 ≤ R := le_max_right _ _
    have hr_lt : r₀ < R - 1 := by linarith
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hr_lt)
  dsimp [f] at hfy_zero
  rw [hcut_y, mul_one] at hfy_zero
  have hy_zero : gradNormSq3 u y = 0 ∧ gradNormSq3 b y = 0 :=
    ⟨by linarith [gradNormSq3_nonneg u y, gradNormSq3_nonneg b y],
     by linarith [gradNormSq3_nonneg u y, gradNormSq3_nonneg b y]⟩
  have hx_eq : x = vec3 (x 0) (x 1) (z₀ + (n : ℝ)) := by
    ext i; fin_cases i <;> simp [z₀, vec3_apply]
  rw [hx_eq, hgn_z_int u hu hu_per (x 0) (x 1) z₀ n, hgn_z_int b hb hb_per (x 0) (x 1) z₀ n]
  exact hy_zero

end CutoffEnergyBasic

end Papers.arxiv_2212_05809
