module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Polychrou, "Solutions of the
   Sinh-Gordon and Sine-Gordon equations and applications", arXiv:2212.09546,
   https://arxiv.org/abs/2212.09546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09546.IsothermalDefs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Characteristic PDE Equivalence and Bäcklund Integral Harmonic Map Construction

This module formalizes Propositions 2 and 3 (`\label{char}` and `\label{PPFD}`) of Section 2 of
Giannis Polychrou, *Solutions of the Sinh-Gordon and sine-Gordon
equations and applications* (`arXiv:2212.09546`):

1. **Characteristic PDE equivalence (Proposition 2)**:
   `correspondsToSinhGordonOn_iff_solvesCharacteristicPDEOn` showing that for `C¹` maps with
   `∂_z u ≠ 0` and `sinh(w) ≠ 0`, `∂_{\bar z} u / ∂_z u = e^{-2 w}` is equivalent to the
   characteristic PDE `∂_x u + i coth(w) ∂_y u = 0`.
2. **Bäcklund integral construction of harmonic maps (Proposition 3)**:
   `backlundIntegralI1`–`backlundIntegralI4`, `backlundHarmonicS`, `backlundHarmonicR`,
   `backlundHarmonicMap`, proving in `backlundHarmonicMap_corresponds_and_isIsothermalHarmonicMapOn`
   that for any `C²` Bäcklund pair `(w, θ)` and `0 < S₀`, `u = R + i S` corresponds to `w` and is
   a harmonic map into the Poincaré upper half-plane, together with
   `not_correspondsToSinhGordonOn_backlundHarmonicMap_without_backlund` showing that Bäcklund
   coupling between `w` and `θ` is essential.

## Main declarations

- `correspondsToSinhGordonOn_iff_solvesCharacteristicPDEOn`.
- `backlundIntegralI1`, `backlundIntegralI2`, `backlundIntegralI3`, `backlundIntegralI4`,
  `backlundHarmonicS`, `backlundHarmonicR`, `backlundHarmonicMap`,
  `backlundHarmonicMap_corresponds_and_isIsothermalHarmonicMapOn`,
  `not_correspondsToSinhGordonOn_backlundHarmonicMap_without_backlund`.

## Source correspondence

- `arXiv:2212.09546`, Section 2:
  - Proposition 2 (`\label{char}`, Eq. `\label{characteristic}`):
    `correspondsToSinhGordonOn_iff_solvesCharacteristicPDEOn`.
  - Proposition 3: `backlundIntegralI1`–`backlundIntegralI4`,
    `backlundHarmonicS`, `backlundHarmonicR`, `backlundHarmonicMap`,
    `backlundHarmonicMap_corresponds_and_isIsothermalHarmonicMapOn`,
    `not_correspondsToSinhGordonOn_backlundHarmonicMap_without_backlund`.

## Formalization Notes

In Section 2, Proposition 3 states the integral
construction for solutions `w` of sinh-Gordon and `θ` of sine-Gordon without explicitly repeating
the Bäcklund coupling (`\label{Back1intro}`–`\label{Back2intro}`) or `S(0, 0) > 0`;
`not_correspondsToSinhGordonOn_backlundHarmonicMap_without_backlund` shows that without Bäcklund
coupling the constructed map fails to correspond to `w`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Laplacian Manifold Topology

/-! ### 4. Characteristic PDE Equivalence (Section 2, Proposition 2 / `\label{char}`) -/

section CharacteristicEquivalence

private lemma ofReal_exp_neg_two_mul_eq_cosh_sinh (r : ℝ) :
    ((Real.exp (-2 * r) : ℝ) : ℂ) =
      ((Real.cosh r : ℂ) - (Real.sinh r : ℂ)) / ((Real.cosh r : ℂ) + (Real.sinh r : ℂ)) := by
  have h1 : Real.cosh r - Real.sinh r = Real.exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : Real.cosh r + Real.sinh r = Real.exp r := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [← ofReal_sub, ← ofReal_add, h1, h2, ← ofReal_div, ← Real.exp_sub]
  congr 2; ring

private lemma cosh_add_sinh_ofReal_ne_zero (r : ℝ) :
    (Real.cosh r : ℂ) + (Real.sinh r : ℂ) ≠ 0 := by
  rw [← ofReal_add, add_comm, Real.sinh_add_cosh]
  exact ofReal_ne_zero.mpr (Real.exp_ne_zero r)

/-- **Proposition 2**: for any `C¹` map `u : Ω → ℂ` with `∂_z u(z) ≠ 0` and
`sinh(w(z)) ≠ 0` on `Ω`, the sinh-Gordon Beltrami correspondence `∂_{\bar z} u / ∂_z u = e^{-2 w}`
holds on `Ω` if and only if `u` solves the characteristic PDE `∂_x u + I coth(w) ∂_y u = 0` on
`Ω`. -/
theorem correspondsToSinhGordonOn_iff_solvesCharacteristicPDEOn {Ω : Set ℂ} {w : ℂ → ℝ}
    {u : ℂ → ℂ} (hsh : ∀ z ∈ Ω, Real.sinh (w z) ≠ 0)
    (huz : ∀ z ∈ Ω, planarWirtingerDeriv u z ≠ 0) :
    CorrespondsToSinhGordonOn Ω w u ↔ SolvesCharacteristicPDEOn Ω w u := by
  rw [correspondsToSinhGordonOn_iff_planarWirtingerDerivBar_eq, solvesCharacteristicPDEOn_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨_, hbel⟩ := h z hz
    have hsh_ne : (Real.sinh (w z) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hsh z hz)
    have hsum_ne : (Real.cosh (w z) : ℂ) + (Real.sinh (w z) : ℂ) ≠ 0 :=
      cosh_add_sinh_ofReal_ne_zero (w z)
    refine ⟨hsh z hz, ?_⟩
    rw [partialX_eq_planarWirtingerDeriv_add, partialY_eq_I_mul_planarWirtingerDeriv_sub, hbel,
      ofReal_exp_neg_two_mul_eq_cosh_sinh]
    field_simp [hsh_ne, hsum_ne]
    ring_nf; simp only [I_sq]; ring
  · obtain ⟨_, hpde⟩ := h z hz
    have hsh_ne : (Real.sinh (w z) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hsh z hz)
    have hsum_ne : (Real.cosh (w z) : ℂ) + (Real.sinh (w z) : ℂ) ≠ 0 :=
      cosh_add_sinh_ofReal_ne_zero (w z)
    rw [partialX_eq_planarWirtingerDeriv_add, partialY_eq_I_mul_planarWirtingerDeriv_sub] at hpde
    refine ⟨huz z hz, ?_⟩
    rw [ofReal_exp_neg_two_mul_eq_cosh_sinh]
    have hpde' : (planarWirtingerDeriv u z + planarWirtingerDerivBar u z) * (Real.sinh (w z) : ℂ) -
        (Real.cosh (w z) : ℂ) * (planarWirtingerDeriv u z - planarWirtingerDerivBar u z) = 0 := by
      have hm := congrArg (· * (Real.sinh (w z) : ℂ)) hpde
      simp only [zero_mul] at hm
      have hdiv_sh : (planarWirtingerDeriv u z + planarWirtingerDerivBar u z +
            I * ((Real.cosh (w z) : ℂ) / (Real.sinh (w z) : ℂ)) *
              (I * (planarWirtingerDeriv u z - planarWirtingerDerivBar u z))) *
          (Real.sinh (w z) : ℂ) =
          (planarWirtingerDeriv u z + planarWirtingerDerivBar u z) * (Real.sinh (w z) : ℂ) +
            (I * I) * ((Real.cosh (w z) : ℂ) *
              (planarWirtingerDeriv u z - planarWirtingerDerivBar u z)) := by
        field_simp [hsh_ne]
      rw [hdiv_sh, I_mul_I] at hm
      linear_combination hm
    have hrel : planarWirtingerDerivBar u z * ((Real.cosh (w z) : ℂ) + (Real.sinh (w z) : ℂ)) =
        ((Real.cosh (w z) : ℂ) - (Real.sinh (w z) : ℂ)) * planarWirtingerDeriv u z := by
      linear_combination hpde'
    rw [div_mul_eq_mul_div, eq_div_iff hsum_ne, hrel]

end CharacteristicEquivalence

/-! ### 5. Bäcklund Integral Construction of Harmonic Maps (Section 2, Prop. 3 / `\label{PPFD}`) -/

section BacklundIntegralConstruction

/-- First Bäcklund line integral `I₁(x) = ∫_0^x cosh w(t, 0) sin θ(t, 0) dt` (Section 2,
Proposition 3 / `\label{PPFD}`). -/
noncomputable def backlundIntegralI1 (w θ : ℂ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.cosh (w t) * Real.sin (θ t)

/-- Second Bäcklund line integral `I₂(x, y) = ∫_0^y sinh w(x, s) cos θ(x, s) ds` (Section 2,
Proposition 3 / `\label{PPFD}`). -/
noncomputable def backlundIntegralI2 (w θ : ℂ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y,
    Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (s : ℂ) * I))

/-- Third Bäcklund line integral `I₃(x) = ∫_0^x e^{2 I₁(t)} cosh w(t, 0) cos θ(t, 0) dt`
(Section 2, Proposition 3 / `\label{PPFD}`). -/
noncomputable def backlundIntegralI3 (w θ : ℂ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x,
    Real.exp (2 * backlundIntegralI1 w θ t) * Real.cosh (w t) * Real.cos (θ t)

/-- Fourth Bäcklund line integral
`I₄(x, y) = e^{2 I₁(x)} ∫_0^y e^{2 I₂(x, s)} sinh w(x, s) sin θ(x, s) ds` (Section 2,
Proposition 3 / `\label{PPFD}`). -/
noncomputable def backlundIntegralI4 (w θ : ℂ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (2 * backlundIntegralI1 w θ x) *
    ∫ s in (0 : ℝ)..y,
      Real.exp (2 * backlundIntegralI2 w θ x s) *
        Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (s : ℂ) * I))

/-- Imaginary-part component `S(x, y) = S₀ e^{2 (I₁(x) + I₂(x, y))}` in Proposition 3. -/
noncomputable def backlundHarmonicS (w θ : ℂ → ℝ) (S₀ : ℝ) (z : ℂ) : ℝ :=
  S₀ * Real.exp (2 * (backlundIntegralI1 w θ z.re + backlundIntegralI2 w θ z.re z.im))

/-- Real-part component `R(x, y) = R₀ + 2 S₀ (I₃(x) - I₄(x, y))` in Proposition 3. -/
noncomputable def backlundHarmonicR (w θ : ℂ → ℝ) (R₀ S₀ : ℝ) (z : ℂ) : ℝ :=
  R₀ + 2 * S₀ * (backlundIntegralI3 w θ z.re - backlundIntegralI4 w θ z.re z.im)

/-- Complex harmonic map `u(z) = R(z) + i S(z)` constructed in Proposition 3. -/
noncomputable def backlundHarmonicMap (w θ : ℂ → ℝ) (R₀ S₀ : ℝ) (z : ℂ) : ℂ :=
  (backlundHarmonicR w θ R₀ S₀ z : ℂ) + (backlundHarmonicS w θ S₀ z : ℂ) * I

@[simp] lemma backlundIntegralI1_zero (w θ : ℂ → ℝ) : backlundIntegralI1 w θ 0 = 0 := by
  simp [backlundIntegralI1]

@[simp] lemma backlundIntegralI2_zero_right (w θ : ℂ → ℝ) (x : ℝ) :
    backlundIntegralI2 w θ x 0 = 0 := by
  simp [backlundIntegralI2]

@[simp] lemma backlundIntegralI3_zero (w θ : ℂ → ℝ) : backlundIntegralI3 w θ 0 = 0 := by
  simp [backlundIntegralI3]

@[simp] lemma backlundIntegralI4_zero_right (w θ : ℂ → ℝ) (x : ℝ) :
    backlundIntegralI4 w θ x 0 = 0 := by
  simp [backlundIntegralI4]

@[simp] lemma backlundHarmonicS_zero (w θ : ℂ → ℝ) (S₀ : ℝ) :
    backlundHarmonicS w θ S₀ 0 = S₀ := by
  simp [backlundHarmonicS]

@[simp] lemma backlundHarmonicR_zero (w θ : ℂ → ℝ) (R₀ S₀ : ℝ) :
    backlundHarmonicR w θ R₀ S₀ 0 = R₀ := by
  simp [backlundHarmonicR]

private noncomputable def coordPairToComplex : ℝ × ℝ →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (((ContinuousLinearMap.mul ℝ ℂ).flip I ∘L ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma coordPairToComplex_apply (p : ℝ × ℝ) :
    coordPairToComplex p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
  simp [coordPairToComplex, mul_comm]

private lemma uIcc_subset_of_convex {I : Set ℝ} (hI : Convex ℝ I) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : [[a, b]] ⊆ I := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab]; exact hI.ordConnected.out ha hb
  · rw [uIcc_of_ge hba]; exact hI.ordConnected.out hb ha

private lemma hasDerivAt_sliceX {f : ℂ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I))
      (partialX f ((x : ℂ) + (y : ℂ) * I)) x := by
  have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  simpa only [Function.comp_def, partialX_apply] using hf.hasFDerivAt.comp_hasDerivAt x hγ

private lemma hasDerivAt_sliceY {f : ℂ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * I))
      (partialY f ((x : ℂ) + (y : ℂ) * I)) y := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  simpa only [Function.comp_def, partialY_apply] using hf.hasFDerivAt.comp_hasDerivAt y hγ

private lemma contDiffOn_integral_zero_right {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIy_conv : Convex ℝ Iy) (hy0 : (0 : ℝ) ∈ Iy) {n : ℕ∞} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ n g.uncurry (Ix ×ˢ Iy)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, g p.1 s) (Ix ×ˢ Iy) := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, g p.1 s) =
      fun p : ℝ × ℝ ↦ p.2 * ∫ u in (0 : ℝ)..1, g p.1 (u * p.2) := by
    ext p
    have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := g p.1) p.2
    simpa only [zero_mul, one_mul, smul_eq_mul] using h.symm
  rw [heq]
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2))
      ((Ix ×ˢ Iy) ×ˢ [[(0 : ℝ), 1]]) (Ix ×ˢ Iy) := by
    rintro ⟨⟨x, y⟩, u⟩ ⟨⟨hx, hy⟩, hu⟩
    rw [uIcc_of_le zero_le_one] at hu
    refine ⟨hx, ?_⟩
    have hcomb : (1 - u) • (0 : ℝ) + u • y ∈ Iy :=
      hIy_conv hy0 hy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    simpa only [smul_eq_mul, mul_zero, zero_add] using hcomb
  have hcd_un : ContDiffOn ℝ n
      (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) ↦ g p.1 (u * p.2))
      ((Ix ×ˢ Iy) ×ˢ [[(0 : ℝ), 1]]) := by
    have hinner : ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
    exact hg.comp hinner.contDiffOn hmaps
  exact contDiffOn_snd.mul (hcd_un.parametric_intervalIntegral (hIx.prod hIy))

private lemma contDiffOn_integral_zero_left {Ix : Set ℝ} (hIx : IsOpen Ix)
    (hIx_conv : Convex ℝ Ix) (hx0 : (0 : ℝ) ∈ Ix) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ Ix) :
    ContDiffOn ℝ 2 (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, φ t) Ix ∧
      ∀ x ∈ Ix, HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, φ t) (φ x) x := by
  have hderiv : ∀ x ∈ Ix, HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, φ t) (φ x) x := by
    intro x hx
    have hsub : [[(0 : ℝ), x]] ⊆ Ix := uIcc_subset_of_convex hIx_conv hx0 hx
    have hc_all : ∀ t ∈ Ix, ContinuousAt φ t := fun t ht ↦
      hφ.continuousOn.continuousAt (hIx.mem_nhds ht)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hφ.continuousOn.mono hsub).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter hIx hc_all x hx) (hc_all x hx)
  refine ⟨fun x hx ↦ ?_, hderiv⟩
  have hφ1 : ContDiffAt ℝ (1 : ℕ) (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (φ t)) x :=
    contDiffAt_const.smulRight ((hφ.of_le (by norm_num)).contDiffAt (hIx.mem_nhds hx))
  have h2 : ContDiffAt ℝ ((1 : ℕ) + 1) (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, φ t) x :=
    (contDiffAt_succ_iff_hasFDerivAt (n := (1 : ℕ))).mpr
      ⟨fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (φ t),
        ⟨Ix, hIx.mem_nhds hx, fun t ht ↦ (hderiv t ht).hasFDerivAt⟩, hφ1⟩
  exact (show ContDiffAt ℝ 2 (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, φ t) x from h2).contDiffWithinAt

private lemma contDiffOn_coordPairToComplex_comp {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {w θ : ℂ → ℝ} (hw2 : ContDiffOn ℝ 2 w (openComplexRect Ix Iy))
    (hθ2 : ContDiffOn ℝ 2 θ (openComplexRect Ix Iy)) :
    IsOpen (openComplexRect Ix Iy) ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ w (coordPairToComplex p)) (Ix ×ˢ Iy) ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ θ (coordPairToComplex p)) (Ix ×ˢ Iy) := by
  have hmaps : MapsTo coordPairToComplex (Ix ×ˢ Iy) (openComplexRect Ix Iy) := fun p hp ↦ by
    rw [coordPairToComplex_apply]; exact mk_mem_openComplexRect_iff.mpr hp
  exact ⟨isOpen_openComplexRect hIx hIy,
    hw2.comp coordPairToComplex.contDiff.contDiffOn hmaps,
    hθ2.comp coordPairToComplex.contDiff.contDiffOn hmaps⟩

private lemma intervalIntegrable_fderiv_of_continuousOn_deriv {g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hcont : ContinuousOn (fun s ↦ deriv (fun t ↦ g t s) x) [[(0 : ℝ), y]]) :
    IntervalIntegrable (fun s ↦ fderiv ℝ (fun t ↦ g t s) x) volume 0 y := by
  have hsmul : ContinuousOn
      (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv (fun t ↦ g t s) x))
      [[(0 : ℝ), y]] :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
      hcont
  refine (hsmul.congr fun s _ ↦ ContinuousLinearMap.ext fun v ↦ ?_).intervalIntegrable
  simp [fderiv_eq_smul_deriv]

private lemma intervalIntegral_fderiv_apply_one {g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hcont : ContinuousOn (fun s ↦ deriv (fun t ↦ g t s) x) [[(0 : ℝ), y]]) :
    (∫ s in (0 : ℝ)..y, fderiv ℝ (fun t ↦ g t s) x) 1 =
      ∫ s in (0 : ℝ)..y, deriv (fun t ↦ g t s) x := by
  have hint := intervalIntegrable_fderiv_of_continuousOn_deriv hcont
  have hcomm := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint).symm
  simpa only [ContinuousLinearMap.apply_apply, fderiv_eq_smul_deriv, one_smul] using hcomm

private lemma hasDerivAt_backlundIntegralI2_left {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIy_conv : Convex ℝ Iy) (hy0 : (0 : ℝ) ∈ Iy) {w θ : ℂ → ℝ}
    (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ)
    (hw2 : ContDiffOn ℝ 2 w (openComplexRect Ix Iy))
    (hθ2 : ContDiffOn ℝ 2 θ (openComplexRect Ix Iy))
    {x : ℝ} (hx : x ∈ Ix) {y : ℝ} (hy : y ∈ Iy) :
    HasDerivAt (fun t ↦ backlundIntegralI2 w θ t y)
      (Real.cosh (w ((x : ℂ) + (y : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) -
        Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ))) x := by
  set Ω := openComplexRect Ix Iy
  obtain ⟨hΩ, hw_pair, hθ_pair⟩ := contDiffOn_coordPairToComplex_comp hIx hIy hw2 hθ2
  let g2 : ℝ → ℝ → ℝ := fun t s ↦
    Real.sinh (w ((t : ℂ) + (s : ℂ) * I)) * Real.cos (θ ((t : ℂ) + (s : ℂ) * I))
  have hg2_cd : ContDiffOn ℝ 2 g2.uncurry (Ix ×ˢ Iy) :=
    ((ContDiff.comp_contDiffOn Real.contDiff_sinh hw_pair).mul
      (ContDiff.comp_contDiffOn Real.contDiff_cos hθ_pair)).congr
      fun p _ ↦ by simp [g2, Function.uncurry, coordPairToComplex_apply]
  have hsubY : [[(0 : ℝ), y]] ⊆ Iy := uIcc_subset_of_convex hIy_conv hy0 hy
  have hF1 : ContDiffOn ℝ 1 g2.uncurry (Ix ×ˢ [[(0 : ℝ), y]]) :=
    (hg2_cd.of_le (by norm_num)).mono (Set.prod_mono_right hsubY)
  have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hIx.mem_nhds hx) hF1
  let H : ℝ → ℝ := fun s ↦
    Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (s : ℂ) * I))
  have hH_ftc : ∀ s ∈ [[(0 : ℝ), y]], HasDerivAt H (deriv (fun t ↦ g2 t s) x) s := by
    intro s hs
    have hz_mem : (x : ℂ) + (s : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hsubY hs⟩
    have hwd : DifferentiableAt ℝ w ((x : ℂ) + (s : ℂ) * I) :=
      (hw2.contDiffAt (hΩ.mem_nhds hz_mem)).differentiableAt (by simp)
    have hθd : DifferentiableAt ℝ θ ((x : ℂ) + (s : ℂ) * I) :=
      (hθ2.contDiffAt (hΩ.mem_nhds hz_mem)).differentiableAt (by simp)
    have dgX := ((Real.hasDerivAt_sinh _).comp x (hasDerivAt_sliceX hwd)).mul
      ((Real.hasDerivAt_cos _).comp x (hasDerivAt_sliceX hθd))
    have dHY := ((Real.hasDerivAt_cosh _).comp s (hasDerivAt_sliceY hwd)).mul
      ((Real.hasDerivAt_sin _).comp s (hasDerivAt_sliceY hθd))
    simp only [Function.comp_def] at dgX dHY
    obtain ⟨hb1, hb2⟩ := hB.2.2.2 _ hz_mem
    have hdgX_eq : deriv (fun t ↦ g2 t s) x =
        Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * partialX w ((x : ℂ) + (s : ℂ) * I) *
          Real.cos (θ ((x : ℂ) + (s : ℂ) * I)) +
        Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) *
          (-Real.sin (θ ((x : ℂ) + (s : ℂ) * I)) * partialX θ ((x : ℂ) + (s : ℂ) * I)) :=
      dgX.deriv
    rw [hdgX_eq]
    convert dHY using 1
    linear_combination
      Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)) * hb1 -
      Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (s : ℂ) * I)) * hb2
  have hH_cd : ContDiffOn ℝ 2 H Iy :=
    (((ContDiff.comp_contDiffOn Real.contDiff_cosh hw_pair).mul
      (ContDiff.comp_contDiffOn Real.contDiff_sin hθ_pair)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun s hs ↦ ⟨hx, hs⟩)).congr
      fun s _ ↦ by simp [H, coordPairToComplex_apply]
  have hcont_d : ContinuousOn (fun s ↦ deriv (fun t ↦ g2 t s) x) [[(0 : ℝ), y]] :=
    ((hH_cd.continuousOn_deriv_of_isOpen hIy (by norm_num)).mono hsubY).congr
      fun s hs ↦ (hH_ftc s hs).deriv.symm
  have hder_param : HasDerivAt (fun t ↦ backlundIntegralI2 w θ t y)
      (∫ s in (0 : ℝ)..y, deriv (fun t ↦ g2 t s) x) x := by
    have h := hparam.hasDerivAt
    rw [intervalIntegral_fderiv_apply_one hcont_d] at h
    simpa [backlundIntegralI2] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_ftc
    hcont_d.intervalIntegrable] at hder_param
  simpa [H] using hder_param

private lemma hasDerivAt_backlundIntegralI4_left {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIy_conv : Convex ℝ Iy) (hy0 : (0 : ℝ) ∈ Iy) {w θ : ℂ → ℝ}
    (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ)
    (hw2 : ContDiffOn ℝ 2 w (openComplexRect Ix Iy))
    (hθ2 : ContDiffOn ℝ 2 θ (openComplexRect Ix Iy))
    (hI1_deriv : ∀ t ∈ Ix, HasDerivAt (backlundIntegralI1 w θ)
      (Real.cosh (w (t : ℂ)) * Real.sin (θ (t : ℂ))) t)
    (hI2_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ backlundIntegralI2 w θ p.1 p.2) (Ix ×ˢ Iy))
    (hI2_derivY : ∀ t ∈ Ix, ∀ s ∈ Iy, HasDerivAt (fun r ↦ backlundIntegralI2 w θ t r)
      (Real.sinh (w ((t : ℂ) + (s : ℂ) * I)) * Real.cos (θ ((t : ℂ) + (s : ℂ) * I))) s)
    {x : ℝ} (hx : x ∈ Ix) {y : ℝ} (hy : y ∈ Iy) :
    HasDerivAt (fun t ↦ backlundIntegralI4 w θ t y)
      (Real.exp (2 * backlundIntegralI1 w θ x) * Real.cosh (w (x : ℂ)) * Real.cos (θ (x : ℂ)) -
        Real.exp (2 * (backlundIntegralI1 w θ x + backlundIntegralI2 w θ x y)) *
          Real.cosh (w ((x : ℂ) + (y : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (y : ℂ) * I))) x := by
  set Ω := openComplexRect Ix Iy
  obtain ⟨hΩ, hw_pair, hθ_pair⟩ := contDiffOn_coordPairToComplex_comp hIx hIy hw2 hθ2
  let g4 : ℝ → ℝ → ℝ := fun t s ↦
    Real.exp (2 * backlundIntegralI2 w θ t s) *
      Real.sinh (w ((t : ℂ) + (s : ℂ) * I)) * Real.sin (θ ((t : ℂ) + (s : ℂ) * I))
  have hg4_cd : ContDiffOn ℝ 2 g4.uncurry (Ix ×ˢ Iy) :=
    (((ContDiff.comp_contDiffOn Real.contDiff_exp
        ((contDiffOn_const (𝕜 := ℝ) (n := 2) (c := (2 : ℝ))).mul hI2_cd)).mul
      (ContDiff.comp_contDiffOn Real.contDiff_sinh hw_pair)).mul
      (ContDiff.comp_contDiffOn Real.contDiff_sin hθ_pair)).congr
      fun p _ ↦ by simp [g4, Function.uncurry, coordPairToComplex_apply]
  have hsubY : [[(0 : ℝ), y]] ⊆ Iy := uIcc_subset_of_convex hIy_conv hy0 hy
  have hF1 : ContDiffOn ℝ 1 g4.uncurry (Ix ×ˢ [[(0 : ℝ), y]]) :=
    (hg4_cd.of_le (by norm_num)).mono (Set.prod_mono_right hsubY)
  have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hIx.mem_nhds hx) hF1
  have hexp1 : HasDerivAt (fun t ↦ Real.exp (2 * backlundIntegralI1 w θ t))
      (Real.exp (2 * backlundIntegralI1 w θ x) *
        (2 * (Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ))))) x :=
    (Real.hasDerivAt_exp _).comp x ((hI1_deriv x hx).const_mul 2)
  let H4 : ℝ → ℝ := fun s ↦
    Real.exp (2 * (backlundIntegralI1 w θ x + backlundIntegralI2 w θ x s)) *
      Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (s : ℂ) * I))
  have hH4_ftc : ∀ s ∈ [[(0 : ℝ), y]],
      HasDerivAt H4
        (-(Real.exp (2 * backlundIntegralI1 w θ x) *
          (2 * (Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ))) * g4 x s +
            deriv (fun t ↦ g4 t s) x))) s := by
    intro s hs
    have hsIy : s ∈ Iy := hsubY hs
    have hz_mem : (x : ℂ) + (s : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hsIy⟩
    have hwd : DifferentiableAt ℝ w ((x : ℂ) + (s : ℂ) * I) :=
      (hw2.contDiffAt (hΩ.mem_nhds hz_mem)).differentiableAt (by simp)
    have hθd : DifferentiableAt ℝ θ ((x : ℂ) + (s : ℂ) * I) :=
      (hθ2.contDiffAt (hΩ.mem_nhds hz_mem)).differentiableAt (by simp)
    have hexp2X := (Real.hasDerivAt_exp _).comp x
      ((hasDerivAt_backlundIntegralI2_left hIx hIy hIy_conv hy0 hB hw2 hθ2 hx hsIy).const_mul 2)
    have dg4X := (hexp2X.mul ((Real.hasDerivAt_sinh _).comp x (hasDerivAt_sliceX hwd))).mul
      ((Real.hasDerivAt_sin _).comp x (hasDerivAt_sliceX hθd))
    have hexp12Y := (Real.hasDerivAt_exp _).comp s
      (((hI2_derivY x hx s hsIy).const_add (backlundIntegralI1 w θ x)).const_mul 2)
    have dH4Y := (hexp12Y.mul ((Real.hasDerivAt_cosh _).comp s (hasDerivAt_sliceY hwd))).mul
      ((Real.hasDerivAt_cos _).comp s (hasDerivAt_sliceY hθd))
    simp only [Function.comp_def] at dg4X dH4Y
    obtain ⟨hb1, hb2⟩ := hB.2.2.2 _ hz_mem
    have hdg4_eq : deriv (fun t ↦ g4 t s) x =
        (Real.exp (2 * backlundIntegralI2 w θ x s) *
            (2 * (Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (s : ℂ) * I)) -
              Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ)))) *
            Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) +
          Real.exp (2 * backlundIntegralI2 w θ x s) *
            (Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * partialX w ((x : ℂ) + (s : ℂ) * I))) *
          Real.sin (θ ((x : ℂ) + (s : ℂ) * I)) +
        Real.exp (2 * backlundIntegralI2 w θ x s) * Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) *
          (Real.cos (θ ((x : ℂ) + (s : ℂ) * I)) * partialX θ ((x : ℂ) + (s : ℂ) * I)) :=
      dg4X.deriv
    rw [hdg4_eq]
    convert dH4Y using 1
    have hexp_split : Real.exp (2 * (backlundIntegralI1 w θ x + backlundIntegralI2 w θ x s)) =
        Real.exp (2 * backlundIntegralI1 w θ x) * Real.exp (2 * backlundIntegralI2 w θ x s) := by
      rw [mul_add, Real.exp_add]
    dsimp only [g4]
    simp only [Pi.mul_apply]
    rw [hexp_split]
    linear_combination
      -(Real.exp (2 * backlundIntegralI1 w θ x) * Real.exp (2 * backlundIntegralI2 w θ x s) *
        Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (s : ℂ) * I)) * hb1) -
      Real.exp (2 * backlundIntegralI1 w θ x) * Real.exp (2 * backlundIntegralI2 w θ x s) *
        Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)) * hb2
  have hH4_cd : ContDiffOn ℝ 2 H4 Iy :=
    (((ContDiff.comp_contDiffOn Real.contDiff_exp
        ((contDiffOn_const (𝕜 := ℝ) (n := 2) (c := (2 : ℝ))).mul
          ((contDiffOn_const (c := backlundIntegralI1 w θ x)).add
            (hI2_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
              (fun s hs ↦ ⟨hx, hs⟩))))).mul
      ((ContDiff.comp_contDiffOn Real.contDiff_cosh hw_pair).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun s hs ↦ ⟨hx, hs⟩))).mul
      ((ContDiff.comp_contDiffOn Real.contDiff_cos hθ_pair).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun s hs ↦ ⟨hx, hs⟩))).congr
      fun s _ ↦ by simp [H4, coordPairToComplex_apply]
  have hcont_d4 : ContinuousOn (fun s ↦ -(Real.exp (2 * backlundIntegralI1 w θ x) *
      (2 * (Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ))) * g4 x s +
        deriv (fun t ↦ g4 t s) x))) [[(0 : ℝ), y]] :=
    ((hH4_cd.continuousOn_deriv_of_isOpen hIy (by norm_num)).mono hsubY).congr
      fun s hs ↦ (hH4_ftc s hs).deriv.symm
  have h_int4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hH4_ftc hcont_d4.intervalIntegrable
  have hF1_x : ContinuousOn (g4 x) [[(0 : ℝ), y]] :=
    (((hg4_cd.continuousOn).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨hx, hs⟩)).mono hsubY)
  have hcont_der4 : ContinuousOn (fun s ↦ deriv (fun t ↦ g4 t s) x) [[(0 : ℝ), y]] := by
    have hrec : ContinuousOn (fun s ↦
        (-(fun r ↦ -(Real.exp (2 * backlundIntegralI1 w θ x) *
          (2 * (Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ))) * g4 x r +
            deriv (fun t ↦ g4 t r) x))) s) / Real.exp (2 * backlundIntegralI1 w θ x) -
          2 * (Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ))) * g4 x s) [[(0 : ℝ), y]] :=
      ((hcont_d4.neg.div_const _).sub (hF1_x.const_mul _))
    refine hrec.congr fun s _ ↦ ?_
    have hexp_ne : Real.exp (2 * backlundIntegralI1 w θ x) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp_ne]; ring
  have hder_param : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..y, g4 t s)
      (∫ s in (0 : ℝ)..y, deriv (fun t ↦ g4 t s) x) x := by
    have h := hparam.hasDerivAt
    rw [intervalIntegral_fderiv_apply_one hcont_der4] at h
    exact h
  have hprod_der := hexp1.mul hder_param
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hF1_x.intervalIntegrable.const_mul _)
      hcont_der4.intervalIntegrable,
    intervalIntegral.integral_const_mul] at h_int4
  have hmul_eq : Real.exp (2 * backlundIntegralI1 w θ x) *
        (2 * (Real.cosh (w (x : ℂ)) * Real.sin (θ (x : ℂ)))) *
        (∫ s in (0 : ℝ)..y, g4 x s) +
      Real.exp (2 * backlundIntegralI1 w θ x) * ∫ s in (0 : ℝ)..y, deriv (fun t ↦ g4 t s) x =
      H4 0 - H4 y := by linarith
  convert hprod_der using 1
  · ext t; simp [backlundIntegralI4, g4]
  · rw [hmul_eq]; simp [H4]

/-- **Proposition 3**: on any convex open coordinate rectangle
`Ω = openComplexRect Ix Iy` containing `0`, if `(w, θ)` is a `C²` Bäcklund pair on `Ω` and
`0 < S₀`, then `u = backlundHarmonicMap w θ R₀ S₀` corresponds to `w`
(`CorrespondsToSinhGordonOn Ω w u`) and is a harmonic map into the Poincaré upper half-plane
(`IsIsothermalHarmonicMapOn Ω poincareUpperHalfPlaneSet poincareConformalExp u`). -/
theorem backlundHarmonicMap_corresponds_and_isIsothermalHarmonicMapOn
    {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy) (hIx_conv : Convex ℝ Ix)
    (hIy_conv : Convex ℝ Iy) (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {w θ : ℂ → ℝ} (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ)
    (hw2 : ContDiffOn ℝ 2 w (openComplexRect Ix Iy))
    (hθ2 : ContDiffOn ℝ 2 θ (openComplexRect Ix Iy)) (R₀ : ℝ) {S₀ : ℝ} (hS₀ : 0 < S₀) :
    let Ω := openComplexRect Ix Iy
    let u := backlundHarmonicMap w θ R₀ S₀
    CorrespondsToSinhGordonOn Ω w u ∧
      IsIsothermalHarmonicMapOn Ω poincareUpperHalfPlaneSet poincareConformalExp u := by
  dsimp only
  set Ω := openComplexRect Ix Iy
  set u := backlundHarmonicMap w θ R₀ S₀
  obtain ⟨hΩ, hw_pair, hθ_pair⟩ := contDiffOn_coordPairToComplex_comp hIx hIy hw2 hθ2
  have hw_x0 : ContDiffOn ℝ 2 (fun t : ℝ ↦ w (t : ℂ)) Ix := by
    have h := hw_pair.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun t ht ↦ ⟨ht, hy0⟩ : MapsTo (fun t : ℝ ↦ (t, (0 : ℝ))) Ix (Ix ×ˢ Iy))
    simpa [Function.comp_def, coordPairToComplex_apply] using h
  have hθ_x0 : ContDiffOn ℝ 2 (fun t : ℝ ↦ θ (t : ℂ)) Ix := by
    have h := hθ_pair.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun t ht ↦ ⟨ht, hy0⟩ : MapsTo (fun t : ℝ ↦ (t, (0 : ℝ))) Ix (Ix ×ˢ Iy))
    simpa [Function.comp_def, coordPairToComplex_apply] using h
  obtain ⟨hI1_cd, hI1_deriv⟩ := contDiffOn_integral_zero_left hIx hIx_conv hx0
    ((ContDiff.comp_contDiffOn Real.contDiff_cosh hw_x0).mul
      (ContDiff.comp_contDiffOn Real.contDiff_sin hθ_x0))
  let g2 : ℝ → ℝ → ℝ := fun x s ↦
    Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (s : ℂ) * I))
  have hg2_cd : ContDiffOn ℝ 2 g2.uncurry (Ix ×ˢ Iy) :=
    ((ContDiff.comp_contDiffOn Real.contDiff_sinh hw_pair).mul
      (ContDiff.comp_contDiffOn Real.contDiff_cos hθ_pair)).congr
      fun p _ ↦ by simp [g2, Function.uncurry, coordPairToComplex_apply]
  have hI2_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ backlundIntegralI2 w θ p.1 p.2) (Ix ×ˢ Iy) :=
    contDiffOn_integral_zero_right hIx hIy hIy_conv hy0 hg2_cd
  have hI2_derivY : ∀ x ∈ Ix, ∀ y ∈ Iy, HasDerivAt (fun s ↦ backlundIntegralI2 w θ x s)
      (g2 x y) y := fun x hx y hy ↦
    (contDiffOn_integral_zero_left hIy hIy_conv hy0
      (hg2_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs ↦ ⟨hx, hs⟩))).2 y hy
  obtain ⟨hI3_cd, hI3_deriv⟩ := contDiffOn_integral_zero_left hIx hIx_conv hx0
    (((ContDiff.comp_contDiffOn Real.contDiff_exp (contDiffOn_const.mul hI1_cd)).mul
      (ContDiff.comp_contDiffOn Real.contDiff_cosh hw_x0)).mul
      (ContDiff.comp_contDiffOn Real.contDiff_cos hθ_x0))
  let g4 : ℝ → ℝ → ℝ := fun x s ↦
    Real.exp (2 * backlundIntegralI2 w θ x s) *
      Real.sinh (w ((x : ℂ) + (s : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (s : ℂ) * I))
  have hg4_cd : ContDiffOn ℝ 2 g4.uncurry (Ix ×ˢ Iy) :=
    (((ContDiff.comp_contDiffOn Real.contDiff_exp
        ((contDiffOn_const (𝕜 := ℝ) (n := 2) (c := (2 : ℝ))).mul hI2_cd)).mul
      (ContDiff.comp_contDiffOn Real.contDiff_sinh hw_pair)).mul
      (ContDiff.comp_contDiffOn Real.contDiff_sin hθ_pair)).congr
      fun p _ ↦ by simp [g4, Function.uncurry, coordPairToComplex_apply]
  have hI4_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ backlundIntegralI4 w θ p.1 p.2) (Ix ×ˢ Iy) :=
    (ContDiff.comp_contDiffOn Real.contDiff_exp
      ((contDiffOn_const (𝕜 := ℝ) (n := 2) (c := (2 : ℝ))).mul
        (hI1_cd.comp contDiffOn_fst (fun _ hp ↦ (Set.mem_prod.mp hp).1)))).mul
      (contDiffOn_integral_zero_right hIx hIy hIy_conv hy0 hg4_cd)
  have hI4_derivY : ∀ x ∈ Ix, ∀ y ∈ Iy, HasDerivAt (fun s ↦ backlundIntegralI4 w θ x s)
      (Real.exp (2 * (backlundIntegralI1 w θ x + backlundIntegralI2 w θ x y)) *
        Real.sinh (w ((x : ℂ) + (y : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (y : ℂ) * I))) y := by
    intro x hx y hy
    have hftc := (contDiffOn_integral_zero_left hIy hIy_conv hy0
      (hg4_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs ↦ ⟨hx, hs⟩))).2 y hy
    have hftc' : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, g4 x r) (g4 x y) y := by
      simpa [Function.comp_def] using hftc
    convert hftc'.const_mul (Real.exp (2 * backlundIntegralI1 w θ x)) using 1
    · ext s; simp [backlundIntegralI4, g4]
    · simp only [g4, mul_add, Real.exp_add]; ring
  have hcoord_maps : MapsTo (fun z : ℂ ↦ (z.re, z.im)) Ω (Ix ×ˢ Iy) := fun z hz ↦ hz
  have hI1_Ω : ContDiffOn ℝ 2 (fun z : ℂ ↦ backlundIntegralI1 w θ z.re) Ω :=
    hI1_cd.comp reCLM.contDiff.contDiffOn (fun z hz ↦ hz.1)
  have hI2_Ω : ContDiffOn ℝ 2 (fun z : ℂ ↦ backlundIntegralI2 w θ z.re z.im) Ω :=
    hI2_cd.comp (reCLM.contDiff.prodMk imCLM.contDiff).contDiffOn hcoord_maps
  have hI3_Ω : ContDiffOn ℝ 2 (fun z : ℂ ↦ backlundIntegralI3 w θ z.re) Ω :=
    hI3_cd.comp reCLM.contDiff.contDiffOn (fun z hz ↦ hz.1)
  have hI4_Ω : ContDiffOn ℝ 2 (fun z : ℂ ↦ backlundIntegralI4 w θ z.re z.im) Ω :=
    hI4_cd.comp (reCLM.contDiff.prodMk imCLM.contDiff).contDiffOn hcoord_maps
  have hS_cd : ContDiffOn ℝ 2 (backlundHarmonicS w θ S₀) Ω := by
    unfold backlundHarmonicS
    exact (contDiffOn_const (𝕜 := ℝ) (n := 2) (c := S₀)).mul
      ((ContDiff.comp_contDiffOn Real.contDiff_exp
        ((contDiffOn_const (𝕜 := ℝ) (n := 2) (c := (2 : ℝ))).mul (hI1_Ω.add hI2_Ω))).congr
        fun _ _ ↦ rfl)
  have hR_cd : ContDiffOn ℝ 2 (backlundHarmonicR w θ R₀ S₀) Ω := by
    unfold backlundHarmonicR
    exact (contDiffOn_const (𝕜 := ℝ) (n := 2) (c := R₀)).add
      ((contDiffOn_const (𝕜 := ℝ) (n := 2) (c := 2 * S₀)).mul (hI3_Ω.sub hI4_Ω))
  have hu_cd : ContDiffOn ℝ 2 u Ω := by
    unfold u backlundHarmonicMap
    exact (Complex.ofRealCLM.contDiff.contDiffOn.comp hR_cd (mapsTo_univ _ _)).add
      ((Complex.ofRealCLM.contDiff.contDiffOn.comp hS_cd (mapsTo_univ _ _)).mul
        (contDiffOn_const (𝕜 := ℝ) (n := 2) (c := I)))
  have hS_pos : ∀ z ∈ Ω, 0 < backlundHarmonicS w θ S₀ z := fun z _ ↦
    mul_pos hS₀ (Real.exp_pos _)
  have hu_maps : MapsTo u Ω poincareUpperHalfPlaneSet := fun z hz ↦ by
    simpa [u, backlundHarmonicMap, mem_poincareUpperHalfPlaneSet_iff] using hS_pos z hz
  have h_pt : ∀ z ∈ Ω,
      planarWirtingerDeriv u z =
        (backlundHarmonicS w θ S₀ z : ℂ) *
          Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) ∧
      planarWirtingerDerivBar u z =
        (backlundHarmonicS w θ S₀ z : ℂ) *
          Complex.exp (-(w z : ℂ) + (θ z : ℂ) * I) := by
    intro z hz
    have hmem : Ω ∈ 𝓝 z := hΩ.mem_nhds hz
    have hRd : DifferentiableAt ℝ (backlundHarmonicR w θ R₀ S₀) z :=
      (hR_cd.contDiffAt hmem).differentiableAt (by simp)
    have hSd : DifferentiableAt ℝ (backlundHarmonicS w θ S₀) z :=
      (hS_cd.contDiffAt hmem).differentiableAt (by simp)
    have hI1d : DifferentiableAt ℝ (fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re) z :=
      (hI1_Ω.contDiffAt hmem).differentiableAt (by simp)
    have hI2d : DifferentiableAt ℝ (fun ζ : ℂ ↦ backlundIntegralI2 w θ ζ.re ζ.im) z :=
      (hI2_Ω.contDiffAt hmem).differentiableAt (by simp)
    have hI3d : DifferentiableAt ℝ (fun ζ : ℂ ↦ backlundIntegralI3 w θ ζ.re) z :=
      (hI3_Ω.contDiffAt hmem).differentiableAt (by simp)
    have hI4d : DifferentiableAt ℝ (fun ζ : ℂ ↦ backlundIntegralI4 w θ ζ.re ζ.im) z :=
      (hI4_Ω.contDiffAt hmem).differentiableAt (by simp)
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * I = z := re_add_im z
    have hI1x : partialX (fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re) z =
        Real.cosh (w (z.re : ℂ)) * Real.sin (θ (z.re : ℂ)) := by
      rw [partialX_comp_re,
        show deriv (backlundIntegralI1 w θ) z.re =
          Real.cosh (w (z.re : ℂ)) * Real.sin (θ (z.re : ℂ)) from (hI1_deriv z.re hz.1).deriv]
    have hI2x : partialX (fun ζ : ℂ ↦ backlundIntegralI2 w θ ζ.re ζ.im) z =
        Real.cosh (w z) * Real.sin (θ z) -
          Real.cosh (w (z.re : ℂ)) * Real.sin (θ (z.re : ℂ)) := by
      rw [partialX_eq_deriv hI2d]
      have hslice : (fun x : ℝ ↦ backlundIntegralI2 w θ
            (((x : ℂ) + (z.im : ℂ) * I).re) (((x : ℂ) + (z.im : ℂ) * I).im)) =
          fun x : ℝ ↦ backlundIntegralI2 w θ x z.im := by ext x; simp
      rw [hslice, (hasDerivAt_backlundIntegralI2_left hIx hIy hIy_conv hy0 hB hw2 hθ2
        hz.1 hz.2).deriv, hz_eq]
    have hI2y : partialY (fun ζ : ℂ ↦ backlundIntegralI2 w θ ζ.re ζ.im) z =
        Real.sinh (w z) * Real.cos (θ z) := by
      rw [partialY_eq_deriv hI2d]
      have hslice : (fun y : ℝ ↦ backlundIntegralI2 w θ
            (((z.re : ℂ) + (y : ℂ) * I).re) (((z.re : ℂ) + (y : ℂ) * I).im)) =
          fun y : ℝ ↦ backlundIntegralI2 w θ z.re y := by ext y; simp
      rw [hslice, (hI2_derivY z.re hz.1 z.im hz.2).deriv]
      dsimp only [g2]; rw [hz_eq]
    have hI3x : partialX (fun ζ : ℂ ↦ backlundIntegralI3 w θ ζ.re) z =
        Real.exp (2 * backlundIntegralI1 w θ z.re) * Real.cosh (w (z.re : ℂ)) *
          Real.cos (θ (z.re : ℂ)) := by
      rw [partialX_comp_re,
        show deriv (backlundIntegralI3 w θ) z.re =
          Real.exp (2 * backlundIntegralI1 w θ z.re) * Real.cosh (w (z.re : ℂ)) *
            Real.cos (θ (z.re : ℂ)) from (hI3_deriv z.re hz.1).deriv]
    have hI4x : partialX (fun ζ : ℂ ↦ backlundIntegralI4 w θ ζ.re ζ.im) z =
        Real.exp (2 * backlundIntegralI1 w θ z.re) * Real.cosh (w (z.re : ℂ)) *
          Real.cos (θ (z.re : ℂ)) -
        Real.exp (2 * (backlundIntegralI1 w θ z.re + backlundIntegralI2 w θ z.re z.im)) *
          Real.cosh (w z) * Real.cos (θ z) := by
      rw [partialX_eq_deriv hI4d]
      have hslice : (fun x : ℝ ↦ backlundIntegralI4 w θ
            (((x : ℂ) + (z.im : ℂ) * I).re) (((x : ℂ) + (z.im : ℂ) * I).im)) =
          fun x : ℝ ↦ backlundIntegralI4 w θ x z.im := by ext x; simp
      rw [hslice, (hasDerivAt_backlundIntegralI4_left hIx hIy hIy_conv hy0 hB hw2 hθ2
        hI1_deriv hI2_cd hI2_derivY hz.1 hz.2).deriv, hz_eq]
    have hI4y : partialY (fun ζ : ℂ ↦ backlundIntegralI4 w θ ζ.re ζ.im) z =
        Real.exp (2 * (backlundIntegralI1 w θ z.re + backlundIntegralI2 w θ z.re z.im)) *
          Real.sinh (w z) * Real.sin (θ z) := by
      rw [partialY_eq_deriv hI4d]
      have hslice : (fun y : ℝ ↦ backlundIntegralI4 w θ
            (((z.re : ℂ) + (y : ℂ) * I).re) (((z.re : ℂ) + (y : ℂ) * I).im)) =
          fun y : ℝ ↦ backlundIntegralI4 w θ z.re y := by ext y; simp
      rw [hslice, (hI4_derivY z.re hz.1 z.im hz.2).deriv, hz_eq]
    have hSx : partialX (backlundHarmonicS w θ S₀) z =
        2 * backlundHarmonicS w θ S₀ z * (Real.cosh (w z) * Real.sin (θ z)) := by
      have h1 : partialX (fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re +
          backlundIntegralI2 w θ ζ.re ζ.im) z = Real.cosh (w z) * Real.sin (θ z) := by
        rw [partialX_add hI1d hI2d, hI1x, hI2x]; ring
      unfold backlundHarmonicS
      rw [partialX_mul (f := fun _ : ℂ ↦ S₀)
          (g := fun ζ : ℂ ↦ Real.exp (2 * (backlundIntegralI1 w θ ζ.re +
            backlundIntegralI2 w θ ζ.re ζ.im)))
          (differentiableAt_const S₀)
          (Real.differentiable_exp.differentiableAt.comp z ((hI1d.add hI2d).const_mul 2)),
        partialX_const, zero_mul, zero_add,
        partialX_comp_real_scalar
          (f := fun ζ : ℂ ↦ 2 * (backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im))
          Real.differentiable_exp.differentiableAt ((hI1d.add hI2d).const_mul 2),
        Real.deriv_exp,
        partialX_mul (f := fun _ : ℂ ↦ (2 : ℝ))
          (g := fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im)
          (differentiableAt_const (2 : ℝ)) (hI1d.add hI2d),
        partialX_const, zero_mul, zero_add, h1]; ring
    have hSy : partialY (backlundHarmonicS w θ S₀) z =
        2 * backlundHarmonicS w θ S₀ z * (Real.sinh (w z) * Real.cos (θ z)) := by
      have h1 : partialY (fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re +
          backlundIntegralI2 w θ ζ.re ζ.im) z = Real.sinh (w z) * Real.cos (θ z) := by
        rw [partialY_add hI1d hI2d, partialY_comp_re, zero_add, hI2y]
      unfold backlundHarmonicS
      rw [partialY_mul (f := fun _ : ℂ ↦ S₀)
          (g := fun ζ : ℂ ↦ Real.exp (2 * (backlundIntegralI1 w θ ζ.re +
            backlundIntegralI2 w θ ζ.re ζ.im)))
          (differentiableAt_const S₀)
          (Real.differentiable_exp.differentiableAt.comp z ((hI1d.add hI2d).const_mul 2)),
        partialY_const, zero_mul, zero_add,
        partialY_comp_real_scalar
          (f := fun ζ : ℂ ↦ 2 * (backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im))
          Real.differentiable_exp.differentiableAt ((hI1d.add hI2d).const_mul 2),
        Real.deriv_exp,
        partialY_mul (f := fun _ : ℂ ↦ (2 : ℝ))
          (g := fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im)
          (differentiableAt_const (2 : ℝ)) (hI1d.add hI2d),
        partialY_const, zero_mul, zero_add, h1]; ring
    have hRx : partialX (backlundHarmonicR w θ R₀ S₀) z =
        2 * backlundHarmonicS w θ S₀ z * (Real.cosh (w z) * Real.cos (θ z)) := by
      unfold backlundHarmonicR backlundHarmonicS
      rw [partialX_add (f := fun _ : ℂ ↦ R₀)
          (g := fun ζ : ℂ ↦
            2 * S₀ * (backlundIntegralI3 w θ ζ.re - backlundIntegralI4 w θ ζ.re ζ.im))
          (differentiableAt_const R₀) ((hI3d.sub hI4d).const_mul (2 * S₀)),
        partialX_const, zero_add,
        partialX_mul (f := fun _ : ℂ ↦ 2 * S₀)
          (g := fun ζ : ℂ ↦ backlundIntegralI3 w θ ζ.re - backlundIntegralI4 w θ ζ.re ζ.im)
          (differentiableAt_const (2 * S₀)) (hI3d.sub hI4d),
        partialX_const, zero_mul, zero_add,
        partialX_sub hI3d hI4d, hI3x, hI4x]; ring
    have hRy : partialY (backlundHarmonicR w θ R₀ S₀) z =
        -2 * backlundHarmonicS w θ S₀ z * (Real.sinh (w z) * Real.sin (θ z)) := by
      unfold backlundHarmonicR backlundHarmonicS
      rw [partialY_add (f := fun _ : ℂ ↦ R₀)
          (g := fun ζ : ℂ ↦
            2 * S₀ * (backlundIntegralI3 w θ ζ.re - backlundIntegralI4 w θ ζ.re ζ.im))
          (differentiableAt_const R₀) ((hI3d.sub hI4d).const_mul (2 * S₀)),
        partialY_const, zero_add,
        partialY_mul (f := fun _ : ℂ ↦ 2 * S₀)
          (g := fun ζ : ℂ ↦ backlundIntegralI3 w θ ζ.re - backlundIntegralI4 w θ ζ.re ζ.im)
          (differentiableAt_const (2 * S₀)) (hI3d.sub hI4d),
        partialY_const, zero_mul, zero_add,
        partialY_sub hI3d hI4d, partialY_comp_re, zero_sub, hI4y]; ring
    have hux : partialX u z =
        ↑(partialX (backlundHarmonicR w θ R₀ S₀) z) +
          ↑(partialX (backlundHarmonicS w θ S₀) z) * I := by
      unfold u backlundHarmonicMap
      rw [partialX_add (f := fun ζ : ℂ ↦ (backlundHarmonicR w θ R₀ S₀ ζ : ℂ))
          (g := fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ) * I)
          (ofRealCLM.differentiableAt.comp z hRd)
          ((ofRealCLM.differentiableAt.comp z hSd).mul (differentiableAt_const I)),
        partialX_ofReal_comp hRd,
        partialX_mul (f := fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ))
          (g := fun _ : ℂ ↦ I) (ofRealCLM.differentiableAt.comp z hSd)
          (differentiableAt_const I),
        partialX_ofReal_comp hSd, partialX_const, mul_zero, add_zero]
    have huy : partialY u z =
        ↑(partialY (backlundHarmonicR w θ R₀ S₀) z) +
          ↑(partialY (backlundHarmonicS w θ S₀) z) * I := by
      unfold u backlundHarmonicMap
      rw [partialY_add (f := fun ζ : ℂ ↦ (backlundHarmonicR w θ R₀ S₀ ζ : ℂ))
          (g := fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ) * I)
          (ofRealCLM.differentiableAt.comp z hRd)
          ((ofRealCLM.differentiableAt.comp z hSd).mul (differentiableAt_const I)),
        partialY_ofReal_comp hRd,
        partialY_mul (f := fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ))
          (g := fun _ : ℂ ↦ I) (ofRealCLM.differentiableAt.comp z hSd)
          (differentiableAt_const I),
        partialY_ofReal_comp hSd, partialY_const, mul_zero, add_zero]
    have hexp_plus : Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) =
        ((Real.cosh (w z) + Real.sinh (w z) : ℝ) : ℂ) *
          ((Real.cos (θ z) : ℂ) + (Real.sin (θ z) : ℂ) * I) := by
      rw [Complex.exp_add, ← ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, show Real.exp (w z) = Real.cosh (w z) + Real.sinh (w z) by
          rw [Real.cosh_eq, Real.sinh_eq]; ring]
    have hexp_minus : Complex.exp (-(w z : ℂ) + (θ z : ℂ) * I) =
        ((Real.cosh (w z) - Real.sinh (w z) : ℝ) : ℂ) *
          ((Real.cos (θ z) : ℂ) + (Real.sin (θ z) : ℂ) * I) := by
      rw [Complex.exp_add, ← ofReal_neg, ← ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, show Real.exp (-w z) = Real.cosh (w z) - Real.sinh (w z) by
          rw [Real.cosh_eq, Real.sinh_eq]; ring]
    refine ⟨?_, ?_⟩
    · rw [planarWirtingerDeriv_eq_partial, hux, huy, hRx, hRy, hSx, hSy, hexp_plus]
      push_cast; ring_nf; simp only [I_sq]; ring
    · rw [planarWirtingerDerivBar_eq_partial, hux, huy, hRx, hRy, hSx, hSy, hexp_minus]
      push_cast; ring_nf; simp only [I_sq]; ring
  have hcorr : CorrespondsToSinhGordonOn Ω w u := by
    rw [correspondsToSinhGordonOn_iff_planarWirtingerDerivBar_eq]
    intro z hz
    obtain ⟨huz, hubar⟩ := h_pt z hz
    have hS_ne : (backlundHarmonicS w θ S₀ z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hS_pos z hz).ne'
    refine ⟨by rw [huz]; exact mul_ne_zero hS_ne (Complex.exp_ne_zero _), ?_⟩
    rw [huz, hubar, ← mul_assoc, mul_comm ((Real.exp (-2 * w z) : ℝ) : ℂ), mul_assoc]
    congr 1
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨hcorr, hΩ, isOpen_poincareUpperHalfPlaneSet, hu_maps, hu_cd,
    contDiffOn_poincareConformalExp.of_le le_top, fun z hz ↦ ?_⟩
  have hmem : Ω ∈ 𝓝 z := hΩ.mem_nhds hz
  have him : 0 < (u z).im := hu_maps hz
  rw [isothermalTension_poincareConformalExp u him]
  have hev : planarWirtingerDeriv u =ᶠ[𝓝 z]
      fun ζ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ) * Complex.exp ((w ζ : ℂ) + (θ ζ : ℂ) * I) :=
    Filter.eventuallyEq_of_mem hmem fun ζ hζ ↦ (h_pt ζ hζ).1
  rw [hev.planarWirtingerDerivBar]
  have hSd : DifferentiableAt ℝ (backlundHarmonicS w θ S₀) z :=
    (hS_cd.contDiffAt hmem).differentiableAt (by simp)
  have hwd : DifferentiableAt ℝ w z := (hw2.contDiffAt hmem).differentiableAt (by simp)
  have hθd : DifferentiableAt ℝ θ z := (hθ2.contDiffAt hmem).differentiableAt (by simp)
  have hSc_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hSd
  have harg_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z :=
    (ofRealCLM.differentiableAt.comp z hwd).add
      ((ofRealCLM.differentiableAt.comp z hθd).mul (differentiableAt_const I))
  have hexp_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ Complex.exp ((w ζ : ℂ) + (θ ζ : ℂ) * I)) z :=
    Complex.differentiable_exp.differentiableAt.comp z harg_d
  have hSc_bar : planarWirtingerDerivBar (fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ)) z =
      (backlundHarmonicS w θ S₀ z : ℂ) *
        ((Real.cosh (w z) * Real.sin (θ z) : ℂ) + I * (Real.sinh (w z) * Real.cos (θ z) : ℂ)) := by
    have hI1d : DifferentiableAt ℝ (fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re) z :=
      (hI1_Ω.contDiffAt hmem).differentiableAt (by simp)
    have hI2d : DifferentiableAt ℝ (fun ζ : ℂ ↦ backlundIntegralI2 w θ ζ.re ζ.im) z :=
      (hI2_Ω.contDiffAt hmem).differentiableAt (by simp)
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * I = z := re_add_im z
    have hSx : partialX (backlundHarmonicS w θ S₀) z =
        2 * backlundHarmonicS w θ S₀ z * (Real.cosh (w z) * Real.sin (θ z)) := by
      have h1 : partialX (fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re +
          backlundIntegralI2 w θ ζ.re ζ.im) z = Real.cosh (w z) * Real.sin (θ z) := by
        rw [partialX_add hI1d hI2d, partialX_comp_re,
          show deriv (backlundIntegralI1 w θ) z.re =
            Real.cosh (w (z.re : ℂ)) * Real.sin (θ (z.re : ℂ)) from (hI1_deriv z.re hz.1).deriv,
          partialX_eq_deriv hI2d]
        have hslice : (fun x : ℝ ↦ backlundIntegralI2 w θ
              (((x : ℂ) + (z.im : ℂ) * I).re) (((x : ℂ) + (z.im : ℂ) * I).im)) =
            fun x : ℝ ↦ backlundIntegralI2 w θ x z.im := by ext x; simp
        rw [hslice, (hasDerivAt_backlundIntegralI2_left hIx hIy hIy_conv hy0 hB hw2 hθ2
          hz.1 hz.2).deriv, hz_eq]; ring
      unfold backlundHarmonicS
      rw [partialX_mul (f := fun _ : ℂ ↦ S₀)
          (g := fun ζ : ℂ ↦ Real.exp (2 * (backlundIntegralI1 w θ ζ.re +
            backlundIntegralI2 w θ ζ.re ζ.im)))
          (differentiableAt_const S₀)
          (Real.differentiable_exp.differentiableAt.comp z ((hI1d.add hI2d).const_mul 2)),
        partialX_const, zero_mul, zero_add,
        partialX_comp_real_scalar
          (f := fun ζ : ℂ ↦ 2 * (backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im))
          Real.differentiable_exp.differentiableAt ((hI1d.add hI2d).const_mul 2),
        Real.deriv_exp,
        partialX_mul (f := fun _ : ℂ ↦ (2 : ℝ))
          (g := fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im)
          (differentiableAt_const (2 : ℝ)) (hI1d.add hI2d),
        partialX_const, zero_mul, zero_add, h1]; ring
    have hSy : partialY (backlundHarmonicS w θ S₀) z =
        2 * backlundHarmonicS w θ S₀ z * (Real.sinh (w z) * Real.cos (θ z)) := by
      have h1 : partialY (fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re +
          backlundIntegralI2 w θ ζ.re ζ.im) z = Real.sinh (w z) * Real.cos (θ z) := by
        rw [partialY_add hI1d hI2d, partialY_comp_re, zero_add, partialY_eq_deriv hI2d]
        have hslice : (fun y : ℝ ↦ backlundIntegralI2 w θ
              (((z.re : ℂ) + (y : ℂ) * I).re) (((z.re : ℂ) + (y : ℂ) * I).im)) =
            fun y : ℝ ↦ backlundIntegralI2 w θ z.re y := by ext y; simp
        rw [hslice, (hI2_derivY z.re hz.1 z.im hz.2).deriv]
        dsimp only [g2]; rw [hz_eq]
      unfold backlundHarmonicS
      rw [partialY_mul (f := fun _ : ℂ ↦ S₀)
          (g := fun ζ : ℂ ↦ Real.exp (2 * (backlundIntegralI1 w θ ζ.re +
            backlundIntegralI2 w θ ζ.re ζ.im)))
          (differentiableAt_const S₀)
          (Real.differentiable_exp.differentiableAt.comp z ((hI1d.add hI2d).const_mul 2)),
        partialY_const, zero_mul, zero_add,
        partialY_comp_real_scalar
          (f := fun ζ : ℂ ↦ 2 * (backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im))
          Real.differentiable_exp.differentiableAt ((hI1d.add hI2d).const_mul 2),
        Real.deriv_exp,
        partialY_mul (f := fun _ : ℂ ↦ (2 : ℝ))
          (g := fun ζ : ℂ ↦ backlundIntegralI1 w θ ζ.re + backlundIntegralI2 w θ ζ.re ζ.im)
          (differentiableAt_const (2 : ℝ)) (hI1d.add hI2d),
        partialY_const, zero_mul, zero_add, h1]; ring
    rw [planarWirtingerDerivBar_ofReal_comp hSd, hSx, hSy]
    push_cast; ring
  have hexp_px : partialX Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) =
      Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) := by
    rw [partialX_apply, ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hexp_py : partialY Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) =
      I * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) := by
    rw [partialY_apply, ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  have harg_px : partialX (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z =
      ((partialX w z : ℝ) : ℂ) + ((partialX θ z : ℝ) : ℂ) * I := by
    rw [partialX_add (f := fun ζ : ℂ ↦ (w ζ : ℂ)) (g := fun ζ : ℂ ↦ (θ ζ : ℂ) * I)
        (ofRealCLM.differentiableAt.comp z hwd)
        ((ofRealCLM.differentiableAt.comp z hθd).mul (differentiableAt_const I)),
      partialX_ofReal_comp hwd,
      partialX_mul (f := fun ζ : ℂ ↦ (θ ζ : ℂ)) (g := fun _ : ℂ ↦ I)
        (ofRealCLM.differentiableAt.comp z hθd) (differentiableAt_const I),
      partialX_ofReal_comp hθd, partialX_const, mul_zero, add_zero]
  have harg_py : partialY (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z =
      ((partialY w z : ℝ) : ℂ) + ((partialY θ z : ℝ) : ℂ) * I := by
    rw [partialY_add (f := fun ζ : ℂ ↦ (w ζ : ℂ)) (g := fun ζ : ℂ ↦ (θ ζ : ℂ) * I)
        (ofRealCLM.differentiableAt.comp z hwd)
        ((ofRealCLM.differentiableAt.comp z hθd).mul (differentiableAt_const I)),
      partialY_ofReal_comp hwd,
      partialY_mul (f := fun ζ : ℂ ↦ (θ ζ : ℂ)) (g := fun _ : ℂ ↦ I)
        (ofRealCLM.differentiableAt.comp z hθd) (differentiableAt_const I),
      partialY_ofReal_comp hθd, partialY_const, mul_zero, add_zero]
  have hexp_bar : planarWirtingerDerivBar (fun ζ : ℂ ↦ Complex.exp ((w ζ : ℂ) + (θ ζ : ℂ) * I)) z =
      Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) *
        (-(Real.sinh (w z) * Real.sin (θ z) : ℂ) - I * (Real.cosh (w z) * Real.cos (θ z) : ℂ)) := by
    have hpx := partialX_comp (g := Complex.exp)
      (f := fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I)
      Complex.differentiable_exp.differentiableAt harg_d
    have hpy := partialY_comp (g := Complex.exp)
      (f := fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I)
      Complex.differentiable_exp.differentiableAt harg_d
    change planarWirtingerDerivBar (Complex.exp ∘ fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z = _
    rw [planarWirtingerDerivBar_eq_partial, hpx, hpy, hexp_px, hexp_py]
    simp only [real_smul]
    have hre_im_x :
        ((partialX (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z).re : ℂ) *
            Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) +
          ((partialX (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z).im : ℂ) *
            (I * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I)) =
        Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) *
          partialX (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z := by
      conv_rhs => rw [← re_add_im (partialX (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z)]
      ring
    have hre_im_y :
        ((partialY (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z).re : ℂ) *
            Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) +
          ((partialY (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z).im : ℂ) *
            (I * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I)) =
        Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) *
          partialY (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z := by
      conv_rhs => rw [← re_add_im (partialY (fun ζ : ℂ ↦ (w ζ : ℂ) + (θ ζ : ℂ) * I) z)]
      ring
    rw [hre_im_x, hre_im_y, harg_px, harg_py]
    obtain ⟨hb1, hb2⟩ := hB.2.2.2 z hz
    have hb1c : ((partialX w z : ℝ) : ℂ) - ((partialY θ z : ℝ) : ℂ) =
        -2 * (Real.sinh (w z) : ℂ) * (Real.sin (θ z) : ℂ) := by exact_mod_cast hb1
    have hb2c : ((partialY w z : ℝ) : ℂ) + ((partialX θ z : ℝ) : ℂ) =
        -2 * (Real.cosh (w z) : ℂ) * (Real.cos (θ z) : ℂ) := by exact_mod_cast hb2
    linear_combination (2 : ℂ)⁻¹ * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) * hb1c +
      (2 : ℂ)⁻¹ * I * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) * hb2c +
      (2 : ℂ)⁻¹ * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) * ((partialY θ z : ℝ) : ℂ) * I_sq
  have hprod_bar :
      planarWirtingerDerivBar
          (fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ) *
            Complex.exp ((w ζ : ℂ) + (θ ζ : ℂ) * I)) z =
        planarWirtingerDerivBar (fun ζ : ℂ ↦ (backlundHarmonicS w θ S₀ ζ : ℂ)) z *
            Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) +
          (backlundHarmonicS w θ S₀ z : ℂ) *
            planarWirtingerDerivBar (fun ζ : ℂ ↦ Complex.exp ((w ζ : ℂ) + (θ ζ : ℂ) * I)) z := by
    rw [planarWirtingerDerivBar_eq_partial,
      partialX_mul hSc_d hexp_d, partialY_mul hSc_d hexp_d,
      planarWirtingerDerivBar_eq_partial, planarWirtingerDerivBar_eq_partial]
    ring
  rw [hprod_bar, hSc_bar, hexp_bar, (h_pt z hz).1, (h_pt z hz).2]
  have him_eq : ((u z).im : ℂ) = (backlundHarmonicS w θ S₀ z : ℂ) := by
    simp [u, backlundHarmonicMap]
  have hS_ne : (backlundHarmonicS w θ S₀ z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hS_pos z hz).ne'
  rw [him_eq]
  have hdiv : I / (backlundHarmonicS w θ S₀ z : ℂ) *
        ((backlundHarmonicS w θ S₀ z : ℂ) * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I)) *
        ((backlundHarmonicS w θ S₀ z : ℂ) * Complex.exp (-(w z : ℂ) + (θ z : ℂ) * I)) =
      I * (backlundHarmonicS w θ S₀ z : ℂ) * Complex.exp (2 * (θ z : ℂ) * I) := by
    rw [div_mul_eq_mul_div,
      show I * ((backlundHarmonicS w θ S₀ z : ℂ) * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I)) =
        (I * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I)) * (backlundHarmonicS w θ S₀ z : ℂ) by ring,
      mul_div_cancel_right₀ _ hS_ne,
      show I * Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) *
          ((backlundHarmonicS w θ S₀ z : ℂ) * Complex.exp (-(w z : ℂ) + (θ z : ℂ) * I)) =
        I * (backlundHarmonicS w θ S₀ z : ℂ) *
          (Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) * Complex.exp (-(w z : ℂ) + (θ z : ℂ) * I))
        by ring, ← Complex.exp_add]
    congr 2; ring
  rw [hdiv]
  have hexp_split : Complex.exp ((w z : ℂ) + (θ z : ℂ) * I) =
      ((Real.cosh (w z) + Real.sinh (w z) : ℝ) : ℂ) *
        ((Real.cos (θ z) : ℂ) + (Real.sin (θ z) : ℂ) * I) := by
    rw [Complex.exp_add, ← ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, show Real.exp (w z) = Real.cosh (w z) + Real.sinh (w z) by
        rw [Real.cosh_eq, Real.sinh_eq]; ring]
  have hexp_2th : Complex.exp (2 * (θ z : ℂ) * I) =
      ((Real.cos (θ z) : ℂ) + (Real.sin (θ z) : ℂ) * I) ^ 2 := by
    rw [show 2 * (θ z : ℂ) * I = ((θ z : ℂ) * I) + ((θ z : ℂ) * I) by ring, Complex.exp_add,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sq]
  rw [hexp_split, hexp_2th, ofReal_add]
  have hhyp : ((Real.cosh (w z) : ℂ) - (Real.sinh (w z) : ℂ)) *
      ((Real.cosh (w z) : ℂ) + (Real.sinh (w z) : ℂ)) = 1 := by
    have h1 : (Real.cosh (w z) : ℂ) ^ 2 - (Real.sinh (w z) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (w z)
    linear_combination h1
  have hI_cancel :
      (backlundHarmonicS w θ S₀ z : ℂ) * ((Real.sin (θ z) : ℂ) - I * (Real.cos (θ z) : ℂ)) *
        ((Real.cos (θ z) : ℂ) + (Real.sin (θ z) : ℂ) * I) +
      I * (backlundHarmonicS w θ S₀ z : ℂ) *
        ((Real.cos (θ z) : ℂ) + (Real.sin (θ z) : ℂ) * I) ^ 2 = 0 := by
    ring_nf; simp only [I_sq, show (I : ℂ) ^ 3 = -I by linear_combination I * I_sq]; ring
  linear_combination
    (backlundHarmonicS w θ S₀ z : ℂ) * ((Real.sin (θ z) : ℂ) - I * (Real.cos (θ z) : ℂ)) *
      ((Real.cos (θ z) : ℂ) + (Real.sin (θ z) : ℂ) * I) * hhyp + hI_cancel

/-- Counterexample showing that the Bäcklund coupling between `w` and `θ` is necessary in
Proposition 3: for the genuine sinh-Gordon solution
`w(z) = log((1 + exp(-2 (z.re + 1))) / (1 - exp(-2 (z.re + 1))))` and genuine sine-Gordon
solution `θ(z) = 0` on `Ω = openComplexRect (Ioi (-1/2)) univ`, `backlundHarmonicMap w θ 0 1`
fails `CorrespondsToSinhGordonOn Ω w` (specifically at `z = I`). -/
theorem not_correspondsToSinhGordonOn_backlundHarmonicMap_without_backlund :
    let Ω : Set ℂ := openComplexRect (Ioi (-1 / 2)) univ
    let w : ℂ → ℝ := fun z ↦
      Real.log ((1 + Real.exp (-2 * (z.re + 1))) / (1 - Real.exp (-2 * (z.re + 1))))
    let θ : ℂ → ℝ := fun _ ↦ 0
    IsSinhGordonSolOn 2 Ω w ∧ IsSineGordonSolOn 2 Ω θ ∧
      ¬ CorrespondsToSinhGordonOn Ω w (backlundHarmonicMap w θ 0 1) := by
  dsimp only
  set Ω : Set ℂ := openComplexRect (Ioi (-1 / 2)) univ
  set w : ℂ → ℝ := fun z ↦
    Real.log ((1 + Real.exp (-2 * (z.re + 1))) / (1 - Real.exp (-2 * (z.re + 1))))
  set θ : ℂ → ℝ := fun _ ↦ 0
  obtain ⟨_, hw_sol, _, hw_pos⟩ := isSinhSineBacklundPairOn_soliton_rightHalfPlane
  let Ω₀ : Set ℂ := openComplexRect (Ioi 0) univ
  let w₀ : ℂ → ℝ := fun z ↦ Real.log ((1 + Real.exp (-2 * z.re)) / (1 - Real.exp (-2 * z.re)))
  have hΩ : IsOpen Ω := isOpen_openComplexRect isOpen_Ioi isOpen_univ
  have hw_eq : w = fun z : ℂ ↦ w₀ (z + 1) := by
    ext z; simp [w, w₀]
  have hw_shift : IsSinhGordonSolOn 2 Ω w := by
    have hmaps : MapsTo (fun z : ℂ ↦ z + 1) Ω Ω₀ := fun z hz ↦ by
      simp only [Ω, Ω₀, mem_openComplexRect_iff, mem_Ioi, mem_univ, and_true,
        add_re, one_re] at hz ⊢
      linarith
    refine ⟨hΩ, ?_, fun z hz ↦ ?_⟩
    · rw [hw_eq]
      exact hw_sol.2.1.comp (contDiffOn_id.add contDiffOn_const) hmaps
    · rw [hw_eq]
      have hcd : ContDiffAt ℝ 2 w₀ (z + 1) :=
        hw_sol.2.1.contDiffAt (hw_sol.1.mem_nhds (hmaps hz))
      have hcd_shift : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ w₀ (ζ + 1)) z :=
        hcd.comp z (contDiffAt_id.add contDiffAt_const)
      have hlap : Δ (fun ζ : ℂ ↦ w₀ (ζ + 1)) z = Δ w₀ (z + 1) := by
        rw [laplacian_eq_partialX_add_partialY hcd_shift, laplacian_eq_partialX_add_partialY hcd]
        have hpx : partialX (fun ζ : ℂ ↦ w₀ (ζ + 1)) = fun ζ ↦ partialX w₀ (ζ + 1) := by
          ext ζ
          rw [partialX_apply, partialX_apply, fderiv_comp_add_right]
        have hpy : partialY (fun ζ : ℂ ↦ w₀ (ζ + 1)) = fun ζ ↦ partialY w₀ (ζ + 1) := by
          ext ζ
          rw [partialY_apply, partialY_apply, fderiv_comp_add_right]
        rw [hpx, hpy, partialX_apply, partialX_apply, fderiv_comp_add_right,
          partialY_apply, partialY_apply, fderiv_comp_add_right]
      rw [hlap, hw_sol.2.2 (z + 1) (hmaps hz)]
  refine ⟨hw_shift, isSineGordonSolOn_zero 2 hΩ, fun hcorr ↦ ?_⟩
  have hzI : I ∈ Ω := by simp [Ω]; norm_num
  obtain ⟨_, hbel⟩ := hcorr I hzI
  set u := backlundHarmonicMap w θ 0 1
  have hu_eq : u = fun z : ℂ ↦
      ↑(2 * backlundIntegralI3 w θ z.re) +
        ↑(Real.exp (2 * z.im * Real.sinh (w z))) * I := by
    ext z
    have hI2_z : backlundIntegralI2 w θ z.re z.im = z.im * Real.sinh (w z) := by
      have hw_const : ∀ s : ℝ, w ((z.re : ℂ) + (s : ℂ) * I) = w z := fun s ↦ by simp [w]
      simp [backlundIntegralI2, θ, hw_const]
    simp only [u, backlundHarmonicMap, backlundHarmonicR, backlundHarmonicS, backlundIntegralI1,
      backlundIntegralI4, hI2_z, θ, Real.sin_zero, mul_zero, intervalIntegral.integral_zero,
      sub_zero, zero_add, mul_one, one_mul, mul_assoc]
  have hw_I : w I = w 0 := by simp [w]
  have hw0_pos : 0 < w 0 := by
    have h1_mem : (1 : ℂ) ∈ Ω₀ := by simp [Ω₀]
    simpa [hw_eq, w₀] using hw_pos 1 h1_mem
  have hw_cdI : ContDiffAt ℝ 2 w I := hw_shift.2.1.contDiffAt (hΩ.mem_nhds hzI)
  let g : ℝ → ℝ := fun x ↦ Real.log ((1 + Real.exp (-2 * (x + 1))) / (1 - Real.exp (-2 * (x + 1))))
  have hw_g : w = fun ζ : ℂ ↦ g ζ.re := rfl
  have hwx_I : partialX w I = partialX w 0 := by
    rw [hw_g, partialX_comp_re, partialX_comp_re]; simp
  have hwx_neg : partialX w 0 < 0 := by
    rw [hw_g, partialX_comp_re]
    let t : ℝ := Real.exp (-2 : ℝ)
    have ht_pos : 0 < t := Real.exp_pos _
    have ht_lt : t < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hnum_pos : 0 < 1 + t := by linarith
    have hden_pos : 0 < 1 - t := by linarith
    have hd_lin : HasDerivAt (fun s : ℝ ↦ -2 * (s + 1)) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).add_const 1).const_mul (-2 : ℝ)
    have h02 : -2 * ((0 : ℝ) + 1) = (-2 : ℝ) := by norm_num
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * (s + 1)))
        (Real.exp (-2 * ((0 : ℝ) + 1)) * (-2)) 0 :=
      hd_lin.exp
    have hden_ne : 1 - Real.exp (-2 * ((0 : ℝ) + 1)) ≠ 0 := by
      rw [h02]; exact hden_pos.ne'
    have hq_ne : (1 + Real.exp (-2 * ((0 : ℝ) + 1))) / (1 - Real.exp (-2 * ((0 : ℝ) + 1))) ≠ 0 := by
      rw [h02]; exact (div_pos hnum_pos hden_pos).ne'
    have hd_div : HasDerivAt
        (fun s : ℝ ↦ (1 + Real.exp (-2 * (s + 1))) / (1 - Real.exp (-2 * (s + 1))))
        (((Real.exp (-2 * ((0 : ℝ) + 1)) * (-2)) * (1 - Real.exp (-2 * ((0 : ℝ) + 1))) -
          (1 + Real.exp (-2 * ((0 : ℝ) + 1))) * -(Real.exp (-2 * ((0 : ℝ) + 1)) * (-2))) /
          (1 - Real.exp (-2 * ((0 : ℝ) + 1))) ^ 2) 0 :=
      (hd_exp.const_add 1).div (hd_exp.const_sub 1) hden_ne
    have hlog := (hd_div.log hq_ne).deriv
    change deriv g 0 < 0
    rw [hlog, h02]
    change (t * (-2) * (1 - t) - (1 + t) * -(t * (-2))) / (1 - t) ^ 2 / ((1 + t) / (1 - t)) < 0
    have hnum_neg : t * (-2) * (1 - t) - (1 + t) * -(t * (-2)) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hden_pos))
      (div_pos hnum_pos hden_pos)
  have hI3_I_deriv : HasDerivAt (backlundIntegralI3 w θ) (Real.cosh (w 0)) 0 := by
    have hw_r : ContDiffOn ℝ 2 (fun r : ℝ ↦ w (r : ℂ)) (Ioi (-1 / 2)) :=
      hw_shift.2.1.comp Complex.ofRealCLM.contDiff.contDiffOn
        fun r hr ↦ by rw [mem_openComplexRect_iff]; exact ⟨hr, mem_univ _⟩
    have hφ : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.cosh (w (r : ℂ)) * Real.cos (θ (r : ℂ)))
        (Ioi (-1 / 2)) :=
      (ContDiff.comp_contDiffOn Real.contDiff_cosh hw_r).mul
        (contDiffOn_const (c := Real.cos (0 : ℝ)))
    have hint := (contDiffOn_integral_zero_left isOpen_Ioi (convex_Ioi (-1 / 2))
      (by simp; norm_num) hφ).2 0 (by simp; norm_num)
    have heq_fn : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.cosh (w (t : ℂ)) * Real.cos (θ (t : ℂ))) =
        backlundIntegralI3 w θ := by
      ext r; simp [backlundIntegralI3, backlundIntegralI1, θ]
    rw [heq_fn] at hint
    simpa [θ] using hint
  have hdI3_diff : DifferentiableAt ℝ (backlundIntegralI3 w θ) 0 := hI3_I_deriv.differentiableAt
  have hI3_re_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ 2 * backlundIntegralI3 w θ ζ.re) I :=
    (DifferentiableAt.comp (g := backlundIntegralI3 w θ) I
      hdI3_diff reCLM.differentiableAt).const_mul (2 : ℝ)
  have hI3_I : DifferentiableAt ℝ (fun ζ : ℂ ↦ ((2 * backlundIntegralI3 w θ ζ.re : ℝ) : ℂ)) I :=
    ofRealCLM.differentiableAt.comp I hI3_re_d
  have hd_inner : DifferentiableAt ℝ (fun ζ : ℂ ↦ 2 * ζ.im * Real.sinh (w ζ)) I :=
    ((differentiableAt_const (2 : ℝ)).mul imCLM.differentiableAt).mul
      ((Real.differentiable_sinh (w I)).comp I (hw_cdI.differentiableAt (by simp)))
  have hd_exp : DifferentiableAt ℝ (fun ζ : ℂ ↦ Real.exp (2 * ζ.im * Real.sinh (w ζ))) I :=
    Real.differentiable_exp.differentiableAt.comp I hd_inner
  have hS_I : DifferentiableAt ℝ
      (fun ζ : ℂ ↦ ((Real.exp (2 * ζ.im * Real.sinh (w ζ)) : ℝ) : ℂ) * I) I :=
    (ofRealCLM.differentiableAt.comp I hd_exp).mul (differentiableAt_const I)
  have hux_I : partialX u I =
      ↑(2 * Real.cosh (w 0)) +
        ↑(2 * Real.exp (2 * Real.sinh (w 0)) * Real.cosh (w 0) * partialX w 0) * I := by
    have h1 : partialX (fun ζ : ℂ ↦ ((2 * backlundIntegralI3 w θ ζ.re : ℝ) : ℂ)) I =
        ↑(2 * Real.cosh (w 0)) := by
      rw [partialX_ofReal_comp hI3_re_d,
        partialX_comp_re (fun r : ℝ ↦ 2 * backlundIntegralI3 w θ r) I]
      simp only [I_re, (hI3_I_deriv.const_mul (2 : ℝ)).deriv]
    have h2 : partialX (fun ζ : ℂ ↦ ((Real.exp (2 * ζ.im * Real.sinh (w ζ)) : ℝ) : ℂ) * I) I =
        ↑(2 * Real.exp (2 * Real.sinh (w 0)) * Real.cosh (w 0) * partialX w 0) * I := by
      rw [partialX_mul (f := fun ζ : ℂ ↦ ((Real.exp (2 * ζ.im * Real.sinh (w ζ)) : ℝ) : ℂ))
          (g := fun _ : ℂ ↦ I)
          (ofRealCLM.differentiableAt.comp I hd_exp) (differentiableAt_const I),
        partialX_const, mul_zero, add_zero, partialX_ofReal_comp hd_exp,
        partialX_comp_real_scalar (Real.differentiable_exp.differentiableAt :
          DifferentiableAt ℝ Real.exp _) hd_inner,
        Real.deriv_exp,
        partialX_mul (f := fun ζ : ℂ ↦ (2 : ℝ) * ζ.im)
          (g := fun ζ : ℂ ↦ Real.sinh (w ζ))
          ((differentiableAt_const (2 : ℝ)).mul imCLM.differentiableAt)
          ((Real.differentiable_sinh (w I)).comp I (hw_cdI.differentiableAt (by simp))),
        partialX_mul (f := fun _ : ℂ ↦ (2 : ℝ)) (g := fun ζ : ℂ ↦ ζ.im)
          (differentiableAt_const (2 : ℝ)) imCLM.differentiableAt,
        partialX_const, zero_mul, partialX_im, mul_zero, zero_add,
        partialX_comp_real_scalar (Real.differentiable_sinh (w I))
          (hw_cdI.differentiableAt (by simp)),
        Real.deriv_sinh]
      simp [hw_I, hwx_I]; ring
    rw [hu_eq, partialX_add hI3_I hS_I, h1, h2]
  have huy_I : partialY u I = ↑(2 * Real.exp (2 * Real.sinh (w 0)) * Real.sinh (w 0)) * I := by
    have h1 : partialY (fun ζ : ℂ ↦ ((2 * backlundIntegralI3 w θ ζ.re : ℝ) : ℂ)) I = 0 := by
      rw [partialY_ofReal_comp hI3_re_d,
        partialY_comp_re (fun r : ℝ ↦ 2 * backlundIntegralI3 w θ r) I, ofReal_zero]
    have h2 : partialY (fun ζ : ℂ ↦ ((Real.exp (2 * ζ.im * Real.sinh (w ζ)) : ℝ) : ℂ) * I) I =
        ↑(2 * Real.exp (2 * Real.sinh (w 0)) * Real.sinh (w 0)) * I := by
      have hwy_I : partialY w I = 0 := partialY_comp_re g I
      rw [partialY_mul (f := fun ζ : ℂ ↦ ((Real.exp (2 * ζ.im * Real.sinh (w ζ)) : ℝ) : ℂ))
          (g := fun _ : ℂ ↦ I)
          (ofRealCLM.differentiableAt.comp I hd_exp) (differentiableAt_const I),
        partialY_const, mul_zero, add_zero, partialY_ofReal_comp hd_exp,
        partialY_comp_real_scalar (Real.differentiable_exp.differentiableAt :
          DifferentiableAt ℝ Real.exp _) hd_inner,
        Real.deriv_exp,
        partialY_mul (f := fun ζ : ℂ ↦ (2 : ℝ) * ζ.im)
          (g := fun ζ : ℂ ↦ Real.sinh (w ζ))
          ((differentiableAt_const (2 : ℝ)).mul imCLM.differentiableAt)
          ((Real.differentiable_sinh (w I)).comp I (hw_cdI.differentiableAt (by simp))),
        partialY_mul (f := fun _ : ℂ ↦ (2 : ℝ)) (g := fun ζ : ℂ ↦ ζ.im)
          (differentiableAt_const (2 : ℝ)) imCLM.differentiableAt,
        partialY_const, zero_mul, partialY_im, mul_one, zero_add,
        partialY_comp_real_scalar (Real.differentiable_sinh (w I))
          (hw_cdI.differentiableAt (by simp)),
        Real.deriv_sinh, hwy_I]
      simp [hw_I]; ring
    rw [hu_eq, partialY_add hI3_I hS_I, h1, h2, zero_add]
  have huz_I : planarWirtingerDeriv u I =
      ↑(Real.cosh (w 0) + Real.exp (2 * Real.sinh (w 0)) * Real.sinh (w 0)) +
        ↑(Real.exp (2 * Real.sinh (w 0)) * Real.cosh (w 0) * partialX w 0) * I := by
    rw [planarWirtingerDeriv_eq_partial, hux_I, huy_I]
    push_cast; ring_nf; simp only [I_sq]; ring
  have hubar_I : planarWirtingerDerivBar u I =
      ↑(Real.cosh (w 0) - Real.exp (2 * Real.sinh (w 0)) * Real.sinh (w 0)) +
        ↑(Real.exp (2 * Real.sinh (w 0)) * Real.cosh (w 0) * partialX w 0) * I := by
    rw [planarWirtingerDerivBar_eq_partial, hux_I, huy_I]
    push_cast; ring_nf; simp only [I_sq]; ring
  have huz_ne : planarWirtingerDeriv u I ≠ 0 := by
    intro h0
    have him0 := congrArg Complex.im h0
    rw [huz_I] at him0
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add,
      zero_im] at him0
    have hprod_ne : Real.exp (2 * Real.sinh (w 0)) * Real.cosh (w 0) * partialX w 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (Real.cosh_pos _).ne') hwx_neg.ne
    exact hprod_ne him0
  rw [beltramiCoeff_apply, div_eq_iff huz_ne, huz_I, hubar_I, hw_I] at hbel
  have him_eq := congrArg Complex.im hbel
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add,
    ofReal_re, zero_mul] at him_eq
  have hexp_lt : Real.exp (-2 * w 0) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfac_pos : 0 < Real.exp (2 * Real.sinh (w 0)) * Real.cosh (w 0) :=
    mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have hprod_neg : Real.exp (2 * Real.sinh (w 0)) * Real.cosh (w 0) * partialX w 0 < 0 :=
    mul_neg_of_pos_of_neg hfac_pos hwx_neg
  nlinarith

end BacklundIntegralConstruction

end Papers.arxiv_2212_09546
