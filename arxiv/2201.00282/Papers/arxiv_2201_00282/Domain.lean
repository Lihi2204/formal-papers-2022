module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Valencia-Negrete, "Approximate
   solutions for Dorodnitzyn's gaseous boundary layer limit formula", arXiv:2201.00282v1,
   https://arxiv.org/abs/2201.00282v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Source: Carla V. Valencia-Negrete, "Approximate solutions for Dorodnitzyn's gaseous boundary
  layer limit formula", arXiv:2201.00282 (v1), https://arxiv.org/abs/2201.00282v1
- Copyright: Copyright © 2022 Carla V. Valencia-Negrete.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer: The source work is licensed "as-is" without warranties of any kind (see Section 5,
  Disclaimer of Warranties and Limitation of Liability, of CC BY 4.0).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; nothing in this formalization implies endorsement by the original author or licensor.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Planar Boundary-Layer Domains and Dorodnitzyn's Coordinate Diffeomorphism

This module formalizes the geometric domain setup, thermodynamic scale constants, Dorodnitzyn's
compressible boundary-layer coordinate transformation, and the normalized height coordinate from
Section 2 and Section 3 of Carla V. Valencia-Negrete, *Approximate solutions for Dorodnitzyn's
gaseous boundary layer limit formula* (`arXiv:2201.00282v1`).

## Main declarations

* `Papers.arxiv_2201_00282.planarDomain`, `Papers.arxiv_2201_00282.planeSliceEmbed`,
  `Papers.arxiv_2201_00282.ambientSlab3D`,
  `Papers.arxiv_2201_00282.exists_isOpen_isBounded_preimage_eq_planarDomain`:
  the planar boundary-layer region `D = {(x, y) ∈ ℝ² | 0 < x < L, 0 < y < h(x)}` and its
  realization as the horizontal slice `D̃ ∩ ℝ²` of a bounded open subset `D̃ ⊆ ℝ³`.
* `Papers.arxiv_2201_00282.IsUpperBoundaryProfile`,
  `Papers.arxiv_2201_00282.IsUpperBoundaryProfile.delta_pos`,
  `Papers.arxiv_2201_00282.IsUpperBoundaryProfile.max_pos`,
  `Papers.arxiv_2201_00282.IsUpperBoundaryProfile.delta_lt_max`,
  `Papers.arxiv_2201_00282.IsUpperBoundaryProfile.bottom_mem_frontier`,
  `Papers.arxiv_2201_00282.IsUpperBoundaryProfile.top_mem_frontier`:
  the `C²` upper-boundary profile predicate on `[0, L]` with endpoint height `δ`, unique interior
  critical point `cCrit`, global maximum `H > δ`, openness/boundedness/nonemptiness of `D`, and
  topological boundary membership along the lower and upper walls.
* `Papers.arxiv_2201_00282.convex_planarDomain_iff_concaveOn`,
  `Papers.arxiv_2201_00282.parabolicUpperProfile`,
  `Papers.arxiv_2201_00282.isUpperBoundaryProfile_parabolicUpperProfile`,
  `Papers.arxiv_2201_00282.concaveOn_parabolicUpperProfile`,
  `Papers.arxiv_2201_00282.convex_planarDomain_parabolicUpperProfile`:
  equivalence between convexity of `D` and concavity of `h` on `(0, L)`, instantiated on an
  explicit concave parabolic upper profile.
* `Papers.arxiv_2201_00282.polytropicExponent`, `Papers.arxiv_2201_00282.pressureTempScale`,
  `Papers.arxiv_2201_00282.enthalpyScale`, `Papers.arxiv_2201_00282.dorodnitzynFirst`,
  `Papers.arxiv_2201_00282.dorodnitzynSecond`,
  `Papers.arxiv_2201_00282.dorodnitzynUpperBoundary`, `Papers.arxiv_2201_00282.dorodnitzynMap`,
  `Papers.arxiv_2201_00282.dorodnitzynImageDomain`:
  the polytropic exponent `b = 1.405`, thermodynamic scales `c₁ = p₀ T₀^(2b/(b-1))` and
  `c₁ (1 - U²/(2 i₀))`, Dorodnitzyn's coordinate map `s(x, y) = (ℓ(x, y), ∫₀ʸ ρ(x, t) dt)`,
  transformed upper boundary `δ(x, h(x))`, and image domain `s(D)`.
* `Papers.arxiv_2201_00282.contDiffOn_dorodnitzynMap`,
  `Papers.arxiv_2201_00282.dorodnitzynMap_image_planarDomain`,
  `Papers.arxiv_2201_00282.injOn_dorodnitzynMap_planarDomain`,
  `Papers.arxiv_2201_00282.dorodnitzynDiffeomorph`,
  `Papers.arxiv_2201_00282.contDiffOn_dorodnitzynDiffeomorph`,
  `Papers.arxiv_2201_00282.contDiffOn_dorodnitzynDiffeomorph_symm`:
  partial derivatives, Jacobian invertibility, global `C^n` regularity, bijectivity onto `s(D)`,
  and the bundled `OpenPartialHomeomorph` diffeomorphism with `C^n` inverse on `s(D)`.
* `Papers.arxiv_2201_00282.normalizedHeight`, `Papers.arxiv_2201_00282.normalizedHeight_mem_Icc`,
  `Papers.arxiv_2201_00282.hasDerivAt_comp_normalizedHeight`,
  `Papers.arxiv_2201_00282.deriv_comp_normalizedHeight`:
  the normalized vertical coordinate `z = s / δ ∈ [0, 1]` and chain-rule scaling
  `∂u/∂z = δ (∂u/∂s)`.
* `Papers.arxiv_2201_00282.stratifiedDensity`,
  `Papers.arxiv_2201_00282.parabolicStratifiedDiffeomorph`,
  `Papers.arxiv_2201_00282.contDiffOn_parabolicStratifiedDiffeomorph_symm`:
  concrete non-constant positive smooth density `ρ(x, y) = ρ₀ (1 + β y)` instantiating the full
  `C^∞` Dorodnitzyn diffeomorphism on the convex parabolic domain.

## Source correspondence

* `arXiv:2201.00282v1`, Section 2 (`template.tex:133-149`, Definition 1):
  `Papers.arxiv_2201_00282.planarDomain`, `Papers.arxiv_2201_00282.planeSliceEmbed`,
  `Papers.arxiv_2201_00282.ambientSlab3D`, `Papers.arxiv_2201_00282.IsUpperBoundaryProfile`,
  `Papers.arxiv_2201_00282.convex_planarDomain_iff_concaveOn`,
  `Papers.arxiv_2201_00282.IsUpperBoundaryProfile.bottom_mem_frontier`,
  `Papers.arxiv_2201_00282.IsUpperBoundaryProfile.top_mem_frontier`.
* `arXiv:2201.00282v1`, Section 2 (`template.tex:152-173`, Definition 2):
  `Papers.arxiv_2201_00282.polytropicExponent`, `Papers.arxiv_2201_00282.pressureTempScale`,
  `Papers.arxiv_2201_00282.enthalpyScale`, `Papers.arxiv_2201_00282.dorodnitzynFirst`,
  `Papers.arxiv_2201_00282.dorodnitzynSecond`,
  `Papers.arxiv_2201_00282.dorodnitzynUpperBoundary`, `Papers.arxiv_2201_00282.dorodnitzynMap`,
  `Papers.arxiv_2201_00282.dorodnitzynImageDomain`,
  `Papers.arxiv_2201_00282.dorodnitzynDiffeomorph`,
  `Papers.arxiv_2201_00282.contDiffOn_dorodnitzynDiffeomorph_symm`.
* `arXiv:2201.00282v1`, Section 3 (`template.tex:276-280`, Remark 2):
  `Papers.arxiv_2201_00282.normalizedHeight`, `Papers.arxiv_2201_00282.normalizedHeight_mem_Icc`,
  `Papers.arxiv_2201_00282.deriv_comp_normalizedHeight`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology unitInterval

namespace Papers.arxiv_2201_00282

/-! ### 1. Planar Boundary-Layer Domain and 3D Ambient Slab -/

section PlanarDomain

/-- The planar boundary-layer domain
`D = {(x, y) ∈ ℝ × ℝ | 0 < x ∧ x < L ∧ 0 < y ∧ y < h x}` bounded laterally by `0` and `L`,
below by the rigid wall `y = 0`, and above by the profile `y = h x`. -/
def planarDomain (L : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < h p.1}

/-- Definitional unfolding of `planarDomain`. -/
theorem planarDomain_def (L : ℝ) (h : ℝ → ℝ) :
    planarDomain L h = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < h p.1} := rfl

@[simp, grind =]
theorem mem_planarDomain {L : ℝ} {h : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ planarDomain L h ↔ 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < h p.1 := Iff.rfl

/-- Horizontal coordinate-plane embedding `(x, y) ↦ (x, y, 0)` of `ℝ × ℝ` into `ℝ³`. -/
noncomputable def planeSliceEmbed (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2, 0]

/-- Definitional unfolding of `planeSliceEmbed`. -/
theorem planeSliceEmbed_def (p : ℝ × ℝ) :
    planeSliceEmbed p = WithLp.toLp 2 ![p.1, p.2, 0] := rfl

@[simp, grind =]
theorem planeSliceEmbed_zero (p : ℝ × ℝ) : planeSliceEmbed p 0 = p.1 := rfl

@[simp, grind =]
theorem planeSliceEmbed_one (p : ℝ × ℝ) : planeSliceEmbed p 1 = p.2 := rfl

@[simp, grind =]
theorem planeSliceEmbed_two (p : ℝ × ℝ) : planeSliceEmbed p 2 = 0 := rfl

/-- Three-dimensional open slab `{(x, y, z) ∈ ℝ³ | (x, y) ∈ D ∧ |z| < 1}` whose intersection
with the horizontal coordinate plane `z = 0` recovers `planarDomain L h`. -/
def ambientSlab3D (L : ℝ) (h : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | (q 0, q 1) ∈ planarDomain L h ∧ |q 2| < 1}

/-- Definitional unfolding of `ambientSlab3D`. -/
theorem ambientSlab3D_def (L : ℝ) (h : ℝ → ℝ) :
    ambientSlab3D L h = {q | (q 0, q 1) ∈ planarDomain L h ∧ |q 2| < 1} := rfl

@[simp, grind =]
theorem mem_ambientSlab3D {L : ℝ} {h : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ ambientSlab3D L h ↔ (q 0, q 1) ∈ planarDomain L h ∧ |q 2| < 1 := Iff.rfl

@[simp, grind =]
theorem preimage_planeSliceEmbed_ambientSlab3D (L : ℝ) (h : ℝ → ℝ) :
    planeSliceEmbed ⁻¹' ambientSlab3D L h = planarDomain L h := by
  ext ⟨x, y⟩
  simp

/-- If the upper profile `h` is continuous on `(0, L)`, then `planarDomain L h` is open in
`ℝ × ℝ`. -/
theorem isOpen_planarDomain {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioo 0 L)) :
    IsOpen (planarDomain L h) := by
  have hU : IsOpen (Set.Ioo (0 : ℝ) L ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
  have hdiff : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 - p.2) (Set.Ioo 0 L ×ˢ Set.Ioi 0) :=
    (hh.comp continuous_fst.continuousOn
      fun (_ : ℝ × ℝ) (hp : _ ∈ Set.Ioo 0 L ×ˢ Set.Ioi 0) ↦ hp.1).sub
      continuous_snd.continuousOn
  have heq : planarDomain L h =
      (Set.Ioo (0 : ℝ) L ×ˢ Set.Ioi (0 : ℝ)) ∩ (fun p : ℝ × ℝ ↦ h p.1 - p.2) ⁻¹' Set.Ioi 0 := by
    ext ⟨x, y⟩
    simp only [mem_planarDomain, mem_inter_iff, mem_prod, mem_Ioo, mem_Ioi, mem_preimage, sub_pos]
    tauto
  rw [heq]
  exact hdiff.isOpen_inter_preimage hU isOpen_Ioi

/-- If the upper profile `h` is bounded above by `H` on `(0, L)`, then `planarDomain L h` is
bounded in `ℝ × ℝ`. -/
theorem isBounded_planarDomain {L H : ℝ} {h : ℝ → ℝ} (hh : ∀ x ∈ Set.Ioo 0 L, h x ≤ H) :
    Bornology.IsBounded (planarDomain L h) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|L| + max H 0, fun p hp ↦ ?_⟩
  have h1 : ‖p.1‖ ≤ |L| := by
    rw [Real.norm_eq_abs, abs_of_pos hp.1]
    exact hp.2.1.le.trans (le_abs_self L)
  have h2 : ‖p.2‖ ≤ max H 0 := by
    rw [Real.norm_eq_abs, abs_of_pos hp.2.2.1]
    exact (hp.2.2.2.le.trans (hh p.1 ⟨hp.1, hp.2.1⟩)).trans (le_max_left H 0)
  rw [Prod.norm_def]
  exact max_le (h1.trans (by linarith [le_max_right H 0])) (h2.trans (by linarith [abs_nonneg L]))

/-- If `h` is continuous on `(0, L)`, then the three-dimensional slab `ambientSlab3D L h` is open
in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_ambientSlab3D {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioo 0 L)) :
    IsOpen (ambientSlab3D L h) := by
  have hproj : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ (q 0, q 1)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have hz : Continuous (fun q : EuclideanSpace ℝ (Fin 3) ↦ |q 2|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 2)
  exact ((isOpen_planarDomain hh).preimage hproj).inter (isOpen_Iio.preimage hz)

/-- If `h` is bounded above by `H` on `(0, L)`, then `ambientSlab3D L h` is bounded in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isBounded_ambientSlab3D {L H : ℝ} {h : ℝ → ℝ} (hh : ∀ x ∈ Set.Ioo 0 L, h x ≤ H) :
    Bornology.IsBounded (ambientSlab3D L h) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|L| + max H 0 + 1, fun q hq ↦ ?_⟩
  rcases hq with ⟨⟨hq0_pos, hq0_lt, hq1_pos, hq1_lt⟩, hq2_abs⟩
  have hq1_le : q 1 ≤ max H 0 :=
    (hq1_lt.le.trans (hh (q 0) ⟨hq0_pos, hq0_lt⟩)).trans (le_max_left H 0)
  have hq0_le : q 0 ≤ |L| := hq0_lt.le.trans (le_abs_self L)
  have hq2_bounds := abs_lt.mp hq2_abs
  have hB : 0 ≤ |L| + max H 0 + 1 := by positivity
  rw [← sq_le_sq₀ (norm_nonneg q) hB, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0sq : (q 0) ^ 2 ≤ |L| ^ 2 := by nlinarith
  have h1sq : (q 1) ^ 2 ≤ (max H 0) ^ 2 := by nlinarith [le_max_right H 0]
  have h2sq : (q 2) ^ 2 ≤ 1 := by nlinarith
  have hprod : 0 ≤ |L| * max H 0 := mul_nonneg (abs_nonneg L) (le_max_right H 0)
  nlinarith [abs_nonneg L, le_max_right H 0]

/-- Realization of `planarDomain L h` as the horizontal planar slice `D̃ ∩ ℝ²` of a bounded open
subset `D̃ ⊆ ℝ³`. -/
theorem exists_isOpen_isBounded_preimage_eq_planarDomain {L H : ℝ} {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L)) (hh_bdd : ∀ x ∈ Set.Ioo 0 L, h x ≤ H) :
    ∃ D3 : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen D3 ∧ Bornology.IsBounded D3 ∧ planeSliceEmbed ⁻¹' D3 = planarDomain L h :=
  ⟨ambientSlab3D L h, isOpen_ambientSlab3D hh_cont, isBounded_ambientSlab3D hh_bdd,
    preimage_planeSliceEmbed_ambientSlab3D L h⟩

/-- If `L > 0` and `h` is positive on `(0, L)`, then `planarDomain L h` is nonempty. -/
theorem nonempty_planarDomain_of_pos {L : ℝ} {h : ℝ → ℝ} (hL : 0 < L)
    (hh : ∀ x ∈ Set.Ioo 0 L, 0 < h x) :
    (planarDomain L h).Nonempty := by
  have hx : L / 2 ∈ Set.Ioo 0 L := ⟨by linarith, by linarith⟩
  have hy : 0 < h (L / 2) := hh (L / 2) hx
  exact ⟨(L / 2, h (L / 2) / 2), hx.1, hx.2, by linarith, by linarith⟩

end PlanarDomain

/-! ### 2. Upper Boundary Profile, Convexity Equivalence, Frontier, and Parabolic Witness -/

section UpperBoundaryProfile

/-- Admissibility predicate for the upper boundary profile `h : ℝ → ℝ` on `[0, L]`:
`0 < L`, `h` is strictly positive and `C²` on `[0, L]`, takes equal endpoint values
`h 0 = h L = δ`, and has a unique critical point `cCrit ∈ (0, L)` which is the global maximum
`h cCrit = H ≥ h x` on `[0, L]`. -/
def IsUpperBoundaryProfile (L δ H cCrit : ℝ) (h : ℝ → ℝ) : Prop :=
  0 < L ∧ (∀ x ∈ Set.Icc 0 L, 0 < h x) ∧ ContDiffOn ℝ 2 h (Set.Icc 0 L) ∧
    h 0 = δ ∧ h L = δ ∧ cCrit ∈ Set.Ioo 0 L ∧
    (∀ x ∈ Set.Ioo 0 L, deriv h x = 0 ↔ x = cCrit) ∧
    h cCrit = H ∧ (∀ x ∈ Set.Icc 0 L, h x ≤ H)

/-- Definitional unfolding of `IsUpperBoundaryProfile`. -/
theorem isUpperBoundaryProfile_def (L δ H cCrit : ℝ) (h : ℝ → ℝ) :
    IsUpperBoundaryProfile L δ H cCrit h =
      (0 < L ∧ (∀ x ∈ Set.Icc 0 L, 0 < h x) ∧ ContDiffOn ℝ 2 h (Set.Icc 0 L) ∧
        h 0 = δ ∧ h L = δ ∧ cCrit ∈ Set.Ioo 0 L ∧
        (∀ x ∈ Set.Ioo 0 L, deriv h x = 0 ↔ x = cCrit) ∧
        h cCrit = H ∧ (∀ x ∈ Set.Icc 0 L, h x ≤ H)) := rfl

@[simp, grind =]
theorem isUpperBoundaryProfile_iff {L δ H cCrit : ℝ} {h : ℝ → ℝ} :
    IsUpperBoundaryProfile L δ H cCrit h ↔
      0 < L ∧ (∀ x ∈ Set.Icc 0 L, 0 < h x) ∧ ContDiffOn ℝ 2 h (Set.Icc 0 L) ∧
        h 0 = δ ∧ h L = δ ∧ cCrit ∈ Set.Ioo 0 L ∧
        (∀ x ∈ Set.Ioo 0 L, deriv h x = 0 ↔ x = cCrit) ∧
        h cCrit = H ∧ (∀ x ∈ Set.Icc 0 L, h x ≤ H) := Iff.rfl

namespace IsUpperBoundaryProfile

variable {L δ H cCrit : ℝ} {h : ℝ → ℝ}

/-- The domain length `L` of an upper boundary profile is strictly positive. -/
theorem length_pos (hh : IsUpperBoundaryProfile L δ H cCrit h) : 0 < L := hh.1

/-- An upper boundary profile is strictly positive throughout `[0, L]`. -/
theorem pos_on_Icc (hh : IsUpperBoundaryProfile L δ H cCrit h) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    0 < h x := hh.2.1 x hx

/-- An upper boundary profile is `C²` on `[0, L]`. -/
theorem contDiffOn (hh : IsUpperBoundaryProfile L δ H cCrit h) :
    ContDiffOn ℝ 2 h (Set.Icc 0 L) := hh.2.2.1

/-- Value of an upper boundary profile at `x = 0`. -/
theorem apply_zero (hh : IsUpperBoundaryProfile L δ H cCrit h) : h 0 = δ := hh.2.2.2.1

/-- Value of an upper boundary profile at `x = L`. -/
theorem apply_length (hh : IsUpperBoundaryProfile L δ H cCrit h) : h L = δ := hh.2.2.2.2.1

/-- The unique critical point `cCrit` lies strictly inside `(0, L)`. -/
theorem crit_mem_Ioo (hh : IsUpperBoundaryProfile L δ H cCrit h) : cCrit ∈ Set.Ioo 0 L :=
  hh.2.2.2.2.2.1

/-- Characterization of the unique critical point of `h` on `(0, L)`. -/
theorem deriv_eq_zero_iff (hh : IsUpperBoundaryProfile L δ H cCrit h) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 L) : deriv h x = 0 ↔ x = cCrit :=
  hh.2.2.2.2.2.2.1 x hx

/-- Value of an upper boundary profile at its critical point `cCrit`. -/
theorem apply_crit (hh : IsUpperBoundaryProfile L δ H cCrit h) : h cCrit = H :=
  hh.2.2.2.2.2.2.2.1

/-- Global upper bound `h x ≤ H` on `[0, L]`. -/
theorem le_max (hh : IsUpperBoundaryProfile L δ H cCrit h) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    h x ≤ H :=
  hh.2.2.2.2.2.2.2.2 x hx

/-- Continuity of an upper boundary profile on `[0, L]`. -/
theorem continuousOn_Icc (hh : IsUpperBoundaryProfile L δ H cCrit h) :
    ContinuousOn h (Set.Icc 0 L) :=
  hh.contDiffOn.continuousOn

/-- Positivity of the endpoint height `δ = h 0 = h L`. -/
theorem delta_pos (hh : IsUpperBoundaryProfile L δ H cCrit h) : 0 < δ := by
  rw [← hh.apply_zero]
  exact hh.pos_on_Icc ⟨le_rfl, hh.length_pos.le⟩

/-- Positivity of the global maximum height `H = h cCrit`. -/
theorem max_pos (hh : IsUpperBoundaryProfile L δ H cCrit h) : 0 < H := by
  rw [← hh.apply_crit]
  exact hh.pos_on_Icc (Set.Ioo_subset_Icc_self hh.crit_mem_Ioo)

/-- Strict inequality `δ < H` between the endpoint height and the interior maximum: if `H ≤ δ`,
then `h 0 = h cCrit = δ`, so Rolle's theorem produces a critical point in `(0, cCrit)`,
contradicting uniqueness of the critical point `cCrit` on `(0, L)`. -/
theorem delta_lt_max (hh : IsUpperBoundaryProfile L δ H cCrit h) : δ < H := by
  have hle : δ ≤ H := hh.apply_zero ▸ hh.le_max ⟨le_rfl, hh.length_pos.le⟩
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  have hc := hh.crit_mem_Ioo
  have hcont : ContinuousOn h (Set.Icc 0 cCrit) :=
    hh.continuousOn_Icc.mono (Set.Icc_subset_Icc_right hc.2.le)
  have hval : h 0 = h cCrit := by rw [hh.apply_zero, hh.apply_crit, hEq]
  obtain ⟨z, hz, hz_deriv⟩ := exists_deriv_eq_zero hc.1 hcont hval
  have hz_eq : z = cCrit := (hh.deriv_eq_zero_iff ⟨hz.1, hz.2.trans hc.2⟩).mp hz_deriv
  exact hz.2.ne hz_eq

/-- Under `IsUpperBoundaryProfile`, the planar domain `planarDomain L h` is open. -/
theorem isOpen_planarDomain (hh : IsUpperBoundaryProfile L δ H cCrit h) :
    IsOpen (Papers.arxiv_2201_00282.planarDomain L h) :=
  Papers.arxiv_2201_00282.isOpen_planarDomain (hh.continuousOn_Icc.mono Set.Ioo_subset_Icc_self)

/-- Under `IsUpperBoundaryProfile`, the planar domain `planarDomain L h` is bounded. -/
theorem isBounded_planarDomain (hh : IsUpperBoundaryProfile L δ H cCrit h) :
    Bornology.IsBounded (Papers.arxiv_2201_00282.planarDomain L h) :=
  Papers.arxiv_2201_00282.isBounded_planarDomain fun _ hx ↦ hh.le_max (Set.Ioo_subset_Icc_self hx)

/-- Under `IsUpperBoundaryProfile`, the planar domain `planarDomain L h` is nonempty. -/
theorem nonempty_planarDomain (hh : IsUpperBoundaryProfile L δ H cCrit h) :
    (Papers.arxiv_2201_00282.planarDomain L h).Nonempty :=
  nonempty_planarDomain_of_pos hh.length_pos fun _ hx ↦ hh.pos_on_Icc (Set.Ioo_subset_Icc_self hx)

private lemma midpoint_segment_tendsto (hh : IsUpperBoundaryProfile L δ H cCrit h)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * x + t * (L / 2) ∈ Set.Ioo 0 L) ∧
      Tendsto (fun t : ℝ ↦ (1 - t) * x + t * (L / 2)) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 x) ∧
      Tendsto (fun t : ℝ ↦ h ((1 - t) * x + t * (L / 2))) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (h x)) := by
  set xt : ℝ → ℝ := fun t ↦ (1 - t) * x + t * (L / 2)
  have hxt_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, xt t ∈ Set.Ioo 0 L := fun t ht ↦ by
    have hL := hh.length_pos
    exact ⟨by dsimp [xt]; nlinarith [hx.1, ht.1, ht.2],
      by dsimp [xt]; nlinarith [hx.2, ht.1, ht.2]⟩
  have hxt_tendsto : Tendsto xt (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 x) := by
    have hc : Continuous xt := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    simpa [xt] using h0
  have hxt_nhds : Tendsto xt (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝[Set.Icc 0 L] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xt hxt_tendsto
      (eventually_nhdsWithin_of_forall fun t ht ↦ Set.Ioo_subset_Icc_self (hxt_mem t ht))
  exact ⟨hxt_mem, hxt_tendsto, (hh.continuousOn_Icc x hx).tendsto.comp hxt_nhds⟩

/-- Every point `(x, 0)` on the lower rigid wall (`x ∈ [0, L]`) belongs to the topological
boundary `frontier (planarDomain L h)`. -/
theorem bottom_mem_frontier (hh : IsUpperBoundaryProfile L δ H cCrit h) {x : ℝ}
    (hx : x ∈ Set.Icc 0 L) :
    (x, (0 : ℝ)) ∈ frontier (Papers.arxiv_2201_00282.planarDomain L h) := by
  rw [hh.isOpen_planarDomain.frontier_eq]
  refine ⟨?_, fun hmem ↦ lt_irrefl 0 hmem.2.2.1⟩
  have hne : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hxt_mem, hxt_tendsto, hh_tendsto⟩ := midpoint_segment_tendsto hh hx
  have hyt_tendsto : Tendsto (fun t : ℝ ↦ t * h ((1 - t) * x + t * (L / 2)))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hh_tendsto
  refine mem_closure_of_tendsto (hxt_tendsto.prodMk_nhds hyt_tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hx' := hxt_mem t ht
  have hpos := hh.pos_on_Icc (Set.Ioo_subset_Icc_self hx')
  exact ⟨hx'.1, hx'.2, mul_pos ht.1 hpos, by nlinarith [ht.2]⟩

/-- Every point `(x, h x)` on the upper boundary curve (`x ∈ [0, L]`) belongs to the topological
boundary `frontier (planarDomain L h)`. -/
theorem top_mem_frontier (hh : IsUpperBoundaryProfile L δ H cCrit h) {x : ℝ}
    (hx : x ∈ Set.Icc 0 L) :
    (x, h x) ∈ frontier (Papers.arxiv_2201_00282.planarDomain L h) := by
  rw [hh.isOpen_planarDomain.frontier_eq]
  refine ⟨?_, fun hmem ↦ lt_irrefl (h x) hmem.2.2.2⟩
  have hne : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hxt_mem, hxt_tendsto, hh_tendsto⟩ := midpoint_segment_tendsto hh hx
  have h1t : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    simpa using h0
  have hyt_tendsto : Tendsto (fun t : ℝ ↦ (1 - t) * h ((1 - t) * x + t * (L / 2)))
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (h x)) := by
    simpa using h1t.mul hh_tendsto
  refine mem_closure_of_tendsto (hxt_tendsto.prodMk_nhds hyt_tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hx' := hxt_mem t ht
  have hpos := hh.pos_on_Icc (Set.Ioo_subset_Icc_self hx')
  exact ⟨hx'.1, hx'.2, by nlinarith [ht.2], by nlinarith [ht.1]⟩

end IsUpperBoundaryProfile

/-- If `h` is concave on `(0, L)`, then `planarDomain L h` is convex in `ℝ × ℝ`. -/
theorem convex_planarDomain_of_concaveOn {L : ℝ} {h : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ioo 0 L) h) :
    Convex ℝ (planarDomain L h) := by
  intro p hp q hq a b ha hb hab
  have hpx : p.1 ∈ Set.Ioo 0 L := ⟨hp.1, hp.2.1⟩
  have hqx : q.1 ∈ Set.Ioo 0 L := ⟨hq.1, hq.2.1⟩
  have hzx : a * p.1 + b * q.1 ∈ Set.Ioo 0 L := hconc.1 hpx hqx ha hb hab
  have hzy_pos : 0 < a * p.2 + b * q.2 := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hq.2.2.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp.2.2.1) (mul_nonneg hb hq.2.2.1.le)
  have hzy_lt : a * p.2 + b * q.2 < a * h p.1 + b * h q.1 := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hq.2.2.2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2.2.2 ha_pos)
        (mul_le_mul_of_nonneg_left hq.2.2.2.le hb)
  have hconc_ineq : a * h p.1 + b * h q.1 ≤ h (a * p.1 + b * q.1) := by
    simpa [smul_eq_mul] using hconc.2 hpx hqx ha hb hab
  exact ⟨hzx.1, hzx.2, hzy_pos, hzy_lt.trans_le hconc_ineq⟩

/-- Equivalence between convexity of the planar boundary-layer domain `planarDomain L h` and
concavity of its positive upper profile `h` on `(0, L)`. -/
theorem convex_planarDomain_iff_concaveOn {L : ℝ} {h : ℝ → ℝ}
    (hh : ∀ x ∈ Set.Ioo 0 L, 0 < h x) :
    Convex ℝ (planarDomain L h) ↔ ConcaveOn ℝ (Set.Ioo 0 L) h := by
  refine ⟨fun hconv ↦ ⟨convex_Ioo 0 L, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    convex_planarDomain_of_concaveOn⟩
  simp only [smul_eq_mul]
  set z : ℝ := a * x + b * y
  set S : ℝ := a * h x + b * h y
  have hz : z ∈ Set.Ioo 0 L := convex_Ioo 0 L hx hy ha hb hab
  have hhz : 0 < h z := hh z hz
  have hhx : 0 < h x := hh x hx
  have hhy : 0 < h y := hh y hy
  have hS_pos : 0 < S := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa [S] using hhy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hhx) (mul_nonneg hb hhy.le)
  by_contra! hlt
  set t : ℝ := (h z + S) / (2 * S)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp : (x, t * h x) ∈ planarDomain L h :=
    ⟨hx.1, hx.2, mul_pos ht0 hhx, by nlinarith⟩
  have hq : (y, t * h y) ∈ planarDomain L h :=
    ⟨hy.1, hy.2, mul_pos ht0 hhy, by nlinarith⟩
  have hmem := hconv hp hq ha hb hab
  have hcomb : (a • (x, t * h x) + b • (y, t * h y)).2 = (h z + S) / 2 := by
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    have hmul : a * (t * h x) + b * (t * h y) = t * S := by dsimp [S]; ring
    rw [hmul]
    dsimp [t]
    field_simp [hS_pos.ne']
  have hmem_snd : (a • (x, t * h x) + b • (y, t * h y)).2 < h z := hmem.2.2.2
  rw [hcomb] at hmem_snd
  linarith

/-- Concrete symmetric parabolic upper-boundary profile
`h(x) = δ + 4 (H - δ) (x / L) (1 - x / L)` taking endpoint height `δ` at `x = 0, L` and global
maximum `H` at the midpoint `cCrit = L / 2`. -/
noncomputable def parabolicUpperProfile (L δ H x : ℝ) : ℝ :=
  δ + 4 * (H - δ) * (x / L) * (1 - x / L)

/-- Definitional unfolding of `parabolicUpperProfile`. -/
theorem parabolicUpperProfile_def (L δ H x : ℝ) :
    parabolicUpperProfile L δ H x = δ + 4 * (H - δ) * (x / L) * (1 - x / L) := rfl

@[simp, grind =]
theorem parabolicUpperProfile_zero (L δ H : ℝ) :
    parabolicUpperProfile L δ H 0 = δ := by
  simp [parabolicUpperProfile_def]

/-- Value of `parabolicUpperProfile` at `x = L` when `L ≠ 0`. -/
theorem parabolicUpperProfile_self {L : ℝ} (hL : L ≠ 0) (δ H : ℝ) :
    parabolicUpperProfile L δ H L = δ := by
  simp [parabolicUpperProfile_def, div_self hL]

/-- Value of `parabolicUpperProfile` at the midpoint `x = L / 2` when `L ≠ 0`. -/
theorem parabolicUpperProfile_half {L : ℝ} (hL : L ≠ 0) (δ H : ℝ) :
    parabolicUpperProfile L δ H (L / 2) = H := by
  rw [parabolicUpperProfile_def]
  have hdiv : L / 2 / L = (1 : ℝ) / 2 := by field_simp
  rw [hdiv]
  ring

/-- Derivative of `parabolicUpperProfile L δ H` at every `x : ℝ`. -/
theorem hasDerivAt_parabolicUpperProfile (L δ H x : ℝ) :
    HasDerivAt (parabolicUpperProfile L δ H)
      (4 * (H - δ) * (1 - 2 * (x / L)) / L) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ t / L) (1 / L) x := (hasDerivAt_id' x).div_const L
  have h1u : HasDerivAt (fun t : ℝ ↦ 1 - t / L) (0 - 1 / L) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub hu
  have hprod : HasDerivAt (fun t : ℝ ↦ 4 * (H - δ) * (t / L) * (1 - t / L))
      ((4 * (H - δ) * (1 / L)) * (1 - x / L) +
        (4 * (H - δ) * (x / L)) * (0 - 1 / L)) x :=
    (hu.const_mul (4 * (H - δ))).mul h1u
  have hsum : HasDerivAt (fun t ↦ δ + 4 * (H - δ) * (t / L) * (1 - t / L))
      (0 + ((4 * (H - δ) * (1 / L)) * (1 - x / L) +
        (4 * (H - δ) * (x / L)) * (0 - 1 / L))) x :=
    (hasDerivAt_const x δ).fun_add hprod
  have hfn : (fun t ↦ δ + 4 * (H - δ) * (t / L) * (1 - t / L)) =
      parabolicUpperProfile L δ H := rfl
  have hd : 0 + ((4 * (H - δ) * (1 / L)) * (1 - x / L) +
      (4 * (H - δ) * (x / L)) * (0 - 1 / L)) =
      4 * (H - δ) * (1 - 2 * (x / L)) / L := by ring
  rwa [hfn, hd] at hsum

/-- For `0 < L`, `0 < δ`, and `δ < H`, `parabolicUpperProfile L δ H` satisfies
`IsUpperBoundaryProfile` with unique critical point `L / 2` and global maximum `H`. -/
theorem isUpperBoundaryProfile_parabolicUpperProfile {L δ H : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hδH : δ < H) :
    IsUpperBoundaryProfile L δ H (L / 2) (parabolicUpperProfile L δ H) := by
  refine ⟨hL, ?_, ?_, parabolicUpperProfile_zero L δ H, parabolicUpperProfile_self hL.ne' δ H,
    ⟨by linarith, by linarith⟩, ?_, parabolicUpperProfile_half hL.ne' δ H, ?_⟩
  · intro x hx
    rw [parabolicUpperProfile_def]
    have hu0 : 0 ≤ x / L := div_nonneg hx.1 hL.le
    have hu1 : x / L ≤ 1 := (div_le_one hL).mpr hx.2
    have hterm : 0 ≤ 4 * (H - δ) * (x / L) * (1 - x / L) := by
      have h1 : 0 ≤ H - δ := by linarith
      have h2 : 0 ≤ 1 - x / L := by linarith
      positivity
    linarith
  · have hcd : ContDiff ℝ 2 (parabolicUpperProfile L δ H) := by
      rw [funext (parabolicUpperProfile_def L δ H)]
      fun_prop
    exact hcd.contDiffOn
  · intro x _
    rw [(hasDerivAt_parabolicUpperProfile L δ H x).deriv]
    constructor
    · intro h0
      have hnum : 4 * (H - δ) * (1 - 2 * (x / L)) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hL.ne'
      have hfac : 1 - 2 * (x / L) = 0 :=
        (mul_eq_zero.mp hnum).resolve_left (by linarith)
      have hxL : x / L = 1 / 2 := by linarith
      rw [div_eq_iff hL.ne'] at hxL
      linarith
    · rintro rfl
      have hdiv : L / 2 / L = (1 : ℝ) / 2 := by field_simp [hL.ne']
      rw [hdiv]
      ring
  · intro x _
    have hid : H - parabolicUpperProfile L δ H x = (H - δ) * (1 - 2 * (x / L)) ^ 2 := by
      rw [parabolicUpperProfile_def]
      ring
    have hnonneg : 0 ≤ (H - δ) * (1 - 2 * (x / L)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- Whenever `δ ≤ H`, `parabolicUpperProfile L δ H` is concave on `(0, L)`. -/
theorem concaveOn_parabolicUpperProfile {L δ H : ℝ} (hδH : δ ≤ H) :
    ConcaveOn ℝ (Set.Ioo 0 L) (parabolicUpperProfile L δ H) := by
  refine ⟨convex_Ioo 0 L, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : parabolicUpperProfile L δ H (a * x + b * y) -
      (a * parabolicUpperProfile L δ H x + b * parabolicUpperProfile L δ H y) =
      4 * (H - δ) * a * b * (x / L - y / L) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, parabolicUpperProfile_def, parabolicUpperProfile_def, parabolicUpperProfile_def]
    ring
  have hnonneg : 0 ≤ 4 * (H - δ) * a * b * (x / L - y / L) ^ 2 := by
    have hHd : 0 ≤ H - δ := sub_nonneg.mpr hδH
    positivity
  linarith

/-- Whenever `δ ≤ H`, the planar domain bounded above by `parabolicUpperProfile L δ H` is convex
in `ℝ × ℝ`. -/
theorem convex_planarDomain_parabolicUpperProfile {L δ H : ℝ} (hδH : δ ≤ H) :
    Convex ℝ (planarDomain L (parabolicUpperProfile L δ H)) :=
  convex_planarDomain_of_concaveOn (concaveOn_parabolicUpperProfile hδH)

end UpperBoundaryProfile

/-! ### 3. Thermodynamic Scales and Dorodnitzyn's Coordinate Transformation -/

section DorodnitzynMap

/-- Adiabatic and polytropic atmosphere exponent `b = 1.405` (`7 / 5 + 1 / 200`). -/
noncomputable def polytropicExponent : ℝ := 1.405

/-- Definitional unfolding of `polytropicExponent`. -/
theorem polytropicExponent_def : polytropicExponent = 1.405 := rfl

/-- The polytropic exponent `b = 1.405` strictly exceeds `1`. -/
theorem one_lt_polytropicExponent : 1 < polytropicExponent := by
  norm_num [polytropicExponent_def]

/-- Thermodynamic pressure-temperature scale `c₁ = p₀ * T₀ ^ (2 * b / (b - 1))` determined by the
lower-boundary pressure `p₀`, absolute surface temperature `T₀`, and polytropic exponent `b`. -/
noncomputable def pressureTempScale (p₀ T₀ b : ℝ) : ℝ :=
  p₀ * T₀ ^ (2 * b / (b - 1))

/-- Definitional unfolding of `pressureTempScale`. -/
theorem pressureTempScale_def (p₀ T₀ b : ℝ) :
    pressureTempScale p₀ T₀ b = p₀ * T₀ ^ (2 * b / (b - 1)) := rfl

/-- Positivity of `pressureTempScale p₀ T₀ b` for positive pressure `p₀` and absolute temperature
`T₀`. -/
theorem pressureTempScale_pos {p₀ T₀ : ℝ} (hp₀ : 0 < p₀) (hT₀ : 0 < T₀) (b : ℝ) :
    0 < pressureTempScale p₀ T₀ b :=
  mul_pos hp₀ (Real.rpow_pos_of_pos hT₀ _)

/-- Horizontal Dorodnitzyn scaling factor `c₁ * (1 - U² / (2 * i₀))` coupling `c₁`, the
free-stream velocity `U`, and the constant total enthalpy `i₀`. -/
noncomputable def enthalpyScale (c₁ U i₀ : ℝ) : ℝ :=
  c₁ * (1 - U ^ 2 / (2 * i₀))

/-- Definitional unfolding of `enthalpyScale`. -/
theorem enthalpyScale_def (c₁ U i₀ : ℝ) :
    enthalpyScale c₁ U i₀ = c₁ * (1 - U ^ 2 / (2 * i₀)) := rfl

/-- Positivity of `enthalpyScale c₁ U i₀` in the sub-limiting velocity regime `U² < 2 i₀` with
`0 < c₁` and `0 < i₀`. -/
theorem enthalpyScale_pos {c₁ U i₀ : ℝ} (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀) :
    0 < enthalpyScale c₁ U i₀ := by
  rw [enthalpyScale_def]
  have hdiv : U ^ 2 / (2 * i₀) < 1 := (div_lt_one (by linarith)).mpr hU
  exact mul_pos hc₁ (sub_pos.mpr hdiv)

/-- First coordinate `ℓ(x, y) = c₁ (1 - U² / (2 i₀)) x` of Dorodnitzyn's transformation. -/
noncomputable def dorodnitzynFirst (c₁ U i₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  enthalpyScale c₁ U i₀ * p.1

/-- Definitional unfolding of `dorodnitzynFirst`. -/
theorem dorodnitzynFirst_def (c₁ U i₀ : ℝ) (p : ℝ × ℝ) :
    dorodnitzynFirst c₁ U i₀ p = enthalpyScale c₁ U i₀ * p.1 := rfl

@[simp, grind =]
theorem dorodnitzynFirst_apply (c₁ U i₀ x y : ℝ) :
    dorodnitzynFirst c₁ U i₀ (x, y) = enthalpyScale c₁ U i₀ * x := rfl

/-- Second coordinate `s(x, y) = ∫₀ʸ ρ(x, t) dt` of Dorodnitzyn's transformation, accumulating
the gas density `ρ` vertically from the lower wall. -/
noncomputable def dorodnitzynSecond (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..p.2, ρ (p.1, y)

/-- Definitional unfolding of `dorodnitzynSecond`. -/
theorem dorodnitzynSecond_def (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dorodnitzynSecond ρ p = ∫ y in (0 : ℝ)..p.2, ρ (p.1, y) := rfl

@[simp, grind =]
theorem dorodnitzynSecond_apply (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    dorodnitzynSecond ρ (x, y) = ∫ t in (0 : ℝ)..y, ρ (x, t) := rfl

/-- Upper boundary height `δ(x, h(x)) = ∫₀^{h(x)} ρ(x, y) dy` in Dorodnitzyn's coordinates. -/
noncomputable def dorodnitzynUpperBoundary (ρ : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..h x, ρ (x, y)

/-- Definitional unfolding of `dorodnitzynUpperBoundary`. -/
theorem dorodnitzynUpperBoundary_def (ρ : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) :
    dorodnitzynUpperBoundary ρ h x = ∫ y in (0 : ℝ)..h x, ρ (x, y) := rfl

/-- `dorodnitzynUpperBoundary ρ h x` equals `dorodnitzynSecond ρ` evaluated on the upper boundary
graph `(x, h x)`. -/
theorem dorodnitzynUpperBoundary_eq_dorodnitzynSecond (ρ : ℝ × ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) :
    dorodnitzynUpperBoundary ρ h x = dorodnitzynSecond ρ (x, h x) := rfl

/-- Dorodnitzyn's planar coordinate transformation `s(x, y) = (ℓ(x, y), s(x, y))`. -/
noncomputable def dorodnitzynMap (c₁ U i₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (dorodnitzynFirst c₁ U i₀ p, dorodnitzynSecond ρ p)

/-- Definitional unfolding of `dorodnitzynMap`. -/
theorem dorodnitzynMap_def (c₁ U i₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dorodnitzynMap c₁ U i₀ ρ p = (dorodnitzynFirst c₁ U i₀ p, dorodnitzynSecond ρ p) := rfl

@[simp, grind =]
theorem dorodnitzynMap_fst (c₁ U i₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (dorodnitzynMap c₁ U i₀ ρ p).1 = dorodnitzynFirst c₁ U i₀ p := rfl

@[simp, grind =]
theorem dorodnitzynMap_snd (c₁ U i₀ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (dorodnitzynMap c₁ U i₀ ρ p).2 = dorodnitzynSecond ρ p := rfl

/-- Image domain `s(D)` of `planarDomain L h` under `dorodnitzynMap c₁ U i₀ ρ`:
`{(ℓ, s) ∈ ℝ × ℝ | 0 < ℓ < κ L ∧ 0 < s < δ(ℓ / κ, h(ℓ / κ))}` where `κ = enthalpyScale c₁ U i₀`. -/
def dorodnitzynImageDomain (c₁ U i₀ L : ℝ) (ρ : ℝ × ℝ → ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < enthalpyScale c₁ U i₀ * L ∧
    0 < q.2 ∧ q.2 < dorodnitzynUpperBoundary ρ h (q.1 / enthalpyScale c₁ U i₀)}

/-- Definitional unfolding of `dorodnitzynImageDomain`. -/
theorem dorodnitzynImageDomain_def (c₁ U i₀ L : ℝ) (ρ : ℝ × ℝ → ℝ) (h : ℝ → ℝ) :
    dorodnitzynImageDomain c₁ U i₀ L ρ h =
      {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < enthalpyScale c₁ U i₀ * L ∧
        0 < q.2 ∧ q.2 < dorodnitzynUpperBoundary ρ h (q.1 / enthalpyScale c₁ U i₀)} := rfl

@[simp, grind =]
theorem mem_dorodnitzynImageDomain {c₁ U i₀ L : ℝ} {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ dorodnitzynImageDomain c₁ U i₀ L ρ h ↔
      0 < q.1 ∧ q.1 < enthalpyScale c₁ U i₀ * L ∧
        0 < q.2 ∧ q.2 < dorodnitzynUpperBoundary ρ h (q.1 / enthalpyScale c₁ U i₀) := Iff.rfl

/-- `dorodnitzynImageDomain` is itself a `planarDomain` with rescaled length
`enthalpyScale c₁ U i₀ * L` and rescaled upper profile
`ℓ ↦ dorodnitzynUpperBoundary ρ h (ℓ / enthalpyScale c₁ U i₀)`. -/
theorem dorodnitzynImageDomain_eq_planarDomain (c₁ U i₀ L : ℝ) (ρ : ℝ × ℝ → ℝ) (h : ℝ → ℝ) :
    dorodnitzynImageDomain c₁ U i₀ L ρ h =
      planarDomain (enthalpyScale c₁ U i₀ * L)
        (fun ℓ ↦ dorodnitzynUpperBoundary ρ h (ℓ / enthalpyScale c₁ U i₀)) := rfl

/-- Positivity of the transformed upper boundary `dorodnitzynUpperBoundary ρ h x` when `0 < h x`
and `y ↦ ρ (x, y)` is continuous and strictly positive on `[0, h x]`. -/
theorem dorodnitzynUpperBoundary_pos {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {x : ℝ}
    (hhx : 0 < h x) (hρ_cont : ContinuousOn (fun y ↦ ρ (x, y)) (Set.Icc 0 (h x)))
    (hρ_pos : ∀ y ∈ Set.Icc 0 (h x), 0 < ρ (x, y)) :
    0 < dorodnitzynUpperBoundary ρ h x := by
  rw [dorodnitzynUpperBoundary_def]
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hhx.le) hρ_cont
  have hle : (∫ _ in (0 : ℝ)..h x, ρ (x, y₀)) ≤ ∫ y in (0 : ℝ)..h x, ρ (x, y) :=
    intervalIntegral.integral_mono_on hhx.le intervalIntegrable_const
      (hρ_cont.intervalIntegrable_of_Icc hhx.le) hmin
  have hconst : (∫ _ in (0 : ℝ)..h x, ρ (x, y₀)) = h x * ρ (x, y₀) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  exact (mul_pos hhx (hρ_pos y₀ hy₀)).trans_le (hconst ▸ hle)

end DorodnitzynMap

/-! ### 4. Partial Derivatives, Smoothness, and Global Diffeomorphism Theorem -/

section DorodnitzynDiffeomorphism

/-- First partial derivative of `dorodnitzynFirst c₁ U i₀` equals `enthalpyScale c₁ U i₀`. -/
@[simp]
theorem partialFst_dorodnitzynFirst (c₁ U i₀ : ℝ) (p : ℝ × ℝ) :
    partialFst (dorodnitzynFirst c₁ U i₀) p = enthalpyScale c₁ U i₀ := by
  have heq : dorodnitzynFirst c₁ U i₀ = fun q : ℝ × ℝ ↦ enthalpyScale c₁ U i₀ • q.1 := rfl
  rw [heq, partialFst_const_smul, partialFst_fst, smul_eq_mul, mul_one]

/-- Second partial derivative of `dorodnitzynFirst c₁ U i₀` vanishes identically. -/
@[simp]
theorem partialSnd_dorodnitzynFirst (c₁ U i₀ : ℝ) (p : ℝ × ℝ) :
    partialSnd (dorodnitzynFirst c₁ U i₀) p = 0 :=
  partialSnd_comp_fst (fun x ↦ enthalpyScale c₁ U i₀ * x) p

/-- Vertical derivative of `dorodnitzynSecond ρ` at `p` equals `ρ p` whenever `ρ` is continuous on
an open set `W` containing the vertical segment `{p.1} × [0, p.2]`. -/
theorem hasDerivAt_dorodnitzynSecond_snd {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContinuousOn ρ W) {p : ℝ × ℝ}
    (hseg : {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W) :
    HasDerivAt (fun y ↦ dorodnitzynSecond ρ (p.1, y)) (ρ p) p.2 := by
  set v : Set ℝ := {y : ℝ | (p.1, y) ∈ W}
  have hv : IsOpen v := hW.preimage (continuous_const.prodMk continuous_id)
  have hpv : p.2 ∈ v := hseg ⟨rfl, Set.right_mem_uIcc⟩
  have hslice : ContinuousOn (fun y ↦ ρ (p.1, y)) v :=
    hρ.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ hy
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hslice.continuousAt (hv.mem_nhds hpv))
  · exact (hslice.mono fun y hy ↦ hseg ⟨rfl, hy⟩).intervalIntegrable
  · exact hslice.stronglyMeasurableAtFilter hv p.2 hpv

/-- Second partial derivative `∂s/∂y` of `dorodnitzynSecond ρ` equals the gas density `ρ p`. -/
theorem partialSnd_dorodnitzynSecond {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContinuousOn ρ W) {p : ℝ × ℝ}
    (hseg : {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W) :
    partialSnd (dorodnitzynSecond ρ) p = ρ p :=
  (hasDerivAt_dorodnitzynSecond_snd hW hρ hseg).deriv

/-- Horizontal derivative of `dorodnitzynSecond ρ` at `p` by differentiation under the integral
sign whenever `ρ` is `C¹` on an open set `W` containing `{p.1} × [0, p.2]`. -/
theorem hasDerivAt_dorodnitzynSecond_fst {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ 1 ρ W) {p : ℝ × ℝ}
    (hseg : {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W) :
    HasDerivAt (fun x ↦ dorodnitzynSecond ρ (x, p.2))
      (∫ y in (0 : ℝ)..p.2, partialFst ρ (p.1, y)) p.1 := by
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hW hρ hseg).2
  have hcongr : (∫ y in (0 : ℝ)..p.2, fderiv ℝ ρ (p.1, y) (1, 0)) =
      ∫ y in (0 : ℝ)..p.2, partialFst ρ (p.1, y) :=
    intervalIntegral.integral_congr fun y hy ↦
      (hρ.partialFst_eq_fderiv hW le_rfl (p := (p.1, y)) (hseg ⟨rfl, hy⟩)).symm
  rwa [hcongr] at hd

/-- First partial derivative `∂s/∂x` of `dorodnitzynSecond ρ` equals
`∫₀^{p.2} ∂ρ/∂x (p.1, y) dy`. -/
theorem partialFst_dorodnitzynSecond {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ 1 ρ W) {p : ℝ × ℝ}
    (hseg : {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W) :
    partialFst (dorodnitzynSecond ρ) p = ∫ y in (0 : ℝ)..p.2, partialFst ρ (p.1, y) :=
  (hasDerivAt_dorodnitzynSecond_fst hW hρ hseg).deriv

private lemma mul_unitInterval_mem_uIcc (y : ℝ) (t : unitInterval) :
    y * (t : ℝ) ∈ Set.uIcc 0 y := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rcases le_total 0 y with hy | hy
  · rw [Set.uIcc_of_le hy]
    exact ⟨mul_nonneg hy ht0, by nlinarith⟩
  · rw [Set.uIcc_of_ge hy]
    exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg hy ht0⟩

/-- If `ρ` is `C^n` (`n : ℕ∞`) on an open set `W` closed under vertical segments from `0`
(`∀ p ∈ W, {p.1} ×ˢ uIcc 0 p.2 ⊆ W`), then `dorodnitzynSecond ρ` is `C^n` on `W`. -/
theorem contDiffOn_dorodnitzynSecond {n : ℕ∞} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ n ρ W) :
    ContDiffOn ℝ n (dorodnitzynSecond ρ) W := by
  set Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (q.1.1, q.1.2 * q.2)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_cd : ContDiff ℝ n Φ := by fun_prop
  set W' : Set ((ℝ × ℝ) × ℝ) := Φ ⁻¹' W
  have hW' : IsOpen W' := hW.preimage hΦ_cont
  have hF : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 * ρ (Φ q)) W' :=
    (contDiff_snd.comp contDiff_fst).contDiffOn.mul (hρ.comp hΦ_cd.contDiffOn fun _ hq ↦ hq)
  have hsub : ∀ p ∈ W, ∀ t : unitInterval, (p, (t : ℝ)) ∈ W' := fun p hp t ↦
    hW_seg p hp ⟨rfl, mul_unitInterval_mem_uIcc p.2 t⟩
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := n)
    (μ := (volume : Measure unitInterval)) (integrable_const (1 : ℝ)) continuous_subtype_val
    hW' hF hsub).congr fun p _ ↦ ?_
  have h1 : (∫ t : unitInterval, (1 : ℝ) • (p.2 * ρ (Φ (p, t)))) =
      ∫ t in (0 : ℝ)..1, p.2 * ρ (p.1, p.2 * t) := by
    simp only [one_smul, Φ]
    exact (TauCeti.intervalIntegral_eq_integral_unitInterval
      (fun t ↦ p.2 * ρ (p.1, p.2 * t))).symm
  rw [h1, intervalIntegral.integral_const_mul]
  have hmul := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ ρ (p.1, s)) p.2
  simpa [dorodnitzynSecond_def, smul_eq_mul] using hmul.symm

/-- Continuity of `dorodnitzynSecond ρ` on an open set `W` closed under vertical segments from `0`
when `ρ` is continuous on `W`. -/
theorem continuousOn_dorodnitzynSecond {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContinuousOn ρ W) :
    ContinuousOn (dorodnitzynSecond ρ) W :=
  contDiffOn_zero.mp (contDiffOn_dorodnitzynSecond (n := 0) hW hW_seg (contDiffOn_zero.mpr hρ))

/-- Continuity of the transformed upper boundary `dorodnitzynUpperBoundary ρ h` on a set `s ⊆ ℝ`
when `h` is continuous on `s`, `ρ` is continuous on an open vertically segment-closed set `W`, and
`(x, h x) ∈ W` for every `x ∈ s`. -/
theorem continuousOn_dorodnitzynUpperBoundary {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContinuousOn ρ W)
    {s : Set ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h s) (hgraph : ∀ x ∈ s, (x, h x) ∈ W) :
    ContinuousOn (dorodnitzynUpperBoundary ρ h) s :=
  (continuousOn_dorodnitzynSecond hW hW_seg hρ).comp (continuousOn_id.prodMk hh) hgraph

/-- If `ρ` is `C^n` (`n : ℕ∞`) on an open vertically segment-closed set `W`, then
`dorodnitzynMap c₁ U i₀ ρ` is `C^n` on `W`. -/
theorem contDiffOn_dorodnitzynMap {n : ℕ∞} (c₁ U i₀ : ℝ) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ n ρ W) :
    ContDiffOn ℝ n (dorodnitzynMap c₁ U i₀ ρ) W := by
  have h1 : ContDiffOn ℝ n (dorodnitzynFirst c₁ U i₀) W :=
    (contDiff_const.mul contDiff_fst).contDiffOn
  exact h1.prodMk (contDiffOn_dorodnitzynSecond hW hW_seg hρ)

/-- Lower-triangular continuous linear equivalence `(dx, dy) ↦ (κ dx, a dx + b dy)` representing
the Jacobian of `dorodnitzynMap` at a point where `κ ≠ 0` and `b = ρ(p) ≠ 0`. -/
private noncomputable def lowerTriangularLinearEquiv (κ a b : ℝ) (hκ : κ ≠ 0) (hb : b ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (κ * v.1, a * v.1 + b * v.2)
      map_add' := fun u v ↦ by ext <;> dsimp <;> ring
      map_smul' := fun r v ↦ by ext <;> dsimp <;> ring
      invFun := fun w ↦ (κ⁻¹ * w.1, b⁻¹ * (w.2 - a * (κ⁻¹ * w.1)))
      left_inv := fun ⟨v1, v2⟩ ↦ by
        ext <;> dsimp
        · exact inv_mul_cancel_left₀ hκ v1
        · rw [inv_mul_cancel_left₀ hκ]
          field_simp [hb]
          ring
      right_inv := fun ⟨w1, w2⟩ ↦ by
        ext <;> dsimp
        · exact mul_inv_cancel_left₀ hκ w1
        · field_simp [hκ, hb]
          ring }

/-- Explicit Fréchet derivative of `dorodnitzynMap c₁ U i₀ ρ` at any point `p ∈ W`. -/
theorem hasFDerivAt_dorodnitzynMap {c₁ U i₀ : ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_seg : ∀ q ∈ W, {q.1} ×ˢ Set.uIcc 0 q.2 ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ 1 ρ W) {p : ℝ × ℝ} (hp : p ∈ W) :
    HasFDerivAt (dorodnitzynMap c₁ U i₀ ρ)
      ((enthalpyScale c₁ U i₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((∫ y in (0 : ℝ)..p.2, partialFst ρ (p.1, y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ρ p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (dorodnitzynFirst c₁ U i₀)
      (enthalpyScale c₁ U i₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hcd1 : ContDiffOn ℝ 1 (dorodnitzynFirst c₁ U i₀) W :=
      (contDiff_const.mul contDiff_fst).contDiffOn
    simpa [partialFst_dorodnitzynFirst, partialSnd_dorodnitzynFirst] using
      hcd1.hasFDerivAt_of_partial_real hW hp
  have hcd2 : ContDiffOn ℝ 1 (dorodnitzynSecond ρ) W :=
    contDiffOn_dorodnitzynSecond (n := 1) hW hW_seg hρ
  have h2 := hcd2.hasFDerivAt_of_partial_real hW hp
  rw [partialFst_dorodnitzynSecond hW hρ (hW_seg p hp),
    partialSnd_dorodnitzynSecond hW hρ.continuousOn (hW_seg p hp)] at h2
  exact h1.prodMk h2

/-- Invertibility of the Fréchet derivative `fderiv ℝ (dorodnitzynMap c₁ U i₀ ρ) p` at every point
`p ∈ W` where `0 < enthalpyScale c₁ U i₀` and `0 < ρ p`. -/
theorem isInvertible_fderiv_dorodnitzynMap {c₁ U i₀ : ℝ}
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hW_seg : ∀ q ∈ W, {q.1} ×ˢ Set.uIcc 0 q.2 ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ q ∈ W, 0 < ρ q)
    {p : ℝ × ℝ} (hp : p ∈ W) :
    (fderiv ℝ (dorodnitzynMap c₁ U i₀ ρ) p).IsInvertible := by
  have hκ : enthalpyScale c₁ U i₀ ≠ 0 := (enthalpyScale_pos hc₁ hi₀ hU).ne'
  have hb : ρ p ≠ 0 := (hρ_pos p hp).ne'
  set e := lowerTriangularLinearEquiv (enthalpyScale c₁ U i₀)
    (∫ y in (0 : ℝ)..p.2, partialFst ρ (p.1, y)) (ρ p) hκ hb
  refine ⟨e, ?_⟩
  rw [(hasFDerivAt_dorodnitzynMap hW hW_seg hρ hp).fderiv]
  ext <;> simp [e, lowerTriangularLinearEquiv]

/-- Openness of `dorodnitzynImageDomain c₁ U i₀ L ρ h` when `h` is continuous and positive on
`(0, L)` and `ρ` is continuous on an open vertically segment-closed neighborhood `W`. -/
theorem isOpen_dorodnitzynImageDomain {c₁ U i₀ L : ℝ}
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContinuousOn ρ W) :
    IsOpen (dorodnitzynImageDomain c₁ U i₀ L ρ h) := by
  rw [dorodnitzynImageDomain_eq_planarDomain]
  have hκ : 0 < enthalpyScale c₁ U i₀ := enthalpyScale_pos hc₁ hi₀ hU
  have hupper : ContinuousOn (dorodnitzynUpperBoundary ρ h) (Set.Ioo 0 L) :=
    continuousOn_dorodnitzynUpperBoundary hW hW_seg hρ hh_cont fun x hx ↦
      hW_dom x hx ⟨rfl, (hh_pos x hx).le, le_rfl⟩
  refine isOpen_planarDomain (hupper.comp (continuous_id.div_const _).continuousOn ?_)
  intro ℓ hℓ
  exact ⟨div_pos hℓ.1 hκ, (div_lt_iff₀ hκ).mpr (by linarith [hℓ.2])⟩

/-- The image of `planarDomain L h` under `dorodnitzynMap c₁ U i₀ ρ` is precisely
`dorodnitzynImageDomain c₁ U i₀ L ρ h`. -/
theorem dorodnitzynMap_image_planarDomain {c₁ U i₀ L : ℝ}
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    {h : ℝ → ℝ} (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    {W : Set (ℝ × ℝ)} (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ_cont : ContinuousOn ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) :
    dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h = dorodnitzynImageDomain c₁ U i₀ L ρ h := by
  have hκ : 0 < enthalpyScale c₁ U i₀ := enthalpyScale_pos hc₁ hi₀ hU
  ext ⟨ℓ, s⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx0, hxL, hy0, hyh⟩, hmap⟩
    have hℓ : enthalpyScale c₁ U i₀ * x = ℓ := congrArg Prod.fst hmap
    have hs : dorodnitzynSecond ρ (x, y) = s := congrArg Prod.snd hmap
    subst hℓ hs
    have hx : x ∈ Set.Ioo 0 L := ⟨hx0, hxL⟩
    have hv_cont : ContinuousOn (fun t ↦ ρ (x, t)) (Set.Icc 0 (h x)) :=
      hρ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        hW_dom x hx ⟨rfl, ht⟩
    have hv_pos : ∀ t ∈ Set.Icc 0 (h x), 0 < ρ (x, t) := fun t ht ↦
      hρ_pos (x, t) (hW_dom x hx ⟨rfl, ht⟩)
    obtain ⟨ψ, hψ_mono, -, hψ_left, -⟩ :=
      TauCeti.exists_contDiff_inverse_intervalIntegral (hh_pos x hx).le hv_cont hv_pos
    have h0_lt : 0 < ∫ t in (0 : ℝ)..y, ρ (x, t) := by
      by_contra! hle
      have hy_le : y ≤ 0 := by
        have h1 := hψ_mono.monotone hle
        rwa [hψ_left y ⟨hy0.le, hyh.le⟩, ← intervalIntegral.integral_same (f := fun t ↦ ρ (x, t))
          (a := 0), hψ_left 0 ⟨le_rfl, (hh_pos x hx).le⟩] at h1
      linarith
    have h_lt_top : (∫ t in (0 : ℝ)..y, ρ (x, t)) < dorodnitzynUpperBoundary ρ h x := by
      rw [dorodnitzynUpperBoundary_def]
      by_contra! hge
      have h1 := hψ_mono.monotone hge
      rw [hψ_left (h x) ⟨(hh_pos x hx).le, le_rfl⟩, hψ_left y ⟨hy0.le, hyh.le⟩] at h1
      linarith
    have hdiv : enthalpyScale c₁ U i₀ * x / enthalpyScale c₁ U i₀ = x :=
      mul_div_cancel_left₀ x hκ.ne'
    refine ⟨mul_pos hκ hx0, mul_lt_mul_of_pos_left hxL hκ, h0_lt, ?_⟩
    simpa [dorodnitzynSecond_apply, hdiv] using h_lt_top
  · rintro ⟨hℓ0, hℓL, hs0, hsh⟩
    set x : ℝ := ℓ / enthalpyScale c₁ U i₀
    have hx0 : 0 < x := div_pos hℓ0 hκ
    have hxL : x < L := (div_lt_iff₀ hκ).mpr (by linarith)
    have hx : x ∈ Set.Ioo 0 L := ⟨hx0, hxL⟩
    have hv_cont : ContinuousOn (fun t ↦ ρ (x, t)) (Set.Icc 0 (h x)) :=
      hρ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        hW_dom x hx ⟨rfl, ht⟩
    have hv_pos : ∀ t ∈ Set.Icc 0 (h x), 0 < ρ (x, t) := fun t ht ↦
      hρ_pos (x, t) (hW_dom x hx ⟨rfl, ht⟩)
    obtain ⟨ψ, hψ_mono, -, hψ_left, hψ_right⟩ :=
      TauCeti.exists_contDiff_inverse_intervalIntegral (hh_pos x hx).le hv_cont hv_pos
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (∫ r in (0 : ℝ)..h x, ρ (x, r)) :=
      ⟨hs0.le, hsh.le⟩
    obtain ⟨hψ_Icc, hψ_int, -⟩ := hψ_right s hs_mem
    have hψ0 : ψ 0 = 0 := by
      simpa using hψ_left 0 ⟨le_rfl, (hh_pos x hx).le⟩
    have hψh : ψ (dorodnitzynUpperBoundary ρ h x) = h x :=
      hψ_left (h x) ⟨(hh_pos x hx).le, le_rfl⟩
    have hy0 : 0 < ψ s := hψ0 ▸ hψ_mono hs0
    have hyh : ψ s < h x := hψh ▸ hψ_mono hsh
    refine ⟨(x, ψ s), ⟨hx0, hxL, hy0, hyh⟩, ?_⟩
    ext
    · exact mul_div_cancel₀ ℓ hκ.ne'
    · exact hψ_int

/-- Global injectivity of `dorodnitzynMap c₁ U i₀ ρ` on `planarDomain L h`. -/
theorem injOn_dorodnitzynMap_planarDomain {c₁ U i₀ L : ℝ}
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    {h : ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ_cont : ContinuousOn ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) :
    Set.InjOn (dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h) := by
  have hκ : enthalpyScale c₁ U i₀ ≠ 0 := (enthalpyScale_pos hc₁ hi₀ hU).ne'
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
  have hx_eq : x₁ = x₂ := mul_left_cancel₀ hκ (congrArg Prod.fst heq)
  subst hx_eq
  have hx : x₁ ∈ Set.Ioo 0 L := ⟨hp₁.1, hp₁.2.1⟩
  have hhx : 0 ≤ h x₁ := (hp₁.2.2.1.trans hp₁.2.2.2).le
  have hv_cont : ContinuousOn (fun t ↦ ρ (x₁, t)) (Set.Icc 0 (h x₁)) :=
    hρ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
      hW_dom x₁ hx ⟨rfl, ht⟩
  have hv_pos : ∀ t ∈ Set.Icc 0 (h x₁), 0 < ρ (x₁, t) := fun t ht ↦
    hρ_pos (x₁, t) (hW_dom x₁ hx ⟨rfl, ht⟩)
  obtain ⟨ψ, -, -, hψ_left, -⟩ :=
    TauCeti.exists_contDiff_inverse_intervalIntegral hhx hv_cont hv_pos
  have hs_eq : (∫ t in (0 : ℝ)..y₁, ρ (x₁, t)) = ∫ t in (0 : ℝ)..y₂, ρ (x₁, t) :=
    congrArg Prod.snd heq
  have hy_eq : y₁ = y₂ := by
    calc
      y₁ = ψ (∫ t in (0 : ℝ)..y₁, ρ (x₁, t)) := (hψ_left y₁ ⟨hp₁.2.2.1.le, hp₁.2.2.2.le⟩).symm
      _ = ψ (∫ t in (0 : ℝ)..y₂, ρ (x₁, t)) := congrArg ψ hs_eq
      _ = y₂ := hψ_left y₂ ⟨hp₂.2.2.1.le, hp₂.2.2.2.le⟩
  exact Prod.ext rfl hy_eq

/-- Global bijectivity of `dorodnitzynMap c₁ U i₀ ρ` from `planarDomain L h` onto
`dorodnitzynImageDomain c₁ U i₀ L ρ h`. -/
theorem bijOn_dorodnitzynMap_planarDomain {c₁ U i₀ L : ℝ}
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    {h : ℝ → ℝ} (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    {W : Set (ℝ × ℝ)} (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    {ρ : ℝ × ℝ → ℝ} (hρ_cont : ContinuousOn ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) :
    Set.BijOn (dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h)
      (dorodnitzynImageDomain c₁ U i₀ L ρ h) :=
  dorodnitzynMap_image_planarDomain hc₁ hi₀ hU hh_pos hW_dom hρ_cont hρ_pos ▸
    (injOn_dorodnitzynMap_planarDomain hc₁ hi₀ hU hW_dom hρ_cont hρ_pos).bijOn_image

/-- If every closed vertical fiber `{x} × [0, h x]` over `x ∈ (0, L)` lies in `W`, then
`planarDomain L h ⊆ W`. -/
theorem planarDomain_subset_ambient {L : ℝ} {h : ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W) :
    planarDomain L h ⊆ W := by
  rintro ⟨x, y⟩ ⟨hx0, hxL, hy0, hyh⟩
  exact hW_dom x ⟨hx0, hxL⟩ ⟨rfl, hy0.le, hyh.le⟩

/-- Continuity of the set-theoretic inverse `invFunOn (dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h)`
across `dorodnitzynImageDomain c₁ U i₀ L ρ h`, proved locally via the inverse function theorem. -/
theorem continuousOn_invFunOn_dorodnitzynMap {c₁ U i₀ L : ℝ}
    {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) :
    ContinuousOn (Function.invFunOn (dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h))
      (dorodnitzynImageDomain c₁ U i₀ L ρ h) := by
  set f := dorodnitzynMap c₁ U i₀ ρ
  set S := planarDomain L h
  set T := dorodnitzynImageDomain c₁ U i₀ L ρ h
  set g := Function.invFunOn f S
  have hbij : Set.BijOn f S T :=
    bijOn_dorodnitzynMap_planarDomain hc₁ hi₀ hU hh_pos hW_dom hρ.continuousOn hρ_pos
  have hinv : Set.InvOn g f S T := hbij.invOn_invFunOn
  have hS_open : IsOpen S := isOpen_planarDomain hh_cont
  have hSW : S ⊆ W := planarDomain_subset_ambient hW_dom
  have hf_cd : ContDiffOn ℝ 1 f S :=
    (contDiffOn_dorodnitzynMap (n := 1) c₁ U i₀ hW hW_seg hρ).mono hSW
  intro q hq
  set p := g q
  have hpS : p ∈ S := hinv.1.mapsTo hbij.surjOn hq
  obtain ⟨e, he⟩ :=
    isInvertible_fderiv_dorodnitzynMap hc₁ hi₀ hU hW hW_seg hρ hρ_pos (hSW hpS)
  obtain ⟨Θ, hΘ, hpΘ, hΘS, -⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf_cd hS_open hpS le_rfl he
  have hqΘ : q ∈ Θ.target := by
    have hfp : f p = q := hinv.2 hq
    rw [← hfp, ← hΘ]
    exact Θ.map_source hpΘ
  have hev : Θ.symm =ᶠ[𝓝 q] g := by
    filter_upwards [Θ.open_target.mem_nhds hqΘ] with q' hq'
    have hp'S : Θ.symm q' ∈ S := hΘS (Θ.map_target hq')
    have hfq' : f (Θ.symm q') = q' := hΘ ▸ Θ.right_inv hq'
    calc
      Θ.symm q' = g (f (Θ.symm q')) := (hinv.1 hp'S).symm
      _ = g q' := congrArg g hfq'
  exact ((Θ.continuousOn_symm.continuousAt
    (Θ.open_target.mem_nhds hqΘ)).congr hev).continuousWithinAt

/-- Bundled global `OpenPartialHomeomorph` realizing Dorodnitzyn's diffeomorphism from
`planarDomain L h` onto `dorodnitzynImageDomain c₁ U i₀ L ρ h`. -/
noncomputable def dorodnitzynDiffeomorph {c₁ U i₀ L : ℝ} {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    {W : Set (ℝ × ℝ)}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun := dorodnitzynMap c₁ U i₀ ρ
  invFun := Function.invFunOn (dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h)
  source := planarDomain L h
  target := dorodnitzynImageDomain c₁ U i₀ L ρ h
  map_source' := fun _ hp ↦
    (bijOn_dorodnitzynMap_planarDomain hc₁ hi₀ hU hh_pos hW_dom hρ.continuousOn hρ_pos).mapsTo hp
  map_target' := fun _ hq ↦
    let hbij := bijOn_dorodnitzynMap_planarDomain hc₁ hi₀ hU hh_pos hW_dom hρ.continuousOn hρ_pos
    hbij.invOn_invFunOn.1.mapsTo hbij.surjOn hq
  left_inv' := fun _ hp ↦
    (bijOn_dorodnitzynMap_planarDomain
      hc₁ hi₀ hU hh_pos hW_dom hρ.continuousOn hρ_pos).invOn_invFunOn.1 hp
  right_inv' := fun _ hq ↦
    (bijOn_dorodnitzynMap_planarDomain
      hc₁ hi₀ hU hh_pos hW_dom hρ.continuousOn hρ_pos).invOn_invFunOn.2 hq
  open_source := isOpen_planarDomain hh_cont
  open_target :=
    isOpen_dorodnitzynImageDomain hc₁ hi₀ hU hh_cont hh_pos hW hW_seg hW_dom hρ.continuousOn
  continuousOn_toFun :=
    ((contDiffOn_dorodnitzynMap (n := 1) c₁ U i₀ hW hW_seg hρ).mono
      (planarDomain_subset_ambient hW_dom)).continuousOn
  continuousOn_invFun :=
    continuousOn_invFunOn_dorodnitzynMap hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ hρ_pos

@[simp, grind =]
theorem dorodnitzynDiffeomorph_source {c₁ U i₀ L : ℝ} {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    {W : Set (ℝ × ℝ)}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) :
    (dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ hρ_pos).source =
      planarDomain L h := rfl

@[simp, grind =]
theorem dorodnitzynDiffeomorph_target {c₁ U i₀ L : ℝ} {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    {W : Set (ℝ × ℝ)}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) :
    (dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ hρ_pos).target =
      dorodnitzynImageDomain c₁ U i₀ L ρ h := rfl

@[simp, grind =]
theorem dorodnitzynDiffeomorph_apply {c₁ U i₀ L : ℝ} {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    {W : Set (ℝ × ℝ)}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p) (p : ℝ × ℝ) :
    dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ hρ_pos p =
      dorodnitzynMap c₁ U i₀ ρ p := rfl

/-- Forward `C^n` smoothness (`n : ℕ∞`) of `dorodnitzynDiffeomorph` on `planarDomain L h`. -/
theorem contDiffOn_dorodnitzynDiffeomorph {n : ℕ∞} {c₁ U i₀ L : ℝ} {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    {W : Set (ℝ × ℝ)}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ1 : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p)
    (hρ : ContDiffOn ℝ n ρ W) :
    ContDiffOn ℝ n
      (dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ1 hρ_pos)
      (planarDomain L h) :=
  (contDiffOn_dorodnitzynMap c₁ U i₀ hW hW_seg hρ).mono (planarDomain_subset_ambient hW_dom)

/-- Inverse `C^n` smoothness (`n : ℕ∞`) of `(dorodnitzynDiffeomorph ...).symm` across the entire
target domain `dorodnitzynImageDomain c₁ U i₀ L ρ h`. -/
theorem contDiffOn_dorodnitzynDiffeomorph_symm {n : ℕ∞} {c₁ U i₀ L : ℝ}
    {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hh_cont : ContinuousOn h (Set.Ioo 0 L))
    (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ1 : ContDiffOn ℝ 1 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p)
    (hρ : ContDiffOn ℝ n ρ W) :
    ContDiffOn ℝ n
      (dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ1 hρ_pos).symm
      (dorodnitzynImageDomain c₁ U i₀ L ρ h) := by
  let ψ := dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ1 hρ_pos
  have hSW : planarDomain L h ⊆ W := planarDomain_subset_ambient hW_dom
  refine ψ.contDiffOn_symm_of_isInvertible_fderiv
    (contDiffOn_dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ1 hρ_pos hρ)
    fun p hp ↦ ?_
  exact isInvertible_fderiv_dorodnitzynMap hc₁ hi₀ hU hW hW_seg hρ1 hρ_pos (hSW hp)

end DorodnitzynDiffeomorphism

/-! ### 5. Normalized Height Coordinate and Vertical Chain Rule -/

section NormalizedHeight

/-- Normalized boundary-layer height `z = s / δ` rescaling `[0, δ]` onto `[0, 1]`. -/
noncomputable def normalizedHeight (s δ : ℝ) : ℝ := s / δ

/-- Definitional unfolding of `normalizedHeight`. -/
theorem normalizedHeight_def (s δ : ℝ) : normalizedHeight s δ = s / δ := rfl

@[simp, grind =]
theorem normalizedHeight_zero (δ : ℝ) : normalizedHeight 0 δ = 0 := by
  simp [normalizedHeight_def]

/-- At the upper boundary `s = δ` (`δ ≠ 0`), `normalizedHeight δ δ = 1`. -/
theorem normalizedHeight_self {δ : ℝ} (hδ : δ ≠ 0) : normalizedHeight δ δ = 1 :=
  div_self hδ

/-- For `0 < δ` and `s ∈ [0, δ]`, the normalized height `s / δ` lies in `[0, 1]`. -/
theorem normalizedHeight_mem_Icc {s δ : ℝ} (hδ : 0 < δ) (hs : s ∈ Set.Icc 0 δ) :
    normalizedHeight s δ ∈ Set.Icc 0 1 :=
  ⟨div_nonneg hs.1 hδ.le, (div_le_one hδ).mpr hs.2⟩

/-- Pointwise derivative of `z' ↦ u (ℓ, δ * z')` with respect to the normalized height `z'` when
the vertical slice `s ↦ u (ℓ, s)` is differentiable at `s = δ * z`: since `ℓ` is independent of
`z'`, `∂u/∂z = δ * ∂u/∂s`. -/
theorem hasDerivAt_comp_normalizedHeight {u : ℝ × ℝ → ℝ} {ℓ δ z : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (ℓ, s)) (δ * z)) :
    HasDerivAt (fun z' ↦ u (ℓ, δ * z')) (δ * partialSnd u (ℓ, δ * z)) z := by
  have hlin : HasDerivAt (fun z' : ℝ ↦ δ * z') (δ * 1) z := (hasDerivAt_id' z).const_mul δ
  have hcomp : HasDerivAt (fun z' ↦ u (ℓ, δ * z'))
      (deriv (fun s ↦ u (ℓ, s)) (δ * z) * (δ * 1)) z := hu.hasDerivAt.comp z hlin
  have hd : deriv (fun s ↦ u (ℓ, s)) (δ * z) * (δ * 1) = δ * partialSnd u (ℓ, δ * z) := by
    rw [partialSnd_def]
    ring
  rwa [hd] at hcomp

/-- Scaling rule `deriv (fun z' ↦ u (ℓ, δ * z')) z = δ * partialSnd u (ℓ, δ * z)` relating
differentiation in the normalized coordinate `z = s / δ` to the second partial derivative in `s`. -/
theorem deriv_comp_normalizedHeight {u : ℝ × ℝ → ℝ} {ℓ δ z : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u (ℓ, s)) (δ * z)) :
    deriv (fun z' ↦ u (ℓ, δ * z')) z = δ * partialSnd u (ℓ, δ * z) :=
  (hasDerivAt_comp_normalizedHeight hu).deriv

end NormalizedHeight

/-! ### 6. Concrete Stratified Density and Full Diffeomorphism Instantiation -/

section ConcreteInstantiation

/-- Smooth non-constant vertically stratified gas density `ρ(x, y) = ρ₀ * (1 + β * y)`. -/
def stratifiedDensity (ρ₀ β : ℝ) (p : ℝ × ℝ) : ℝ :=
  ρ₀ * (1 + β * p.2)

/-- Definitional unfolding of `stratifiedDensity`. -/
theorem stratifiedDensity_def (ρ₀ β : ℝ) (p : ℝ × ℝ) :
    stratifiedDensity ρ₀ β p = ρ₀ * (1 + β * p.2) := rfl

@[simp, grind =]
theorem stratifiedDensity_apply (ρ₀ β x y : ℝ) :
    stratifiedDensity ρ₀ β (x, y) = ρ₀ * (1 + β * y) := rfl

/-- Ambient open slab `ℝ × (-1 / β, H + 1)` on which `stratifiedDensity ρ₀ β` is strictly
positive and closed under vertical segments from `y = 0`. -/
noncomputable def stratifiedSlab (β H : ℝ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Set.Ioo (-1 / β) (H + 1)

/-- Definitional unfolding of `stratifiedSlab`. -/
theorem stratifiedSlab_def (β H : ℝ) :
    stratifiedSlab β H = Set.univ ×ˢ Set.Ioo (-1 / β) (H + 1) := rfl

/-- Openness of `stratifiedSlab β H`. -/
theorem isOpen_stratifiedSlab (β H : ℝ) : IsOpen (stratifiedSlab β H) :=
  isOpen_univ.prod isOpen_Ioo

/-- `stratifiedDensity ρ₀ β` is real-analytic (`ContDiffOn ℝ ⊤`) on any subset `s ⊆ ℝ × ℝ`. -/
theorem contDiffOn_stratifiedDensity (ρ₀ β : ℝ) (s : Set (ℝ × ℝ)) :
    ContDiffOn ℝ ⊤ (stratifiedDensity ρ₀ β) s := by
  have hcd : ContDiff ℝ ⊤ (stratifiedDensity ρ₀ β) := by
    rw [funext (stratifiedDensity_def ρ₀ β)]
    fun_prop
  exact hcd.contDiffOn

/-- Strict positivity of `stratifiedDensity ρ₀ β` throughout `stratifiedSlab β H` when `0 < ρ₀`
and `0 < β`. -/
theorem stratifiedDensity_pos {ρ₀ β H : ℝ} (hρ₀ : 0 < ρ₀) (hβ : 0 < β) {p : ℝ × ℝ}
    (hp : p ∈ stratifiedSlab β H) :
    0 < stratifiedDensity ρ₀ β p := by
  rw [stratifiedDensity_def]
  have hlt : -1 / β < p.2 := hp.2.1
  have hmul : -1 < β * p.2 := by
    have h1 := (div_lt_iff₀ hβ).mp hlt
    linarith
  exact mul_pos hρ₀ (by linarith)

/-- When `0 < β` and `0 ≤ H`, `stratifiedSlab β H` contains the vertical segment `{p.1} × [0, p.2]`
for every `p ∈ stratifiedSlab β H`. -/
theorem stratifiedSlab_uIcc_subset {β H : ℝ} (hβ : 0 < β) (hH : 0 ≤ H) {p : ℝ × ℝ}
    (hp : p ∈ stratifiedSlab β H) :
    {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ stratifiedSlab β H := by
  rintro ⟨_, y⟩ ⟨-, hy⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / β) (H + 1) :=
    ⟨div_neg_of_neg_of_pos (by norm_num) hβ, by linarith⟩
  exact ⟨trivial, (convex_Ioo (-1 / β) (H + 1)).ordConnected.uIcc_subset h0_mem hp.2 hy⟩

/-- Closed-form quadratic evaluation of `dorodnitzynSecond (stratifiedDensity ρ₀ β)` at `(x, y)`. -/
theorem dorodnitzynSecond_stratifiedDensity (ρ₀ β x y : ℝ) :
    dorodnitzynSecond (stratifiedDensity ρ₀ β) (x, y) = ρ₀ * (y + β * y ^ 2 / 2) := by
  rw [dorodnitzynSecond_apply]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun s : ℝ ↦ ρ₀ * (s + β * s ^ 2 / 2)) (ρ₀ * (1 + β * t)) t := by
    intro t _
    have hsq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t := by
      have hm := (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
      have hfn : (fun s : ℝ ↦ s * s) = fun s : ℝ ↦ s ^ 2 := by ext s; ring
      rwa [hfn] at hm
    have hsq : HasDerivAt (fun s : ℝ ↦ β * s ^ 2 / 2) (β * (1 * t + t * 1) / 2) t :=
      (hsq0.const_mul β).div_const 2
    have h1 : HasDerivAt (fun s : ℝ ↦ s + β * s ^ 2 / 2)
        (1 + β * (1 * t + t * 1) / 2) t := (hasDerivAt_id' t).fun_add hsq
    have h2 := h1.const_mul ρ₀
    have hd : ρ₀ * (1 + β * (1 * t + t * 1) / 2) = ρ₀ * (1 + β * t) := by ring
    rwa [hd] at h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ ρ₀ * (1 + β * t)) volume 0 y :=
    (continuous_const.mul (continuous_const.add
      (continuous_const.mul continuous_id))).intervalIntegrable 0 y
  simpa [stratifiedDensity_apply] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Every closed vertical fiber `{x} × [0, parabolicUpperProfile L δ H x]` over `x ∈ (0, L)` lies
in `stratifiedSlab β H`. -/
theorem parabolic_vertical_subset_stratifiedSlab {L δ H β : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hδH : δ < H) (hβ : 0 < β)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    {x} ×ˢ Set.Icc 0 (parabolicUpperProfile L δ H x) ⊆ stratifiedSlab β H := by
  have hprof := isUpperBoundaryProfile_parabolicUpperProfile hL hδ hδH
  intro _ hq
  exact ⟨trivial, lt_of_lt_of_le (div_neg_of_neg_of_pos (by norm_num) hβ) hq.2.1,
    lt_of_le_of_lt (hq.2.2.trans (hprof.le_max (Set.Ioo_subset_Icc_self hx))) (by linarith)⟩

/-- Concrete instantiation of `dorodnitzynDiffeomorph` for `parabolicUpperProfile L δ H` and
`stratifiedDensity ρ₀ β`, realizing a genuine non-affine `C^∞` diffeomorphism on a nonempty
bounded open convex planar domain. -/
noncomputable def parabolicStratifiedDiffeomorph {c₁ U i₀ L δ H ρ₀ β : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hδH : δ < H)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hρ₀ : 0 < ρ₀) (hβ : 0 < β) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  let hprof := isUpperBoundaryProfile_parabolicUpperProfile hL hδ hδH
  dorodnitzynDiffeomorph (W := stratifiedSlab β H)
    (hprof.continuousOn_Icc.mono Set.Ioo_subset_Icc_self)
    (fun _ hx ↦ hprof.pos_on_Icc (Set.Ioo_subset_Icc_self hx))
    hc₁ hi₀ hU (isOpen_stratifiedSlab β H)
    (fun _ hp ↦ stratifiedSlab_uIcc_subset hβ hprof.max_pos.le hp)
    (fun _ hx ↦ parabolic_vertical_subset_stratifiedSlab hL hδ hδH hβ hx)
    ((contDiffOn_stratifiedDensity ρ₀ β (stratifiedSlab β H)).of_le le_top)
    (fun _ hp ↦ stratifiedDensity_pos hρ₀ hβ hp)

/-- Both `parabolicStratifiedDiffeomorph` and its inverse are `C^∞` (`ContDiffOn ℝ ∞`) on the
convex parabolic planar domain and its Dorodnitzyn image domain, which are both nonempty. -/
theorem contDiffOn_parabolicStratifiedDiffeomorph_symm {c₁ U i₀ L δ H ρ₀ β : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hδH : δ < H)
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hρ₀ : 0 < ρ₀) (hβ : 0 < β) :
    let ψ := parabolicStratifiedDiffeomorph hL hδ hδH hc₁ hi₀ hU hρ₀ hβ
    Convex ℝ ψ.source ∧ ψ.source.Nonempty ∧ ψ.target.Nonempty ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  intro ψ
  have hprof := isUpperBoundaryProfile_parabolicUpperProfile hL hδ hδH
  have hsrc : ψ.source = planarDomain L (parabolicUpperProfile L δ H) := rfl
  obtain ⟨p₀, hp₀⟩ := hprof.nonempty_planarDomain
  have hcd_top : ContDiffOn ℝ ∞ (stratifiedDensity ρ₀ β) (stratifiedSlab β H) :=
    (contDiffOn_stratifiedDensity ρ₀ β (stratifiedSlab β H)).of_le le_top
  refine ⟨hsrc ▸ convex_planarDomain_parabolicUpperProfile hδH.le, ⟨p₀, hp₀⟩,
    ⟨ψ p₀, ψ.map_source hp₀⟩, ?_, ?_⟩
  · exact contDiffOn_dorodnitzynDiffeomorph (n := ⊤)
      (hprof.continuousOn_Icc.mono Set.Ioo_subset_Icc_self)
      (fun _ hx ↦ hprof.pos_on_Icc (Set.Ioo_subset_Icc_self hx))
      hc₁ hi₀ hU (isOpen_stratifiedSlab β H)
      (fun _ hp ↦ stratifiedSlab_uIcc_subset hβ hprof.max_pos.le hp)
      (fun _ hx ↦ parabolic_vertical_subset_stratifiedSlab hL hδ hδH hβ hx)
      ((contDiffOn_stratifiedDensity ρ₀ β (stratifiedSlab β H)).of_le le_top)
      (fun _ hp ↦ stratifiedDensity_pos hρ₀ hβ hp) hcd_top
  · exact contDiffOn_dorodnitzynDiffeomorph_symm (n := ⊤)
      (hprof.continuousOn_Icc.mono Set.Ioo_subset_Icc_self)
      (fun _ hx ↦ hprof.pos_on_Icc (Set.Ioo_subset_Icc_self hx))
      hc₁ hi₀ hU (isOpen_stratifiedSlab β H)
      (fun _ hp ↦ stratifiedSlab_uIcc_subset hβ hprof.max_pos.le hp)
      (fun _ hx ↦ parabolic_vertical_subset_stratifiedSlab hL hδ hδH hβ hx)
      ((contDiffOn_stratifiedDensity ρ₀ β (stratifiedSlab β H)).of_le le_top)
      (fun _ hp ↦ stratifiedDensity_pos hρ₀ hβ hp) hcd_top

end ConcreteInstantiation

end Papers.arxiv_2201_00282
