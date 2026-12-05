module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.PlanarCalculus
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linear Second-Order Hyperbolic Goursat Problem

This module formalizes Section 5.3 (Eqs. (5.9)–(5.10)) of
`char_pal_gen.tex`: the Goursat problem for the linear
second-order hyperbolic equation in canonical coordinates
`∂_{x₁} ∂_{x₂} u + a ∂_{x₁} u + b ∂_{x₂} u + c u = f` on the quadrant `[x₁₀, ∞) × [x₂₀, ∞)`
with characteristic data `u(x₁₀, x₂) = φ(x₂)` and `u(x₁, x₂₀) = ψ(x₁)` satisfying
`φ(x₂₀) = ψ(x₁₀)`.

## Main declarations

* `goursatQuad`, `openGoursatQuad`, `goursatQuadRect`: quadrant domains and compact subrectangles.
* `goursatDeriv₁`, `goursatDeriv₂`: quadrant-within partial derivatives on `goursatQuad x₁₀ x₂₀`.
* `IsGoursatClassicalSol`, `SatisfiesGoursatIntEq`: Eq. (5.9) and the equivalent Volterra
  integro-differential equation (5.10).
* `goursatLinear_representation`, `goursatLinear_representation_of_c2`: derivation of Eq. (5.10)
  from Eq. (5.9) (including direct invocation of Theorem 1 / `theorem_4_1_closure` in characteristic
  coordinates `γ₁(x) = x₁, γ₂(x) = x₂`), and the converse PDE verification
  `goursatLinear_pde_of_intEq`.
* `goursatLinear_exists_c1_solution`, `goursatLinear_unique`, `goursatLinear_unique_pde`:
  global existence and uniqueness on `goursatQuad x₁₀ x₂₀` via Bielecki exponential-weighted
  contraction on compact squares `goursatQuadRect x₁₀ x₂₀ R`.
* `goursatLinear_c2_regularity`: `C²` regularity upgrade under `C¹` coefficients/forcing and
  `C²` Goursat data.

## Source correspondence

* `char_pal_gen.tex`:
  - Section 5.3, Eqs. (5.9)–(5.10), lines 481–503.

## Formalization Notes

In `char_pal_gen.tex` (line 498, Eq. (5.10)), the corner term
prints `\psi(x_2^{(0)})` instead of `\psi(x_1^{(0)})` (equivalently `\phi(x_2^{(0)})`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral Real

/-! ### Quadrant domains and boundary derivatives -/

section DomainsAndDerivatives

/-- Closed characteristic quadrant `[x₁₀, ∞) × [x₂₀, ∞)`. -/
def goursatQuad (x₁₀ x₂₀ : ℝ) : Set (ℝ × ℝ) :=
  Ici x₁₀ ×ˢ Ici x₂₀

theorem goursatQuad_def (x₁₀ x₂₀ : ℝ) :
    goursatQuad x₁₀ x₂₀ = Ici x₁₀ ×ˢ Ici x₂₀ := by rfl

@[simp]
theorem mem_goursatQuad_iff (x₁₀ x₂₀ : ℝ) (x : ℝ × ℝ) :
    x ∈ goursatQuad x₁₀ x₂₀ ↔ x₁₀ ≤ x.1 ∧ x₂₀ ≤ x.2 := by
  rfl

/-- Open characteristic quadrant `(x₁₀, ∞) × (x₂₀, ∞)`. -/
def openGoursatQuad (x₁₀ x₂₀ : ℝ) : Set (ℝ × ℝ) :=
  Ioi x₁₀ ×ˢ Ioi x₂₀

theorem openGoursatQuad_def (x₁₀ x₂₀ : ℝ) :
    openGoursatQuad x₁₀ x₂₀ = Ioi x₁₀ ×ˢ Ioi x₂₀ := by rfl

@[simp]
theorem mem_openGoursatQuad_iff (x₁₀ x₂₀ : ℝ) (x : ℝ × ℝ) :
    x ∈ openGoursatQuad x₁₀ x₂₀ ↔ x₁₀ < x.1 ∧ x₂₀ < x.2 := by
  rfl

/-- Compact square `[x₁₀, x₁₀ + R] × [x₂₀, x₂₀ + R]` inside `goursatQuad x₁₀ x₂₀`. -/
def goursatQuadRect (x₁₀ x₂₀ R : ℝ) : Set (ℝ × ℝ) :=
  Icc x₁₀ (x₁₀ + R) ×ˢ Icc x₂₀ (x₂₀ + R)

theorem goursatQuadRect_def (x₁₀ x₂₀ R : ℝ) :
    goursatQuadRect x₁₀ x₂₀ R = Icc x₁₀ (x₁₀ + R) ×ˢ Icc x₂₀ (x₂₀ + R) := by rfl

@[simp]
theorem mem_goursatQuadRect_iff (x₁₀ x₂₀ R : ℝ) (x : ℝ × ℝ) :
    x ∈ goursatQuadRect x₁₀ x₂₀ R ↔
      x₁₀ ≤ x.1 ∧ x.1 ≤ x₁₀ + R ∧ x₂₀ ≤ x.2 ∧ x.2 ≤ x₂₀ + R := by
  rw [goursatQuadRect_def, mem_prod, mem_Icc, mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

theorem isOpen_openGoursatQuad (x₁₀ x₂₀ : ℝ) : IsOpen (openGoursatQuad x₁₀ x₂₀) :=
  isOpen_Ioi.prod isOpen_Ioi

theorem openGoursatQuad_subset_goursatQuad (x₁₀ x₂₀ : ℝ) :
    openGoursatQuad x₁₀ x₂₀ ⊆ goursatQuad x₁₀ x₂₀ :=
  Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self

theorem interior_goursatQuad (x₁₀ x₂₀ : ℝ) :
    interior (goursatQuad x₁₀ x₂₀) = openGoursatQuad x₁₀ x₂₀ := by
  rw [goursatQuad_def, openGoursatQuad_def, interior_prod_eq, interior_Ici, interior_Ici]

theorem goursatQuadRect_subset_goursatQuad (x₁₀ x₂₀ R : ℝ) :
    goursatQuadRect x₁₀ x₂₀ R ⊆ goursatQuad x₁₀ x₂₀ :=
  Set.prod_mono Icc_subset_Ici_self Icc_subset_Ici_self

theorem goursatQuadRect_mono {x₁₀ x₂₀ R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    goursatQuadRect x₁₀ x₂₀ R₁ ⊆ goursatQuadRect x₁₀ x₂₀ R₂ :=
  Set.prod_mono (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_right (by linarith))

theorem goursatQuadRect_mem_nhdsWithin {x₁₀ x₂₀ R : ℝ} {x : ℝ × ℝ}
    (h1 : x.1 < x₁₀ + R) (h2 : x.2 < x₂₀ + R) :
    goursatQuadRect x₁₀ x₂₀ R ∈ 𝓝[goursatQuad x₁₀ x₂₀] x := by
  refine mem_nhdsWithin.mpr ⟨Iio (x₁₀ + R) ×ˢ Iio (x₂₀ + R), isOpen_Iio.prod isOpen_Iio,
    ⟨h1, h2⟩, fun y hy ↦ ?_⟩
  rw [mem_goursatQuadRect_iff]
  exact ⟨hy.2.1, hy.1.1.le, hy.2.2, hy.1.2.le⟩

theorem uniqueDiffOn_goursatQuad (x₁₀ x₂₀ : ℝ) : UniqueDiffOn ℝ (goursatQuad x₁₀ x₂₀) :=
  (uniqueDiffOn_Ici x₁₀).prod (uniqueDiffOn_Ici x₂₀)

theorem uniqueDiffOn_goursatQuadRect {x₁₀ x₂₀ R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (goursatQuadRect x₁₀ x₂₀ R) :=
  (uniqueDiffOn_Icc (by linarith : x₁₀ < x₁₀ + R)).prod
    (uniqueDiffOn_Icc (by linarith : x₂₀ < x₂₀ + R))

/-- First-coordinate derivative of `u` within the closed quadrant `goursatQuad x₁₀ x₂₀`. -/
def goursatDeriv₁ (x₁₀ x₂₀ : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u (goursatQuad x₁₀ x₂₀) x (1, 0)

/-- Second-coordinate derivative of `u` within the closed quadrant `goursatQuad x₁₀ x₂₀`. -/
def goursatDeriv₂ (x₁₀ x₂₀ : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ u (goursatQuad x₁₀ x₂₀) x (0, 1)

theorem goursatDeriv₁_def (x₁₀ x₂₀ : ℝ) (u : ℝ × ℝ → ℝ) :
    goursatDeriv₁ x₁₀ x₂₀ u = fun x ↦ fderivWithin ℝ u (goursatQuad x₁₀ x₂₀) x (1, 0) := by rfl

theorem goursatDeriv₂_def (x₁₀ x₂₀ : ℝ) (u : ℝ × ℝ → ℝ) :
    goursatDeriv₂ x₁₀ x₂₀ u = fun x ↦ fderivWithin ℝ u (goursatQuad x₁₀ x₂₀) x (0, 1) := by rfl

@[simp]
theorem goursatDeriv₁_apply (x₁₀ x₂₀ : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    goursatDeriv₁ x₁₀ x₂₀ u x = fderivWithin ℝ u (goursatQuad x₁₀ x₂₀) x (1, 0) := by rfl

@[simp]
theorem goursatDeriv₂_apply (x₁₀ x₂₀ : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    goursatDeriv₂ x₁₀ x₂₀ u x = fderivWithin ℝ u (goursatQuad x₁₀ x₂₀) x (0, 1) := by rfl

theorem goursatDeriv₁_eq_partialX₁_of_mem_open {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hx : x ∈ openGoursatQuad x₁₀ x₂₀) :
    goursatDeriv₁ x₁₀ x₂₀ u x = partialX₁ u x := by
  have hmem : goursatQuad x₁₀ x₂₀ ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (interior_goursatQuad x₁₀ x₂₀ ▸ hx)
  rw [goursatDeriv₁_apply, partialX₁_apply, fderivWithin_of_mem_nhds hmem]

theorem goursatDeriv₂_eq_partialX₂_of_mem_open {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hx : x ∈ openGoursatQuad x₁₀ x₂₀) :
    goursatDeriv₂ x₁₀ x₂₀ u x = partialX₂ u x := by
  have hmem : goursatQuad x₁₀ x₂₀ ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (interior_goursatQuad x₁₀ x₂₀ ▸ hx)
  rw [goursatDeriv₂_apply, partialX₂_apply, fderivWithin_of_mem_nhds hmem]

theorem continuousOn_goursatDeriv₁ {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀)) :
    ContinuousOn (goursatDeriv₁ x₁₀ x₂₀ u) (goursatQuad x₁₀ x₂₀) :=
  (hu.continuousOn_fderivWithin (uniqueDiffOn_goursatQuad x₁₀ x₂₀) le_rfl).clm_apply
    continuousOn_const

theorem continuousOn_goursatDeriv₂ {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀)) :
    ContinuousOn (goursatDeriv₂ x₁₀ x₂₀ u) (goursatQuad x₁₀ x₂₀) :=
  (hu.continuousOn_fderivWithin (uniqueDiffOn_goursatQuad x₁₀ x₂₀) le_rfl).clm_apply
    continuousOn_const

theorem hasDerivWithinAt_slice_x₁_goursatQuad {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀)) (hx : x ∈ goursatQuad x₁₀ x₂₀) :
    HasDerivWithinAt (fun t ↦ u (t, x.2)) (goursatDeriv₁ x₁₀ x₂₀ u x) (Ici x₁₀) x.1 :=
  (hu.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.comp_hasDerivWithinAt x.1
    (HasDerivAt.hasDerivWithinAt ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)))
    fun _ ht ↦
      (mem_goursatQuad_iff _ _ _).mpr ⟨mem_Ici.mp ht, ((mem_goursatQuad_iff _ _ _).mp hx).2⟩

theorem hasDerivWithinAt_slice_x₂_goursatQuad {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hu : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀)) (hx : x ∈ goursatQuad x₁₀ x₂₀) :
    HasDerivWithinAt (fun s ↦ u (x.1, s)) (goursatDeriv₂ x₁₀ x₂₀ u x) (Ici x₂₀) x.2 :=
  (hu.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.comp_hasDerivWithinAt x.2
    (HasDerivAt.hasDerivWithinAt ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)))
    fun _ hs ↦
      (mem_goursatQuad_iff _ _ _).mpr ⟨((mem_goursatQuad_iff _ _ _).mp hx).1, mem_Ici.mp hs⟩

private lemma hasDerivWithinAt_Ici_of_contDiffOn {x₀ t : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici x₀)) (ht : t ∈ Ici x₀) :
    HasDerivWithinAt g (derivWithin g (Ici x₀) t) (Ici x₀) t := by
  have hd := (hg.differentiableOn one_ne_zero t ht).hasFDerivWithinAt.hasDerivWithinAt
  rw [hd.derivWithin (uniqueDiffOn_Ici x₀ t ht)]
  exact hd

private lemma continuousOn_derivWithin_Ici {x₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici x₀)) : ContinuousOn (derivWithin g (Ici x₀)) (Ici x₀) :=
  ((hg.continuousOn_fderivWithin (uniqueDiffOn_Ici x₀) le_rfl).clm_apply continuousOn_const).congr
    fun t ht ↦ ((hg.differentiableOn one_ne_zero t ht).hasFDerivWithinAt.hasDerivWithinAt
      |>.derivWithin (uniqueDiffOn_Ici x₀ t ht)).symm

private lemma contDiffOn_one_derivWithin_Ici {x₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ici x₀)) : ContDiffOn ℝ 1 (derivWithin g (Ici x₀)) (Ici x₀) := by
  have hfd := hg.fderivWithin (uniqueDiffOn_Ici x₀) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  refine (hfd.clm_apply (contDiffOn_const (c := (1 : ℝ)))).congr fun t ht ↦ ?_
  exact ((hg.differentiableOn (by norm_num) t ht).hasFDerivWithinAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici x₀ t ht)).symm

private lemma rect_interior_nonempty {a R : ℝ} (hR : 0 < R) :
    (interior (Icc a (a + R))).Nonempty := by
  rw [interior_Icc]; exact ⟨a + R / 2, by linarith, by linarith⟩

private lemma hasFDerivWithinAt_goursatRhs_rect {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ R : ℝ} (hR : 0 < R)
    (hφ : ContDiffOn ℝ 1 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici x₁₀))
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (goursatQuadRect x₁₀ x₂₀ R))
    {x : ℝ × ℝ} (hx : x ∈ goursatQuadRect x₁₀ x₂₀ R) :
    HasFDerivWithinAt
      (fun q : ℝ × ℝ ↦ φ q.2 + ψ q.1 - ψ x₁₀ +
        ∫ y₁ in x₁₀..q.1, ∫ y₂ in x₂₀..q.2, W (y₁, y₂))
      ((derivWithin ψ (Ici x₁₀) x.1 + ∫ y₂ in x₂₀..x.2, W (x.1, y₂)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (derivWithin φ (Ici x₂₀) x.2 + ∫ y₁ in x₁₀..x.1, W (y₁, x.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (goursatQuadRect x₁₀ x₂₀ R) x := by
  have hx' := (mem_goursatQuadRect_iff _ _ _ _).mp hx
  have hI_rect := hasFDerivWithinAt_rectIntegral (convex_Icc _ _) (rect_interior_nonempty hR)
    (convex_Icc _ _) (rect_interior_nonempty hR) (left_mem_Icc.mpr (by linarith))
    (left_mem_Icc.mpr (by linarith)) hW hx
  have hφ_d := (hasDerivWithinAt_Ici_of_contDiffOn hφ hx'.2.2.1).comp_hasFDerivWithinAt x
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).hasFDerivWithinAt
    fun _ hq ↦ (goursatQuadRect_subset_goursatQuad x₁₀ x₂₀ R hq).2
  have hψ_d := (hasDerivWithinAt_Ici_of_contDiffOn hψ hx'.1).comp_hasFDerivWithinAt x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).hasFDerivWithinAt
    fun _ hq ↦ (goursatQuadRect_subset_goursatQuad x₁₀ x₂₀ R hq).1
  have hsum := ((hφ_d.add hψ_d).sub
    (hasFDerivWithinAt_const (ψ x₁₀) x (goursatQuadRect x₁₀ x₂₀ R))).add hI_rect
  have hL : derivWithin φ (Ici x₂₀) x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
      derivWithin ψ (Ici x₁₀) x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ - 0 +
      ((∫ z₂ in x₂₀..x.2, W (x.1, z₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ z₁ in x₁₀..x.1, W (z₁, x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (derivWithin ψ (Ici x₁₀) x.1 + ∫ y₂ in x₂₀..x.2, W (x.1, y₂)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (derivWithin φ (Ici x₂₀) x.2 + ∫ y₁ in x₁₀..x.1, W (y₁, x.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by ext <;> simp
  exact hL ▸ hsum

end DomainsAndDerivatives

/-! ### Classical and integral formulations of the linear Goursat problem (Eqs. (5.9)–(5.10)) -/

section EquationsAndRepresentation

/-- Classical solution predicate for the linear Goursat problem Eq. (5.9): `u` is `C¹` on
`goursatQuad x₁₀ x₂₀`, satisfies `∂_{x₁} (∂_{x₂} u) + a ∂_{x₁} u + b ∂_{x₂} u + c u = f` on
`openGoursatQuad x₁₀ x₂₀`, and satisfies `u(x₁₀, x₂) = φ(x₂)` (`x₂ > x₂₀`),
`u(x₁, x₂₀) = ψ(x₁)` (`x₁ > x₁₀`). -/
def IsGoursatClassicalSol (a b c f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x₁₀ x₂₀ : ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀) ∧
    (∀ x ∈ openGoursatQuad x₁₀ x₂₀,
      HasDerivAt (fun t ↦ partialX₂ u (t, x.2))
        (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.1) ∧
    (∀ x₂, x₂₀ < x₂ → u (x₁₀, x₂) = φ x₂) ∧
    (∀ x₁, x₁₀ < x₁ → u (x₁, x₂₀) = ψ x₁)

theorem isGoursatClassicalSol_iff (a b c f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x₁₀ x₂₀ : ℝ)
    (u : ℝ × ℝ → ℝ) :
    IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u ↔
      ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀) ∧
        (∀ x ∈ openGoursatQuad x₁₀ x₂₀,
          HasDerivAt (fun t ↦ partialX₂ u (t, x.2))
            (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.1) ∧
        (∀ x₂, x₂₀ < x₂ → u (x₁₀, x₂) = φ x₂) ∧
        (∀ x₁, x₁₀ < x₁ → u (x₁, x₂₀) = ψ x₁) := by rfl

/-- Volterra integro-differential equation (5.10) on `goursatQuad x₁₀ x₂₀` (with the corrected
corner term `ψ x₁₀` for the printed typo `\psi(x_2^{(0)})` in line 498 of `char_pal_gen.tex`). -/
def SatisfiesGoursatIntEq (a b c f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x₁₀ x₂₀ : ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ goursatQuad x₁₀ x₂₀,
    u x = φ x.2 + ψ x.1 - ψ x₁₀ +
      ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2,
        (f (y₁, y₂) - a (y₁, y₂) * partialX₁ u (y₁, y₂) -
          b (y₁, y₂) * partialX₂ u (y₁, y₂) - c (y₁, y₂) * u (y₁, y₂))

theorem satisfiesGoursatIntEq_iff (a b c f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x₁₀ x₂₀ : ℝ)
    (u : ℝ × ℝ → ℝ) :
    SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u ↔
      ∀ x ∈ goursatQuad x₁₀ x₂₀,
        u x = φ x.2 + ψ x.1 - ψ x₁₀ +
          ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2,
            (f (y₁, y₂) - a (y₁, y₂) * partialX₁ u (y₁, y₂) -
              b (y₁, y₂) * partialX₂ u (y₁, y₂) - c (y₁, y₂) * u (y₁, y₂)) := by rfl

private lemma ae_Ioo_of_mem_Ioc {a b : ℝ} : ∀ᵐ t ∂volume, t ∈ Ioc a b → t ∈ Ioo a b := by
  refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton (a := b)))
  simp only [mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and, not_lt] at ht
  exact mem_singleton_iff.mpr (le_antisymm ht.1.2 (ht.2 ht.1.1))

private lemma goursat_double_integral_congr_derivs (a b c f : ℝ × ℝ → ℝ) (x₁₀ x₂₀ : ℝ)
    (u : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ goursatQuad x₁₀ x₂₀) :
    (∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2,
      (f (y₁, y₂) - a (y₁, y₂) * partialX₁ u (y₁, y₂) -
        b (y₁, y₂) * partialX₂ u (y₁, y₂) - c (y₁, y₂) * u (y₁, y₂))) =
      ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2,
        (f (y₁, y₂) - a (y₁, y₂) * goursatDeriv₁ x₁₀ x₂₀ u (y₁, y₂) -
          b (y₁, y₂) * goursatDeriv₂ x₁₀ x₂₀ u (y₁, y₂) - c (y₁, y₂) * u (y₁, y₂)) := by
  rw [mem_goursatQuad_iff] at hx
  rcases eq_or_lt_of_le hx.1 with h1 | _; · simp [← h1]
  rcases eq_or_lt_of_le hx.2 with h2 | _; · simp [← h2]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_Ioo_of_mem_Ioc (a := x₁₀) (b := x.1)] with y₁ hy₁_imp
  rw [uIoc_of_le hx.1]
  intro hy₁
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_Ioo_of_mem_Ioc (a := x₂₀) (b := x.2)] with y₂ hy₂_imp
  rw [uIoc_of_le hx.2]
  intro hy₂
  have hmem : (y₁, y₂) ∈ openGoursatQuad x₁₀ x₂₀ := ⟨(hy₁_imp hy₁).1, (hy₂_imp hy₂).1⟩
  rw [goursatDeriv₁_eq_partialX₁_of_mem_open hmem, goursatDeriv₂_eq_partialX₂_of_mem_open hmem]

/-- Eq. (5.10) holds with `partialX₁`/`partialX₂` if and only if it holds with the quadrant-within
derivatives `goursatDeriv₁`/`goursatDeriv₂`. -/
theorem satisfiesGoursatIntEq_iff_goursatDeriv (a b c f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ)
    (x₁₀ x₂₀ : ℝ) (u : ℝ × ℝ → ℝ) :
    SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u ↔
      ∀ x ∈ goursatQuad x₁₀ x₂₀,
        u x = φ x.2 + ψ x.1 - ψ x₁₀ +
          ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2,
            (f (y₁, y₂) - a (y₁, y₂) * goursatDeriv₁ x₁₀ x₂₀ u (y₁, y₂) -
              b (y₁, y₂) * goursatDeriv₂ x₁₀ x₂₀ u (y₁, y₂) - c (y₁, y₂) * u (y₁, y₂)) := by
  constructor <;> intro h x hx
  · rw [← goursat_double_integral_congr_derivs a b c f x₁₀ x₂₀ u hx]; exact h x hx
  · rw [goursat_double_integral_congr_derivs a b c f x₁₀ x₂₀ u hx]; exact h x hx

private lemma boundary_extension_at_corner {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hu_cont : ContinuousOn u (goursatQuad x₁₀ x₂₀))
    (hψ_cont : ContinuousWithinAt ψ (Ici x₁₀) x₁₀) (hcompat : φ x₂₀ = ψ x₁₀)
    (hbc_left : ∀ x₂, x₂₀ < x₂ → u (x₁₀, x₂) = φ x₂)
    (hbc_bot : ∀ x₁, x₁₀ < x₁ → u (x₁, x₂₀) = ψ x₁) :
    (∀ x₂, x₂₀ ≤ x₂ → u (x₁₀, x₂) = φ x₂) ∧ (∀ x₁, x₁₀ ≤ x₁ → u (x₁, x₂₀) = ψ x₁) := by
  have hcorner : u (x₁₀, x₂₀) = ψ x₁₀ := by
    have ht1 : Tendsto (fun t : ℝ ↦ u (t, x₂₀)) (𝓝[Ioi x₁₀] x₁₀) (𝓝 (u (x₁₀, x₂₀))) :=
      (hu_cont (x₁₀, x₂₀) ⟨le_rfl, le_rfl⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id.prodMk continuous_const).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht ↦ ⟨(mem_Ioi.mp ht).le,
            le_rfl⟩⟩
    have heq : (fun t : ℝ ↦ u (t, x₂₀)) =ᶠ[𝓝[Ioi x₁₀] x₁₀] ψ :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ hbc_bot t (mem_Ioi.mp ht)
    have hne : (𝓝[Ioi x₁₀] x₁₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
    exact tendsto_nhds_unique (ht1.congr' heq)
      (hψ_cont.tendsto.mono_left (nhdsWithin_mono x₁₀ Ioi_subset_Ici_self))
  refine ⟨fun x₂ hx₂ ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
  · rcases eq_or_lt_of_le hx₂ with rfl | hlt
    · exact hcorner.trans hcompat.symm
    · exact hbc_left x₂ hlt
  · rcases eq_or_lt_of_le hx₁ with rfl | hlt
    · exact hcorner
    · exact hbc_bot x₁ hlt

/-- **Section 5.3 representation via Theorem 1 (Eq. (4.1))**: instantiates `theorem_4_1_closure`
with canonical characteristic coordinates `γ₁(x) = x₁, γ₂(x) = x₂` (`a₀ = 0, b₀ = 1/2, c₀ = 0`)
to derive Eq. (5.10) from a `C²` interior solution of Eq. (5.9) that is `C¹` up to the quadrant
boundary. -/
theorem goursatLinear_representation_of_c2 {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (goursatQuad x₁₀ x₂₀)) (hb : ContinuousOn b (goursatQuad x₁₀ x₂₀))
    (hc : ContinuousOn c (goursatQuad x₁₀ x₂₀)) (hf : ContinuousOn f (goursatQuad x₁₀ x₂₀))
    (hψ_cont : ContinuousWithinAt ψ (Ici x₁₀) x₁₀) (hcompat : φ x₂₀ = ψ x₁₀)
    (hu_c1 : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀))
    (hu_c2 : ContDiffOn ℝ 2 u (openGoursatQuad x₁₀ x₂₀))
    (hpde : ∀ x ∈ openGoursatQuad x₁₀ x₂₀,
      partialX₁X₂ u x + a x * partialX₁ u x + b x * partialX₂ u x + c x * u x = f x)
    (hbc_left : ∀ x₂, x₂₀ < x₂ → u (x₁₀, x₂) = φ x₂)
    (hbc_bot : ∀ x₁, x₁₀ < x₁ → u (x₁, x₂₀) = ψ x₁) :
    SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u := by
  obtain ⟨hleft_ext, hbot_ext⟩ :=
    boundary_extension_at_corner hu_c1.continuousOn hψ_cont hcompat hbc_left hbc_bot
  rw [satisfiesGoursatIntEq_iff_goursatDeriv]
  intro x hx
  have hx' := (mem_goursatQuad_iff _ _ _).mp hx
  have hxx : x = (x.1, x.2) := (Prod.eta x).symm
  rcases eq_or_lt_of_le hx'.1 with hx1 | hx1
  · rw [hxx, ← hx1, hleft_ext x.2 hx'.2]; simp
  rcases eq_or_lt_of_le hx'.2 with hx2 | hx2
  · rw [hxx, ← hx2, hbot_ext x.1 hx'.1]; simp [hcompat]
  let a₀ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let b₀ : ℝ × ℝ → ℝ := fun _ ↦ (1 : ℝ) / 2
  let c₀ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let F_semi : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ :=
    fun p ↦ f p.1 - a p.1 * p.2.2.1 - b p.1 * p.2.2.2 - c p.1 * p.2.1
  let W : ℝ × ℝ → ℝ := fun y ↦
    f y - a y * goursatDeriv₁ x₁₀ x₂₀ u y - b y * goursatDeriv₂ x₁₀ x₂₀ u y - c y * u y
  have hhyp : IsHyperbolicOn a₀ b₀ c₀ univ :=
    (isHyperbolicOn_iff ..).mpr fun _ _ ↦ by norm_num [a₀, b₀, c₀]
  have hchar₁ : IsCharacteristicOn a₀ b₀ c₀ Prod.fst univ :=
    (isCharacteristicOn_iff ..).mpr fun _ _ ↦ by simp [a₀, b₀, c₀]
  have hchar₂ : IsCharacteristicOn a₀ b₀ c₀ Prod.snd univ :=
    (isCharacteristicOn_iff ..).mpr fun _ _ ↦ by simp [a₀, b₀, c₀]
  have hd : IsCharDiffeoOn Prod.fst Prod.snd id univ univ :=
    (isCharDiffeoOn_iff ..).mpr ⟨isOpen_univ, isOpen_univ, contDiffOn_fst.prodMk contDiffOn_snd,
      contDiffOn_id, mapsTo_univ _ _, mapsTo_univ _ _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hrect_sub : Icc x₁₀ x.1 ×ˢ Icc x₂₀ x.2 ⊆ goursatQuad x₁₀ x₂₀ :=
    Set.prod_mono Icc_subset_Ici_self Icc_subset_Ici_self
  have hoo_sub : Ioo x₁₀ x.1 ×ˢ Ioo x₂₀ x.2 ⊆ openGoursatQuad x₁₀ x₂₀ :=
    Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self
  have hsol_oo : IsSemilinearSolution a₀ b₀ c₀ F_semi u (id '' (Ioo x₁₀ x.1 ×ˢ Ioo x₂₀ x.2)) :=
    (isSemilinearSolution_iff ..).mpr fun _ ⟨z, hz, hzx⟩ ↦ by
      subst hzx
      have hp := hpde z (hoo_sub hz)
      rw [hyperbolicOp_apply]; simp only [id_eq]; dsimp only [a₀, b₀, c₀, F_semi]; linarith
  have hW_cont : ContinuousOn W (Icc x₁₀ x.1 ×ˢ Icc x₂₀ x.2) :=
    (((hf.mono hrect_sub).sub ((ha.mono hrect_sub).mul ((continuousOn_goursatDeriv₁ hu_c1).mono
      hrect_sub))).sub ((hb.mono hrect_sub).mul ((continuousOn_goursatDeriv₂ hu_c1).mono
      hrect_sub))).sub ((hc.mono hrect_sub).mul (hu_c1.continuousOn.mono hrect_sub))
  have hW_eq : ∀ z ∈ Ioo x₁₀ x.1 ×ˢ Ioo x₂₀ x.2,
      W z = kernelKTilde a₀ b₀ c₀ F_semi Prod.fst Prod.snd id z
        (u (id z)) (partialX₁ u (id z)) (partialX₂ u (id z)) := fun z hz ↦ by
    have hbeta : betaCoeff a₀ b₀ c₀ Prod.fst Prod.snd z = 1 := by simp [betaCoeff_apply, a₀, b₀, c₀]
    have hA1 : hyperbolicOp a₀ b₀ c₀ Prod.fst z = 0 := by
      simp [hyperbolicOp_apply, a₀, b₀, c₀, partialX₁X₁_apply, partialX₁X₂_apply, partialX₂X₂_apply,
        show partialX₁ (Prod.fst : ℝ × ℝ → ℝ) = fun _ ↦ 1 from funext partialX₁_fst,
        show partialX₂ (Prod.fst : ℝ × ℝ → ℝ) = fun _ ↦ 0 from funext partialX₂_fst]
    have hA2 : hyperbolicOp a₀ b₀ c₀ Prod.snd z = 0 := by
      simp [hyperbolicOp_apply, a₀, b₀, c₀, partialX₁X₁_apply, partialX₁X₂_apply, partialX₂X₂_apply,
        show partialX₁ (Prod.snd : ℝ × ℝ → ℝ) = fun _ ↦ 0 from funext partialX₁_snd,
        show partialX₂ (Prod.snd : ℝ × ℝ → ℝ) = fun _ ↦ 1 from funext partialX₂_snd]
    rw [kernelKTilde_apply, id_eq, hbeta, inv_one, one_mul, kernelK_apply, id_eq, hA1, hA2]
    dsimp only [W, F_semi]
    rw [goursatDeriv₁_eq_partialX₁_of_mem_open (hoo_sub hz),
      goursatDeriv₂_eq_partialX₂_of_mem_open (hoo_sub hz)]
    ring
  have h41 := theorem_4_1_closure hx1 hx2 hhyp hchar₁ hchar₂ hd (subset_univ _)
    (by simpa using hu_c1.continuousOn.mono hrect_sub) (by simpa using hu_c2.mono hoo_sub)
    hsol_oo hW_cont hW_eq
  simp only [id_eq] at h41
  rw [hbot_ext x₁₀ le_rfl, hleft_ext x.2 hx'.2, hbot_ext x.1 hx'.1, ← hxx] at h41
  linarith

/-- **Section 5.3 representation (general `C¹` + mixed-derivative classical solution)**:
every `IsGoursatClassicalSol` satisfies Eq. (5.10) on `goursatQuad x₁₀ x₂₀`. -/
theorem goursatLinear_representation {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (goursatQuad x₁₀ x₂₀)) (hb : ContinuousOn b (goursatQuad x₁₀ x₂₀))
    (hc : ContinuousOn c (goursatQuad x₁₀ x₂₀)) (hf : ContinuousOn f (goursatQuad x₁₀ x₂₀))
    (hψ_cont : ContinuousWithinAt ψ (Ici x₁₀) x₁₀) (hcompat : φ x₂₀ = ψ x₁₀)
    (hsol : IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u) :
    SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u := by
  obtain ⟨hu_c1, hpde, hbc_left, hbc_bot⟩ := hsol
  obtain ⟨hleft_ext, hbot_ext⟩ :=
    boundary_extension_at_corner hu_c1.continuousOn hψ_cont hcompat hbc_left hbc_bot
  rw [satisfiesGoursatIntEq_iff_goursatDeriv]
  intro x hx
  have hx' := (mem_goursatQuad_iff _ _ _).mp hx
  have hxx : x = (x.1, x.2) := (Prod.eta x).symm
  rcases eq_or_lt_of_le hx'.1 with hx1 | hx1
  · rw [hxx, ← hx1, hleft_ext x.2 hx'.2]; simp
  rcases eq_or_lt_of_le hx'.2 with hx2 | hx2
  · rw [hxx, ← hx2, hbot_ext x.1 hx'.1]; simp [hcompat]
  let W : ℝ × ℝ → ℝ := fun y ↦
    f y - a y * goursatDeriv₁ x₁₀ x₂₀ u y - b y * goursatDeriv₂ x₁₀ x₂₀ u y - c y * u y
  have hrect_sub : Icc x₁₀ x.1 ×ˢ Icc x₂₀ x.2 ⊆ goursatQuad x₁₀ x₂₀ :=
    Set.prod_mono Icc_subset_Ici_self Icc_subset_Ici_self
  have hW_cont : ContinuousOn W (Icc x₁₀ x.1 ×ˢ Icc x₂₀ x.2) :=
    (((hf.mono hrect_sub).sub ((ha.mono hrect_sub).mul ((continuousOn_goursatDeriv₁ hu_c1).mono
      hrect_sub))).sub ((hb.mono hrect_sub).mul ((continuousOn_goursatDeriv₂ hu_c1).mono
      hrect_sub))).sub ((hc.mono hrect_sub).mul (hu_c1.continuousOn.mono hrect_sub))
  have hW_int : IntegrableOn (Function.uncurry fun z₁ z₂ ↦ W (z₁, z₂))
      (uIoc x₁₀ x.1 ×ˢ uIoc x₂₀ x.2) := by
    rw [uIoc_of_le hx1.le, uIoc_of_le hx2.le]
    exact (hW_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hinner_eq : ∀ z₂ ∈ Ioo x₂₀ x.2, (∫ z₁ in x₁₀..x.1, W (z₁, z₂)) =
      goursatDeriv₂ x₁₀ x₂₀ u (x.1, z₂) - goursatDeriv₂ x₁₀ x₂₀ u (x₁₀, z₂) := fun z₂ hz₂ ↦ by
    have hz₂_oo := mem_Ioo.mp hz₂
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1.le
      ((continuousOn_goursatDeriv₂ hu_c1).comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨(mem_Icc.mp ht).1, hz₂_oo.1.le⟩)
      (fun t ht ↦ ?_) ((hW_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨ht, hz₂_oo.1.le, hz₂_oo.2.le⟩).intervalIntegrable_of_Icc hx1.le)
    have ht_oo := mem_Ioo.mp ht
    have hopen : (t, z₂) ∈ openGoursatQuad x₁₀ x₂₀ := ⟨ht_oo.1, hz₂_oo.1⟩
    have hev : (fun τ ↦ partialX₂ u (τ, z₂)) =ᶠ[𝓝 t]
        fun τ ↦ goursatDeriv₂ x₁₀ x₂₀ u (τ, z₂) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht_oo.1) fun τ hτ ↦
        (goursatDeriv₂_eq_partialX₂_of_mem_open (x := (τ, z₂)) ⟨mem_Ioi.mp hτ, hz₂_oo.1⟩).symm
    refine ((hpde (t, z₂) hopen).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    dsimp only [W]
    rw [goursatDeriv₁_eq_partialX₁_of_mem_open hopen, goursatDeriv₂_eq_partialX₂_of_mem_open hopen]
  have houter_congr : (∫ z₂ in x₂₀..x.2, ∫ z₁ in x₁₀..x.1, W (z₁, z₂)) =
      ∫ z₂ in x₂₀..x.2,
        (goursatDeriv₂ x₁₀ x₂₀ u (x.1, z₂) - goursatDeriv₂ x₁₀ x₂₀ u (x₁₀, z₂)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_Ioo_of_mem_Ioc (a := x₂₀) (b := x.2)] with z₂ hz₂_imp
    rw [uIoc_of_le hx2.le]
    exact fun hz₂ ↦ hinner_eq z₂ (hz₂_imp hz₂)
  have hg_int : ∀ c₁ ∈ Ici x₁₀,
      IntervalIntegrable (fun s ↦ goursatDeriv₂ x₁₀ x₂₀ u (c₁, s)) volume x₂₀ x.2 :=
    fun c₁ hc₁ ↦ ((continuousOn_goursatDeriv₂ hu_c1).comp
      (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨mem_Ici.mp hc₁, (mem_Icc.mp hs).1⟩).intervalIntegrable_of_Icc hx2.le
  have hvert : ∀ c₁ ∈ Ici x₁₀,
      (∫ z₂ in x₂₀..x.2, goursatDeriv₂ x₁₀ x₂₀ u (c₁, z₂)) = u (c₁, x.2) - u (c₁, x₂₀) :=
    fun c₁ hc₁ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx2.le
      (hu_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨mem_Ici.mp hc₁, (mem_Icc.mp hs).1⟩)
      (fun s hs ↦ (hasDerivWithinAt_slice_x₂_goursatQuad hu_c1 (x := (c₁, s))
        ((mem_goursatQuad_iff _ _ _).mpr ⟨mem_Ici.mp hc₁, (mem_Ioo.mp hs).1.le⟩)).hasDerivAt
        (Ici_mem_nhds (mem_Ioo.mp hs).1)) (hg_int c₁ hc₁)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hW_int, houter_congr,
    intervalIntegral.integral_sub (hg_int x.1 hx'.1) (hg_int x₁₀ le_rfl),
    hvert x.1 hx'.1, hvert x₁₀ le_rfl, hbot_ext x₁₀ le_rfl, hleft_ext x.2 hx'.2,
    hbot_ext x.1 hx'.1, ← hxx]
  linarith

/-- Any `C¹` solution of the integral equation (5.10) has explicit integral representations for
both quadrant partial derivatives `goursatDeriv₁` and `goursatDeriv₂`, satisfies the boundary
conditions on `[x₂₀, ∞)` and `[x₁₀, ∞)`, and satisfies Eq. (5.9) in both mixed-derivative orders
on `openGoursatQuad x₁₀ x₂₀`. -/
theorem goursatLinear_pde_of_intEq {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (goursatQuad x₁₀ x₂₀)) (hb : ContinuousOn b (goursatQuad x₁₀ x₂₀))
    (hc : ContinuousOn c (goursatQuad x₁₀ x₂₀)) (hf : ContinuousOn f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) (hu_c1 : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀))
    (hint : SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u) :
    (∀ x ∈ goursatQuad x₁₀ x₂₀,
      goursatDeriv₁ x₁₀ x₂₀ u x = derivWithin ψ (Ici x₁₀) x.1 +
        ∫ y₂ in x₂₀..x.2,
          (f (x.1, y₂) - a (x.1, y₂) * goursatDeriv₁ x₁₀ x₂₀ u (x.1, y₂) -
            b (x.1, y₂) * goursatDeriv₂ x₁₀ x₂₀ u (x.1, y₂) - c (x.1, y₂) * u (x.1, y₂))) ∧
    (∀ x ∈ goursatQuad x₁₀ x₂₀,
      goursatDeriv₂ x₁₀ x₂₀ u x = derivWithin φ (Ici x₂₀) x.2 +
        ∫ y₁ in x₁₀..x.1,
          (f (y₁, x.2) - a (y₁, x.2) * goursatDeriv₁ x₁₀ x₂₀ u (y₁, x.2) -
            b (y₁, x.2) * goursatDeriv₂ x₁₀ x₂₀ u (y₁, x.2) - c (y₁, x.2) * u (y₁, x.2))) ∧
    (∀ x₂, x₂₀ ≤ x₂ → u (x₁₀, x₂) = φ x₂) ∧ (∀ x₁, x₁₀ ≤ x₁ → u (x₁, x₂₀) = ψ x₁) ∧
    (∀ x ∈ openGoursatQuad x₁₀ x₂₀,
      HasDerivAt (fun t ↦ partialX₂ u (t, x.2))
        (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.1) ∧
    (∀ x ∈ openGoursatQuad x₁₀ x₂₀,
      HasDerivAt (fun s ↦ partialX₁ u (x.1, s))
        (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.2) := by
  have hint_g := (satisfiesGoursatIntEq_iff_goursatDeriv a b c f φ ψ x₁₀ x₂₀ u).mp hint
  let W : ℝ × ℝ → ℝ := fun y ↦
    f y - a y * goursatDeriv₁ x₁₀ x₂₀ u y - b y * goursatDeriv₂ x₁₀ x₂₀ u y - c y * u y
  have hW_cont : ContinuousOn W (goursatQuad x₁₀ x₂₀) :=
    ((hf.sub (ha.mul (continuousOn_goursatDeriv₁ hu_c1))).sub
      (hb.mul (continuousOn_goursatDeriv₂ hu_c1))).sub (hc.mul hu_c1.continuousOn)
  have hfd_rect : ∀ x ∈ goursatQuad x₁₀ x₂₀,
      goursatDeriv₁ x₁₀ x₂₀ u x = derivWithin ψ (Ici x₁₀) x.1 + ∫ y₂ in x₂₀..x.2, W (x.1, y₂) ∧
      goursatDeriv₂ x₁₀ x₂₀ u x = derivWithin φ (Ici x₂₀) x.2 + ∫ y₁ in x₁₀..x.1, W (y₁, x.2) := by
    intro x hx
    have hx' := (mem_goursatQuad_iff _ _ _).mp hx
    let R := max (x.1 - x₁₀) (x.2 - x₂₀) + 1
    have hR : 0 < R := by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀), hx'.1]
    have hx_rect : x ∈ goursatQuadRect x₁₀ x₂₀ R := (mem_goursatQuadRect_iff _ _ _ _).mpr
      ⟨hx'.1, by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀)],
       hx'.2, by linarith [le_max_right (x.1 - x₁₀) (x.2 - x₂₀)]⟩
    have hrect_nhds : goursatQuadRect x₁₀ x₂₀ R ∈ 𝓝[goursatQuad x₁₀ x₂₀] x :=
      goursatQuadRect_mem_nhdsWithin (by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀)])
        (by linarith [le_max_right (x.1 - x₁₀) (x.2 - x₂₀)])
    have hu_fd := ((hasFDerivWithinAt_goursatRhs_rect hR hφ hψ
      (hW_cont.mono (goursatQuadRect_subset_goursatQuad x₁₀ x₂₀ R)) hx_rect).congr
        (fun q hq ↦ hint_g q (goursatQuadRect_subset_goursatQuad x₁₀ x₂₀ R hq))
        (hint_g x hx)).mono_of_mem_nhdsWithin hrect_nhds
    have hfderiv := hu_fd.fderivWithin (uniqueDiffOn_goursatQuad x₁₀ x₂₀ x hx)
    exact ⟨by rw [goursatDeriv₁_apply, hfderiv]; simp, by rw [goursatDeriv₂_apply, hfderiv]; simp⟩
  have hbc1 : ∀ x₂, x₂₀ ≤ x₂ → u (x₁₀, x₂) = φ x₂ := fun x₂ hx₂ ↦ by
    simpa [hcompat] using hint_g (x₁₀, x₂) ⟨le_rfl, hx₂⟩
  have hbc2 : ∀ x₁, x₁₀ ≤ x₁ → u (x₁, x₂₀) = ψ x₁ := fun x₁ hx₁ ↦ by
    simpa [hcompat] using hint_g (x₁, x₂₀) ⟨hx₁, le_rfl⟩
  have hW_open : ∀ x ∈ openGoursatQuad x₁₀ x₂₀,
      W (x.1, x.2) = f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x := fun x hx ↦ by
    dsimp only [W]
    rw [goursatDeriv₁_eq_partialX₁_of_mem_open hx,
      goursatDeriv₂_eq_partialX₂_of_mem_open hx, Prod.eta]
  have hpde1 : ∀ x ∈ openGoursatQuad x₁₀ x₂₀, HasDerivAt (fun t ↦ partialX₂ u (t, x.2))
      (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.1 := fun x hx ↦ by
    have hx_o := (mem_openGoursatQuad_iff _ _ _).mp hx
    have hint_d := (intervalIntegral_hasDerivWithinAt_of_convex (convex_Ici x₁₀)
      ⟨x₁₀ + 1, by rw [interior_Ici]; exact mem_Ioi.mpr (by linarith)⟩
      (le_rfl : x₁₀ ∈ Ici x₁₀) hx_o.1.le (hW_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨ht, hx_o.2.le⟩)).hasDerivAt (Ici_mem_nhds hx_o.1)
    have hsum_d : HasDerivAt (fun t ↦ derivWithin φ (Ici x₂₀) x.2 + ∫ y₁ in x₁₀..t, W (y₁, x.2))
        (W (x.1, x.2)) x.1 := by
      simpa using (hasDerivAt_const x.1 (derivWithin φ (Ici x₂₀) x.2)).fun_add hint_d
    exact (hW_open x hx ▸ hsum_d).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioi_mem_nhds hx_o.1) fun t ht ↦ by
        have ht_o : (t, x.2) ∈ openGoursatQuad x₁₀ x₂₀ := ⟨mem_Ioi.mp ht, hx_o.2⟩
        dsimp only; rw [← goursatDeriv₂_eq_partialX₂_of_mem_open ht_o]
        exact (hfd_rect _ (openGoursatQuad_subset_goursatQuad _ _ ht_o)).2)
  have hpde2 : ∀ x ∈ openGoursatQuad x₁₀ x₂₀, HasDerivAt (fun s ↦ partialX₁ u (x.1, s))
      (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.2 := fun x hx ↦ by
    have hx_o := (mem_openGoursatQuad_iff _ _ _).mp hx
    have hint_d := (intervalIntegral_hasDerivWithinAt_of_convex (convex_Ici x₂₀)
      ⟨x₂₀ + 1, by rw [interior_Ici]; exact mem_Ioi.mpr (by linarith)⟩
      (le_rfl : x₂₀ ∈ Ici x₂₀) hx_o.2.le (hW_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hx_o.1.le, hs⟩)).hasDerivAt (Ici_mem_nhds hx_o.2)
    have hsum_d : HasDerivAt (fun s ↦ derivWithin ψ (Ici x₁₀) x.1 + ∫ y₂ in x₂₀..s, W (x.1, y₂))
        (W (x.1, x.2)) x.2 := by
      simpa using (hasDerivAt_const x.2 (derivWithin ψ (Ici x₁₀) x.1)).fun_add hint_d
    exact (hW_open x hx ▸ hsum_d).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioi_mem_nhds hx_o.2) fun s hs ↦ by
        have hs_o : (x.1, s) ∈ openGoursatQuad x₁₀ x₂₀ := ⟨hx_o.1, mem_Ioi.mp hs⟩
        dsimp only; rw [← goursatDeriv₁_eq_partialX₁_of_mem_open hs_o]
        exact (hfd_rect _ (openGoursatQuad_subset_goursatQuad _ _ hs_o)).1)
  exact ⟨fun x hx ↦ (hfd_rect x hx).1, fun x hx ↦ (hfd_rect x hx).2, hbc1, hbc2, hpde1, hpde2⟩

/-- Equivalence between Eq. (5.9) and Eq. (5.10) for `C¹` functions on `goursatQuad x₁₀ x₂₀`. -/
theorem goursatLinear_classicalSol_iff_intEq {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (goursatQuad x₁₀ x₂₀)) (hb : ContinuousOn b (goursatQuad x₁₀ x₂₀))
    (hc : ContinuousOn c (goursatQuad x₁₀ x₂₀)) (hf : ContinuousOn f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) (hu_c1 : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀)) :
    IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u ↔
      SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u := by
  constructor
  · exact goursatLinear_representation ha hb hc hf (hψ.continuousOn x₁₀ le_rfl) hcompat
  · intro hint
    obtain ⟨_, _, hbc1, hbc2, hpde1, _⟩ :=
      goursatLinear_pde_of_intEq ha hb hc hf hφ hψ hcompat hu_c1 hint
    exact ⟨hu_c1, hpde1, fun x₂ hx₂ ↦ hbc1 x₂ hx₂.le, fun x₁ hx₁ ↦ hbc2 x₁ hx₁.le⟩

end EquationsAndRepresentation

/-! ### Bielecki weighted estimates and Grönwall-type uniqueness on compact squares -/

section BieleckiContraction

private abbrev RectCarrier (x₁₀ x₂₀ R : ℝ) : Type :=
  ↥(Icc x₁₀ (x₁₀ + R)) × ↥(Icc x₂₀ (x₂₀ + R))

private def projRect (x₁₀ x₂₀ R : ℝ) (hR : 0 ≤ R) (x : ℝ × ℝ) : RectCarrier x₁₀ x₂₀ R :=
  (Set.projIcc x₁₀ (x₁₀ + R) (by linarith) x.1, Set.projIcc x₂₀ (x₂₀ + R) (by linarith) x.2)

private lemma continuous_projRect (x₁₀ x₂₀ R : ℝ) (hR : 0 ≤ R) :
    Continuous (projRect x₁₀ x₂₀ R hR) :=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

private lemma projRect_val_of_mem {x₁₀ x₂₀ R : ℝ} (hR : 0 ≤ R) {x : ℝ × ℝ}
    (hx : x ∈ goursatQuadRect x₁₀ x₂₀ R) :
    ((projRect x₁₀ x₂₀ R hR x).1.1, (projRect x₁₀ x₂₀ R hR x).2.1) = x := by
  have hx' := (mem_goursatQuadRect_iff _ _ _ _).mp hx
  ext <;> simp [projRect, Set.projIcc_of_mem (by linarith : x₁₀ ≤ x₁₀ + R) ⟨hx'.1, hx'.2.1⟩,
    Set.projIcc_of_mem (by linarith : x₂₀ ≤ x₂₀ + R) ⟨hx'.2.2.1, hx'.2.2.2⟩]

private lemma rectCarrier_mem {x₁₀ x₂₀ R : ℝ} (z : RectCarrier x₁₀ x₂₀ R) :
    (z.1.1, z.2.1) ∈ goursatQuadRect x₁₀ x₂₀ R :=
  (mem_goursatQuadRect_iff _ _ _ _).mpr
    ⟨(mem_Icc.mp z.1.2).1, (mem_Icc.mp z.1.2).2,
     (mem_Icc.mp z.2.2).1, (mem_Icc.mp z.2.2).2⟩

private lemma rect_continuousOn_fst_int {x₁₀ x₂₀ R : ℝ} (hR : 0 < R) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (goursatQuadRect x₁₀ x₂₀ R)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y₂ in x₂₀..p.2, F (p.1, y₂))
      (goursatQuadRect x₁₀ x₂₀ R) :=
  continuousOn_rectIntegral_fst_partial (convex_Icc _ _) (rect_interior_nonempty hR)
    (convex_Icc _ _) (rect_interior_nonempty hR) (left_mem_Icc.mpr (by linarith)) hF

private lemma rect_continuousOn_snd_int {x₁₀ x₂₀ R : ℝ} (hR : 0 < R) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (goursatQuadRect x₁₀ x₂₀ R)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y₁ in x₁₀..p.1, F (y₁, p.2))
      (goursatQuadRect x₁₀ x₂₀ R) :=
  continuousOn_rectIntegral_snd_partial (convex_Icc _ _) (rect_interior_nonempty hR)
    (convex_Icc _ _) (rect_interior_nonempty hR) (left_mem_Icc.mpr (by linarith)) hF

private lemma rect_continuousOn_double_int {x₁₀ x₂₀ R : ℝ} (hR : 0 < R) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (goursatQuadRect x₁₀ x₂₀ R)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y₁ in x₁₀..p.1, ∫ y₂ in x₂₀..p.2, F (y₁, y₂))
      (goursatQuadRect x₁₀ x₂₀ R) :=
  (contDiffOn_one_rectIntegral (convex_Icc _ _) (rect_interior_nonempty hR)
    (convex_Icc _ _) (rect_interior_nonempty hR) (left_mem_Icc.mpr (by linarith))
    (left_mem_Icc.mpr (by linarith)) hF).continuousOn

private lemma rect_abs_bound {x₁₀ x₂₀ R : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (goursatQuadRect x₁₀ x₂₀ R)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R, |g y| ≤ K := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  exact ⟨max 0 K₀, le_max_left _ _, fun y hy ↦
    (by simpa [Real.norm_eq_abs] using hK₀ y hy : |g y| ≤ K₀).trans (le_max_right _ _)⟩

private lemma exp_integral_bound_1d {M a b : ℝ} (hM : 0 < M) (hab : a ≤ b) :
    (∫ t in a..b, Real.exp (M * (t - a))) ≤ M⁻¹ * Real.exp (M * (b - a)) := by
  have hder : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ M⁻¹ * Real.exp (M * (s - a))) (Real.exp (M * (t - a))) t := fun t _ ↦
    ((((hasDerivAt_id' t).sub_const a).const_mul M).exp.const_mul M⁻¹).congr_deriv
      (by simp only [mul_one]; rw [mul_left_comm, inv_mul_cancel₀ hM.ne', mul_one])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hab)]
  linarith [mul_nonneg (inv_nonneg.mpr hM.le) (Real.exp_pos (M * (a - a))).le]

private lemma exp_integral_bound_fst {M x₁₀ x₂₀ x₁ x₂ : ℝ} (hM : 0 < M) (hx₁ : x₁₀ ≤ x₁) :
    (∫ y₁ in x₁₀..x₁, Real.exp (M * ((y₁ - x₁₀) + (x₂ - x₂₀)))) ≤
      M⁻¹ * Real.exp (M * ((x₁ - x₁₀) + (x₂ - x₂₀))) := by
  simp_rw [mul_add, Real.exp_add, intervalIntegral.integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (exp_integral_bound_1d hM hx₁) (Real.exp_pos _).le).trans_eq
    (by ring)

private lemma exp_integral_bound_snd {M x₁₀ x₂₀ x₁ x₂ : ℝ} (hM : 0 < M) (hx₂ : x₂₀ ≤ x₂) :
    (∫ y₂ in x₂₀..x₂, Real.exp (M * ((x₁ - x₁₀) + (y₂ - x₂₀)))) ≤
      M⁻¹ * Real.exp (M * ((x₁ - x₁₀) + (x₂ - x₂₀))) := by
  simp_rw [mul_add, Real.exp_add, intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (exp_integral_bound_1d hM hx₂) (Real.exp_pos _).le).trans_eq
    (by ring)

private lemma exp_integral_bound_rect {M x₁₀ x₂₀ x₁ x₂ : ℝ} (hM : 0 < M)
    (hx₁ : x₁₀ ≤ x₁) (hx₂ : x₂₀ ≤ x₂) :
    (∫ y₁ in x₁₀..x₁, ∫ y₂ in x₂₀..x₂, Real.exp (M * ((y₁ - x₁₀) + (y₂ - x₂₀)))) ≤
      M⁻¹ * M⁻¹ * Real.exp (M * ((x₁ - x₁₀) + (x₂ - x₂₀))) := by
  have hleft : IntervalIntegrable
      (fun y₁ ↦ ∫ y₂ in x₂₀..x₂, Real.exp (M * ((y₁ - x₁₀) + (y₂ - x₂₀)))) volume x₁₀ x₁ :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hx₁
  have hmono := intervalIntegral.integral_mono_on hx₁ hleft
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hx₁)
    fun y₁ _ ↦ exp_integral_bound_snd hM hx₂
  rw [intervalIntegral.integral_const_mul] at hmono
  refine hmono.trans ?_
  simpa [mul_assoc] using
    mul_le_mul_of_nonneg_left (exp_integral_bound_fst (x₂₀ := x₂₀) (x₂ := x₂) hM hx₁)
      (inv_nonneg.mpr hM.le)

private lemma abs_integral_sub_le {a b : ℝ} (hab : a ≤ b) {g₁ g₂ h : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hbd : ∀ t ∈ Icc a b, |g₁ t - g₂ t| ≤ h t) :
    |(∫ t in a..b, g₁ t) - ∫ t in a..b, g₂ t| ≤ ∫ t in a..b, h t := by
  rw [← intervalIntegral.integral_sub (hg₁.intervalIntegrable_of_Icc hab)
    (hg₂.intervalIntegrable_of_Icc hab)]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab ((hg₁.sub hg₂).norm.intervalIntegrable_of_Icc hab)
      (hh.intervalIntegrable_of_Icc hab) fun t ht ↦ by simpa [Real.norm_eq_abs] using hbd t ht)

private lemma rect_fst_integral_sub_le {x₁₀ x₂₀ R : ℝ} {G₁ G₂ H : ℝ × ℝ → ℝ}
    (hG₁ : ContinuousOn G₁ (goursatQuadRect x₁₀ x₂₀ R))
    (hG₂ : ContinuousOn G₂ (goursatQuadRect x₁₀ x₂₀ R))
    (hH : ContinuousOn H (goursatQuadRect x₁₀ x₂₀ R))
    (hbd : ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R, |G₁ y - G₂ y| ≤ H y)
    {x : ℝ × ℝ} (hx : x ∈ goursatQuadRect x₁₀ x₂₀ R) :
    |(∫ y₂ in x₂₀..x.2, G₁ (x.1, y₂)) - ∫ y₂ in x₂₀..x.2, G₂ (x.1, y₂)| ≤
      ∫ y₂ in x₂₀..x.2, H (x.1, y₂) := by
  have hx' := (mem_goursatQuadRect_iff _ _ _ _).mp hx
  have hm : ∀ y₂ ∈ Icc x₂₀ x.2, (x.1, y₂) ∈ goursatQuadRect x₁₀ x₂₀ R := fun y₂ hy₂ ↦
    (mem_goursatQuadRect_iff _ _ _ _).mpr ⟨hx'.1, hx'.2.1, hy₂.1, hy₂.2.trans hx'.2.2.2⟩
  exact abs_integral_sub_le hx'.2.2.1 (hG₁.comp (continuousOn_const.prodMk continuousOn_id) hm)
    (hG₂.comp (continuousOn_const.prodMk continuousOn_id) hm)
    (hH.comp (continuousOn_const.prodMk continuousOn_id) hm) fun y₂ hy₂ ↦ hbd _ (hm y₂ hy₂)

private lemma rect_snd_integral_sub_le {x₁₀ x₂₀ R : ℝ} {G₁ G₂ H : ℝ × ℝ → ℝ}
    (hG₁ : ContinuousOn G₁ (goursatQuadRect x₁₀ x₂₀ R))
    (hG₂ : ContinuousOn G₂ (goursatQuadRect x₁₀ x₂₀ R))
    (hH : ContinuousOn H (goursatQuadRect x₁₀ x₂₀ R))
    (hbd : ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R, |G₁ y - G₂ y| ≤ H y)
    {x : ℝ × ℝ} (hx : x ∈ goursatQuadRect x₁₀ x₂₀ R) :
    |(∫ y₁ in x₁₀..x.1, G₁ (y₁, x.2)) - ∫ y₁ in x₁₀..x.1, G₂ (y₁, x.2)| ≤
      ∫ y₁ in x₁₀..x.1, H (y₁, x.2) := by
  have hx' := (mem_goursatQuadRect_iff _ _ _ _).mp hx
  have hm : ∀ y₁ ∈ Icc x₁₀ x.1, (y₁, x.2) ∈ goursatQuadRect x₁₀ x₂₀ R := fun y₁ hy₁ ↦
    (mem_goursatQuadRect_iff _ _ _ _).mpr ⟨hy₁.1, hy₁.2.trans hx'.2.1, hx'.2.2.1, hx'.2.2.2⟩
  exact abs_integral_sub_le hx'.1 (hG₁.comp (continuousOn_id.prodMk continuousOn_const) hm)
    (hG₂.comp (continuousOn_id.prodMk continuousOn_const) hm)
    (hH.comp (continuousOn_id.prodMk continuousOn_const) hm) fun y₁ hy₁ ↦ hbd _ (hm y₁ hy₁)

private lemma abs_doubleIntegral_sub_le {x₁₀ x₂₀ R : ℝ} (hR : 0 < R)
    {G₁ G₂ H : ℝ × ℝ → ℝ} (hG₁ : ContinuousOn G₁ (goursatQuadRect x₁₀ x₂₀ R))
    (hG₂ : ContinuousOn G₂ (goursatQuadRect x₁₀ x₂₀ R))
    (hH : ContinuousOn H (goursatQuadRect x₁₀ x₂₀ R))
    (hbd : ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R, |G₁ y - G₂ y| ≤ H y)
    {x : ℝ × ℝ} (hx : x ∈ goursatQuadRect x₁₀ x₂₀ R) :
    |(∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2, G₁ (y₁, y₂)) -
        ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2, G₂ (y₁, y₂)| ≤
      ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2, H (y₁, y₂) := by
  have hx' := (mem_goursatQuadRect_iff _ _ _ _).mp hx
  have hm : ∀ y₁ ∈ Icc x₁₀ x.1, (y₁, x.2) ∈ goursatQuadRect x₁₀ x₂₀ R := fun y₁ hy₁ ↦
    (mem_goursatQuadRect_iff _ _ _ _).mpr ⟨hy₁.1, hy₁.2.trans hx'.2.1, hx'.2.2.1, hx'.2.2.2⟩
  exact abs_integral_sub_le hx'.1
    ((rect_continuousOn_fst_int hR hG₁).comp (continuousOn_id.prodMk continuousOn_const) hm)
    ((rect_continuousOn_fst_int hR hG₂).comp (continuousOn_id.prodMk continuousOn_const) hm)
    ((rect_continuousOn_fst_int hR hH).comp (continuousOn_id.prodMk continuousOn_const) hm)
    fun y₁ hy₁ ↦ rect_fst_integral_sub_le hG₁ hG₂ hH hbd (hm y₁ hy₁)

private lemma bielecki_gronwall_zero {x₁₀ x₂₀ R A₁ A₂ A₃ : ℝ} (hR : 0 < R)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    {e : ℝ × ℝ → ℝ} (he_cont : ContinuousOn e (goursatQuadRect x₁₀ x₂₀ R))
    (hbound : ∀ x ∈ goursatQuadRect x₁₀ x₂₀ R,
      |e x| ≤ A₁ * (∫ y₂ in x₂₀..x.2, |e (x.1, y₂)|) +
        A₂ * (∫ y₁ in x₁₀..x.1, |e (y₁, x.2)|) +
        A₃ * (∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2, |e (y₁, y₂)|)) :
    ∀ x ∈ goursatQuadRect x₁₀ x₂₀ R, e x = 0 := by
  let M : ℝ := max 1 (6 * (A₁ + A₂ + A₃ + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_big : 6 * (A₁ + A₂ + A₃ + 1) ≤ M := le_max_right _ _
  have hA₁M : A₁ * M⁻¹ ≤ 1 / 6 := by rw [← div_eq_mul_inv, div_le_iff₀ hM]; linarith
  have hA₂M : A₂ * M⁻¹ ≤ 1 / 6 := by rw [← div_eq_mul_inv, div_le_iff₀ hM]; linarith
  have hA₃M : A₃ * (M⁻¹ * M⁻¹) ≤ 1 / 6 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.mpr hM.le)
      (inv_le_one_of_one_le₀ hM1)) hA₃).trans (by rw [← div_eq_mul_inv, div_le_iff₀ hM]; linarith)
  let w : ℝ × ℝ → ℝ := fun y ↦ |e y| * Real.exp (-M * ((y.1 - x₁₀) + (y.2 - x₂₀)))
  have hw_cont : ContinuousOn w (goursatQuadRect x₁₀ x₂₀ R) :=
    he_cont.abs.mul (Continuous.continuousOn (by fun_prop))
  have hne : (goursatQuadRect x₁₀ x₂₀ R).Nonempty :=
    ⟨(x₁₀, x₂₀), (mem_goursatQuadRect_iff _ _ _ _).mpr ⟨le_rfl, by linarith, le_rfl, by linarith⟩⟩
  obtain ⟨p, hp_mem, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hw_cont
  let C : ℝ := w p
  have hC_nn : 0 ≤ C := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hp' := (mem_goursatQuadRect_iff _ _ _ _).mp hp_mem
  have hE_cont : ContinuousOn (fun y : ℝ × ℝ ↦ C * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))))
      (goursatQuadRect x₁₀ x₂₀ R) := Continuous.continuousOn (by fun_prop)
  have hbd_E : ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R,
      |(|e y|) - (0 : ℝ)| ≤ C * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) := fun y hy ↦ by
    have hm := mul_le_mul_of_nonneg_right (hp_max hy)
      (Real.exp_pos (M * ((y.1 - x₁₀) + (y.2 - x₂₀)))).le
    dsimp only [w] at hm
    rw [mul_assoc, ← Real.exp_add] at hm
    simpa [C, w, sub_zero, abs_abs, neg_mul] using hm
  have hI1 : (∫ y₂ in x₂₀..p.2, |e (p.1, y₂)|) ≤
      C * M⁻¹ * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀))) := by
    have hbd := rect_fst_integral_sub_le he_cont.abs continuousOn_const hE_cont hbd_E hp_mem
    simp only [intervalIntegral.integral_zero, sub_zero, intervalIntegral.integral_const_mul] at hbd
    refine (le_abs_self _).trans (hbd.trans ?_)
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (exp_integral_bound_snd (x₁₀ := x₁₀) (x₁ := p.1) hM hp'.2.2.1)
        hC_nn
  have hI2 : (∫ y₁ in x₁₀..p.1, |e (y₁, p.2)|) ≤
      C * M⁻¹ * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀))) := by
    have hbd := rect_snd_integral_sub_le he_cont.abs continuousOn_const hE_cont hbd_E hp_mem
    simp only [intervalIntegral.integral_zero, sub_zero, intervalIntegral.integral_const_mul] at hbd
    refine (le_abs_self _).trans (hbd.trans ?_)
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (exp_integral_bound_fst (x₂₀ := x₂₀) (x₂ := p.2) hM hp'.1) hC_nn
  have hI3 : (∫ y₁ in x₁₀..p.1, ∫ y₂ in x₂₀..p.2, |e (y₁, y₂)|) ≤
      C * (M⁻¹ * M⁻¹) * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀))) := by
    have hbd := abs_doubleIntegral_sub_le hR he_cont.abs continuousOn_const hE_cont hbd_E hp_mem
    simp only [intervalIntegral.integral_zero, sub_zero, intervalIntegral.integral_const_mul] at hbd
    refine (le_abs_self _).trans (hbd.trans ?_)
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (exp_integral_bound_rect hM hp'.1 hp'.2.2.1) hC_nn
  have hcomb : |e p| ≤ (1 / 2) * C * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀))) := by
    have hmul : A₁ * (C * M⁻¹ * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))) +
        A₂ * (C * M⁻¹ * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))) +
        A₃ * (C * (M⁻¹ * M⁻¹) * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))) ≤
        (1 / 2) * C * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀))) := by
      have hsum : A₁ * M⁻¹ + A₂ * M⁻¹ + A₃ * (M⁻¹ * M⁻¹) ≤ 1 / 2 := by linarith
      have hmul_le := mul_le_mul_of_nonneg_right hsum
        (mul_nonneg hC_nn (Real.exp_pos (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))).le)
      calc A₁ * (C * M⁻¹ * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))) +
            A₂ * (C * M⁻¹ * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))) +
            A₃ * (C * (M⁻¹ * M⁻¹) * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀))))
          = (A₁ * M⁻¹ + A₂ * M⁻¹ + A₃ * (M⁻¹ * M⁻¹)) *
              (C * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))) := by ring
        _ ≤ (1 / 2) * (C * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀)))) := hmul_le
        _ = (1 / 2) * C * Real.exp (M * ((p.1 - x₁₀) + (p.2 - x₂₀))) := by ring
    exact (hbound p hp_mem).trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hI1 hA₁)
      (mul_le_mul_of_nonneg_left hI2 hA₂)) (mul_le_mul_of_nonneg_left hI3 hA₃)).trans hmul)
  have hC_half : C ≤ (1 / 2) * C := by
    have hm := mul_le_mul_of_nonneg_right hcomb
      (Real.exp_pos (-M * ((p.1 - x₁₀) + (p.2 - x₂₀)))).le
    rw [mul_assoc ((1 / 2 : ℝ) * C), ← Real.exp_add] at hm
    simpa [C, w, neg_mul] using hm
  have hC_zero : C = 0 := by linarith
  intro x hx
  exact abs_eq_zero.mp ((mul_eq_zero.mp (le_antisymm ((hp_max hx).trans hC_zero.le)
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))).resolve_right (Real.exp_pos _).ne')

end BieleckiContraction

/-! ### Existence and uniqueness for Eq. (5.10) and classical solutions of Eq. (5.9) -/

section ExistenceAndUniqueness

private def goursatRhs (a b c f u p₁ p₂ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  f y - a y * p₁ y - b y * p₂ y - c y * u y

private def IsGoursatRectTriple (a b c f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x₁₀ x₂₀ R : ℝ)
    (u p₁ p₂ : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u (goursatQuadRect x₁₀ x₂₀ R) ∧
    ContinuousOn p₁ (goursatQuadRect x₁₀ x₂₀ R) ∧
    ContinuousOn p₂ (goursatQuadRect x₁₀ x₂₀ R) ∧
    ∀ x ∈ goursatQuadRect x₁₀ x₂₀ R,
      u x = φ x.2 + ψ x.1 - ψ x₁₀ +
        ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2, goursatRhs a b c f u p₁ p₂ (y₁, y₂) ∧
      p₁ x = derivWithin ψ (Ici x₁₀) x.1 +
        ∫ y₂ in x₂₀..x.2, goursatRhs a b c f u p₁ p₂ (x.1, y₂) ∧
      p₂ x = derivWithin φ (Ici x₂₀) x.2 +
        ∫ y₁ in x₁₀..x.1, goursatRhs a b c f u p₁ p₂ (y₁, x.2)

private lemma rect_coeff_bound {a b c : ℝ × ℝ → ℝ} {x₁₀ x₂₀ R : ℝ}
    (ha : ContinuousOn a (goursatQuadRect x₁₀ x₂₀ R))
    (hb : ContinuousOn b (goursatQuadRect x₁₀ x₂₀ R))
    (hc : ContinuousOn c (goursatQuadRect x₁₀ x₂₀ R)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R, |a y| + |b y| + |c y| ≤ K := by
  obtain ⟨K, hK, hbd⟩ := rect_abs_bound ((ha.abs.add hb.abs).add hc.abs)
  exact ⟨K, hK, fun y hy ↦ by
    simpa [abs_of_nonneg (by positivity : 0 ≤ |a y| + |b y| + |c y|)] using hbd y hy⟩

private lemma goursatRect_triple_unique {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ R : ℝ}
    (hR : 0 < R) (ha : ContinuousOn a (goursatQuadRect x₁₀ x₂₀ R))
    (hb : ContinuousOn b (goursatQuadRect x₁₀ x₂₀ R))
    (hc : ContinuousOn c (goursatQuadRect x₁₀ x₂₀ R))
    (hf : ContinuousOn f (goursatQuadRect x₁₀ x₂₀ R))
    {u₁ p₁₁ p₁₂ u₂ p₂₁ p₂₂ : ℝ × ℝ → ℝ}
    (h1 : IsGoursatRectTriple a b c f φ ψ x₁₀ x₂₀ R u₁ p₁₁ p₁₂)
    (h2 : IsGoursatRectTriple a b c f φ ψ x₁₀ x₂₀ R u₂ p₂₁ p₂₂) :
    ∀ x ∈ goursatQuadRect x₁₀ x₂₀ R, u₁ x = u₂ x ∧ p₁₁ x = p₂₁ x ∧ p₁₂ x = p₂₂ x := by
  rcases h1 with ⟨hu₁, hp₁₁, hp₁₂, heq₁⟩; rcases h2 with ⟨hu₂, hp₂₁, hp₂₂, heq₂⟩
  obtain ⟨K, hK, hbd⟩ := rect_coeff_bound ha hb hc
  let W₁ := goursatRhs a b c f u₁ p₁₁ p₁₂; let W₂ := goursatRhs a b c f u₂ p₂₁ p₂₂
  let e : ℝ × ℝ → ℝ := fun y ↦ |u₁ y - u₂ y| + |p₁₁ y - p₂₁ y| + |p₁₂ y - p₂₂ y|
  have hW₁_cont : ContinuousOn W₁ (goursatQuadRect x₁₀ x₂₀ R) :=
    ((hf.sub (ha.mul hp₁₁)).sub (hb.mul hp₁₂)).sub (hc.mul hu₁)
  have hW₂_cont : ContinuousOn W₂ (goursatQuadRect x₁₀ x₂₀ R) :=
    ((hf.sub (ha.mul hp₂₁)).sub (hb.mul hp₂₂)).sub (hc.mul hu₂)
  have he_cont : ContinuousOn e (goursatQuadRect x₁₀ x₂₀ R) :=
    ((hu₁.sub hu₂).abs.add (hp₁₁.sub hp₂₁).abs).add (hp₁₂.sub hp₂₂).abs
  have hW_diff : ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R, |W₁ y - W₂ y| ≤ K * e y := fun y hy ↦ by
    have h1e : |p₁₁ y - p₂₁ y| ≤ e y := by
      dsimp only [e]; linarith [abs_nonneg (u₁ y - u₂ y), abs_nonneg (p₁₂ y - p₂₂ y)]
    have h2e : |p₁₂ y - p₂₂ y| ≤ e y := by
      dsimp only [e]; linarith [abs_nonneg (u₁ y - u₂ y), abs_nonneg (p₁₁ y - p₂₁ y)]
    have h3e : |u₁ y - u₂ y| ≤ e y := by
      dsimp only [e]; linarith [abs_nonneg (p₁₁ y - p₂₁ y), abs_nonneg (p₁₂ y - p₂₂ y)]
    have htri : |W₁ y - W₂ y| ≤
        |a y| * |p₁₁ y - p₂₁ y| + |b y| * |p₁₂ y - p₂₂ y| + |c y| * |u₁ y - u₂ y| := by
      rw [show W₁ y - W₂ y = -(a y * (p₁₁ y - p₂₁ y) + b y * (p₁₂ y - p₂₂ y) +
          c y * (u₁ y - u₂ y)) from by dsimp only [W₁, W₂, goursatRhs]; ring, abs_neg]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
      simp [abs_mul]
    have hsum : |a y| * |p₁₁ y - p₂₁ y| + |b y| * |p₁₂ y - p₂₂ y| + |c y| * |u₁ y - u₂ y| ≤
        (|a y| + |b y| + |c y|) * e y :=
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1e (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2e (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left h3e (abs_nonneg _))).trans_eq (by ring)
    exact htri.trans (hsum.trans (mul_le_mul_of_nonneg_right (hbd y hy)
      (by dsimp only [e]; positivity)))
  have hgron : ∀ x ∈ goursatQuadRect x₁₀ x₂₀ R, e x = 0 := by
    refine bielecki_gronwall_zero hR hK hK hK he_cont fun x hx ↦ ?_
    have hKe : ContinuousOn (fun y ↦ K * e y) (goursatQuadRect x₁₀ x₂₀ R) :=
      continuousOn_const.mul he_cont
    have he_nn : ∀ y, |e y| = e y := fun y ↦ abs_of_nonneg (by dsimp only [e]; positivity)
    have hdu : |u₁ x - u₂ x| ≤ K * (∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2, |e (y₁, y₂)|) := by
      rw [(heq₁ x hx).1, (heq₂ x hx).1, add_sub_add_left_eq_sub]
      simpa [he_nn, intervalIntegral.integral_const_mul] using
        abs_doubleIntegral_sub_le hR hW₁_cont hW₂_cont hKe hW_diff hx
    have hdp1 : |p₁₁ x - p₂₁ x| ≤ K * (∫ y₂ in x₂₀..x.2, |e (x.1, y₂)|) := by
      rw [(heq₁ x hx).2.1, (heq₂ x hx).2.1, add_sub_add_left_eq_sub]
      simpa [he_nn, intervalIntegral.integral_const_mul] using
        rect_fst_integral_sub_le hW₁_cont hW₂_cont hKe hW_diff hx
    have hdp2 : |p₁₂ x - p₂₂ x| ≤ K * (∫ y₁ in x₁₀..x.1, |e (y₁, x.2)|) := by
      rw [(heq₁ x hx).2.2, (heq₂ x hx).2.2, add_sub_add_left_eq_sub]
      simpa [he_nn, intervalIntegral.integral_const_mul] using
        rect_snd_integral_sub_le hW₁_cont hW₂_cont hKe hW_diff hx
    rw [he_nn x]; dsimp only [e]; linarith
  intro x hx
  have hex : |u₁ x - u₂ x| + |p₁₁ x - p₂₁ x| + |p₁₂ x - p₂₂ x| = 0 := hgron x hx
  have hnn₁ := abs_nonneg (u₁ x - u₂ x)
  have hnn₂ := abs_nonneg (p₁₁ x - p₂₁ x)
  have hnn₃ := abs_nonneg (p₁₂ x - p₂₂ x)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith))⟩

private lemma exists_goursatRect_triple {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ R : ℝ}
    (hR : 0 < R) (ha : ContinuousOn a (goursatQuadRect x₁₀ x₂₀ R))
    (hb : ContinuousOn b (goursatQuadRect x₁₀ x₂₀ R))
    (hc : ContinuousOn c (goursatQuadRect x₁₀ x₂₀ R))
    (hf : ContinuousOn f (goursatQuadRect x₁₀ x₂₀ R))
    (hφ : ContDiffOn ℝ 1 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici x₁₀)) :
    ∃ u p₁ p₂ : ℝ × ℝ → ℝ,
      IsGoursatRectTriple a b c f φ ψ x₁₀ x₂₀ R u p₁ p₂ ∧
      ContDiffOn ℝ 1 u (goursatQuadRect x₁₀ x₂₀ R) ∧
      ∀ x ∈ goursatQuadRect x₁₀ x₂₀ R,
        fderivWithin ℝ u (goursatQuadRect x₁₀ x₂₀ R) x =
          p₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  obtain ⟨K, hK, hbd⟩ := rect_coeff_bound ha hb hc
  let M : ℝ := max 1 (2 * (K + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hKM : K * M⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hM]; linarith [le_max_right (1 : ℝ) (2 * (K + 1))]
  have hKM2 : K * (M⁻¹ * M⁻¹) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.mpr hM.le)
      (inv_le_one_of_one_le₀ hM1)) hK).trans hKM
  let pr := projRect x₁₀ x₂₀ R hR.le
  let X := C(RectCarrier x₁₀ x₂₀ R, ℝ × ℝ × ℝ)
  let lift : X → ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun v y ↦ Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) • v (pr y)
  let W : X → ℝ × ℝ → ℝ := fun v ↦
    goursatRhs a b c f (fun y ↦ (lift v y).1) (fun y ↦ (lift v y).2.1) (fun y ↦ (lift v y).2.2)
  have hlift_cont : ∀ v : X, Continuous (lift v) := fun v ↦
    (continuous_exp.comp (by fun_prop)).smul
      (v.continuous.comp (continuous_projRect x₁₀ x₂₀ R hR.le))
  have hW_cont : ∀ v : X, ContinuousOn (W v) (goursatQuadRect x₁₀ x₂₀ R) := fun v ↦
    ((hf.sub (ha.mul (hlift_cont v).continuousOn.snd.fst)).sub
      (hb.mul (hlift_cont v).continuousOn.snd.snd)).sub (hc.mul (hlift_cont v).continuousOn.fst)
  let Φ : X → X := fun v ↦
    ⟨fun z ↦ Real.exp (-M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀))) •
      (φ z.2.1 + ψ z.1.1 - ψ x₁₀ +
        ∫ y₁ in x₁₀..z.1.1, ∫ y₂ in x₂₀..z.2.1, W v (y₁, y₂),
       derivWithin ψ (Ici x₁₀) z.1.1 + ∫ y₂ in x₂₀..z.2.1, W v (z.1.1, y₂),
       derivWithin φ (Ici x₂₀) z.2.1 + ∫ y₁ in x₁₀..z.1.1, W v (y₁, z.2.1)), by
      have hι : Continuous (fun z : RectCarrier x₁₀ x₂₀ R ↦ (z.1.1, z.2.1)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)
      have h1 := (((hφ.continuousOn.comp continuousOn_snd fun _ hp ↦
          ((mem_goursatQuad_iff _ _ _).mp (goursatQuadRect_subset_goursatQuad _ _ _ hp)).2).add
        (hψ.continuousOn.comp continuousOn_fst fun _ hp ↦
          ((mem_goursatQuad_iff _ _ _).mp (goursatQuadRect_subset_goursatQuad _ _ _ hp)).1)).sub
        (continuousOn_const (c := ψ x₁₀))).add (rect_continuousOn_double_int hR (hW_cont v))
      have h2 := ((continuousOn_derivWithin_Ici hψ).comp continuousOn_fst fun _ hp ↦
        ((mem_goursatQuad_iff _ _ _).mp (goursatQuadRect_subset_goursatQuad _ _ _ hp)).1).add
        (rect_continuousOn_fst_int hR (hW_cont v))
      have h3 := ((continuousOn_derivWithin_Ici hφ).comp continuousOn_snd fun _ hp ↦
        ((mem_goursatQuad_iff _ _ _).mp (goursatQuadRect_subset_goursatQuad _ _ _ hp)).2).add
        (rect_continuousOn_snd_int hR (hW_cont v))
      exact (Continuous.comp continuous_exp (by fun_prop)).smul
        ((h1.comp_continuous hι rectCarrier_mem).prodMk
          ((h2.comp_continuous hι rectCarrier_mem).prodMk
            (h3.comp_continuous hι rectCarrier_mem)))⟩
  have hΦ_apply : ∀ v z, Φ v z = Real.exp (-M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀))) •
      (φ z.2.1 + ψ z.1.1 - ψ x₁₀ +
        ∫ y₁ in x₁₀..z.1.1, ∫ y₂ in x₂₀..z.2.1, W v (y₁, y₂),
       derivWithin ψ (Ici x₁₀) z.1.1 + ∫ y₂ in x₂₀..z.2.1, W v (z.1.1, y₂),
       derivWithin φ (Ici x₂₀) z.2.1 + ∫ y₁ in x₁₀..z.1.1, W v (y₁, z.2.1)) := fun _ _ ↦ rfl
  have hLip : LipschitzWith (1 / 2 : NNReal) Φ := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le (Φ v₁ - Φ v₂) (by positivity)).mpr fun z ↦ ?_
    have hz_mem := rectCarrier_mem z
    have hz' := (mem_goursatQuadRect_iff _ _ _ _).mp hz_mem
    have hW_bd : ∀ y ∈ goursatQuadRect x₁₀ x₂₀ R,
        |W v₁ y - W v₂ y| ≤ K * ‖v₁ - v₂‖ * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) := by
      intro y hy
      have hln : ‖lift v₁ y - lift v₂ y‖ ≤
          ‖v₁ - v₂‖ * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) := by
        rw [show lift v₁ y - lift v₂ y =
            Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) • (v₁ (pr y) - v₂ (pr y)) from
            (smul_sub _ _ _).symm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (v₁ - v₂) (pr y))
          (Real.exp_pos _).le
      have h1 : |(lift v₁ y).1 - (lift v₂ y).1| ≤
          ‖v₁ - v₂‖ * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (lift v₁ y - lift v₂ y)).trans hln
      have h2 : |(lift v₁ y).2.1 - (lift v₂ y).2.1| ≤
          ‖v₁ - v₂‖ * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) := by
        simpa [Real.norm_eq_abs] using
          ((norm_fst_le _).trans (norm_snd_le (lift v₁ y - lift v₂ y))).trans hln
      have h3 : |(lift v₁ y).2.2 - (lift v₂ y).2.2| ≤
          ‖v₁ - v₂‖ * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))) := by
        simpa [Real.norm_eq_abs] using
          ((norm_snd_le _).trans (norm_snd_le (lift v₁ y - lift v₂ y))).trans hln
      have htri : |W v₁ y - W v₂ y| ≤
          |a y| * |(lift v₁ y).2.1 - (lift v₂ y).2.1| +
            |b y| * |(lift v₁ y).2.2 - (lift v₂ y).2.2| +
            |c y| * |(lift v₁ y).1 - (lift v₂ y).1| := by
        rw [show W v₁ y - W v₂ y = -(a y * ((lift v₁ y).2.1 - (lift v₂ y).2.1) +
            b y * ((lift v₁ y).2.2 - (lift v₂ y).2.2) +
            c y * ((lift v₁ y).1 - (lift v₂ y).1)) from by dsimp only [W, goursatRhs]; ring,
          abs_neg]
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
        simp [abs_mul]
      have hsum : |a y| * |(lift v₁ y).2.1 - (lift v₂ y).2.1| +
            |b y| * |(lift v₁ y).2.2 - (lift v₂ y).2.2| +
            |c y| * |(lift v₁ y).1 - (lift v₂ y).1| ≤
          (|a y| + |b y| + |c y|) * (‖v₁ - v₂‖ * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀)))) :=
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))).trans_eq (by ring)
      exact htri.trans (hsum.trans ((mul_le_mul_of_nonneg_right (hbd y hy)
        (by positivity)).trans_eq (by ring)))
    have hmaj_cont : ContinuousOn
        (fun y : ℝ × ℝ ↦ K * ‖v₁ - v₂‖ * Real.exp (M * ((y.1 - x₁₀) + (y.2 - x₂₀))))
        (goursatQuadRect x₁₀ x₂₀ R) := Continuous.continuousOn (by fun_prop)
    have hstep : ∀ {r t : ℝ}, r ≤ 1 / 2 → t ≤ r * (‖v₁ - v₂‖ *
        Real.exp (M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀)))) →
        t ≤ (1 / 2) * ‖v₁ - v₂‖ * Real.exp (M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀))) :=
      fun hr ht ↦ ht.trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring))
    have hD1 : |(∫ y₁ in x₁₀..z.1.1, ∫ y₂ in x₂₀..z.2.1, W v₁ (y₁, y₂)) -
          ∫ y₁ in x₁₀..z.1.1, ∫ y₂ in x₂₀..z.2.1, W v₂ (y₁, y₂)| ≤
        (1 / 2) * ‖v₁ - v₂‖ * Real.exp (M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀))) := by
      have hbi := abs_doubleIntegral_sub_le hR (hW_cont v₁) (hW_cont v₂) hmaj_cont hW_bd hz_mem
      simp_rw [intervalIntegral.integral_const_mul] at hbi
      exact hstep hKM2 (hbi.trans ((mul_le_mul_of_nonneg_left
        (exp_integral_bound_rect hM hz'.1 hz'.2.2.1) (by positivity)).trans_eq (by ring)))
    have hD2 : |(∫ y₂ in x₂₀..z.2.1, W v₁ (z.1.1, y₂)) -
          ∫ y₂ in x₂₀..z.2.1, W v₂ (z.1.1, y₂)| ≤
        (1 / 2) * ‖v₁ - v₂‖ * Real.exp (M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀))) := by
      have hbi := rect_fst_integral_sub_le (hW_cont v₁) (hW_cont v₂) hmaj_cont hW_bd hz_mem
      rw [intervalIntegral.integral_const_mul] at hbi
      exact hstep hKM (hbi.trans ((mul_le_mul_of_nonneg_left
        (exp_integral_bound_snd (x₁₀ := x₁₀) (x₁ := z.1.1) hM hz'.2.2.1)
        (by positivity)).trans_eq (by ring)))
    have hD3 : |(∫ y₁ in x₁₀..z.1.1, W v₁ (y₁, z.2.1)) -
          ∫ y₁ in x₁₀..z.1.1, W v₂ (y₁, z.2.1)| ≤
        (1 / 2) * ‖v₁ - v₂‖ * Real.exp (M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀))) := by
      have hbi := rect_snd_integral_sub_le (hW_cont v₁) (hW_cont v₂) hmaj_cont hW_bd hz_mem
      rw [intervalIntegral.integral_const_mul] at hbi
      exact hstep hKM (hbi.trans ((mul_le_mul_of_nonneg_left
        (exp_integral_bound_fst (x₂₀ := x₂₀) (x₂ := z.2.1) hM hz'.1)
        (by positivity)).trans_eq (by ring)))
    have heq_sub : Φ v₁ z - Φ v₂ z = Real.exp (-M * ((z.1.1 - x₁₀) + (z.2.1 - x₂₀))) •
        ((∫ y₁ in x₁₀..z.1.1, ∫ y₂ in x₂₀..z.2.1, W v₁ (y₁, y₂)) -
          ∫ y₁ in x₁₀..z.1.1, ∫ y₂ in x₂₀..z.2.1, W v₂ (y₁, y₂),
         (∫ y₂ in x₂₀..z.2.1, W v₁ (z.1.1, y₂)) - ∫ y₂ in x₂₀..z.2.1, W v₂ (z.1.1, y₂),
         (∫ y₁ in x₁₀..z.1.1, W v₁ (y₁, z.2.1)) - ∫ y₁ in x₁₀..z.1.1, W v₂ (y₁, z.2.1)) := by
      rw [hΦ_apply, hΦ_apply, ← smul_sub]; congr 1; ext <;> simp
    rw [ContinuousMap.sub_apply, heq_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Prod.norm_mk, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (max_le hD1 (max_le hD2 hD3))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp (-M * _)), mul_assoc, ← Real.exp_add]
    norm_num [neg_mul]
  have hContr : ContractingWith (1 / 2 : NNReal) Φ := ⟨by norm_num, hLip⟩
  obtain ⟨v, hv_fp, _⟩ := hContr.exists_fixedPoint (0 : X) (edist_ne_top _ _)
  let u : ℝ × ℝ → ℝ := fun y ↦ (lift v y).1
  let p₁ : ℝ × ℝ → ℝ := fun y ↦ (lift v y).2.1
  let p₂ : ℝ × ℝ → ℝ := fun y ↦ (lift v y).2.2
  have htriple : IsGoursatRectTriple a b c f φ ψ x₁₀ x₂₀ R u p₁ p₂ := by
    refine ⟨(hlift_cont v).continuousOn.fst, (hlift_cont v).continuousOn.snd.fst,
      (hlift_cont v).continuousOn.snd.snd, fun x hx ↦ ?_⟩
    have hv_at : Φ v (pr x) = v (pr x) := DFunLike.congr_fun hv_fp (pr x)
    have hpr_eq := projRect_val_of_mem hR.le hx
    have hpr1 : (pr x).1.1 = x.1 := congr_arg Prod.fst hpr_eq
    have hpr2 : (pr x).2.1 = x.2 := congr_arg Prod.snd hpr_eq
    dsimp only [u, p₁, p₂, lift]; rw [← hv_at, hΦ_apply, hpr1, hpr2, smul_smul, ← Real.exp_add]
    simp [neg_mul, W, lift]
  have hfd : ∀ x ∈ goursatQuadRect x₁₀ x₂₀ R, HasFDerivWithinAt u
      (p₁ x • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ x • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (goursatQuadRect x₁₀ x₂₀ R) x := fun x hx ↦ by
    have hrhs := hasFDerivWithinAt_goursatRhs_rect hR hφ hψ (hW_cont v) hx
    rw [(htriple.2.2.2 x hx).2.1, (htriple.2.2.2 x hx).2.2]
    exact hrhs.congr (fun y hy ↦ (htriple.2.2.2 y hy).1) (htriple.2.2.2 x hx).1
  have huniq : UniqueDiffOn ℝ (goursatQuadRect x₁₀ x₂₀ R) := uniqueDiffOn_goursatQuadRect hR
  have hu_c1 : ContDiffOn ℝ 1 u (goursatQuadRect x₁₀ x₂₀ R) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin huniq]
    refine ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    rw [WithTop.coe_zero, contDiffOn_zero]
    exact ((htriple.2.1.smul continuousOn_const).add (htriple.2.2.1.smul continuousOn_const)).congr
      fun p hp ↦ (hfd p hp).fderivWithin (huniq p hp)
  exact ⟨u, p₁, p₂, htriple, hu_c1, fun x hx ↦ (hfd x hx).fderivWithin (huniq x hx)⟩

/-- Uniqueness for `C¹` solutions of the integral equation (5.10) on `goursatQuad x₁₀ x₂₀`. -/
theorem goursatLinear_unique {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (goursatQuad x₁₀ x₂₀)) (hb : ContinuousOn b (goursatQuad x₁₀ x₂₀))
    (hc : ContinuousOn c (goursatQuad x₁₀ x₂₀)) (hf : ContinuousOn f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) (hu₁ : ContDiffOn ℝ 1 u₁ (goursatQuad x₁₀ x₂₀))
    (hu₂ : ContDiffOn ℝ 1 u₂ (goursatQuad x₁₀ x₂₀))
    (hint₁ : SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u₁)
    (hint₂ : SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u₂) :
    ∀ x ∈ goursatQuad x₁₀ x₂₀, u₁ x = u₂ x := by
  intro x hx
  have hx' := (mem_goursatQuad_iff _ _ _).mp hx
  let R : ℝ := max (x.1 - x₁₀) (x.2 - x₂₀) + 1
  have hR : 0 < R := by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀)]
  have hsub := goursatQuadRect_subset_goursatQuad x₁₀ x₂₀ R
  have hx_rect : x ∈ goursatQuadRect x₁₀ x₂₀ R := (mem_goursatQuadRect_iff _ _ _ _).mpr
    ⟨hx'.1, by linarith [le_max_left (x.1 - x₁₀) (x.2 - x₂₀)],
     hx'.2, by linarith [le_max_right (x.1 - x₁₀) (x.2 - x₂₀)]⟩
  have mk_triple : ∀ u, ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀) →
      SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u →
      IsGoursatRectTriple a b c f φ ψ x₁₀ x₂₀ R u
        (goursatDeriv₁ x₁₀ x₂₀ u) (goursatDeriv₂ x₁₀ x₂₀ u) := fun u hu hint ↦ by
    obtain ⟨hp1, hp2, _⟩ := goursatLinear_pde_of_intEq ha hb hc hf hφ hψ hcompat hu hint
    have hint_g := (satisfiesGoursatIntEq_iff_goursatDeriv a b c f φ ψ x₁₀ x₂₀ u).mp hint
    exact ⟨hu.continuousOn.mono hsub, (continuousOn_goursatDeriv₁ hu).mono hsub,
      (continuousOn_goursatDeriv₂ hu).mono hsub, fun y hy ↦
        ⟨hint_g y (hsub hy), hp1 y (hsub hy), hp2 y (hsub hy)⟩⟩
  exact (goursatRect_triple_unique hR (ha.mono hsub) (hb.mono hsub) (hc.mono hsub) (hf.mono hsub)
    (mk_triple u₁ hu₁ hint₁) (mk_triple u₂ hu₂ hint₂) x hx_rect).1

/-- Uniqueness for classical solutions (`IsGoursatClassicalSol`) of Eq. (5.9) on
`goursatQuad x₁₀ x₂₀`. -/
theorem goursatLinear_unique_pde {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (goursatQuad x₁₀ x₂₀)) (hb : ContinuousOn b (goursatQuad x₁₀ x₂₀))
    (hc : ContinuousOn c (goursatQuad x₁₀ x₂₀)) (hf : ContinuousOn f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) (hsol₁ : IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u₁)
    (hsol₂ : IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u₂) :
    ∀ x ∈ goursatQuad x₁₀ x₂₀, u₁ x = u₂ x :=
  goursatLinear_unique ha hb hc hf hφ hψ hcompat hsol₁.1 hsol₂.1
    (goursatLinear_representation ha hb hc hf (hψ.continuousOn x₁₀ le_rfl) hcompat hsol₁)
    (goursatLinear_representation ha hb hc hf (hψ.continuousOn x₁₀ le_rfl) hcompat hsol₂)

/-- **Global existence for the linear Goursat problem (Eqs. (5.9)–(5.10))**: under continuous
coefficients/forcing and `C¹` Goursat data with `φ x₂₀ = ψ x₁₀`, there exists a `C¹` solution
`u` on `goursatQuad x₁₀ x₂₀` satisfying Eq. (5.10), Eq. (5.9) (with continuous mixed partial slices
in both orders on `openGoursatQuad x₁₀ x₂₀`), and the characteristic boundary conditions. -/
theorem goursatLinear_exists_c1_solution {a b c f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    (ha : ContinuousOn a (goursatQuad x₁₀ x₂₀)) (hb : ContinuousOn b (goursatQuad x₁₀ x₂₀))
    (hc : ContinuousOn c (goursatQuad x₁₀ x₂₀)) (hf : ContinuousOn f (goursatQuad x₁₀ x₂₀))
    (hφ : ContDiffOn ℝ 1 φ (Ici x₂₀)) (hψ : ContDiffOn ℝ 1 ψ (Ici x₁₀))
    (hcompat : φ x₂₀ = ψ x₁₀) :
    ∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀) ∧ SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u ∧
      IsGoursatClassicalSol a b c f φ ψ x₁₀ x₂₀ u ∧
      (∀ x ∈ openGoursatQuad x₁₀ x₂₀,
        HasDerivAt (fun t ↦ partialX₂ u (t, x.2))
          (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.1) ∧
      (∀ x ∈ openGoursatQuad x₁₀ x₂₀,
        HasDerivAt (fun s ↦ partialX₁ u (x.1, s))
          (f x - a x * partialX₁ u x - b x * partialX₂ u x - c x * u x) x.2) ∧
      (∀ x₂, x₂₀ ≤ x₂ → u (x₁₀, x₂) = φ x₂) ∧ (∀ x₁, x₁₀ ≤ x₁ → u (x₁, x₂₀) = ψ x₁) := by
  choose uₙ p₁ₙ p₂ₙ hspec using fun n : ℕ ↦
    exists_goursatRect_triple (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (ha.mono (goursatQuadRect_subset_goursatQuad _ _ _))
      (hb.mono (goursatQuadRect_subset_goursatQuad _ _ _))
      (hc.mono (goursatQuadRect_subset_goursatQuad _ _ _))
      (hf.mono (goursatQuadRect_subset_goursatQuad _ _ _)) hφ hψ
  have hagree_le : ∀ {m n : ℕ}, m ≤ n → ∀ x ∈ goursatQuadRect x₁₀ x₂₀ ((m : ℝ) + 1),
      uₙ m x = uₙ n x ∧ p₁ₙ m x = p₁ₙ n x ∧ p₂ₙ m x = p₂ₙ n x := fun {m n} hmn x hxm ↦ by
    have hsub := goursatQuadRect_mono (x₁₀ := x₁₀) (x₂₀ := x₂₀)
      (R₁ := (m : ℝ) + 1) (R₂ := (n : ℝ) + 1) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    rcases (hspec n).1 with ⟨hun, hp1n, hp2n, heqn⟩
    have hsub_q := goursatQuadRect_subset_goursatQuad x₁₀ x₂₀ ((m : ℝ) + 1)
    exact goursatRect_triple_unique (by positivity) (ha.mono hsub_q) (hb.mono hsub_q)
      (hc.mono hsub_q) (hf.mono hsub_q) (hspec m).1
      ⟨hun.mono hsub, hp1n.mono hsub, hp2n.mono hsub, fun y hy ↦ heqn y (hsub hy)⟩ x hxm
  let idx : ℝ × ℝ → ℕ := fun x ↦ Nat.ceil (max 0 (max (x.1 - x₁₀) (x.2 - x₂₀))) + 1
  let u : ℝ × ℝ → ℝ := fun x ↦ uₙ (idx x) x
  have hx_mem_idx : ∀ {x : ℝ × ℝ}, x ∈ goursatQuad x₁₀ x₂₀ →
      x ∈ goursatQuadRect x₁₀ x₂₀ ((idx x : ℝ) + 1) ∧
      x.1 < x₁₀ + ((idx x : ℝ) + 1) ∧ x.2 < x₂₀ + ((idx x : ℝ) + 1) := fun {x} hx ↦ by
    have hx' := (mem_goursatQuad_iff _ _ _).mp hx
    have hceil := Nat.le_ceil (max 0 (max (x.1 - x₁₀) (x.2 - x₂₀)))
    have hidx : (idx x : ℝ) = (Nat.ceil (max 0 (max (x.1 - x₁₀) (x.2 - x₂₀))) : ℝ) + 1 := by
      push_cast [idx]; rfl
    have hlt1 : x.1 < x₁₀ + ((idx x : ℝ) + 1) := by
      linarith [le_max_right 0 (max (x.1 - x₁₀) (x.2 - x₂₀)), le_max_left (x.1 - x₁₀) (x.2 - x₂₀)]
    have hlt2 : x.2 < x₂₀ + ((idx x : ℝ) + 1) := by
      linarith [le_max_right 0 (max (x.1 - x₁₀) (x.2 - x₂₀)), le_max_right (x.1 - x₁₀) (x.2 - x₂₀)]
    exact ⟨(mem_goursatQuadRect_iff _ _ _ _).mpr ⟨hx'.1, hlt1.le, hx'.2, hlt2.le⟩, hlt1, hlt2⟩
  have hu_eq_on : ∀ n : ℕ, ∀ y ∈ goursatQuadRect x₁₀ x₂₀ ((n : ℝ) + 1), u y = uₙ n y :=
    fun n y hy ↦ by
      have hy_i := (hx_mem_idx (goursatQuadRect_subset_goursatQuad _ _ _ hy)).1
      rcases le_total (idx y) n with h | h
      · exact (hagree_le h y hy_i).1
      · exact (hagree_le h y hy).1.symm
  have hu_c1 : ContDiffOn ℝ 1 u (goursatQuad x₁₀ x₂₀) := fun x hx ↦ by
    obtain ⟨hx_rect, hlt1, hlt2⟩ := hx_mem_idx hx
    exact (((hspec (idx x)).2.1 x hx_rect).congr (fun y hy ↦ hu_eq_on (idx x) y hy)
      (hu_eq_on (idx x) x hx_rect)).mono_of_mem_nhdsWithin
      (goursatQuadRect_mem_nhdsWithin hlt1 hlt2)
  have hp_eq : ∀ n : ℕ, ∀ y ∈ goursatQuadRect x₁₀ x₂₀ ((n : ℝ) + 1),
      y.1 < x₁₀ + ((n : ℝ) + 1) → y.2 < x₂₀ + ((n : ℝ) + 1) →
      goursatDeriv₁ x₁₀ x₂₀ u y = p₁ₙ n y ∧ goursatDeriv₂ x₁₀ x₂₀ u y = p₂ₙ n y :=
    fun n y hy hlt1 hlt2 ↦ by
      have hnhds := goursatQuadRect_mem_nhdsWithin (R := (n : ℝ) + 1) hlt1 hlt2
      have hfd_n : HasFDerivWithinAt (uₙ n)
          (p₁ₙ n y • ContinuousLinearMap.fst ℝ ℝ ℝ + p₂ₙ n y • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (goursatQuadRect x₁₀ x₂₀ ((n : ℝ) + 1)) y := by
        rw [← (hspec n).2.2 y hy]
        exact ((hspec n).2.1.differentiableOn one_ne_zero y hy).hasFDerivWithinAt
      have hfd := ((hfd_n.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun z hz ↦ hu_eq_on n z hz) (hu_eq_on n y hy)).fderivWithin
        (uniqueDiffOn_goursatQuad x₁₀ x₂₀ y (goursatQuadRect_subset_goursatQuad _ _ _ hy))
      exact ⟨by rw [goursatDeriv₁_apply, hfd]; simp, by rw [goursatDeriv₂_apply, hfd]; simp⟩
  have hint : SatisfiesGoursatIntEq a b c f φ ψ x₁₀ x₂₀ u := by
    rw [satisfiesGoursatIntEq_iff_goursatDeriv]
    intro x hx
    obtain ⟨hx_rect, hlt1, hlt2⟩ := hx_mem_idx hx
    have hx' := (mem_goursatQuad_iff _ _ _).mp hx
    have hint_eq : (∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2,
          (f (y₁, y₂) - a (y₁, y₂) * goursatDeriv₁ x₁₀ x₂₀ u (y₁, y₂) -
            b (y₁, y₂) * goursatDeriv₂ x₁₀ x₂₀ u (y₁, y₂) - c (y₁, y₂) * u (y₁, y₂))) =
        ∫ y₁ in x₁₀..x.1, ∫ y₂ in x₂₀..x.2,
          goursatRhs a b c f (uₙ (idx x)) (p₁ₙ (idx x)) (p₂ₙ (idx x)) (y₁, y₂) := by
      refine intervalIntegral.integral_congr fun y₁ hy₁ ↦ intervalIntegral.integral_congr
        fun y₂ hy₂ ↦ ?_
      rw [uIcc_of_le hx'.1] at hy₁; rw [uIcc_of_le hx'.2] at hy₂
      have hy_rect : (y₁, y₂) ∈ goursatQuadRect x₁₀ x₂₀ ((idx x : ℝ) + 1) :=
        ⟨⟨hy₁.1, hy₁.2.trans hlt1.le⟩, ⟨hy₂.1, hy₂.2.trans hlt2.le⟩⟩
      have hp := hp_eq (idx x) (y₁, y₂) hy_rect (hy₁.2.trans_lt hlt1) (hy₂.2.trans_lt hlt2)
      simp only [goursatRhs, hu_eq_on (idx x) (y₁, y₂) hy_rect, hp.1, hp.2]
    change uₙ (idx x) x = _; rw [((hspec (idx x)).1.2.2.2 x hx_rect).1, hint_eq]
  obtain ⟨_, _, hbc1, hbc2, hpde1, hpde2⟩ :=
    goursatLinear_pde_of_intEq ha hb hc hf hφ hψ hcompat hu_c1 hint
  exact ⟨u, hu_c1, hint, (goursatLinear_classicalSol_iff_intEq ha hb hc hf hφ hψ hcompat hu_c1).mpr
    hint, hpde1, hpde2, hbc1, hbc2⟩

end ExistenceAndUniqueness

end Papers.arxiv_2204_09408

end
