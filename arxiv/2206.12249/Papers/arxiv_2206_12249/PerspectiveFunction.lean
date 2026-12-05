module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2206_12249.FunctionKBSpace

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Extended-Real Convex Functions, Recession Slopes, and Perspective Functions

This module formalizes extended-real convex functions on $[0, \infty)$, recession slopes
$\eta'(\infty) = \lim_{x \to +\infty} \eta(x) / x$, perspective functions $\phi_\eta$,
universal Borel measurability, and canonical lifts to $L^0(\mu; \overline{\mathbb{R}})$ in
Lean with standard axioms for Étienne Bernard, *"Loskot-Rudnicki's inequality and General
Relative Entropy inequality for Cauchy problems preserving positivity"*, `arXiv:2206.12249v1`.

## Main declarations

- `Papers.arxiv_2206_12249.IsConvexERealOnIciZero`,
  `Papers.arxiv_2206_12249.IsConvexERealOnIciZero.of_bddBelow`,
  `Papers.arxiv_2206_12249.ConvexOn.isConvexERealOnIciZero`,
  `Papers.arxiv_2206_12249.IsConvexERealOnIciZero.exists_affine_le`
- `Papers.arxiv_2206_12249.recessionSlope`, `Papers.arxiv_2206_12249.recessionSlopeReal`,
  `Papers.arxiv_2206_12249.tendsto_div_recessionSlope`,
  `Papers.arxiv_2206_12249.tendsto_div_recessionSlopeReal`,
  `Papers.arxiv_2206_12249.recessionSlopeReal_eq_iSup`
- `Papers.arxiv_2206_12249.perspectivePhiEReal`, `Papers.arxiv_2206_12249.perspectivePhi`,
  `Papers.arxiv_2206_12249.aePerspectivePhiEReal`, `Papers.arxiv_2206_12249.aePerspectivePhi`,
  `Papers.arxiv_2206_12249.coeFn_aePerspectivePhiEReal_eq_mul_div`,
  `Papers.arxiv_2206_12249.coeFn_aePerspectivePhi_eq_mul_div`,
  `Papers.arxiv_2206_12249.toReal_coeFn_aePerspectivePhi_eq_mul_div`

## Source correspondence

- `GREArXiv.tex`, Section 2 (`\label{reformulation}`, lines
  164–173): `IsConvexERealOnIciZero`, `recessionSlope`, `recessionSlopeReal`,
  `perspectivePhiEReal`, `perspectivePhi`, `aePerspectivePhiEReal`, `aePerspectivePhi`.
-/

public noncomputable section

namespace Papers.arxiv_2206_12249

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Extended-Real Convex Functions, Recession Slopes, and Perspective Functions -/

section ConvexAndPerspective

/-- Extended-real convexity on `[0, ∞)` into `(-∞, +∞]`: `η x ≠ ⊥` for all `x ≥ 0` and
`η (a * x + b * y) ≤ a * η x + b * η y` for all `x, y ≥ 0` and convex weights `a, b ≥ 0` with
`a + b = 1`. -/
@[expose] def IsConvexERealOnIciZero (η : ℝ → EReal) : Prop :=
  (∀ x : ℝ, 0 ≤ x → η x ≠ ⊥) ∧
    ∀ ⦃x y a b : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      η (a * x + b * y) ≤ (a : EReal) * η x + (b : EReal) * η y

/-- Defining identity for `IsConvexERealOnIciZero`. -/
theorem isConvexERealOnIciZero_def (η : ℝ → EReal) :
    IsConvexERealOnIciZero η =
      ((∀ x : ℝ, 0 ≤ x → η x ≠ ⊥) ∧
        ∀ ⦃x y a b : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
          η (a * x + b * y) ≤ (a : EReal) * η x + (b : EReal) * η y) := rfl

/-- Defining equivalence for `IsConvexERealOnIciZero`. -/
@[simp, grind =] theorem isConvexERealOnIciZero_iff (η : ℝ → EReal) :
    IsConvexERealOnIciZero η ↔
      (∀ x : ℝ, 0 ≤ x → η x ≠ ⊥) ∧
        ∀ ⦃x y a b : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
          η (a * x + b * y) ≤ (a : EReal) * η x + (b : EReal) * η y := Iff.rfl

/-- An extended-real convex function on `[0, ∞)` never takes the value `⊥` on `[0, ∞)`. -/
theorem IsConvexERealOnIciZero.ne_bot {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {x : ℝ} (hx : 0 ≤ x) : η x ≠ ⊥ := hη.1 x hx

/-- An extended-real function `η : ℝ → EReal` bounded below by a real constant on `[0, ∞)` and
satisfying the convexity inequality on `[0, ∞)` belongs to `IsConvexERealOnIciZero`. -/
theorem IsConvexERealOnIciZero.of_bddBelow {η : ℝ → EReal} {C : ℝ}
    (hbdd : ∀ s : ℝ, 0 ≤ s → (C : EReal) ≤ η s)
    (hconv : ∀ ⦃x y a b : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      η (a * x + b * y) ≤ (a : EReal) * η x + (b : EReal) * η y) :
    IsConvexERealOnIciZero η :=
  ⟨fun x hx hbot ↦ EReal.coe_ne_bot C (le_bot_iff.mp ((hbdd x hx).trans_eq hbot)), hconv⟩

/-- Every real convex function `η : ℝ → ℝ` on `Set.Ici 0` embeds as an `IsConvexERealOnIciZero`
extended-real convex function. -/
theorem ConvexOn.isConvexERealOnIciZero {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η) :
    IsConvexERealOnIciZero (fun x ↦ (η x : EReal)) := by
  refine ⟨fun x _ ↦ EReal.coe_ne_bot (η x), fun {x y a b} hx hy ha hb hab ↦ ?_⟩
  have hreal : η (a * x + b * y) ≤ a * η x + b * η y := by
    simpa only [smul_eq_mul] using hη.2 hx hy ha hb hab
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal

/-- Nonnegativity in a Köthe function space implies almost-everywhere nonnegativity of its
canonical `AEEqFun` representative. -/
theorem ae_nonneg_toAEEqFun {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [KoetheFunctionSpace μ E] {f : E} (hf : 0 ≤ f) :
    ∀ᵐ ω ∂μ, (0 : ℝ) ≤ KoetheFunctionSpace.toAEEqFun (μ := μ) f ω := by
  filter_upwards [(KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ)).mpr hf] with ω hω
  rwa [Pi.zero_apply] at hω

/-- Effective domain `{x ≥ 0 | η x ≠ ⊤}` of an extended-real function `η : ℝ → EReal` on
`[0, ∞)`. -/
@[expose] def effDom (η : ℝ → EReal) : Set ℝ := {x : ℝ | 0 ≤ x ∧ η x ≠ ⊤}
/-- Defining identity for `effDom`. -/
theorem effDom_def (η : ℝ → EReal) : effDom η = {x : ℝ | 0 ≤ x ∧ η x ≠ ⊤} := rfl
/-- Membership characterization for `effDom`. -/
@[simp] theorem mem_effDom_iff {η : ℝ → EReal} {x : ℝ} : x ∈ effDom η ↔ 0 ≤ x ∧ η x ≠ ⊤ := Iff.rfl

/-- The effective domain `effDom η` of an extended-real convex function on `[0, ∞)` is convex. -/
theorem convex_effDom {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) :
    Convex ℝ (effDom η) := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
  have hx_eq : η x = ((η x).toReal : EReal) := (EReal.coe_toReal hx.2 (hη.ne_bot hx.1)).symm
  have hy_eq : η y = ((η y).toReal : EReal) := (EReal.coe_toReal hy.2 (hη.ne_bot hy.1)).symm
  have hle := hη.2 hx.1 hy.1 ha hb hab
  rw [hx_eq, hy_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hle
  exact (hle.trans_lt (EReal.coe_lt_top _)).ne

/-- On `effDom η`, `x ↦ (η x).toReal` is a real convex function. -/
theorem convexOn_toReal_effDom {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) :
    ConvexOn ℝ (effDom η) (fun x ↦ (η x).toReal) := by
  refine ⟨convex_effDom hη, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hz : a * x + b * y ∈ effDom η := by
    simpa only [smul_eq_mul] using (convex_effDom hη) hx hy ha hb hab
  have hx_eq : η x = ((η x).toReal : EReal) := (EReal.coe_toReal hx.2 (hη.ne_bot hx.1)).symm
  have hy_eq : η y = ((η y).toReal : EReal) := (EReal.coe_toReal hy.2 (hη.ne_bot hy.1)).symm
  have hz_eq : η (a * x + b * y) = ((η (a * x + b * y)).toReal : EReal) :=
    (EReal.coe_toReal hz.2 (hη.ne_bot hz.1)).symm
  have hle := hη.2 hx.1 hy.1 ha hb hab
  rwa [hx_eq, hy_eq, hz_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle

/-- Supporting-line existence at any interior point of the effective domain of an extended-real
convex function on `[0, ∞)`. -/
theorem exists_supporting_line_of_mem_interior_effDom {η : ℝ → EReal}
    (hη : IsConvexERealOnIciZero η) {s₀ : ℝ} (hs₀ : s₀ ∈ interior (effDom η)) :
    ∃ m c : ℝ, m * s₀ + c = (η s₀).toReal ∧
      ∀ s : ℝ, 0 ≤ s → ((m * s + c : ℝ) : EReal) ≤ η s := by
  have hconv := convexOn_toReal_effDom hη
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hs₀)
  let xL : ℝ := s₀ - r / 2
  let xR : ℝ := s₀ + r / 2
  have hxL_mem : xL ∈ effDom η := interior_subset <| hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, show xL - s₀ = -(r / 2) by ring, abs_neg,
      abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos
  have hxR_mem : xR ∈ effDom η := interior_subset <| hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, show xR - s₀ = r / 2 by ring,
      abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos
  let S : Set ℝ := (fun x ↦ ((η s₀).toReal - (η x).toReal) / (s₀ - x)) ''
    {x : ℝ | x ∈ effDom η ∧ x < s₀}
  have hSne : S.Nonempty := ⟨_, xL, ⟨hxL_mem, by dsimp only [xL]; linarith⟩, rfl⟩
  have hSbdd : BddAbove S := ⟨((η xR).toReal - (η s₀).toReal) / (xR - s₀), by
    rintro _ ⟨x, ⟨hxD, hxs₀⟩, rfl⟩
    exact hconv.slope_mono_adjacent hxD hxR_mem hxs₀ (by dsimp only [xR]; linarith)⟩
  let m : ℝ := sSup S
  let c : ℝ := (η s₀).toReal - m * s₀
  refine ⟨m, c, by ring, fun s hs ↦ ?_⟩
  by_cases hsD : η s = ⊤
  · rw [hsD]; exact le_top
  have hs_mem : s ∈ effDom η := ⟨hs, hsD⟩
  rw [← EReal.coe_toReal hsD (hη.ne_bot hs), EReal.coe_le_coe_iff,
    show m * s + c = m * (s - s₀) + (η s₀).toReal by ring]
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · have hmul := mul_le_mul_of_nonneg_right (le_csSup hSbdd ⟨s, ⟨hs_mem, hlt⟩, rfl⟩)
      (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp
  · have hm_le : m ≤ ((η s).toReal - (η s₀).toReal) / (s - s₀) := csSup_le hSne <| by
      rintro _ ⟨x, ⟨hxD, hxs₀⟩, rfl⟩; exact hconv.slope_mono_adjacent hxD hs_mem hxs₀ hgt
    have hmul := mul_le_mul_of_nonneg_right hm_le (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

/-- Every extended-real convex function `η` on `[0, ∞)` admits a global real affine minorant
`s ↦ a * s + b` on `[0, ∞)`. -/
theorem IsConvexERealOnIciZero.exists_affine_le {η : ℝ → EReal}
    (hη : IsConvexERealOnIciZero η) :
    ∃ a b : ℝ, ∀ s : ℝ, 0 ≤ s → ((a * s + b : ℝ) : EReal) ≤ η s := by
  by_cases hne : (effDom η).Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    by_cases hsub : ∃ x₂ ∈ effDom η, x₂ ≠ x₁
    · obtain ⟨x₂, hx₂, hne₁₂⟩ := hsub
      let l : ℝ := min x₁ x₂
      let r : ℝ := max x₁ x₂
      have hl : l ∈ effDom η := by
        rcases min_choice x₁ x₂ with h | h <;> (dsimp only [l]; rwa [h])
      have hr : r ∈ effDom η := by
        rcases max_choice x₁ x₂ with h | h <;> (dsimp only [r]; rwa [h])
      have hlr : l < r := lt_of_le_of_ne min_le_max fun heq ↦ hne₁₂ <| by
        have h1 : x₁ ≤ r := le_max_left _ _; have h2 : l ≤ x₁ := min_le_left _ _
        have h3 : x₂ ≤ r := le_max_right _ _; have h4 : l ≤ x₂ := min_le_right _ _
        linarith
      let s₀ : ℝ := (l + r) / 2
      have hs₀_int : s₀ ∈ interior (effDom η) := mem_interior.mpr
        ⟨Set.Ioo l r, Set.Ioo_subset_Icc_self.trans ((convex_effDom hη).ordConnected.out hl hr),
          isOpen_Ioo, ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩⟩
      obtain ⟨m, c, _, hmc⟩ := exists_supporting_line_of_mem_interior_effDom hη hs₀_int
      exact ⟨m, c, hmc⟩
    · push Not at hsub
      refine ⟨0, (η x₁).toReal, fun s hs ↦ ?_⟩
      by_cases hsD : η s = ⊤
      · rw [hsD]; exact le_top
      have hs_eq : s = x₁ := hsub s ⟨hs, hsD⟩
      subst hs_eq; rw [zero_mul, zero_add, EReal.coe_toReal hx₁.2 (hη.ne_bot hx₁.1)]
  · refine ⟨0, 0, fun s hs ↦ ?_⟩
    have hs_top : η s = ⊤ := by by_contra hntop; exact hne ⟨s, hs, hntop⟩
    rw [hs_top]; exact le_top

/-- Recession slope $\eta'(\infty) = \lim_{x \to +\infty} \eta(x) / x$ in `EReal`. -/
@[expose] def recessionSlope (η : ℝ → EReal) : EReal :=
  limUnder atTop (fun x : ℝ ↦ η x / (x : EReal))

/-- Defining identity for `recessionSlope`. -/
theorem recessionSlope_def (η : ℝ → EReal) :
    recessionSlope η = limUnder atTop (fun x : ℝ ↦ η x / (x : EReal)) := rfl

/-- Recession slope $\eta'(\infty) = \lim_{x \to +\infty} \eta(x) / x$ in `EReal` for a real
function `η : ℝ → ℝ`. -/
@[expose] def recessionSlopeReal (η : ℝ → ℝ) : EReal :=
  recessionSlope (fun x ↦ (η x : EReal))

/-- Defining identity for `recessionSlopeReal`. -/
theorem recessionSlopeReal_def (η : ℝ → ℝ) :
    recessionSlopeReal η = recessionSlope (fun x ↦ (η x : EReal)) := rfl

private lemma tendsto_secant_iSup_of_convexOn_Ici {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ConvexOn ℝ (Set.Ici x₀) g) :
    Tendsto (fun x : ℝ ↦ (((g x - g x₀) / (x - x₀) : ℝ) : EReal)) atTop
      (𝓝 (⨆ z : Set.Ioi x₀, (((g z.1 - g x₀) / (z.1 - x₀) : ℝ) : EReal))) := by
  let q : ℝ → EReal := fun x ↦ (((g x - g x₀) / (x - x₀) : ℝ) : EReal)
  have hmono : ∀ ⦃x y : ℝ⦄, x₀ < x → x ≤ y → q x ≤ q y := fun x y hx hxy ↦
    EReal.coe_le_coe_iff.mpr <|
      hg.secant_mono le_rfl hx.le (hx.trans_le hxy).le hx.ne' (hx.trans_le hxy).ne' hxy
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [lt_iSup_iff] at hb; obtain ⟨⟨z, hz⟩, hbz⟩ := hb
    filter_upwards [eventually_ge_atTop z] with x hx; exact hbz.trans_le (hmono hz hx)
  · filter_upwards [eventually_gt_atTop x₀] with x hx
    exact (le_iSup (fun z : Set.Ioi x₀ ↦ q z.1) ⟨x, hx⟩).trans_lt hb

private lemma exists_ne_bot_and_tendsto_div {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) :
    ∃ L : EReal, L ≠ ⊥ ∧ Tendsto (fun x : ℝ ↦ η x / (x : EReal)) atTop (𝓝 L) := by
  by_cases hunb : ∀ M : ℝ, ∃ y ≥ M, 0 < y ∧ η y ≠ ⊤
  · obtain ⟨x₀, _, hx₀_pos, hx₀_top⟩ := hunb 1
    have hall : ∀ x ≥ x₀, η x ≠ ⊤ := fun x hx ↦ by
      obtain ⟨y, hyx, hy_pos, hy_top⟩ := hunb x
      exact ((convex_effDom hη).ordConnected.out ⟨hx₀_pos.le, hx₀_top⟩ ⟨hy_pos.le, hy_top⟩
        ⟨hx, hyx⟩).2
    let g : ℝ → ℝ := fun x ↦ (η x).toReal
    have hg_conv : ConvexOn ℝ (Set.Ici x₀) g := (convexOn_toReal_effDom hη).subset
      (fun x hx ↦ ⟨hx₀_pos.le.trans hx, hall x hx⟩) (convex_Ici x₀)
    let L : EReal := ⨆ z : Set.Ioi x₀, (((g z.1 - g x₀) / (z.1 - x₀) : ℝ) : EReal)
    have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ EReal.coe_ne_bot _ <| le_bot_iff.mp <|
      (le_iSup (fun z : Set.Ioi x₀ ↦ (((g z.1 - g x₀) / (z.1 - x₀) : ℝ) : EReal))
        ⟨x₀ + 1, lt_add_one x₀⟩).trans_eq hbot
    have h1_real : Tendsto (fun x : ℝ ↦ (x - x₀) / x) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 - x₀ / x) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h0
      exact h0.congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [sub_div, div_self hx.ne']
    have hmul_lim := EReal.Tendsto.mul (EReal.tendsto_coe.mpr h1_real)
      (tendsto_secant_iSup_of_convexOn_Ici hg_conv) (Or.inl one_ne_zero) (Or.inl one_ne_zero)
      (Or.inl (EReal.coe_ne_bot 1)) (Or.inl (EReal.coe_ne_top 1))
    rw [EReal.coe_one, one_mul] at hmul_lim
    have hrem_lim : Tendsto (fun x : ℝ ↦ ((g x₀ / x : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
      rw [← EReal.coe_zero]; exact EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_id)
    have hsum_lim := (EReal.continuousAt_add (Or.inr (by simp)) (Or.inl hL_ne_bot)).tendsto.comp
      (hmul_lim.prodMk_nhds hrem_lim)
    rw [add_zero] at hsum_lim
    refine ⟨L, hL_ne_bot, hsum_lim.congr' ?_⟩
    filter_upwards [eventually_gt_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀_pos.trans hx
    have hne_sub : x - x₀ ≠ 0 := (sub_pos.mpr hx).ne'
    have hgx : η x = (g x : EReal) := (EReal.coe_toReal (hall x hx.le) (hη.ne_bot hx_pos.le)).symm
    dsimp only [Function.comp_def]
    rw [← EReal.coe_mul, ← EReal.coe_add, hgx, ← EReal.coe_div]
    congr 1; field_simp [hx_pos.ne', hne_sub]; ring
  · push Not at hunb; obtain ⟨M, hM⟩ := hunb
    refine ⟨⊤, top_ne_bot, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (max M 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hx)
    rw [hM x ((le_max_left M 1).trans hx) hx_pos,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hx_pos) (EReal.coe_ne_top x)]

/-- Genuine limit convergence `η x / x → recessionSlope η` as `x → +∞` for every extended-real
convex function `η` on `[0, ∞)`. -/
theorem tendsto_div_recessionSlope {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) :
    Tendsto (fun x : ℝ ↦ η x / (x : EReal)) atTop (𝓝 (recessionSlope η)) := by
  obtain ⟨_, _, hL⟩ := exists_ne_bot_and_tendsto_div hη
  rwa [recessionSlope_def, hL.limUnder_eq]

/-- For every extended-real convex function `η` on `[0, ∞)`, `recessionSlope η ≠ ⊥`. -/
theorem recessionSlope_ne_bot {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η) :
    recessionSlope η ≠ ⊥ := by
  obtain ⟨_, _, hL⟩ := exists_ne_bot_and_tendsto_div hη
  rwa [recessionSlope_def, hL.limUnder_eq]

/-- Supremum formula for `recessionSlopeReal η` of a real convex function `η` on `Set.Ici 0`:
`recessionSlopeReal η = ⨆ x : Set.Ioi (0 : ℝ), (((η x - η 0) / x : ℝ) : EReal)`. -/
theorem recessionSlopeReal_eq_iSup {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η) :
    recessionSlopeReal η = ⨆ x : Set.Ioi (0 : ℝ), (((η x.1 - η 0) / x.1 : ℝ) : EReal) := by
  let L : EReal := ⨆ x : Set.Ioi (0 : ℝ), (((η x.1 - η 0) / x.1 : ℝ) : EReal)
  have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ EReal.coe_ne_bot _ <| le_bot_iff.mp <|
    (le_iSup (fun x : Set.Ioi (0 : ℝ) ↦ (((η x.1 - η 0) / x.1 : ℝ) : EReal))
      ⟨1, zero_lt_one⟩).trans_eq hbot
  have hq : Tendsto (fun x : ℝ ↦ (((η x - η 0) / x : ℝ) : EReal)) atTop (𝓝 L) := by
    simpa only [sub_zero] using tendsto_secant_iSup_of_convexOn_Ici hη
  have hrem : Tendsto (fun x : ℝ ↦ ((η 0 / x : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero]; exact EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_id)
  have hsum := (EReal.continuousAt_add (Or.inr (by simp)) (Or.inl hL_ne_bot)).tendsto.comp
    (hq.prodMk_nhds hrem)
  rw [add_zero] at hsum
  have hlim : Tendsto (fun x : ℝ ↦ (η x : EReal) / (x : EReal)) atTop (𝓝 L) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    dsimp only [Function.comp_def]
    rw [← EReal.coe_add, ← EReal.coe_div, sub_div, sub_add_cancel]
  rw [recessionSlopeReal_def, recessionSlope_def, hlim.limUnder_eq]

/-- Genuine limit convergence `((η x / x : ℝ) : EReal) → recessionSlopeReal η` as `x → +∞` for
any real convex function `η` on `Set.Ici 0`. -/
theorem tendsto_div_recessionSlopeReal {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η) :
    Tendsto (fun x : ℝ ↦ ((η x / x : ℝ) : EReal)) atTop (𝓝 (recessionSlopeReal η)) := by
  have h := tendsto_div_recessionSlope (ConvexOn.isConvexERealOnIciZero hη)
  rw [← recessionSlopeReal_def] at h
  exact h.congr fun x ↦ EReal.coe_div (η x) x

/-- For every real convex function `η` on `Set.Ici 0`, `recessionSlopeReal η ≠ ⊥`. -/
theorem recessionSlopeReal_ne_bot {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η) :
    recessionSlopeReal η ≠ ⊥ :=
  recessionSlope_ne_bot (ConvexOn.isConvexERealOnIciZero hη)

/-- Extended-real perspective function $\phi_\eta : \mathbb{R} \times \mathbb{R} \to
\overline{\mathbb{R}}$, matching $v \eta(u / v)$ for $v > 0$, $0$ for $v \le 0, u \le 0$, and
$u \eta'(\infty)$ for $v \le 0, u > 0$. -/
@[expose] def perspectivePhiEReal (η : ℝ → EReal) (u v : ℝ) : EReal :=
  if 0 < v then (v : EReal) * η (u / v) else if u ≤ 0 then 0 else (u : EReal) * recessionSlope η

/-- Defining identity for `perspectivePhiEReal`. -/
theorem perspectivePhiEReal_def (η : ℝ → EReal) (u v : ℝ) :
    perspectivePhiEReal η u v =
      if 0 < v then (v : EReal) * η (u / v)
      else if u ≤ 0 then 0 else (u : EReal) * recessionSlope η := rfl

/-- Evaluation of `perspectivePhiEReal` for `0 < v`. -/
@[simp, grind =] theorem perspectivePhiEReal_of_pos (η : ℝ → EReal) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    perspectivePhiEReal η u v = (v : EReal) * η (u / v) := by
  rw [perspectivePhiEReal_def, ite_eq_left_iff.mpr fun h ↦ (h hv).elim]

/-- Evaluation of `perspectivePhiEReal` at `(0, 0)`. -/
@[simp, grind =] theorem perspectivePhiEReal_zero_zero (η : ℝ → EReal) :
    perspectivePhiEReal η 0 0 = 0 := by simp [perspectivePhiEReal_def]

/-- Evaluation of `perspectivePhiEReal` at `(u, 0)` for `0 < u`. -/
theorem perspectivePhiEReal_of_zero_of_pos (η : ℝ → EReal) {u : ℝ} (hu : 0 < u) :
    perspectivePhiEReal η u 0 = (u : EReal) * recessionSlope η := by
  rw [perspectivePhiEReal_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hu h).elim]

/-- Positive `1`-homogeneity of `perspectivePhiEReal` on `[0, ∞) × [0, ∞)`. -/
theorem perspectivePhiEReal_mul_left (η : ℝ → EReal) {c u v : ℝ} (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    perspectivePhiEReal η (c * u) (c * v) = (c : EReal) * perspectivePhiEReal η u v := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · rcases hu.eq_or_lt with rfl | hu_pos
    · simp
    · rw [mul_zero, perspectivePhiEReal_of_zero_of_pos η (mul_pos hc hu_pos),
        perspectivePhiEReal_of_zero_of_pos η hu_pos, EReal.coe_mul, mul_assoc]
  · rw [perspectivePhiEReal_of_pos η _ (mul_pos hc hv_pos), perspectivePhiEReal_of_pos η u hv_pos,
      mul_div_mul_left u v hc.ne', EReal.coe_mul, mul_assoc]

/-- Perspective function $\phi_\eta : \mathbb{R} \times \mathbb{R} \to \overline{\mathbb{R}}$
associated to a real function `η : ℝ → ℝ`. -/
@[expose] def perspectivePhi (η : ℝ → ℝ) (u v : ℝ) : EReal :=
  perspectivePhiEReal (fun x ↦ (η x : EReal)) u v

/-- Defining identity for `perspectivePhi`. -/
theorem perspectivePhi_def (η : ℝ → ℝ) (u v : ℝ) :
    perspectivePhi η u v = perspectivePhiEReal (fun x ↦ (η x : EReal)) u v := rfl

/-- Evaluation of `perspectivePhi` for `0 < v`. -/
@[simp, grind =] theorem perspectivePhi_of_pos (η : ℝ → ℝ) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    perspectivePhi η u v = ((v * η (u / v) : ℝ) : EReal) := by
  rw [perspectivePhi_def, perspectivePhiEReal_of_pos _ u hv, ← EReal.coe_mul]

/-- Evaluation of `perspectivePhi` at `(0, 0)`. -/
@[simp, grind =] theorem perspectivePhi_zero_zero (η : ℝ → ℝ) :
    perspectivePhi η 0 0 = 0 := by
  rw [perspectivePhi_def, perspectivePhiEReal_zero_zero]

/-- Evaluation of `perspectivePhi` at `(u, 0)` for `0 < u`. -/
theorem perspectivePhi_of_zero_of_pos (η : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    perspectivePhi η u 0 = (u : EReal) * recessionSlopeReal η := by
  rw [perspectivePhi_def, perspectivePhiEReal_of_zero_of_pos _ hu, recessionSlopeReal_def]

/-- Positive `1`-homogeneity of `perspectivePhi` on `[0, ∞) × [0, ∞)`. -/
theorem perspectivePhi_mul_left (η : ℝ → ℝ) {c u v : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    perspectivePhi η (c * u) (c * v) = (c : EReal) * perspectivePhi η u v :=
  perspectivePhiEReal_mul_left (fun x ↦ (η x : EReal)) hc hu hv

/-- If `s ↦ a * s + b` minorizes an extended-real convex function `η` on `[0, ∞)`, then `a` lies
below `recessionSlope η`. -/
theorem le_recessionSlope_of_affine_le {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {a b : ℝ} (hab : ∀ s : ℝ, 0 ≤ s → ((a * s + b : ℝ) : EReal) ≤ η s) :
    (a : EReal) ≤ recessionSlope η := by
  have hlhs : Tendsto (fun x : ℝ ↦ ((a + b / x : ℝ) : EReal)) atTop (𝓝 (a : EReal)) := by
    have hreal : Tendsto (fun x : ℝ ↦ a + b / x) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hreal
    exact EReal.tendsto_coe.mpr hreal
  refine le_of_tendsto_of_tendsto hlhs (tendsto_div_recessionSlope hη) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hle := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hx.le) (hab x hx.le)
  rwa [show ((a * x + b : ℝ) : EReal) / (x : EReal) = ((a + b / x : ℝ) : EReal) by
    rw [← EReal.coe_div, add_div, mul_div_cancel_right₀ a hx.ne']] at hle

/-- Every affine minorant `s ↦ a * s + b` of `η` on `[0, ∞)` induces a homogeneous linear minorant
`(u, v) ↦ a * u + b * v` of `perspectivePhiEReal η u v` on `[0, ∞) × [0, ∞)`. -/
theorem affine_le_perspectivePhiEReal {η : ℝ → EReal} (hη : IsConvexERealOnIciZero η)
    {a b u v : ℝ} (hab : ∀ s : ℝ, 0 ≤ s → ((a * s + b : ℝ) : EReal) ≤ η s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((a * u + b * v : ℝ) : EReal) ≤ perspectivePhiEReal η u v := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · rcases hu.eq_or_lt with rfl | hu_pos
    · simp
    · rw [mul_zero, add_zero, perspectivePhiEReal_of_zero_of_pos η hu_pos, mul_comm a u,
        EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (le_recessionSlope_of_affine_le hη hab)
        (EReal.coe_nonneg.mpr hu)
  · rw [perspectivePhiEReal_of_pos η u hv_pos]
    have hmul := mul_le_mul_of_nonneg_left (hab (u / v) (div_nonneg hu hv))
      (EReal.coe_nonneg.mpr hv)
    rwa [show (v : EReal) * ((a * (u / v) + b : ℝ) : EReal) = ((a * u + b * v : ℝ) : EReal) by
      rw [← EReal.coe_mul]; congr 1; field_simp [hv_pos.ne']] at hmul

private lemma finite_diff_interior_of_convex {D : Set ℝ} (hD : Convex ℝ D) :
    (D \ interior D).Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  obtain ⟨x₁, hx₁⟩ := hinf.nonempty
  have hinf₂ := hinf.sdiff (Set.finite_singleton x₁); obtain ⟨x₂, hx₂, hne₂₁⟩ := hinf₂.nonempty
  obtain ⟨x₃, ⟨hx₃, hne₃₁⟩, hne₃₂⟩ := (hinf₂.sdiff (Set.finite_singleton x₂)).nonempty
  have hmid : ∀ {a b c : ℝ}, a ∈ D \ interior D → b ∈ D \ interior D → c ∈ D \ interior D →
      a < b → b < c → False := fun {a b c} ha hb hc hab hbc ↦ hb.2 <| mem_interior.mpr
    ⟨Set.Ioo a c, Set.Ioo_subset_Icc_self.trans (hD.ordConnected.out ha.1 hc.1), isOpen_Ioo,
      ⟨hab, hbc⟩⟩
  rcases lt_or_gt_of_ne (Ne.symm hne₂₁) with h12 | h21 <;>
    rcases lt_or_gt_of_ne (Ne.symm hne₃₁) with h13 | h31 <;>
    rcases lt_or_gt_of_ne (Ne.symm hne₃₂) with h23 | h32
  all_goals first
    | exact hmid hx₁ hx₂ hx₃ h12 h23 | exact hmid hx₁ hx₃ hx₂ h13 h32
    | exact hmid hx₃ hx₁ hx₂ h31 h12 | exact hmid hx₂ hx₁ hx₃ h21 h13
    | exact hmid hx₂ hx₃ hx₁ h23 h31 | exact hmid hx₃ hx₂ hx₁ h32 h21

/-- Every extended-real convex function `η` on `[0, ∞)` is automatically Borel measurable on
`[0, ∞)` without any auxiliary measurability hypothesis. -/
theorem IsConvexERealOnIciZero.measurable_ite_nonneg {η : ℝ → EReal}
    (hη : IsConvexERealOnIciZero η) :
    Measurable (fun s : ℝ ↦ if 0 ≤ s then η s else 0) := by
  classical
  let g : ℝ → EReal := fun s ↦ if 0 ≤ s then η s else 0
  let D : Set ℝ := effDom η; let U : Set ℝ := interior D; let B : Set ℝ := D \ U
  have hB_fin : B.Finite := finite_diff_interior_of_convex (convex_effDom hη)
  have hU_meas : MeasurableSet U := isOpen_interior.measurableSet
  have hD_meas : MeasurableSet D :=
    (Set.union_sdiff_cancel (interior_subset : U ⊆ D)) ▸ hU_meas.union hB_fin.measurableSet
  let A₁ : Set ℝ := Set.Iio 0; let A₂ : Set ℝ := Set.Ici 0 \ D
  have hcontU : ContinuousOn (fun s : ℝ ↦ ((η s).toReal : EReal)) U :=
    continuous_coe_real_ereal.comp_continuousOn (convexOn_toReal_effDom hη).continuousOn_interior
  have hmeas_real : Measurable (U.indicator (fun s : ℝ ↦ ((η s).toReal : EReal))) := by
    have hpw := hcontU.measurable_piecewise
      (continuous_const (y := (0 : EReal))).continuousOn hU_meas
    rwa [show U.piecewise (fun s : ℝ ↦ ((η s).toReal : EReal)) (fun _ ↦ (0 : EReal)) =
      U.indicator (fun s : ℝ ↦ ((η s).toReal : EReal)) from Set.piecewise_eq_indicator] at hpw
  intro S hS
  have hcover : g ⁻¹' S = (A₁ ∩ g ⁻¹' S) ∪ (A₂ ∩ g ⁻¹' S) ∪ (U ∩ g ⁻¹' S) ∪ (B ∩ g ⁻¹' S) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with (((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) | ⟨_, hx⟩) <;>
      exact hx⟩
    by_cases hx0 : x < 0
    · exact Or.inl (Or.inl (Or.inl ⟨hx0, hx⟩))
    · push Not at hx0; by_cases hxD : x ∈ D
      · by_cases hxU : x ∈ U
        · exact Or.inl (Or.inr ⟨hxU, hx⟩)
        · exact Or.inr ⟨⟨hxD, hxU⟩, hx⟩
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hx0, hxD⟩, hx⟩))
  rw [hcover]
  refine MeasurableSet.union (MeasurableSet.union (MeasurableSet.union ?h1 ?h2) ?h3) ?h4
  case h1 =>
    have heq : A₁ ∩ g ⁻¹' S = A₁ ∩ (fun _ : ℝ ↦ (0 : EReal)) ⁻¹' S := by
      ext x; simp only [A₁, g, Set.mem_inter_iff, Set.mem_Iio, Set.mem_preimage]
      exact and_congr_right fun hx ↦ by rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim]
    rw [heq]; exact measurableSet_Iio.inter (measurable_const hS)
  case h2 =>
    have heq : A₂ ∩ g ⁻¹' S = A₂ ∩ (fun _ : ℝ ↦ (⊤ : EReal)) ⁻¹' S := by
      ext x; simp only [A₂, D, effDom, g, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ici,
        Set.mem_ofPred_eq, not_and, not_not, Set.mem_preimage]
      exact and_congr_right fun ⟨hx0, htop⟩ ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ (h hx0).elim, htop hx0]
    rw [heq]; exact (measurableSet_Ici.diff hD_meas).inter (measurable_const hS)
  case h3 =>
    have heq : U ∩ g ⁻¹' S = U ∩ (U.indicator (fun s : ℝ ↦ ((η s).toReal : EReal))) ⁻¹' S := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
      refine and_congr_right fun hxU ↦ ?_
      have hxD : x ∈ D := interior_subset hxU
      rw [Set.indicator_of_mem hxU]
      change (if 0 ≤ x then η x else 0) ∈ S ↔ _
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxD.1).elim, EReal.coe_toReal hxD.2 (hη.ne_bot hxD.1)]
    rw [heq]; exact hU_meas.inter (hmeas_real hS)
  case h4 => exact (hB_fin.subset Set.inter_subset_left).measurableSet

/-- Joint Borel measurability of `(u, v) ↦ perspectivePhiEReal η (max u 0) (max v 0)` for every
extended-real convex function `η` on `[0, ∞)`. -/
theorem IsConvexERealOnIciZero.measurable_perspectivePhiEReal_max {η : ℝ → EReal}
    (hη : IsConvexERealOnIciZero η) :
    Measurable (fun p : ℝ × ℝ ↦ perspectivePhiEReal η (max p.1 0) (max p.2 0)) := by
  let η0 : ℝ → EReal := fun s ↦ if 0 ≤ s then η s else 0
  let uMax : ℝ × ℝ → ℝ := fun p ↦ max p.1 0
  let vMax : ℝ × ℝ → ℝ := fun p ↦ max p.2 0
  have hu : Measurable uMax := measurable_fst.max measurable_const
  have hv : Measurable vMax := measurable_snd.max measurable_const
  have hite : Measurable (fun p : ℝ × ℝ ↦
      if 0 < vMax p then (vMax p : EReal) * η0 (uMax p / vMax p)
      else if uMax p ≤ 0 then (0 : EReal) else (uMax p : EReal) * recessionSlope η) :=
    Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) hv)
      ((measurable_coe_real_ereal.comp hv).mul (hη.measurable_ite_nonneg.comp (hu.div hv)))
      (Measurable.ite (measurableSet_le hu measurable_const) measurable_const
        ((measurable_coe_real_ereal.comp hu).mul measurable_const))
  have hfun_eq : (fun p : ℝ × ℝ ↦
      if 0 < vMax p then (vMax p : EReal) * η0 (uMax p / vMax p)
      else if uMax p ≤ 0 then (0 : EReal) else (uMax p : EReal) * recessionSlope η) =
      fun p : ℝ × ℝ ↦ perspectivePhiEReal η (max p.1 0) (max p.2 0) := by
    ext p; simp only [perspectivePhiEReal_def, uMax, vMax, η0]
    split_ifs with hvpos hdiv hu0 <;>
      [rfl; exact (hdiv (div_nonneg (le_max_right _ _) hvpos.le)).elim; rfl; rfl]
  rwa [hfun_eq] at hite

/-- Joint Borel measurability of `(u, v) ↦ perspectivePhi η (max u 0) (max v 0)` for every real
convex function `η` on `Set.Ici 0`. -/
theorem ConvexOn.measurable_perspectivePhi_max {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η) :
    Measurable (fun p : ℝ × ℝ ↦ perspectivePhi η (max p.1 0) (max p.2 0)) :=
  (ConvexOn.isConvexERealOnIciZero hη).measurable_perspectivePhiEReal_max

private lemma aestronglyMeasurable_of_measurable_ereal' {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → EReal} (hg : Measurable g) : AEStronglyMeasurable g μ := by
  let _ : TopologicalSpace.MetrizableSpace EReal :=
    EReal.expHomeomorph.isEmbedding.metrizableSpace
  exact hg.aestronglyMeasurable

/-- Canonical lift of `perspectivePhiEReal η` to `X →ₘ[μ] EReal` (clamping negative representative
values to `0` so that on `0 ≤ f` and `0 ≤ g` it represents `x ↦ perspectivePhiEReal η (f x) (g x)`
`μ`-almost everywhere). -/
def aePerspectivePhiEReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → EReal) (hη : IsConvexERealOnIciZero η) (f g : X →ₘ[μ] ℝ) : X →ₘ[μ] EReal :=
  AEEqFun.mk (fun x ↦ perspectivePhiEReal η (max (f x) 0) (max (g x) 0))
    (aestronglyMeasurable_of_measurable_ereal'
      (hη.measurable_perspectivePhiEReal_max.comp (f.measurable.prodMk g.measurable)))

/-- Representative formula for `aePerspectivePhiEReal`. -/
theorem coeFn_aePerspectivePhiEReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → EReal) (hη : IsConvexERealOnIciZero η) (f g : X →ₘ[μ] ℝ) :
    (aePerspectivePhiEReal μ η hη f g : X → EReal) =ᵐ[μ]
      fun x ↦ perspectivePhiEReal η (max (f x) 0) (max (g x) 0) :=
  AEEqFun.coeFn_mk _ _

/-- For `0 ≤ f` and `0 ≤ g` in `X →ₘ[μ] ℝ`, `aePerspectivePhiEReal μ η hη f g` is `μ`-almost
everywhere equal to `fun x ↦ perspectivePhiEReal η (f x) (g x)`. -/
theorem coeFn_aePerspectivePhiEReal_of_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → EReal) (hη : IsConvexERealOnIciZero η) {f g : X →ₘ[μ] ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (aePerspectivePhiEReal μ η hη f g : X → EReal) =ᵐ[μ]
      fun x ↦ perspectivePhiEReal η (f x) (g x) := by
  filter_upwards [coeFn_aePerspectivePhiEReal μ η hη f g, AEEqFun.coeFn_le.mpr hf,
    AEEqFun.coeFn_le.mpr hg,
    (AEEqFun.coeFn_zero : ((0 : X →ₘ[μ] ℝ) : X → ℝ) =ᵐ[μ] 0)] with x hx hfx hgx h0x
  rw [h0x, Pi.zero_apply] at hfx hgx
  rw [hx, max_eq_left hfx, max_eq_left hgx]

/-- Canonical lift of `perspectivePhi η` to `X →ₘ[μ] EReal` for a real convex function `η` on
`Set.Ici 0`. -/
@[expose] def aePerspectivePhi {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → ℝ) (hη : ConvexOn ℝ (Set.Ici 0) η) (f g : X →ₘ[μ] ℝ) : X →ₘ[μ] EReal :=
  aePerspectivePhiEReal μ (fun x ↦ (η x : EReal)) (ConvexOn.isConvexERealOnIciZero hη) f g

/-- Defining identity for `aePerspectivePhi`. -/
theorem aePerspectivePhi_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → ℝ) (hη : ConvexOn ℝ (Set.Ici 0) η) (f g : X →ₘ[μ] ℝ) :
    aePerspectivePhi μ η hη f g =
      aePerspectivePhiEReal μ (fun x ↦ (η x : EReal))
        (ConvexOn.isConvexERealOnIciZero hη) f g := rfl

/-- For `0 ≤ f` and `0 ≤ g` in `X →ₘ[μ] ℝ`, `aePerspectivePhi μ η hη f g` is `μ`-almost
everywhere equal to `fun x ↦ perspectivePhi η (f x) (g x)`. -/
theorem coeFn_aePerspectivePhi_of_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → ℝ) (hη : ConvexOn ℝ (Set.Ici 0) η) {f g : X →ₘ[μ] ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (aePerspectivePhi μ η hη f g : X → EReal) =ᵐ[μ]
      fun x ↦ perspectivePhi η (f x) (g x) :=
  coeFn_aePerspectivePhiEReal_of_nonneg μ _ (ConvexOn.isConvexERealOnIciZero hη) hf hg

/-- For `0 ≤ f` and `0 < g` almost everywhere, `aePerspectivePhiEReal μ η hη f g` is `μ`-almost
everywhere equal to `fun x ↦ (g x : EReal) * η (f x / g x)`. -/
theorem coeFn_aePerspectivePhiEReal_eq_mul_div {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℝ → EReal) (hη : IsConvexERealOnIciZero η) {f g : X →ₘ[μ] ℝ}
    (hf : 0 ≤ f) (hg : ∀ᵐ x ∂μ, 0 < g x) :
    (aePerspectivePhiEReal μ η hη f g : X → EReal) =ᵐ[μ]
      fun x ↦ (g x : EReal) * η (f x / g x) := by
  have hg0 : 0 ≤ g := AEEqFun.coeFn_le.mp <| by
    filter_upwards [hg, (AEEqFun.coeFn_zero : ((0 : X →ₘ[μ] ℝ) : X → ℝ) =ᵐ[μ] 0)] with x hgx h0x
    rw [h0x, Pi.zero_apply]; exact hgx.le
  filter_upwards [coeFn_aePerspectivePhiEReal_of_nonneg μ η hη hf hg0, hg] with x hx hgx
  rw [hx, perspectivePhiEReal_of_pos η (f x) hgx]

/-- For `0 ≤ f` and `0 < g` almost everywhere, `aePerspectivePhi μ H hH f g` is `μ`-almost
everywhere equal to `fun x ↦ ((g x * H (f x / g x) : ℝ) : EReal)`. -/
theorem coeFn_aePerspectivePhi_eq_mul_div {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (H : ℝ → ℝ) (hH : ConvexOn ℝ (Set.Ici 0) H) {f g : X →ₘ[μ] ℝ}
    (hf : 0 ≤ f) (hg : ∀ᵐ x ∂μ, 0 < g x) :
    (aePerspectivePhi μ H hH f g : X → EReal) =ᵐ[μ]
      fun x ↦ ((g x * H (f x / g x) : ℝ) : EReal) := by
  filter_upwards [coeFn_aePerspectivePhiEReal_eq_mul_div μ (fun x ↦ (H x : EReal))
    (ConvexOn.isConvexERealOnIciZero hH) hf hg] with x hx
  rw [aePerspectivePhi_def, hx, EReal.coe_mul]

/-- For `0 ≤ f` and `0 < g` almost everywhere, the real part of `aePerspectivePhi μ H hH f g` is
`μ`-almost everywhere equal to `fun x ↦ g x * H (f x / g x)`. -/
theorem toReal_coeFn_aePerspectivePhi_eq_mul_div {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (H : ℝ → ℝ) (hH : ConvexOn ℝ (Set.Ici 0) H) {f g : X →ₘ[μ] ℝ}
    (hf : 0 ≤ f) (hg : ∀ᵐ x ∂μ, 0 < g x) :
    (fun x ↦ ((aePerspectivePhi μ H hH f g : X → EReal) x).toReal) =ᵐ[μ]
      fun x ↦ g x * H (f x / g x) := by
  filter_upwards [coeFn_aePerspectivePhi_eq_mul_div μ H hH hf hg] with x hx
  rw [hx, EReal.toReal_coe]

end ConvexAndPerspective

end Papers.arxiv_2206_12249
end
