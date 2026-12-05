module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.TietzeExtension

/-!
# Continuous Full Fiber Measure Systems and Proper Fiber Cutoffs

This module builds the measure-theoretic foundation for the Haar system equivalence theorem for
second countable locally compact Hausdorff groupoids: for every continuous open surjection
`f : X → Y` between second countable locally compact Hausdorff spaces, there exists a continuous
family of Radon measures supported and full on the fibers of `f` (Blanchard's theorem), together
with a continuous nonnegative cutoff function whose support has compact intersection with the
preimage of every compact subset of `Y`.

## Main declarations

- `Papers.arxiv_2203_15620.ContinuousFiberSystem`: continuous family of positive linear
  functionals on `C_c(X, ℝ)` indexed by `Y`, supported and strictly positive on the fibers of `f`.
- `Papers.arxiv_2203_15620.ContinuousFiberSystem.measure`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.measure_def`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.regular_measure`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.integral_measure`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.measure_compl_fiber_eq_zero`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.measure_open_pos_of_fiber_nonempty`:
  Riesz–Markov–Kakutani measure bridge for a `ContinuousFiberSystem`.
- `Papers.arxiv_2203_15620.exists_compactlySupported_extension`: Tietze extension of compactly
  supported continuous real functions from closed subsets of locally compact Hausdorff spaces.
- `Papers.arxiv_2203_15620.fiberSlice`, `Papers.arxiv_2203_15620.fiberSlice_def`,
  `Papers.arxiv_2203_15620.fiberSlice_apply`, `Papers.arxiv_2203_15620.fiberSlice_add`,
  `Papers.arxiv_2203_15620.fiberSlice_smul`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.continuous_functional_fiberSlice`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.hasCompactSupport_functional_fiberSlice`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.sliceIntegral`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.sliceIntegral_def`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.sliceIntegral_apply`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.sliceIntegral_add`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.sliceIntegral_smul`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.sliceIntegral_nonneg`,
  `Papers.arxiv_2203_15620.ContinuousFiberSystem.sliceIntegral_congr_on_fiber`: slice
  integration of `C_c(W × X, ℝ)` along a continuous map `g : W → Y`.
- `Papers.arxiv_2203_15620.exists_continuousFiberSystem`: Blanchard's construction of a
  continuous full fiber system for any continuous open surjection between second countable locally
  compact Hausdorff spaces.
- `Papers.arxiv_2203_15620.exists_proper_cutoff_of_open_surjection`: existence of a continuous
  nonnegative function `h : X → ℝ` strictly positive somewhere on every fiber and having compact
  support intersection with `f ⁻¹' K` for every compact `K ⊆ Y`.

## Source correspondence

- `\label{sec:integrable-groupoids}`, `\label{thm-haar}` (`arXiv:2203.15620v1`): measure-theoretic
  foundation (Blanchard's continuous full fiber systems, compactly supported Tietze extensions,
  slice integration, and proper fiber cutoffs) used to transfer Haar systems across groupoid
  equivalences.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

private lemma continuous_of_continuous_on_open_zero_off {α : Type*} [TopologicalSpace α]
    {U s : Set α} (hU : IsOpen U) (hs : IsClosed s) (hsU : s ⊆ U)
    {f : α → ℝ} {g : ↥U → ℝ} (hg : Continuous g)
    (hfU : ∀ x (hx : x ∈ U), f x = g ⟨x, hx⟩) (hf_zero : ∀ x ∉ s, f x = 0) :
    Continuous f := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ U
  · have hcon : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 <| by
      have heq : U.domRestrict f = g := by ext z; exact hfU z.1 z.2
      simpa only [heq] using hg
    exact hcon.continuousAt (hU.mem_nhds hx)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hs.isOpen_compl.mem_nhds fun hm ↦ hx (hsU hm)] with z hz
    exact (hf_zero z hz).symm

/-! ### 1. Continuous Fiber Systems and Riesz Measure Bridge -/

/-- A continuous full fiber system for a map `f : X → Y`: a family `functional y` of positive
linear functionals on `C_c(X, ℝ)` depending continuously on `y : Y`, vanishing on functions that
vanish on `f ⁻¹' {y}`, and strictly positive on nonnegative functions that are strictly positive
somewhere on `f ⁻¹' {y}`. -/
@[ext]
structure ContinuousFiberSystem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) where
  /-- The family of positive linear functionals on `C_c(X, ℝ)` indexed by `Y`. -/
  functional : Y → (C_c(X, ℝ) →ₚ[ℝ] ℝ)
  /-- Continuity of `y ↦ functional y φ` for every `φ : C_c(X, ℝ)`. -/
  continuous_apply : ∀ φ : C_c(X, ℝ), Continuous (fun y : Y ↦ functional y φ)
  /-- Support property: `functional y φ = 0` whenever `φ` vanishes on `f ⁻¹' {y}`. -/
  eq_zero_of_eq_zero_on_fiber :
    ∀ (y : Y) (φ : C_c(X, ℝ)), (∀ x : X, f x = y → φ x = 0) → functional y φ = 0
  /-- Fullness property: `0 < functional y φ` whenever `φ ≥ 0` is strictly positive somewhere
  on `f ⁻¹' {y}`. -/
  pos_of_pos_on_fiber :
    ∀ (y : Y) (φ : C_c(X, ℝ)),
      (∀ x : X, 0 ≤ φ x) → (∃ x : X, f x = y ∧ 0 < φ x) → 0 < functional y φ

section RieszBridge

variable {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]

/-- The regular Borel measure on `X` associated with `S.functional y` via the
Riesz–Markov–Kakutani representation theorem. -/
noncomputable def ContinuousFiberSystem.measure {f : X → Y} (S : ContinuousFiberSystem f)
    (y : Y) : Measure X := RealRMK.rieszMeasure (S.functional y)

/-- Definitional unfolding of `ContinuousFiberSystem.measure`. -/
theorem ContinuousFiberSystem.measure_def {f : X → Y} (S : ContinuousFiberSystem f) (y : Y) :
    S.measure y = RealRMK.rieszMeasure (S.functional y) := rfl

/-- Every fiber measure `S.measure y` of a `ContinuousFiberSystem` is regular. -/
instance ContinuousFiberSystem.regular_measure {f : X → Y} (S : ContinuousFiberSystem f)
    (y : Y) : (S.measure y).Regular := RealRMK.regular_rieszMeasure (S.functional y)

/-- Integration against `S.measure y` agrees with `S.functional y` on `C_c(X, ℝ)`. -/
@[simp, grind =]
theorem ContinuousFiberSystem.integral_measure {f : X → Y} (S : ContinuousFiberSystem f)
    (y : Y) (φ : C_c(X, ℝ)) : ∫ x, φ x ∂(S.measure y) = S.functional y φ :=
  RealRMK.integral_rieszMeasure (S.functional y) φ

/-- Each fiber measure `S.measure y` is supported on the fiber `f ⁻¹' {y}` whenever `f` is
continuous and `Y` is `T₁`. -/
theorem ContinuousFiberSystem.measure_compl_fiber_eq_zero {f : X → Y}
    (hf : Continuous f) [T1Space Y] (S : ContinuousFiberSystem f) (y : Y) :
    S.measure y (f ⁻¹' {y})ᶜ = 0 := by
  have hU : IsOpen (f ⁻¹' {y})ᶜ := (isClosed_singleton.preimage hf).isOpen_compl
  have hK_zero : ∀ K : Set X, K ⊆ (f ⁻¹' {y})ᶜ → IsCompact K → S.measure y K = 0 := by
    intro K hKU hK
    obtain ⟨φ, hφ_one, hφ_comp, hφ_supp, hφ_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let Φ : C_c(X, ℝ) := ⟨φ, hasCompactSupport_def.mpr hφ_comp⟩
    have hΦ_zero : S.functional y Φ = 0 := S.eq_zero_of_eq_zero_on_fiber y Φ fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hφ_supp hm hx
    have hle := RealRMK.rieszMeasure_le_of_eq_one (S.functional y) (f := Φ)
      (fun x ↦ (hφ_Icc x).1) hK hφ_one
    rw [hΦ_zero, ENNReal.ofReal_zero] at hle; exact le_bot_iff.mp hle
  by_contra hne
  obtain ⟨K, hKU, hK, hpos⟩ := (S.regular_measure y).innerRegular hU 0 (pos_iff_ne_zero.mpr hne)
  rw [hK_zero K hKU hK] at hpos; exact lt_irrefl 0 hpos

/-- Every open set meeting the fiber `f ⁻¹' {y}` has strictly positive `S.measure y`-measure. -/
theorem ContinuousFiberSystem.measure_open_pos_of_fiber_nonempty {f : X → Y}
    (S : ContinuousFiberSystem f) (y : Y) {U : Set X} (hU : IsOpen U)
    (hne : (U ∩ f ⁻¹' {y}).Nonempty) : 0 < S.measure y U := by
  obtain ⟨x₀, hx₀U, hx₀y⟩ := hne
  obtain ⟨φ, hφ_one, hφ_comp, hφ_supp, hφ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      isCompact_singleton hU (singleton_subset_iff.mpr hx₀U)
  let Φ : C_c(X, ℝ) := ⟨φ, hasCompactSupport_def.mpr hφ_comp⟩
  have hpos : 0 < S.functional y Φ := S.pos_of_pos_on_fiber y Φ (fun x ↦ (hφ_Icc x).1)
    ⟨x₀, hx₀y, by have h1 : Φ x₀ = 1 := hφ_one rfl; linarith⟩
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le (RealRMK.le_rieszMeasure_tsupport_subset
    (S.functional y) (fun x ↦ mem_Icc.mp (hφ_Icc x)) hφ_supp)

end RieszBridge

/-! ### 2. Compactly Supported Tietze Extension -/

/-- A compactly supported continuous real function on a closed subset `C` of a locally compact
Hausdorff space `M` extends to a compactly supported continuous function on `M`, preserving
nonnegativity when the given function is nonnegative. -/
theorem exists_compactlySupported_extension {M : Type*} [TopologicalSpace M]
    [LocallyCompactSpace M] [T2Space M] {C : Set M} (hC : IsClosed C) (φ : C_c(↥C, ℝ)) :
    ∃ Ψ : C_c(M, ℝ), (∀ p : ↥C, Ψ p.1 = φ p) ∧ (0 ≤ φ → 0 ≤ Ψ) := by
  classical
  let K : Set M := Subtype.val '' tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.isCompact.image continuous_subtype_val
  obtain ⟨V, hV_open, hKV, _, hV_comp⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  let L : Set M := closure V
  have : CompactSpace ↥L := isCompact_iff_compactSpace.mp hV_comp
  let C_L : Set ↥L := Subtype.val ⁻¹' C
  have hC_L : IsClosed C_L := hC.preimage continuous_subtype_val
  let φ_L : C(↥C_L, ℝ) := ⟨fun p ↦ φ ⟨p.1.1, p.2⟩,
    φ.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨g, hg_nn, hg_ext⟩ :
      ∃ g : C(↥L, ℝ), (0 ≤ φ → ∀ y : ↥L, 0 ≤ g y) ∧ g.restrict C_L = φ_L := by
    by_cases hnn : 0 ≤ φ
    · obtain ⟨g, hg_mem, hg_eq⟩ := φ_L.exists_restrict_eq_forall_mem_of_closed
        (t := Ici (0 : ℝ)) (fun p ↦ hnn ⟨p.1.1, p.2⟩) ⟨0, le_rfl⟩ hC_L
      exact ⟨g, fun _ y ↦ hg_mem y, hg_eq⟩
    · obtain ⟨g, hg_eq⟩ := φ_L.exists_restrict_eq hC_L; exact ⟨g, fun h ↦ absurd h hnn, hg_eq⟩
  obtain ⟨χ, hχ_one, hχ_comp, hχ_supp, hχ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
  let Ψfun : M → ℝ := fun x ↦ if hx : x ∈ L then χ x * g ⟨x, hx⟩ else 0
  have hΨ_cont : Continuous Ψfun := continuous_of_continuous_on_open_zero_off hV_open
    isClosed_closure hχ_supp (g := fun z : ↥V ↦ χ z.1 * g ⟨z.1, subset_closure z.2⟩)
    ((χ.continuous.comp continuous_subtype_val).mul
      (g.continuous.comp (continuous_subtype_val.codRestrict fun z ↦ subset_closure z.2)))
    (fun x hx ↦ by have hxL : x ∈ L := subset_closure hx; simp only [Ψfun, hxL, ↓reduceDIte])
    (fun x hx ↦ by
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      by_cases hxL : x ∈ L <;> simp [Ψfun, hxL, hχx])
  have hΨ_supp : HasCompactSupport Ψfun :=
    HasCompactSupport.of_support_subset_isCompact hχ_comp fun x hx ↦ by
      by_contra hnot; have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp only [Function.mem_support, Ψfun] at hx
      by_cases hxL : x ∈ L <;> simp [hxL, hχx] at hx
  refine ⟨⟨⟨Ψfun, hΨ_cont⟩, hΨ_supp⟩, fun p ↦ ?_, fun hnn x ↦ ?_⟩
  · by_cases hpK : p.1 ∈ K
    · have hpL : p.1 ∈ L := subset_closure (hKV hpK)
      have hgp : g ⟨p.1, hpL⟩ = φ p := DFunLike.congr_fun hg_ext ⟨⟨p.1, hpL⟩, p.2⟩
      simp [Ψfun, hpL, hχ_one hpK, hgp]
    · have hφp : φ p = 0 := image_eq_zero_of_notMem_tsupport fun hp ↦ hpK ⟨p, hp, rfl⟩
      by_cases hpL : p.1 ∈ L
      · have hgp : g ⟨p.1, hpL⟩ = 0 := by
          simpa [φ_L, hφp] using DFunLike.congr_fun hg_ext ⟨⟨p.1, hpL⟩, p.2⟩
        simp [Ψfun, hpL, hgp, hφp]
      · simp [Ψfun, hpL, hφp]
  · change 0 ≤ Ψfun x; dsimp only [Ψfun]; split_ifs with hxL
    exacts [mul_nonneg (hχ_Icc x).1 (hg_nn hnn ⟨x, hxL⟩), le_rfl]

/-! ### 3. Slice Integration Along Continuous Maps -/

section SliceIntegration

/-- The fiber slice `x ↦ Ψ (w, x)` of a compactly supported continuous function `Ψ` on
`W × X`, as an element of `C_c(X, ℝ)`. -/
noncomputable def fiberSlice {W X : Type*} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
    (Ψ : C_c(W × X, ℝ)) (w : W) : C_c(X, ℝ) where
  toFun x := Ψ (w, x)
  continuous_toFun := Ψ.continuous.comp (continuous_const.prodMk continuous_id)
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (Ψ.hasCompactSupport.isCompact.image continuous_snd) fun x hx ↦
    ⟨(w, x), subset_tsupport _ hx, rfl⟩

/-- Definitional unfolding of `fiberSlice`. -/
theorem fiberSlice_def {W X : Type*} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
    (Ψ : C_c(W × X, ℝ)) (w : W) : (fiberSlice Ψ w : X → ℝ) = fun x ↦ Ψ (w, x) := rfl

/-- Pointwise evaluation of `fiberSlice`. -/
@[simp, grind =]
theorem fiberSlice_apply {W X : Type*} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
    (Ψ : C_c(W × X, ℝ)) (w : W) (x : X) : fiberSlice Ψ w x = Ψ (w, x) := rfl

/-- Slicing commutes with addition of compactly supported functions. -/
@[simp]
theorem fiberSlice_add {W X : Type*} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
    (Ψ₁ Ψ₂ : C_c(W × X, ℝ)) (w : W) :
    fiberSlice (Ψ₁ + Ψ₂) w = fiberSlice Ψ₁ w + fiberSlice Ψ₂ w := by ext; simp

/-- Slicing commutes with real scalar multiplication of compactly supported functions. -/
@[simp]
theorem fiberSlice_smul {W X : Type*} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
    (c : ℝ) (Ψ : C_c(W × X, ℝ)) (w : W) :
    fiberSlice (c • Ψ) w = c • fiberSlice Ψ w := by ext; simp

/-- For a continuous fiber system `S` for `f : X → Y`, a continuous map `g : W → Y` from a
locally compact space `W`, and `Ψ : C_c(W × X, ℝ)`, the slice integral
`w ↦ S.functional (g w) (fiberSlice Ψ w)` is continuous on `W`. -/
theorem ContinuousFiberSystem.continuous_functional_fiberSlice {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    {g : W → Y} (hg : Continuous g) (Ψ : C_c(W × X, ℝ)) :
    Continuous (fun w : W ↦ S.functional (g w) (fiberSlice Ψ w)) := by
  let K₂ : Set X := Prod.snd '' tsupport Ψ
  have hK₂ : IsCompact K₂ := Ψ.hasCompactSupport.isCompact.image continuous_snd
  obtain ⟨φ₀_map, hφ₀_one, hφ₀_comp, -, hφ₀_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK₂ isOpen_univ (subset_univ _)
  let φ₀ : C_c(X, ℝ) := ⟨φ₀_map, hasCompactSupport_def.mpr hφ₀_comp⟩
  rw [continuous_iff_continuousAt]; intro w₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N₁, hN₁_comp, hN₁_mem⟩ := exists_compact_mem_nhds w₀
  obtain ⟨M₀, hM₀⟩ := (hN₁_comp.image ((S.continuous_apply φ₀).comp hg)).bddAbove
  let M : ℝ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := ε / (3 * M); have hδ : 0 < δ := by positivity
  have hcont_w₀ : ∀ᶠ w in 𝓝 w₀,
      |S.functional (g w) (fiberSlice Ψ w₀) - S.functional (g w₀) (fiberSlice Ψ w₀)| < ε / 2 := by
    simpa only [Function.comp_apply, Real.dist_eq] using Metric.tendsto_nhds.mp
      ((S.continuous_apply (fiberSlice Ψ w₀)).comp hg).continuousAt (ε / 2) (half_pos hε)
  have htube : ∀ᶠ w in 𝓝 w₀, ∀ x ∈ K₂, |Ψ (w, x) - Ψ (w₀, x)| < δ :=
    hK₂.eventually_forall_of_forall_eventually fun x _ ↦ ((Ψ.continuous.sub
      (Ψ.continuous.comp (continuous_const.prodMk continuous_snd))).abs.continuousAt).eventually
        (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hN₁_mem, hcont_w₀, htube] with w hwN₁ hw_cont hw_tube
  have hbd_x : ∀ x : X, |(fiberSlice Ψ w - fiberSlice Ψ w₀) x| ≤ (δ • φ₀) x := fun x ↦ by
    simp only [CompactlySupportedContinuousMap.sub_apply, fiberSlice_apply,
      CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
    change |Ψ (w, x) - Ψ (w₀, x)| ≤ δ * φ₀_map x
    by_cases hx : x ∈ K₂
    · simpa [hφ₀_one hx] using (hw_tube x hx).le
    · have hw1 : Ψ (w, x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨(w, x), hm, rfl⟩
      have hw0 : Ψ (w₀, x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨(w₀, x), hm, rfl⟩
      simpa [hw1, hw0] using mul_nonneg hδ.le (hφ₀_Icc x).1
  have hdiff_le :
      |S.functional (g w) (fiberSlice Ψ w) - S.functional (g w) (fiberSlice Ψ w₀)| ≤
        δ * S.functional (g w) φ₀ := by
    have hneg : -(δ • φ₀) ≤ fiberSlice Ψ w - fiberSlice Ψ w₀ :=
      CompactlySupportedContinuousMap.le_def.mpr fun x ↦ by
        simpa only [CompactlySupportedContinuousMap.neg_apply] using (abs_le.mp (hbd_x x)).1
    have hpos : fiberSlice Ψ w - fiberSlice Ψ w₀ ≤ δ • φ₀ :=
      CompactlySupportedContinuousMap.le_def.mpr fun x ↦ (abs_le.mp (hbd_x x)).2
    rw [← map_sub (S.functional (g w))]
    exact abs_le.mpr ⟨by simpa only [map_neg, map_smul, smul_eq_mul] using
        OrderHomClass.mono (S.functional (g w)) hneg,
      by simpa only [map_smul, smul_eq_mul] using OrderHomClass.mono (S.functional (g w)) hpos⟩
  have hδM : δ * S.functional (g w) φ₀ < ε / 2 := by
    calc δ * S.functional (g w) φ₀ ≤ δ * M :=
          mul_le_mul_of_nonneg_left ((hM₀ ⟨w, hwN₁, rfl⟩).trans (le_max_left _ _)) hδ.le
      _ = ε / 3 := by dsimp [δ]; field_simp [hM_pos.ne']
      _ < ε / 2 := by linarith
  rw [Real.dist_eq]
  exact ((abs_sub_le _ _ _).trans_lt (add_lt_add (hdiff_le.trans_lt hδM) hw_cont)).trans_eq
    (add_halves ε)

/-- The slice integral `w ↦ S.functional (g w) (fiberSlice Ψ w)` has compact support on any
Hausdorff space `W`. -/
theorem ContinuousFiberSystem.hasCompactSupport_functional_fiberSlice {X Y W : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {f : X → Y}
    (S : ContinuousFiberSystem f) [TopologicalSpace W] [T2Space W]
    (g : W → Y) (Ψ : C_c(W × X, ℝ)) :
    HasCompactSupport (fun w : W ↦ S.functional (g w) (fiberSlice Ψ w)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (Ψ.hasCompactSupport.isCompact.image continuous_fst) fun w hw ↦ ?_
  by_contra hwK; have hslice : fiberSlice Ψ w = 0 := by
    ext x; change Ψ (w, x) = 0
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hwK ⟨(w, x), hm, rfl⟩
  simp [hslice] at hw

/-- Bundled compactly supported slice integral `w ↦ S.functional (g w) (fiberSlice Ψ w)` in
`C_c(W, ℝ)`. -/
noncomputable def ContinuousFiberSystem.sliceIntegral {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    [T2Space W] (g : W → Y) (hg : Continuous g) (Ψ : C_c(W × X, ℝ)) : C_c(W, ℝ) :=
  ⟨⟨fun w ↦ S.functional (g w) (fiberSlice Ψ w), S.continuous_functional_fiberSlice hg Ψ⟩,
    S.hasCompactSupport_functional_fiberSlice g Ψ⟩

/-- Definitional unfolding of `ContinuousFiberSystem.sliceIntegral`. -/
theorem ContinuousFiberSystem.sliceIntegral_def {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    [T2Space W] (g : W → Y) (hg : Continuous g) (Ψ : C_c(W × X, ℝ)) :
    (S.sliceIntegral g hg Ψ : W → ℝ) = fun w ↦ S.functional (g w) (fiberSlice Ψ w) := rfl

/-- Pointwise evaluation of `ContinuousFiberSystem.sliceIntegral`. -/
@[simp, grind =]
theorem ContinuousFiberSystem.sliceIntegral_apply {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    [T2Space W] (g : W → Y) (hg : Continuous g) (Ψ : C_c(W × X, ℝ)) (w : W) :
    S.sliceIntegral g hg Ψ w = S.functional (g w) (fiberSlice Ψ w) := rfl

/-- Slice integration is additive in `Ψ`. -/
@[simp]
theorem ContinuousFiberSystem.sliceIntegral_add {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    [T2Space W] (g : W → Y) (hg : Continuous g) (Ψ₁ Ψ₂ : C_c(W × X, ℝ)) :
    S.sliceIntegral g hg (Ψ₁ + Ψ₂) = S.sliceIntegral g hg Ψ₁ + S.sliceIntegral g hg Ψ₂ := by
  ext w; simp [map_add]

/-- Slice integration commutes with real scalar multiplication. -/
@[simp]
theorem ContinuousFiberSystem.sliceIntegral_smul {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    [T2Space W] (g : W → Y) (hg : Continuous g) (c : ℝ) (Ψ : C_c(W × X, ℝ)) :
    S.sliceIntegral g hg (c • Ψ) = c • S.sliceIntegral g hg Ψ := by ext w; simp [map_smul]

/-- Slice integration preserves nonnegativity. -/
theorem ContinuousFiberSystem.sliceIntegral_nonneg {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    [T2Space W] (g : W → Y) (hg : Continuous g) {Ψ : C_c(W × X, ℝ)} (hΨ : 0 ≤ Ψ) :
    0 ≤ S.sliceIntegral g hg Ψ := CompactlySupportedContinuousMap.le_def.mpr fun w ↦
  (S.functional (g w)).map_nonneg fun x ↦ hΨ (w, x)

/-- The slice integral depends only on the values of `Ψ` on the fiber product
`{(w, x) | g w = f x}`. -/
theorem ContinuousFiberSystem.sliceIntegral_congr_on_fiber {X Y W : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) [TopologicalSpace W] [LocallyCompactSpace W]
    [T2Space W] {g : W → Y} (hg : Continuous g) {Ψ₁ Ψ₂ : C_c(W × X, ℝ)}
    (heq : ∀ w x, g w = f x → Ψ₁ (w, x) = Ψ₂ (w, x)) :
    S.sliceIntegral g hg Ψ₁ = S.sliceIntegral g hg Ψ₂ := by
  ext w; simp only [sliceIntegral_apply]
  have hzero : S.functional (g w) (fiberSlice Ψ₁ w - fiberSlice Ψ₂ w) = 0 :=
    S.eq_zero_of_eq_zero_on_fiber (g w) _ fun x hx ↦ sub_eq_zero.mpr (heq w x hx.symm)
  rw [map_sub] at hzero; exact sub_eq_zero.mp hzero

end SliceIntegration

/-! ### 4. Blanchard's Existence Theorem for Continuous Fiber Systems -/

section Existence

universe u v

private def lipschitzSubalgebra (K : Type*) [MetricSpace K] [CompactSpace K] :
    Subalgebra ℝ C(K, ℝ) where
  carrier := { ψ : C(K, ℝ) | ∃ M : ℝ≥0, LipschitzWith M ψ }
  zero_mem' := ⟨0, LipschitzWith.const 0⟩
  one_mem' := ⟨0, LipschitzWith.const 1⟩
  add_mem' := by
    rintro f g ⟨Mf, hf⟩ ⟨Mg, hg⟩; refine ⟨Mf + Mg, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    calc dist (f x + g x) (f y + g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
          dist_add_add_le _ _ _ _
      _ ≤ Mf * dist x y + Mg * dist x y := add_le_add (hf.dist_le_mul x y) (hg.dist_le_mul x y)
      _ = ↑(Mf + Mg) * dist x y := by push_cast; ring
  mul_mem' := by
    rintro f g ⟨Mf, hf⟩ ⟨Mg, hg⟩
    refine ⟨‖f‖₊ * Mg + ‖g‖₊ * Mf, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h1 : |f x * g x - f y * g y| ≤ ‖f‖ * |g x - g y| + ‖g‖ * |f x - f y| := by
      have hid : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
      rw [hid]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (abs_nonneg _))
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm y) (abs_nonneg _))
    rw [Real.dist_eq]
    calc |f x * g x - f y * g y|
        ≤ ‖f‖ * dist (g x) (g y) + ‖g‖ * dist (f x) (f y) := by simpa [Real.dist_eq] using h1
      _ ≤ ‖f‖ * (Mg * dist x y) + ‖g‖ * (Mf * dist x y) :=
          add_le_add (mul_le_mul_of_nonneg_left (hg.dist_le_mul x y) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (norm_nonneg _))
      _ = ↑(‖f‖₊ * Mg + ‖g‖₊ * Mf) * dist x y := by
          simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]; ring
  algebraMap_mem' r := ⟨0, LipschitzWith.const r⟩

private lemma lipschitzSubalgebra_separatesPoints (K : Type*) [MetricSpace K] [CompactSpace K] :
    (lipschitzSubalgebra K).SeparatesPoints := fun _ y hxy ↦
  ⟨_, ⟨⟨fun z ↦ dist z y, (LipschitzWith.dist_left y).continuous⟩,
    ⟨1, LipschitzWith.dist_left y⟩, rfl⟩, by simp [dist_self, dist_eq_zero.not.mpr hxy]⟩

private structure FiberPOULevel {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (B₀ : Set X) (n : ℕ) where
  idx : Type u
  center : idx → ↥B₀
  pou : PartitionOfUnity idx ↥(f '' B₀) univ
  subord : ∀ i : idx, tsupport (pou i) ⊆
    Subtype.val ⁻¹' (f '' (B₀ ∩ Metric.ball (center i : X) ((1 / 2 : ℝ) ^ n)))

private structure FiberPOUStepResult {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (B₀ : Set X) (n : ℕ) (prev : FiberPOULevel f B₀ n) where
  next : FiberPOULevel f B₀ (n + 1)
  parent : next.idx → prev.idx
  dist_center :
    ∀ j : next.idx, dist (next.center j : X) (prev.center (parent j) : X) < (1 / 2 : ℝ) ^ n
  sum_fiber : ∀ [DecidableEq prev.idx] (i : prev.idx) (y : ↥(f '' B₀)),
    (∑ j ∈ next.pou.finsupport y with parent j = i, next.pou j y) = prev.pou i y
  nz_imp : ∀ (j : next.idx) (y : ↥(f '' B₀)), next.pou j y ≠ 0 → prev.pou (parent j) y ≠ 0

private noncomputable def fiberPOUStep {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf_open : IsOpenMap f) {B₀ : Set X} (hB₀_open : IsOpen B₀) (n : ℕ)
    (prev : FiberPOULevel f B₀ n) : FiberPOUStepResult f B₀ n prev := by
  classical
  let B : prev.idx → Set X := fun i ↦ B₀ ∩ Metric.ball (prev.center i : X) ((1 / 2 : ℝ) ^ n)
  let U : prev.idx → Set ↥(f '' B₀) := fun i ↦ Subtype.val ⁻¹' (f '' B i)
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦
    (hf_open _ (hB₀_open.inter Metric.isOpen_ball)).preimage continuous_subtype_val
  let W : ∀ i : prev.idx, ↥(B i) → Set ↥(U i) := fun i x' ↦
    { z : ↥(U i) | (z.1 : Y) ∈ f '' (B₀ ∩ Metric.ball (x' : X) ((1 / 2 : ℝ) ^ (n + 1))) }
  have hW_open : ∀ i x', IsOpen (W i x') := fun i x' ↦ (hf_open _ (hB₀_open.inter
    Metric.isOpen_ball)).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hW_cov : ∀ i, (univ : Set ↥(U i)) ⊆ ⋃ x' : ↥(B i), W i x' := fun i ⟨_, hz⟩ _ ↦ by
    obtain ⟨x, hxBi, hfx⟩ := hz; exact mem_iUnion.mpr ⟨⟨x, hxBi⟩, ⟨x, ⟨hxBi.1, by simp⟩, hfx⟩⟩
  let γ : ∀ i : prev.idx, PartitionOfUnity ↥(B i) ↥(U i) univ := fun i ↦ Classical.choose
    (PartitionOfUnity.exists_isSubordinate isClosed_univ (W i) (hW_open i) (hW_cov i))
  have hγ_sub : ∀ i x', tsupport (γ i x') ⊆ W i x' := fun i ↦ Classical.choose_spec
    (PartitionOfUnity.exists_isSubordinate isClosed_univ (W i) (hW_open i) (hW_cov i))
  let βfun : (Σ i : prev.idx, ↥(B i)) → ↥(f '' B₀) → ℝ := fun j y ↦
    if hy : y ∈ U j.1 then prev.pou j.1 y * γ j.1 j.2 ⟨y, hy⟩ else 0
  have hβ_cont : ∀ j, Continuous (βfun j) := fun ⟨i, x'⟩ ↦
    continuous_of_continuous_on_open_zero_off (hU_open i) isClosed_closure (prev.subord i)
      (g := fun z : ↥(U i) ↦ prev.pou i z.1 * γ i x' z)
      (((prev.pou i).continuous.comp continuous_subtype_val).mul (γ i x').continuous)
      (fun y hy ↦ by simp only [βfun, hy, ↓reduceDIte])
      (fun y hy ↦ by
        have hαy : prev.pou i y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyU : y ∈ U i <;> simp [βfun, hyU, hαy])
  have hβ_lf : LocallyFinite fun j ↦ Function.support (βfun j) := by
    intro y₀; obtain ⟨S₀, hS₀⟩ := prev.pou.locallyFinite.exists_finset_support y₀
    have hloc_i : ∀ i : prev.idx, ∃ N ∈ 𝓝 y₀, ∃ T : Finset ↥(B i),
        ∀ y ∈ N, ∀ x' ∉ T, βfun ⟨i, x'⟩ y = 0 := fun i ↦ by
      by_cases hy₀ : y₀ ∈ U i
      · obtain ⟨T, hT⟩ := (γ i).locallyFinite.exists_finset_support ⟨y₀, hy₀⟩
        obtain ⟨O, hOT, hO_open, hyO⟩ := _root_.mem_nhds_iff.mp hT
        refine ⟨Subtype.val '' O, IsOpen.mem_nhds
          ((hU_open i).isOpenEmbedding_subtypeVal.isOpenMap _ hO_open) ⟨⟨y₀, hy₀⟩, hyO, rfl⟩,
          T, ?_⟩
        rintro y ⟨⟨z, hz⟩, hzO, rfl⟩ x' hx'
        have hγ0 : γ i x' ⟨z, hz⟩ = 0 := by by_contra hnz; exact hx' (hOT hzO hnz)
        simp [βfun, hz, hγ0]
      · refine ⟨(tsupport (prev.pou i))ᶜ, isClosed_closure.isOpen_compl.mem_nhds
          (fun hm ↦ hy₀ (prev.subord i hm)), ∅, fun y hy x' _ ↦ ?_⟩
        have hαy : prev.pou i y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyU : y ∈ U i <;> simp [βfun, hyU, hαy]
    choose N hN T hT using hloc_i
    refine ⟨{ y | Function.support (fun i ↦ prev.pou i y) ⊆ S₀ } ∩ ⋂ i ∈ S₀, N i,
      Filter.inter_mem hS₀ ((Filter.biInter_finset_mem S₀).mpr fun i _ ↦ hN i),
      (S₀.sigma T).finite_toSet.subset ?_⟩
    rintro ⟨i, x'⟩ ⟨y, hy_supp, hyM⟩
    have hiS₀ : i ∈ S₀ := hyM.1 (by
      rw [mem_support]; intro h0; apply hy_supp; by_cases hyU : y ∈ U i <;> simp [βfun, hyU, h0])
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
      ⟨hiS₀, by by_contra hx'; exact hy_supp (hT i y (mem_iInter₂.mp hyM.2 i hiS₀) x' hx')⟩)
  have hsum_i : ∀ (y : ↥(f '' B₀)) (i : prev.idx),
      (∑ j ∈ (hβ_lf.point_finite y).toFinset with j.1 = i, βfun j y) = prev.pou i y := by
    intro y i; by_cases hα0 : prev.pou i y = 0
    · rw [hα0]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hj
      by_cases hy : y ∈ U j.1 <;> simp [βfun, hy, hα0]
    · have hy : y ∈ U i := prev.subord i (subset_closure hα0)
      have h_bij : ∑ j ∈ (hβ_lf.point_finite y).toFinset with j.1 = i, βfun j y =
          ∑ x' ∈ (γ i).finsupport ⟨y, hy⟩, prev.pou i y * γ i x' ⟨y, hy⟩ := by
        refine Finset.sum_bij'
          (fun j hj ↦ cast (congrArg (fun k ↦ ↥(B k)) (Finset.mem_filter.mp hj).2) j.2)
          (fun x' _ ↦ ⟨i, x'⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨k, x'⟩ hj; obtain ⟨hj_supp, rfl⟩ := Finset.mem_filter.mp hj
          rw [Finite.mem_toFinset, mem_ofPred_eq, mem_support] at hj_supp
          simp only [βfun, hy, ↓reduceDIte, mul_ne_zero_iff] at hj_supp
          exact (γ k).mem_finsupport ⟨y, hy⟩ |>.mpr hj_supp.2
        · intro x' hx'; refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          rw [PartitionOfUnity.mem_finsupport, mem_support] at hx'
          rw [Finite.mem_toFinset, mem_ofPred_eq, mem_support]; simp [βfun, hy, hα0, hx']
        · rintro ⟨k, x'⟩ hj; obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hj; rfl
        · intro _ _; rfl
        · rintro ⟨k, x'⟩ hj; obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hj; simp [βfun, hy]
      rw [h_bij, ← Finset.mul_sum, (γ i).sum_finsupport (mem_univ _), mul_one]
  have hβ_sum_one : ∀ y : ↥(f '' B₀), ∑ᶠ j, βfun j y = 1 := fun y ↦ by
    have hmaps : MapsTo Sigma.fst ((hβ_lf.point_finite y).toFinset : Set (Σ i, ↥(B i)))
        (prev.pou.finsupport y) := by
      rintro ⟨i, x'⟩ hj; rw [Finset.mem_coe, Finite.mem_toFinset, mem_ofPred_eq, mem_support] at hj
      rw [Finset.mem_coe, PartitionOfUnity.mem_finsupport, mem_support]
      by_cases hy : y ∈ U i
      · simp only [βfun, hy, ↓reduceDIte, mul_ne_zero_iff] at hj; exact hj.1
      · simp [βfun, hy] at hj
    rw [finsum_eq_sum_of_support_subset (fun j ↦ βfun j y) (s := (hβ_lf.point_finite y).toFinset)
      (fun j hj ↦ Finset.mem_coe.mpr ((Finite.mem_toFinset _).mpr hj)),
      ← Finset.sum_fiberwise_of_maps_to (fun _ hj ↦ hmaps hj)]
    simp_rw [hsum_i y, prev.pou.sum_finsupport (mem_univ y)]
  let α' : PartitionOfUnity (Σ i : prev.idx, ↥(B i)) ↥(f '' B₀) univ :=
    { toFun := fun j ↦ ⟨βfun j, hβ_cont j⟩, locallyFinite' := hβ_lf
      nonneg' := fun ⟨i, x'⟩ y ↦ by
        by_cases hy : y ∈ U i
        · simpa [βfun, hy] using mul_nonneg (prev.pou.nonneg i y) ((γ i).nonneg x' ⟨y, hy⟩)
        · simp [βfun, hy]
      sum_eq_one' := fun y _ ↦ hβ_sum_one y, sum_le_one' := fun y ↦ (hβ_sum_one y).le }
  have hsub' : ∀ j : Σ i : prev.idx, ↥(B i), tsupport (α' j) ⊆
      Subtype.val ⁻¹' (f '' (B₀ ∩ Metric.ball (j.2 : X) ((1 / 2 : ℝ) ^ (n + 1)))) := by
    rintro ⟨i, x'⟩ y hy_tsupp
    have hsupp_sub : Function.support (α' ⟨i, x'⟩) ⊆ Function.support (prev.pou i) := by
      intro z hz; rw [mem_support] at hz ⊢; intro h0; apply hz
      by_cases hzU : z ∈ U i
      · change (if hz' : z ∈ U i then prev.pou i z * γ i x' ⟨z, hz'⟩ else 0) = 0; simp [hzU, h0]
      · change (if hz' : z ∈ U i then prev.pou i z * γ i x' ⟨z, hz'⟩ else 0) = 0; simp [hzU]
    have hyU : y ∈ U i := prev.subord i (closure_mono hsupp_sub hy_tsupp)
    change ⟨y, hyU⟩ ∈ W i x'; refine hγ_sub i x' ?_
    rw [tsupport, _root_.mem_closure_iff]; intro O hO hyO
    obtain ⟨z, hzO', hz_supp⟩ := _root_.mem_closure_iff.mp hy_tsupp (Subtype.val '' O)
      ((hU_open i).isOpenEmbedding_subtypeVal.isOpenMap _ hO) ⟨⟨y, hyU⟩, hyO, rfl⟩
    obtain ⟨w, hwO, rfl⟩ := hzO'; refine ⟨w, hwO, ?_⟩
    rw [mem_support] at hz_supp ⊢; intro h0; apply hz_supp
    change (if hw : w.1 ∈ U i then prev.pou i w.1 * γ i x' ⟨w.1, hw⟩ else 0) = 0; simp [w.2, h0]
  refine
    { next := ⟨Σ i : prev.idx, ↥(B i), fun j ↦ ⟨(j.2 : X), j.2.2.1⟩, α', hsub'⟩
      parent := Sigma.fst, dist_center := fun ⟨_, x'⟩ ↦ x'.2.2
      sum_fiber := fun {_} i y ↦ by
        have hfin_eq : α'.finsupport y = (hβ_lf.point_finite y).toFinset := by
          ext j; simp only [PartitionOfUnity.mem_finsupport, Finite.mem_toFinset, mem_ofPred_eq,
            mem_support]; exact Iff.rfl
        change (∑ j ∈ α'.finsupport y with j.1 = i, βfun j y) = prev.pou i y
        rw [hfin_eq]; convert hsum_i y i
      nz_imp := fun ⟨i, x'⟩ y hnz ↦ by
        by_cases hy : y ∈ U i
        · change (if hy' : y ∈ U i then prev.pou i y * γ i x' ⟨y, hy'⟩ else 0) ≠ 0 at hnz
          simp only [hy, ↓reduceDIte, mul_ne_zero_iff] at hnz; exact hnz.1
        · change (if hy' : y ∈ U i then prev.pou i y * γ i x' ⟨y, hy'⟩ else 0) ≠ 0 at hnz
          simp [hy] at hnz }

private noncomputable def fiberPOUTower {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf_open : IsOpenMap f) {B₀ : Set X} (hB₀_open : IsOpen B₀) :
    ∀ n : ℕ, FiberPOULevel f B₀ n
  | 0 => by
    classical
    let V : ↥B₀ → Set ↥(f '' B₀) := fun x ↦
      Subtype.val ⁻¹' (f '' (B₀ ∩ Metric.ball (x : X) ((1 / 2 : ℝ) ^ 0)))
    have hex := PartitionOfUnity.exists_isSubordinate isClosed_univ V
      (fun x ↦ (hf_open _ (hB₀_open.inter Metric.isOpen_ball)).preimage continuous_subtype_val)
      fun ⟨_, hy⟩ _ ↦ by
        obtain ⟨x, hxB₀, rfl⟩ := hy; exact mem_iUnion.mpr ⟨⟨x, hxB₀⟩, ⟨x, ⟨hxB₀, by simp⟩, rfl⟩⟩
    exact ⟨↥B₀, id, Classical.choose hex, Classical.choose_spec hex⟩
  | n + 1 => (fiberPOUStep hf_open hB₀_open n (fiberPOUTower hf_open hB₀_open n)).next

private lemma levelEval_abs_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {B₀ : Set X} [CompactSpace ↥(closure B₀)] {n : ℕ}
    (L : FiberPOULevel f B₀ n) (ψ : C(closure B₀, ℝ)) (y : ↥(f '' B₀)) :
    |∑ᶠ i : L.idx, L.pou i y * ψ ⟨(L.center i : X), subset_closure (L.center i).2⟩| ≤ ‖ψ‖ := by
  simp_rw [← smul_eq_mul]
  rw [← L.pou.sum_finsupport_smul_eq_finsum
    (fun i _ ↦ ψ ⟨(L.center i : X), subset_closure (L.center i).2⟩)]
  calc |∑ i ∈ L.pou.finsupport y,
          L.pou i y • ψ ⟨(L.center i : X), subset_closure (L.center i).2⟩|
      ≤ ∑ i ∈ L.pou.finsupport y,
          |L.pou i y * ψ ⟨(L.center i : X), subset_closure (L.center i).2⟩| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ L.pou.finsupport y, L.pou i y * ‖ψ‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (L.pou.nonneg i y)]
        exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (L.pou.nonneg i y)
    _ = ‖ψ‖ := by rw [← Finset.sum_mul, L.pou.sum_finsupport (mem_univ y), one_mul]

private noncomputable def levelEval {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {B₀ : Set X} [CompactSpace ↥(closure B₀)] (n : ℕ)
    (L : FiberPOULevel f B₀ n) : C(closure B₀, ℝ) →ₗ[ℝ] (↥(f '' B₀) →ᵇ ℝ) where
  toFun ψ :=
    { toFun := fun y ↦ ∑ᶠ i : L.idx, L.pou i y * ψ ⟨(L.center i : X), subset_closure (L.center i).2⟩
      continuous_toFun := L.pou.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const
      map_bounded' := ⟨2 * ‖ψ‖, fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans ((add_le_add (levelEval_abs_le L ψ y₁)
          (levelEval_abs_le L ψ y₂)).trans_eq (by ring))⟩ }
  map_add' ψ₁ ψ₂ := by
    ext y; have hfin := L.pou.locallyFinite.point_finite y
    have hsupp : ∀ φ : C(closure B₀, ℝ), (Function.support fun i : L.idx ↦
        L.pou i y * φ ⟨(L.center i : X), subset_closure (L.center i).2⟩).Finite :=
      fun φ ↦ hfin.subset fun i hi ↦ (mul_ne_zero_iff.mp hi).1
    change (∑ᶠ i : L.idx, L.pou i y * (ψ₁ _ + ψ₂ _)) =
      (∑ᶠ i : L.idx, L.pou i y * ψ₁ _) + (∑ᶠ i : L.idx, L.pou i y * ψ₂ _)
    simp_rw [mul_add]; exact finsum_add_distrib (hsupp ψ₁) (hsupp ψ₂)
  map_smul' c ψ := by
    ext y; change (∑ᶠ i : L.idx, L.pou i y * (c * ψ _)) = c * (∑ᶠ i : L.idx, L.pou i y * ψ _)
    simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, mul_finsum]

private lemma levelEval_step_dist_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf_open : IsOpenMap f) {B₀ : Set X} (hB₀_open : IsOpen B₀)
    [CompactSpace ↥(closure B₀)] (n : ℕ) {M : ℝ≥0} {ψ : C(closure B₀, ℝ)}
    (hψ : LipschitzWith M ψ) :
    dist (levelEval n (fiberPOUTower hf_open hB₀_open n) ψ)
      (levelEval (n + 1) (fiberPOUTower hf_open hB₀_open (n + 1)) ψ) ≤
        (M : ℝ) * (1 / 2 : ℝ) ^ n := by
  classical
  let L₀ := fiberPOUTower hf_open hB₀_open n
  let step := fiberPOUStep hf_open hB₀_open n L₀; let L₁ := step.next
  change dist (levelEval n L₀ ψ) (levelEval (n + 1) L₁ ψ) ≤ (M : ℝ) * (1 / 2 : ℝ) ^ n
  rw [BoundedContinuousFunction.dist_le (by positivity)]; intro y; rw [Real.dist_eq, abs_sub_comm]
  let c₀ : L₀.idx → ↥(closure B₀) := fun i ↦ ⟨(L₀.center i : X), subset_closure (L₀.center i).2⟩
  let c₁ : L₁.idx → ↥(closure B₀) := fun j ↦ ⟨(L₁.center j : X), subset_closure (L₁.center j).2⟩
  have hsum1 : levelEval (n + 1) L₁ ψ y = ∑ j ∈ L₁.pou.finsupport y, L₁.pou j y * ψ (c₁ j) := by
    change ∑ᶠ j : L₁.idx, L₁.pou j y * ψ (c₁ j) = _; simp_rw [← smul_eq_mul]
    exact (L₁.pou.sum_finsupport_smul_eq_finsum (fun j _ ↦ ψ (c₁ j))).symm
  have hsum0 : levelEval n L₀ ψ y =
      ∑ j ∈ L₁.pou.finsupport y, L₁.pou j y * ψ (c₀ (step.parent j)) := by
    have hLHS : levelEval n L₀ ψ y = ∑ i ∈ L₀.pou.finsupport y, L₀.pou i y * ψ (c₀ i) := by
      change ∑ᶠ i : L₀.idx, L₀.pou i y * ψ (c₀ i) = _; simp_rw [← smul_eq_mul]
      exact (L₀.pou.sum_finsupport_smul_eq_finsum (fun i _ ↦ ψ (c₀ i))).symm
    have hmaps : MapsTo step.parent (L₁.pou.finsupport y : Set L₁.idx) (L₀.pou.finsupport y) :=
      fun j hj ↦ (L₀.pou.mem_finsupport y).mpr (step.nz_imp j y ((L₁.pou.mem_finsupport y).mp hj))
    rw [hLHS, ← Finset.sum_fiberwise_of_maps_to (s := L₁.pou.finsupport y)
      (t := L₀.pou.finsupport y) (fun _ hj ↦ hmaps hj)
      (fun j ↦ L₁.pou j y * ψ (c₀ (step.parent j)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∑ j ∈ L₁.pou.finsupport y with step.parent j = i,
        L₁.pou j y * ψ (c₀ (step.parent j)) =
        (∑ j ∈ L₁.pou.finsupport y with step.parent j = i, L₁.pou j y) * ψ (c₀ i) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hinner, step.sum_fiber i y]
  rw [hsum1, hsum0, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ L₁.pou.finsupport y, (L₁.pou j y * ψ (c₁ j) - L₁.pou j y * ψ (c₀ (step.parent j)))|
      ≤ ∑ j ∈ L₁.pou.finsupport y, |L₁.pou j y * (ψ (c₁ j) - ψ (c₀ (step.parent j)))| := by
        simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ L₁.pou.finsupport y, L₁.pou j y * ((M : ℝ) * (1 / 2 : ℝ) ^ n) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (L₁.pou.nonneg j y)]
          refine mul_le_mul_of_nonneg_left ?_ (L₁.pou.nonneg j y)
          have hdist := hψ.dist_le_mul (c₁ j) (c₀ (step.parent j)); rw [Real.dist_eq] at hdist
          exact hdist.trans (mul_le_mul_of_nonneg_left (step.dist_center j).le M.2)
    _ = (M : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [← Finset.sum_mul, L₁.pou.sum_finsupport (mem_univ y), one_mul]

private noncomputable def localFiberLimit {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_open : IsOpenMap f) {B₀ : Set X}
    (hB₀_open : IsOpen B₀) (hK : IsCompact (closure B₀)) [CompactSpace ↥(closure B₀)] :
    { L : C(closure B₀, ℝ) →ₗ[ℝ] (↥(f '' B₀) →ᵇ ℝ) //
      (∀ ψ, ‖L ψ‖ ≤ ‖ψ‖) ∧ (∀ ψ, (∀ x, 0 ≤ ψ x) → ∀ y, 0 ≤ L ψ y) ∧ (∀ y, L 1 y = 1) ∧
      (∀ (y : ↥(f '' B₀)) (ψ : C(closure B₀, ℝ)),
        (∀ x : ↥(closure B₀), f x.1 = y.1 → ψ x = 0) → L ψ y = 0) } := by
  classical
  let F : ℕ → C(closure B₀, ℝ) →ₗ[ℝ] (↥(f '' B₀) →ᵇ ℝ) :=
    fun n ↦ levelEval n (fiberPOUTower hf_open hB₀_open n)
  have hF_bd : ∀ n (ψ : C(closure B₀, ℝ)), ‖F n ψ‖ ≤ ‖ψ‖ := fun n ψ ↦
    (BoundedContinuousFunction.norm_le (norm_nonneg ψ)).mpr fun y ↦ levelEval_abs_le _ ψ y
  have hcauchy : ∀ ψ : C(closure B₀, ℝ), CauchySeq (fun n ↦ F n ψ) := fun ψ ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (lipschitzSubalgebra ↥(closure B₀)) (lipschitzSubalgebra_separatesPoints ↥(closure B₀))
      ψ (ε / 3) (by positivity)
    obtain ⟨M, hM⟩ := g.2
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (cauchySeq_of_le_geometric (1 / 2) M (by norm_num)
      fun n ↦ levelEval_step_dist_le hf_open hB₀_open n hM) (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_err : dist (F m ψ) (F m g.1) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (hF_bd m (ψ - g.1)).trans_lt (by simpa [norm_sub_rev] using hg)
    have hn_err : dist (F n g.1) (F n ψ) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]; exact (hF_bd n (g.1 - ψ)).trans_lt hg
    calc dist (F m ψ) (F n ψ) ≤ dist (F m ψ) (F m g.1) + dist (F m g.1) (F n ψ) :=
          dist_triangle _ _ _
      _ ≤ dist (F m ψ) (F m g.1) + (dist (F m g.1) (F n g.1) + dist (F n g.1) (F n ψ)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hm_err (add_lt_add (hN m hm n hn) hn_err)
      _ = ε := by ring
  let Lfun : C(closure B₀, ℝ) → (↥(f '' B₀) →ᵇ ℝ) := fun ψ ↦ limUnder atTop (fun n ↦ F n ψ)
  have htend_pt : ∀ ψ y, Tendsto (fun n ↦ F n ψ y) atTop (𝓝 (Lfun ψ y)) := fun ψ y ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hcauchy ψ).tendsto_limUnder ε hε] with n hn
    exact (BoundedContinuousFunction.dist_coe_le_dist y).trans_lt hn
  let L : C(closure B₀, ℝ) →ₗ[ℝ] (↥(f '' B₀) →ᵇ ℝ) :=
    { toFun := Lfun
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext y; exact tendsto_nhds_unique (htend_pt (ψ₁ + ψ₂) y)
          (by simpa only [map_add, add_apply] using (htend_pt ψ₁ y).add (htend_pt ψ₂ y))
      map_smul' := fun c ψ ↦ by
        ext y; exact tendsto_nhds_unique (htend_pt (c • ψ) y)
          (by simpa only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply] using
            tendsto_const_nhds.mul (htend_pt ψ y)) }
  refine ⟨L, fun ψ ↦ (BoundedContinuousFunction.norm_le (norm_nonneg ψ)).mpr fun y ↦
    le_of_tendsto (htend_pt ψ y).abs (Eventually.of_forall fun n ↦
      (BoundedContinuousFunction.norm_coe_le_norm (F n ψ) y).trans (hF_bd n ψ)),
    fun ψ hψ y ↦ ge_of_tendsto (htend_pt ψ y) (Eventually.of_forall fun n ↦ by
      let T := fiberPOUTower hf_open hB₀_open n
      change 0 ≤ ∑ᶠ i : T.idx, T.pou i y * ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩
      exact finsum_nonneg fun i ↦ mul_nonneg (T.pou.nonneg i y) (hψ _)),
    fun y ↦ tendsto_nhds_unique (htend_pt 1 y) (by
      have h1 : ∀ n, F n 1 y = 1 := fun n ↦ by
        let T := fiberPOUTower hf_open hB₀_open n
        change (∑ᶠ i : T.idx, T.pou i y * (1 : C(closure B₀, ℝ)) _) = 1
        simp [T.pou.sum_eq_one (mem_univ y)]
      simp [h1]),
    fun y ψ hψ_zero ↦ ?_⟩
  by_contra hne
  let ε : ℝ := |L ψ y| / 2; have hε : 0 < ε := half_pos (abs_pos.mpr hne)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((htend_pt ψ y).abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hne))))
  have hex_n : ∀ k : ℕ, ∃ (z : X) (c : ↥B₀),
      f z = y.1 ∧ dist z c.1 < (1 / 2 : ℝ) ^ (k + N) ∧ ε < |ψ ⟨c.1, subset_closure c.2⟩| := by
    intro k; set n := k + N; set T := fiberPOUTower hf_open hB₀_open n
    have heq : F n ψ y = ∑ i ∈ T.pou.finsupport y,
        T.pou i y * ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩ := by
      change (∑ᶠ i : T.idx, T.pou i y * ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩) = _
      simp_rw [← smul_eq_mul]; exact (T.pou.sum_finsupport_smul_eq_finsum
        (fun i _ ↦ ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩)).symm
    have hgt : ε < |∑ i ∈ T.pou.finsupport y,
        T.pou i y * ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩| := by
      rw [← heq]; exact hN n (Nat.le_add_left N k)
    have hex_i : ∃ i ∈ T.pou.finsupport y,
        ε < |ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩| := by
      by_contra h_all; push Not at h_all
      have hbad : |∑ i ∈ T.pou.finsupport y,
          T.pou i y * ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩| ≤ ε := by
        calc |∑ i ∈ T.pou.finsupport y,
                T.pou i y * ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩|
            ≤ ∑ i ∈ T.pou.finsupport y,
                |T.pou i y * ψ ⟨(T.center i : X), subset_closure (T.center i).2⟩| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ T.pou.finsupport y, T.pou i y * ε := Finset.sum_le_sum fun i hi ↦ by
              rw [abs_mul, abs_of_nonneg (T.pou.nonneg i y)]
              exact mul_le_mul_of_nonneg_left (h_all i hi) (T.pou.nonneg i y)
          _ = ε := by rw [← Finset.sum_mul, T.pou.sum_finsupport (mem_univ y), one_mul]
      linarith
    obtain ⟨i, hi_supp, hi_gt⟩ := hex_i
    obtain ⟨z, ⟨_, hz_ball⟩, hfz⟩ :=
      T.subord i (subset_closure ((T.pou.mem_finsupport y).mp hi_supp))
    exact ⟨z, T.center i, hfz, hz_ball, hi_gt⟩
  choose z c hfz hdist hgt using hex_n
  obtain ⟨x_inf, hx_inf_K, φ, hφ_mono, hφ_lim⟩ :=
    hK.tendsto_subseq (fun k ↦ subset_closure (c k).2)
  have hz_lim : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 x_inf) := by
    rw [Metric.tendsto_nhds] at hφ_lim ⊢; intro δ hδ
    have hpow : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (φ k + N)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    filter_upwards [hφ_lim (δ / 2) (half_pos hδ),
      Metric.tendsto_nhds.mp hpow (δ / 2) (half_pos hδ)] with k hk1 hk2
    calc dist (z (φ k)) x_inf ≤ dist (z (φ k)) (c (φ k)).1 + dist (c (φ k)).1 x_inf :=
          dist_triangle _ _ _
      _ < (1 / 2 : ℝ) ^ (φ k + N) + δ / 2 := add_lt_add (hdist (φ k)) hk1
      _ < δ / 2 + δ / 2 := by gcongr; simpa [Real.dist_eq, abs_of_nonneg] using hk2
      _ = δ := add_halves δ
  have hfx_inf : f x_inf = y.1 := tendsto_nhds_unique ((hf_cont.continuousAt.tendsto).comp hz_lim)
    ((tendsto_const_nhds (x := y.1)).congr fun k ↦ (hfz (φ k)).symm)
  have hψ_sub_lim : Tendsto (fun k ↦ |ψ ⟨(c (φ k)).1, subset_closure (c (φ k)).2⟩|)
      atTop (𝓝 |ψ ⟨x_inf, hx_inf_K⟩|) :=
    (ψ.continuous.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hφ_lim)).abs
  rw [hψ_zero ⟨x_inf, hx_inf_K⟩ hfx_inf, abs_zero] at hψ_sub_lim
  linarith [ge_of_tendsto hψ_sub_lim (Eventually.of_forall fun k ↦ (hgt (φ k)).le)]

private noncomputable def localFiberExt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_open : IsOpenMap f) {B₀ : Set X}
    (hB₀_open : IsOpen B₀) (hK : IsCompact (closure B₀)) [CompactSpace ↥(closure B₀)] :
    { Λ : Y → C(closure B₀, ℝ) →ₗ[ℝ] ℝ //
      (∀ ψ, Continuous (fun y ↦ Λ y ψ)) ∧ (∀ y ψ, |Λ y ψ| ≤ ‖ψ‖) ∧
      (∀ y ψ, (∀ x, 0 ≤ ψ x) → 0 ≤ Λ y ψ) ∧ (∀ y ∈ f '' B₀, 0 < Λ y 1) ∧
      (∀ y ψ, (∀ x : ↥(closure B₀), f x.1 = y → ψ x = 0) → Λ y ψ = 0) } := by
  classical
  obtain ⟨L, hL_norm, hL_pos, hL_one, hL_zero⟩ := localFiberLimit hf_cont hf_open hB₀_open hK
  let U : Set Y := f '' B₀; have hU_open : IsOpen U := hf_open B₀ hB₀_open
  let θ : Y → ℝ := fun y ↦ if Uᶜ.Nonempty then min 1 (Metric.infDist y Uᶜ) else 1
  have hθ_cont : Continuous θ := by
    by_cases hne : Uᶜ.Nonempty
    · simp only [θ, hne, ↓reduceIte]; exact continuous_const.min (Metric.continuous_infDist_pt Uᶜ)
    · simp only [θ, hne, ↓reduceIte]; exact continuous_const
  have hθ_nonneg : ∀ y, 0 ≤ θ y := fun y ↦ by
    by_cases hne : Uᶜ.Nonempty <;> simp [θ, hne, Metric.infDist_nonneg]
  have hθ_le_one : ∀ y, θ y ≤ 1 := fun y ↦ by by_cases hne : Uᶜ.Nonempty <;> simp [θ, hne]
  have hθ_pos_iff : ∀ y, 0 < θ y ↔ y ∈ U := fun y ↦ by
    by_cases hne : Uᶜ.Nonempty
    · simp only [θ, hne, ↓reduceIte, lt_min_iff, zero_lt_one, true_and]
      rw [← hU_open.isClosed_compl.notMem_iff_infDist_pos hne, mem_compl_iff, not_not]
    · simp only [θ, hne, ↓reduceIte, zero_lt_one, true_iff]; by_contra hyU; exact hne ⟨y, hyU⟩
  let Λ : Y → C(closure B₀, ℝ) →ₗ[ℝ] ℝ := fun y ↦
    { toFun := fun ψ ↦ if hy : y ∈ U then θ y * L ψ ⟨y, hy⟩ else 0
      map_add' := fun ψ₁ ψ₂ ↦ by by_cases hy : y ∈ U <;> simp [hy, map_add, mul_add]
      map_smul' := fun c ψ ↦ by by_cases hy : y ∈ U <;> simp [hy, map_smul, smul_eq_mul]; ring }
  have hΛ_bd_θ : ∀ y ψ, |Λ y ψ| ≤ θ y * ‖ψ‖ := fun y ψ ↦ by
    by_cases hy : y ∈ U
    · simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, hy, ↓reduceDIte,
        abs_mul, abs_of_nonneg (hθ_nonneg y)]
      exact mul_le_mul_of_nonneg_left
        ((BoundedContinuousFunction.norm_coe_le_norm (L ψ) ⟨y, hy⟩).trans (hL_norm ψ))
        (hθ_nonneg y)
    · simp [Λ, hy, mul_nonneg (hθ_nonneg y) (norm_nonneg ψ)]
  refine ⟨Λ, fun ψ ↦ continuous_iff_continuousAt.mpr fun y₀ ↦ ?_,
    fun y ψ ↦ (hΛ_bd_θ y ψ).trans (mul_le_of_le_one_left (norm_nonneg ψ) (hθ_le_one y)),
    fun y ψ hψ ↦ by
      by_cases hy : y ∈ U
      · simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, hy, ↓reduceDIte]
        exact mul_nonneg (hθ_nonneg y) (hL_pos ψ hψ ⟨y, hy⟩)
      · simp [Λ, hy],
    fun y hy ↦ by
      have hyU : y ∈ U := hy
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, hyU, ↓reduceDIte, hL_one ⟨y, hyU⟩, mul_one]
      exact (hθ_pos_iff y).mpr hy,
    fun y ψ hψ_zero ↦ by
      by_cases hy : y ∈ U
      · simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, hy, ↓reduceDIte,
          hL_zero ⟨y, hy⟩ ψ hψ_zero, mul_zero]
      · simp [Λ, hy]⟩
  by_cases hy₀ : y₀ ∈ U
  · have hcon : ContinuousOn (fun y ↦ Λ y ψ) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict (fun y ↦ Λ y ψ) = fun z : ↥U ↦ θ z.1 * L ψ z := by
        ext z; simp [Set.domRestrict_apply, Λ, z.2]
      have hprod : Continuous (fun z : ↥U ↦ θ z.1 * L ψ z) :=
        (hθ_cont.comp continuous_subtype_val).mul (L ψ).continuous
      simpa only [heq] using hprod
    exact hcon.continuousAt (hU_open.mem_nhds hy₀)
  · have hΛ₀ : Λ y₀ ψ = 0 := by simp [Λ, hy₀]
    rw [ContinuousAt, hΛ₀, Metric.tendsto_nhds]; intro ε hε
    have hθ₀ : θ y₀ = 0 := le_antisymm (not_lt.mp ((hθ_pos_iff y₀).not.mpr hy₀)) (hθ_nonneg _)
    have hθ_tend : Tendsto (fun y ↦ θ y * ‖ψ‖) (𝓝 y₀) (𝓝 0) := by
      simpa [hθ₀] using (hθ_cont.continuousAt (x := y₀)).tendsto.mul tendsto_const_nhds
    filter_upwards [Metric.tendsto_nhds.mp hθ_tend ε hε] with y hy
    rw [Real.dist_eq, sub_zero] at hy ⊢
    rw [abs_of_nonneg (mul_nonneg (hθ_nonneg y) (norm_nonneg ψ))] at hy
    exact (hΛ_bd_θ y ψ).trans_lt hy

private lemma exists_countable_compact_basis {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X] :
    ∃ B : ℕ → Set X, (∀ m, IsOpen (B m)) ∧ (∀ m, (B m).Nonempty) ∧
      (∀ m, IsCompact (closure (B m))) ∧
      ∀ (W : Set X) (x : X), IsOpen W → x ∈ W → ∃ m, x ∈ B m ∧ closure (B m) ⊆ W := by
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  let S : Set (Set X) := { U ∈ ℬ | U.Nonempty ∧ IsCompact (closure U) }
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨V, hV_open, hxV, -, hV_comp⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton isOpen_univ (subset_univ {x₀})
    obtain ⟨U, hUℬ, hxU, hUV⟩ := hℬ_basis.exists_subset_of_mem_open (hxV rfl) hV_open
    exact ⟨U, hUℬ, ⟨x₀, hxU⟩, hV_comp.of_isClosed_subset isClosed_closure (closure_mono hUV)⟩
  have : Countable ↥S := (hℬ_cnt.mono (sep_subset _ _)).to_subtype
  have : Nonempty ↥S := hS_ne.coe_sort
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ↥S
  refine ⟨fun m ↦ (e m : Set X), fun m ↦ hℬ_basis.isOpen (e m).2.1, fun m ↦ (e m).2.2.1,
    fun m ↦ (e m).2.2.2, fun W x hW hxW ↦ ?_⟩
  obtain ⟨V, hV_open, hxV, hVW, hV_comp⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hW (singleton_subset_iff.mpr hxW)
  obtain ⟨U, hUℬ, hxU, hUV⟩ := hℬ_basis.exists_subset_of_mem_open (hxV rfl) hV_open
  obtain ⟨m, hm⟩ := he_surj ⟨U, hUℬ, ⟨x, hxU⟩,
    hV_comp.of_isClosed_subset isClosed_closure (closure_mono hUV)⟩
  refine ⟨m, ?_⟩; dsimp only; rw [congrArg Subtype.val hm]
  exact ⟨hxU, (closure_mono hUV).trans hVW⟩

/-- **Blanchard's continuous full fiber system theorem**: every continuous open surjection
`f : X → Y` between second countable locally compact Hausdorff spaces admits a
`ContinuousFiberSystem f`. -/
theorem exists_continuousFiberSystem {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [SecondCountableTopology X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] {f : X → Y} (hf_cont : Continuous f)
    (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    Nonempty (ContinuousFiberSystem f) := by
  rcases isEmpty_or_nonempty X with hX_empty | _
  · have hY_empty : IsEmpty Y := ⟨fun y ↦ (hf_surj y).elim fun x _ ↦ hX_empty.false x⟩
    exact ⟨⟨fun y ↦ hY_empty.elim y, fun _ ↦ continuous_of_discreteTopology,
      fun y _ _ ↦ hY_empty.elim y, fun y _ _ _ ↦ hY_empty.elim y⟩⟩
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨B, hB_open, hB_ne, hB_comp, hB_basis⟩ := exists_countable_compact_basis (X := X)
  have hKc : ∀ m, CompactSpace ↥(closure (B m)) :=
    fun m ↦ isCompact_iff_compactSpace.mp (hB_comp m)
  let Λ := fun m ↦ @localFiberExt _ _ _ _ f hf_cont hf_open (B m) (hB_open m) (hB_comp m) (hKc m)
  let evalFun : Y → C_c(X, ℝ) → ℝ := fun y (φ : C_c(X, ℝ)) ↦
    ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * (Λ m).1 y (φ.toContinuousMap.restrict (closure (B m)))
  have hterm_bd : ∀ (φ : C_c(X, ℝ)) (m : ℕ) (y : Y),
      ‖(1 / 2 : ℝ) ^ (m + 1) * (Λ m).1 y (φ.toContinuousMap.restrict (closure (B m)))‖ ≤
        ‖φ.toBoundedContinuousFunction‖ * (1 / 2 : ℝ) ^ (m + 1) := fun φ m y ↦ by
    have : CompactSpace ↥(closure (B m)) := hKc m
    have hrest : ‖φ.toContinuousMap.restrict (closure (B m))‖ ≤
        ‖φ.toBoundedContinuousFunction‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      fun x ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm x.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm ‖_‖]
    exact mul_le_mul_of_nonneg_left (((Λ m).2.2.1 y _).trans hrest) (by positivity)
  have hsumm_bd : ∀ φ : C_c(X, ℝ),
      Summable (fun m : ℕ ↦ ‖φ.toBoundedContinuousFunction‖ * (1 / 2 : ℝ) ^ (m + 1)) := fun φ ↦
    Summable.mul_left _ (by simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ))
  have hsumm : ∀ y (φ : C_c(X, ℝ)), Summable (fun m : ℕ ↦
      (1 / 2 : ℝ) ^ (m + 1) * (Λ m).1 y (φ.toContinuousMap.restrict (closure (B m)))) :=
    fun y φ ↦ Summable.of_norm_bounded (hsumm_bd φ) (fun m ↦ hterm_bd φ m y)
  let functional : Y → (C_c(X, ℝ) →ₚ[ℝ] ℝ) := fun y ↦ PositiveLinearMap.mk₀
    { toFun := fun φ ↦ evalFun y φ
      map_add' := fun φ₁ φ₂ ↦ by
        dsimp only [evalFun]
        have hadd : ∀ m, (Λ m).1 y ((φ₁ + φ₂).toContinuousMap.restrict (closure (B m))) =
            (Λ m).1 y (φ₁.toContinuousMap.restrict (closure (B m))) +
              (Λ m).1 y (φ₂.toContinuousMap.restrict (closure (B m))) := fun m ↦ by
          rw [← map_add ((Λ m).1 y)]; rfl
        simp_rw [hadd, mul_add]; exact Summable.tsum_add (hsumm y φ₁) (hsumm y φ₂)
      map_smul' := fun c φ ↦ by
        dsimp only [evalFun]
        have hsmul : ∀ m, (Λ m).1 y ((c • φ).toContinuousMap.restrict (closure (B m))) =
            c * (Λ m).1 y (φ.toContinuousMap.restrict (closure (B m))) := fun m ↦ by
          rw [← smul_eq_mul, ← map_smul ((Λ m).1 y)]; rfl
        simp_rw [hsmul, mul_left_comm]; exact (hsumm y φ).tsum_mul_left c }
    (fun φ hφ ↦ tsum_nonneg fun m ↦ mul_nonneg (by positivity) ((Λ m).2.2.2.1 y _ fun x ↦ hφ x.1))
  refine ⟨{
    functional := functional
    continuous_apply := fun φ ↦ continuous_tsum
      (fun m ↦ continuous_const.mul ((Λ m).2.1 _)) (hsumm_bd φ) (fun m y ↦ hterm_bd φ m y)
    eq_zero_of_eq_zero_on_fiber := fun y φ hφ_zero ↦ by
      have hm_zero : ∀ m, (Λ m).1 y (φ.toContinuousMap.restrict (closure (B m))) = 0 :=
        fun m ↦ (Λ m).2.2.2.2.2 y _ fun x hx ↦ hφ_zero x.1 hx
      change evalFun y φ = 0; dsimp only [evalFun]; simp [hm_zero]
    pos_of_pos_on_fiber := fun y φ hφ_nn ⟨x₀, hx₀y, hx₀_pos⟩ ↦ ?_ }⟩
  obtain ⟨m, hx₀Bm, hBmW⟩ := hB_basis { x : X | 0 < φ x } x₀
    (isOpen_lt continuous_const φ.continuous) hx₀_pos
  have : CompactSpace ↥(closure (B m)) := hKc m
  obtain ⟨xmin, hxminK, hxmin⟩ := (hB_comp m).exists_isMinOn
    ((hB_ne m).mono subset_closure) φ.continuous.continuousOn
  have hle_φ : φ xmin • (1 : C(closure (B m), ℝ)) ≤ φ.toContinuousMap.restrict (closure (B m)) :=
    fun x ↦ by simpa using hxmin x.2
  have hlin_pos : 0 < (Λ m).1 y (φ.toContinuousMap.restrict (closure (B m))) := by
    have hdiff_nn := (Λ m).2.2.2.1 y
      (φ.toContinuousMap.restrict (closure (B m)) - φ xmin • (1 : C(closure (B m), ℝ)))
      fun x ↦ sub_nonneg.mpr (hle_φ x)
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at hdiff_nn
    exact lt_of_lt_of_le (mul_pos (hBmW hxminK) ((Λ m).2.2.2.2.1 y ⟨x₀, hx₀Bm, hx₀y⟩)) hdiff_nn
  exact (mul_pos (by positivity) hlin_pos).trans_le ((hsumm y φ).le_tsum m fun k _ ↦
    mul_nonneg (by positivity) ((Λ k).2.2.2.1 y _ fun x ↦ hφ_nn x.1))

end Existence

/-! ### 5. Proper-Support Fiber Cutoff Function -/

/-- For any continuous open surjection `f : X → Y` between second countable locally compact
Hausdorff spaces, there exists a continuous nonnegative function `h : X → ℝ` that is strictly
positive at some point of every fiber `f ⁻¹' {y}` and such that `f ⁻¹' K ∩ tsupport h` is
compact for every compact `K ⊆ Y`. -/
theorem exists_proper_cutoff_of_open_surjection {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] [SecondCountableTopology Y] {f : X → Y}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    ∃ h : X → ℝ, Continuous h ∧ (∀ x : X, 0 ≤ h x) ∧
      (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K ∩ tsupport h)) ∧
      (∀ y : Y, ∃ x : X, f x = y ∧ 0 < h x) := by
  classical
  rcases isEmpty_or_nonempty X with hX_empty | _
  · refine ⟨fun _ ↦ 0, continuous_zero, fun _ ↦ le_rfl, fun K _ ↦ ?_, fun y ↦ ?_⟩
    · rw [Set.eq_empty_of_isEmpty (f ⁻¹' K ∩ tsupport (fun _ : X ↦ (0 : ℝ)))]
      exact isCompact_empty
    · obtain ⟨x, _⟩ := hf_surj y; exact hX_empty.elim x
  let L : CompactExhaustion Y := (CompactExhaustion.choice Y).shiftr.shiftr
  let M : ℕ → Set Y := fun n ↦ L (n + 2) \ interior (L (n + 1))
  have hM_comp : ∀ n, IsCompact (M n) := fun n ↦ (L.isCompact (n + 2)).diff isOpen_interior
  have hM_sub : ∀ n, M n ⊆ (L n)ᶜ := fun n _ hy hyL ↦ hy.2 (L.subset_interior_succ n hyL)
  have hM_cover : ∀ y : Y, ∃ n : ℕ, y ∈ M n := fun y ↦ by
    have hfind_ge : 2 ≤ L.find y := by
      have hm := L.mem_find y; by_contra hlt
      rcases (by omega : L.find y = 0 ∨ L.find y = 1) with h0 | h1
      · rw [h0] at hm; exact hm
      · rw [h1] at hm; exact hm
    refine ⟨L.find y - 2, ?_, fun hy_int ↦ ?_⟩
    · rw [Nat.sub_add_cancel hfind_ge]; exact L.mem_find y
    · exact (by rw [L.mem_iff_find_le]; omega : y ∉ L (L.find y - 2 + 1)) (interior_subset hy_int)
  have hstep : ∀ n : ℕ, ∃ (s : Finset ↥(M n)) (φ : ↥(M n) → C_c(X, ℝ)),
      (∀ y, 0 ≤ φ y) ∧ (∀ y, tsupport (φ y) ⊆ f ⁻¹' (L n)ᶜ) ∧
      (∀ z ∈ M n, ∃ y ∈ s, ∃ x : X, f x = z ∧ 0 < φ y x) := fun n ↦ by
    have hOn : IsOpen (L n)ᶜ := (L.isCompact n).isClosed.isOpen_compl
    have hpt : ∀ y : ↥(M n), ∃ φ : C_c(X, ℝ), (0 ≤ φ) ∧ tsupport φ ⊆ f ⁻¹' (L n)ᶜ ∧
        ∃ x : X, f x = y.1 ∧ 0 < φ x := fun y ↦ by
      obtain ⟨x₀, hx₀⟩ := hf_surj y.1
      obtain ⟨φ₀, hφ₀_one, hφ₀_comp, hφ₀_supp, hφ₀_Icc⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton
          (hOn.preimage hf_cont)
          (singleton_subset_iff.mpr (by rw [mem_preimage, hx₀]; exact hM_sub n y.2))
      refine ⟨⟨φ₀, hasCompactSupport_def.mpr hφ₀_comp⟩, fun x ↦ (hφ₀_Icc x).1, hφ₀_supp,
        x₀, hx₀, ?_⟩
      change 0 < φ₀ x₀; rw [hφ₀_one rfl]; exact zero_lt_one
    choose φ hφ_nn hφ_supp hx_ex using hpt
    obtain ⟨s, hs⟩ := (hM_comp n).elim_finite_subcover (fun y ↦ f '' { x : X | 0 < φ y x })
      (fun y ↦ hf_open _ (isOpen_lt continuous_const (φ y).continuous)) fun z hz ↦ by
        obtain ⟨x, hfx, hx_pos⟩ := hx_ex ⟨z, hz⟩; exact mem_iUnion.mpr ⟨⟨z, hz⟩, x, hx_pos, hfx⟩
    refine ⟨s, φ, hφ_nn, hφ_supp, fun z hz ↦ ?_⟩
    obtain ⟨y, hy, x, hx_pos, hfx⟩ := mem_iUnion₂.mp (hs hz); exact ⟨y, hy, x, hfx, hx_pos⟩
  choose s φ hφ_nn hφ_supp hs_pos using hstep
  let g : ℕ → C_c(X, ℝ) := fun n ↦ ∑ y ∈ s n, φ n y
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) / (‖(g n).toBoundedContinuousFunction‖ + 1)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  let hn : ℕ → C_c(X, ℝ) := fun n ↦ c n • g n
  have hn_nonneg : ∀ n x, 0 ≤ hn n x := fun n x ↦ by
    change 0 ≤ c n * (∑ y ∈ s n, φ n y) x; rw [CompactlySupportedContinuousMap.sum_apply]
    exact mul_nonneg (hc_pos n).le (Finset.sum_nonneg fun y _ ↦ hφ_nn n y x)
  have hn_bound : ∀ n x, ‖hn n x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn_nonneg n x)]; change c n * g n x ≤ (1 / 2 : ℝ) ^ (n + 1)
    have hg_le : g n x ≤ ‖(g n).toBoundedContinuousFunction‖ :=
      le_trans (le_abs_self _) ((g n).toBoundedContinuousFunction.norm_coe_le_norm x)
    have hden : 0 < ‖(g n).toBoundedContinuousFunction‖ + 1 := by positivity
    calc c n * g n x ≤ c n * (‖(g n).toBoundedContinuousFunction‖ + 1) :=
          mul_le_mul_of_nonneg_left (hg_le.trans (le_add_of_nonneg_right zero_le_one)) (hc_pos n).le
      _ = (1 / 2 : ℝ) ^ (n + 1) := by dsimp [c]; field_simp [hden.ne']
  have hsumm_pow : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)
  have hsumm_x : ∀ x : X, Summable (fun n ↦ hn n x) :=
    fun x ↦ Summable.of_norm_bounded hsumm_pow (fun n ↦ hn_bound n x)
  let h : X → ℝ := fun x ↦ ∑' n : ℕ, hn n x
  refine ⟨h, continuous_tsum (fun n ↦ (hn n).continuous) hsumm_pow hn_bound,
    fun x ↦ tsum_nonneg fun n ↦ hn_nonneg n x, ?_, ?_⟩
  · intro K hK; obtain ⟨N, hKN⟩ := L.exists_superset_of_isCompact hK
    let U : Set X := f ⁻¹' interior (L (N + 1))
    let C : Set X := ⋃ n ∈ Finset.range (N + 1), tsupport (hn n)
    have hC_comp : IsCompact C :=
      (Finset.range (N + 1)).finite_toSet.isCompact_biUnion fun n _ ↦ (hn n).hasCompactSupport
    have hU_zero : ∀ z ∈ U, ∀ n ≥ N + 1, hn n z = 0 := fun z hz n hnN ↦ by
      have hfz_not : z ∉ f ⁻¹' (L n)ᶜ := fun hm ↦ hm (L.subset hnN (interior_subset hz))
      have hg_zero : g n z = 0 := by
        change (∑ y ∈ s n, φ n y) z = 0; rw [CompactlySupportedContinuousMap.sum_apply]
        exact Finset.sum_eq_zero fun y _ ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hfz_not (hφ_supp n y hm)
      change c n * g n z = 0; rw [hg_zero, mul_zero]
    have htsupp_sub : f ⁻¹' K ∩ tsupport h ⊆ C := fun x ⟨hxK, hx_tsupp⟩ ↦ by
      by_contra hxC
      obtain ⟨z, ⟨hzU, hzC⟩, hz_supp⟩ := _root_.mem_closure_iff.mp hx_tsupp (U ∩ Cᶜ)
        ((isOpen_interior.preimage hf_cont).inter hC_comp.isClosed.isOpen_compl)
        ⟨L.subset_interior_succ N (hKN hxK), hxC⟩
      have hz_eq : h z = ∑ n ∈ Finset.range (N + 1), hn n z :=
        tsum_eq_sum fun n hn_not ↦ hU_zero z hzU n (by simpa using hn_not)
      have hsum_zero : ∑ n ∈ Finset.range (N + 1), hn n z = 0 := Finset.sum_eq_zero fun n hn_m ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hzC (mem_biUnion hn_m hm)
      rw [mem_support, hz_eq, hsum_zero] at hz_supp; exact hz_supp rfl
    exact hC_comp.of_isClosed_subset
      ((hK.isClosed.preimage hf_cont).inter isClosed_closure) htsupp_sub
  · intro y; obtain ⟨n, hyn⟩ := hM_cover y; obtain ⟨j, hj, x, hfx, hx_pos⟩ := hs_pos n y hyn
    refine ⟨x, hfx, ?_⟩
    have hg_pos : 0 < g n x := by
      change 0 < (∑ y ∈ s n, φ n y) x; rw [CompactlySupportedContinuousMap.sum_apply]
      exact Finset.sum_pos' (fun y _ ↦ hφ_nn n y x) ⟨j, hj, hx_pos⟩
    exact (mul_pos (hc_pos n) hg_pos).trans_le ((hsumm_x x).le_tsum n fun m _ ↦ hn_nonneg m x)

end Papers.arxiv_2203_15620
