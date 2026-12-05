module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucio Guerra, "Note about holomorphic maps
   on a compact Riemann surface", arXiv:2201.09289, https://arxiv.org/abs/2201.09289. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Biholomorphic Rigidity from Infinitely Many Common Fibres

Formalization of Section 2 of `arXiv:2201.09289`: if `f : X → Y` and `f' : X → Y'` are finite
holomorphic maps of the same degree `d` from a compact connected Riemann surface `X` to compact
connected Hausdorff Riemann surfaces `Y` and `Y'`, and there exist infinitely many pairs
`(y, y') ∈ Y × Y'` with `f^*(y) = f'^*(y')`, then there exists a biholomorphic isomorphism
`g : Y ≃ₘ Y'` such that `f' = g ∘ f`.

## Main declarations

* `Papers.«arxiv-2201.09289».symFiberMap`, `symFiberMap_injective`: the injective map
  `Y → Sym X (degree f)` sending `y` to the fibre multiset of `f` over `y`.
* `Papers.«arxiv-2201.09289».divisorPullback_ofPoint_eq_iff_fiberMultiset_eq`: equivalence
  between equality of pullback point divisors `f^*(y) = f'^*(y')` and equality of fibre
  multisets.
* `Papers.«arxiv-2201.09289».exists_biholomorph_of_infinite_common_fibres`: existence of a
  biholomorphism `g : Y ≃ₘ Y'` with `g ∘ f = f'` whenever `f` and `f'` share infinitely many
  fibres.

## Source correspondence

* `main.tex` (`arXiv:2201.09289`), Section 2 (`\label{preliminary}`).
-/

@[expose] public section

open Filter Function IsManifold Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2201_09289

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

universe u

section SymmetricProduct

variable {X Y Y' : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Y'] [ChartedSpace ℂ Y']
  [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℂ) 1 Y']
  [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y]
  [T2Space Y'] [PreconnectedSpace Y']

/-- The induced map `Y → Sym X (degree f)` sending `y` to the fibre multiset of `f` over `y`. -/
noncomputable def symFiberMap (f : FiniteHolomorphicMap X Y) : Y → Sym X (degree f) :=
  fun y ↦ ⟨fiberMultiset f y, f.card_fiberMultiset y⟩

/-- The induced map `symFiberMap f : Y → Sym X (degree f)` is injective. -/
theorem symFiberMap_injective (f : FiniteHolomorphicMap X Y) :
    Function.Injective (symFiberMap f) := by
  intro y₁ y₂ h
  have hm : fiberMultiset f y₁ = fiberMultiset f y₂ := congrArg Subtype.val h
  obtain ⟨x, hx⟩ := f.surjective y₁
  have hmem₁ : x ∈ fiberMultiset f y₁ :=
    (mem_fiberMultiset (f.finite_fiber y₁)).2 ⟨hx, localMultiplicity_pos f x⟩
  rw [hm, mem_fiberMultiset (f.finite_fiber y₂)] at hmem₁
  exact hx.symm.trans hmem₁.1

omit [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y] [T2Space Y']
  [PreconnectedSpace Y'] in
/-- Pullback point divisors `f^*(y)` and `f'^*(y')` agree if and only if the fibre multisets
`fiberMultiset f y` and `fiberMultiset f' y'` agree. -/
theorem divisorPullback_ofPoint_eq_iff_fiberMultiset_eq
    (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y') (y : Y) (y' : Y') :
    divisorPullback f (WeilDivisor.ofPoint y) = divisorPullback f' (WeilDivisor.ofPoint y') ↔
      fiberMultiset f y = fiberMultiset f' y' := by
  classical
  constructor
  · intro h
    ext x
    have hcoeff := congrArg (fun D : WeilDivisor X ↦ WeilDivisor.coeff D x) h
    rw [coeff_divisorPullback, coeff_divisorPullback] at hcoeff
    rw [count_fiberMultiset (f.finite_fiber y), count_fiberMultiset (f'.finite_fiber y')]
    by_cases hxy : f x = y <;> by_cases hxy' : f' x = y'
    · simp only [hxy, hxy', WeilDivisor.coeff_ofPoint_self, mul_one, ↓reduceIte] at hcoeff ⊢
      exact Int.ofNat.inj hcoeff
    · rw [hxy, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hxy',
        mul_one, mul_zero] at hcoeff
      have := localMultiplicity_pos f x
      omega
    · rw [hxy', WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hxy,
        mul_one, mul_zero] at hcoeff
      have := localMultiplicity_pos f' x
      omega
    · simp [hxy, hxy']
  · intro h
    apply WeilDivisor.ext
    intro x
    have hcnt := congrArg (fun m : Multiset X ↦ m.count x) h
    rw [count_fiberMultiset (f.finite_fiber y), count_fiberMultiset (f'.finite_fiber y')] at hcnt
    rw [coeff_divisorPullback, coeff_divisorPullback]
    by_cases hxy : f x = y <;> by_cases hxy' : f' x = y'
    · simp only [hxy, hxy', ↓reduceIte, WeilDivisor.coeff_ofPoint_self, mul_one] at hcnt ⊢
      exact congrArg Nat.cast hcnt
    · simp only [hxy, hxy', ↓reduceIte] at hcnt
      have := localMultiplicity_pos f x
      omega
    · simp only [hxy, hxy', ↓reduceIte] at hcnt
      have := localMultiplicity_pos f' x
      omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hxy, WeilDivisor.coeff_ofPoint_of_ne hxy',
        mul_zero, mul_zero]

omit [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [PreconnectedSpace Y] in
/-- If there are infinitely many pairs `(y, y') ∈ Y × Y'` with `f^*(y) = f'^*(y')`, then the
projection onto `Y` of such points is infinite. -/
theorem commonFibre_left_infinite (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y')
    (hinf : { p : Y × Y' | divisorPullback f (WeilDivisor.ofPoint p.1) =
      divisorPullback f' (WeilDivisor.ofPoint p.2) }.Infinite) :
    { y : Y | ∃ y' : Y', divisorPullback f (WeilDivisor.ofPoint y) =
      divisorPullback f' (WeilDivisor.ofPoint y') }.Infinite := by
  intro hfin
  let S := { y : Y | ∃ y' : Y', divisorPullback f (WeilDivisor.ofPoint y) =
    divisorPullback f' (WeilDivisor.ofPoint y') }
  let T (y : Y) := { y' : Y' | divisorPullback f (WeilDivisor.ofPoint y) =
    divisorPullback f' (WeilDivisor.ofPoint y') }
  have hTfin : ∀ y : Y, (T y).Finite := by
    intro y
    refine Set.Subsingleton.finite fun y₁' hy₁' y₂' hy₂' ↦ symFiberMap_injective f' ?_
    exact Subtype.ext ((divisorPullback_ofPoint_eq_iff_fiberMultiset_eq f' f' y₁' y₂').1
      (hy₁'.symm.trans hy₂'))
  have hsub : { p : Y × Y' | divisorPullback f (WeilDivisor.ofPoint p.1) =
      divisorPullback f' (WeilDivisor.ofPoint p.2) } ⊆
      ⋃ y ∈ S, ({y} : Set Y) ×ˢ T y := by
    rintro ⟨y, y'⟩ hp
    refine mem_iUnion₂.2 ⟨y, ⟨y', hp⟩, mem_singleton y, hp⟩
  exact hinf ((hfin.biUnion fun y _ ↦ (finite_singleton y).prod (hTfin y)).subset hsub)

end SymmetricProduct

section TopologyHelpers

/-- Every infinite subset `E` of a compact space admits a point `x₀` every neighborhood of which
meets `E` infinitely often. -/
private theorem exists_clusterPoint_of_infinite {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {E : Set X} (hE : E.Infinite) : ∃ x₀ : X, ∀ U ∈ 𝓝 x₀, (U ∩ E).Infinite := by
  by_contra! hall
  choose U hU hUfin using hall
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ hU x)
  have hsub : E ⊆ ⋃ x ∈ t, (U x ∩ E) := fun x hx ↦ by
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion₂.2 ⟨y, hyt, hxy, hx⟩
  exact hE ((t.finite_toSet.biUnion fun x _ ↦ hUfin x).subset hsub)

/-- A punctured open ball `Metric.ball c r \ {c}` (`0 < r`) in `ℂ` is connected. -/
private theorem isConnected_ball_compl_singleton (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ {c}) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  let T : Set ℂ := (fun t : ℝ ↦ c + (t : ℂ)) '' Ioo 0 r
  have hT_conn : IsConnected T := (isConnected_Ioo hr).image _ (by fun_prop)
  have hT_sub : T ⊆ Metric.ball c r \ {c} := by
    rintro _ ⟨t, ⟨ht0, htr⟩, rfl⟩
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_self_add_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
    exact ⟨htr, ht0.ne'⟩
  let z₀ : ℂ := c + ((r / 2 : ℝ) : ℂ)
  have hz₀_T : z₀ ∈ T := mem_image_of_mem _ ⟨half_pos hr, half_lt_self hr⟩
  have hball_eq : Metric.ball c r \ {c} = ⋃ ρ : Ioo (0 : ℝ) r, (Metric.sphere c ρ.1 ∪ T) := by
    ext z
    simp only [Set.mem_sdiff, Metric.mem_ball, mem_singleton_iff, mem_iUnion, mem_union,
      Metric.mem_sphere]
    constructor
    · rintro ⟨hzr, hzc⟩
      exact ⟨⟨dist z c, dist_pos.2 hzc, hzr⟩, Or.inl rfl⟩
    · rintro ⟨⟨ρ, hρ0, hρr⟩, rfl | hzT⟩
      · exact ⟨hρr, dist_pos.1 hρ0⟩
      · exact hT_sub hzT
  rw [hball_eq]
  refine ⟨⟨z₀, mem_iUnion.2 ⟨⟨r / 2, half_pos hr, half_lt_self hr⟩, Or.inr hz₀_T⟩⟩, ?_⟩
  refine isPreconnected_iUnion ⟨z₀, mem_iInter.2 fun _ ↦ Or.inr hz₀_T⟩ fun ρ ↦ ?_
  refine (isConnected_sphere hrank c ρ.2.1.le).isPreconnected.union' ?_ hT_conn.isPreconnected
  refine ⟨c + (ρ.1 : ℂ), ?_, mem_image_of_mem _ ρ.2⟩
  simp [abs_of_pos ρ.2.1]

/-- Deleting a point from a preconnected open subset of a Riemann surface preserves
preconnectedness. -/
private theorem isPreconnected_open_diff_singleton {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {U : Set Y} (hUopen : IsOpen U)
    (hUconn : IsPreconnected U) (b : Y) : IsPreconnected (U \ {b}) := by
  by_cases hb : b ∉ U
  · rwa [sdiff_singleton_eq_self hb]
  push Not at hb
  have : T1Space Y := ChartedSpace.t1Space ℂ Y
  let e := chartAt ℂ b
  have hbe : b ∈ e.source := mem_chart_source ℂ b
  have hmem : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e b) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hbe))
      ((e.continuousAt_symm (e.map_source hbe)).preimage_mem_nhds
        (by rw [e.left_inv hbe]; exact hUopen.mem_nhds hb))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (e b)
    (mem_interior_iff_mem_nhds.2 hmem)
  have hball_sub : Metric.ball (e b) r ⊆ e.target ∩ e.symm ⁻¹' U :=
    hball.trans interior_subset
  let B₀ := e.source ∩ e ⁻¹' Metric.ball (e b) r
  have hB₀_open : IsOpen B₀ := e.isOpen_inter_preimage Metric.isOpen_ball
  have hB₀_sub : B₀ ⊆ U := by
    intro y hy
    have h1 := (hball_sub hy.2).2
    rwa [mem_preimage, e.left_inv hy.1] at h1
  let D := B₀ \ {b}
  have hD_eq : D = e.symm '' (Metric.ball (e b) r \ {e b}) := by
    ext y
    simp only [D, B₀, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image]
    refine ⟨fun ⟨⟨hye, hyb⟩, hyne⟩ ↦ ⟨e y, ⟨hyb, fun h ↦ hyne (e.injOn hye hbe h)⟩, e.left_inv hye⟩,
      ?_⟩
    rintro ⟨z, ⟨hzb, hzne⟩, rfl⟩
    have hzt : z ∈ e.target := (hball_sub hzb).1
    refine ⟨⟨e.map_target hzt, by rwa [e.right_inv hzt]⟩, fun h ↦ hzne ?_⟩
    rw [← h, e.right_inv hzt]
  have hD_conn : IsConnected D := by
    rw [hD_eq]
    refine (isConnected_ball_compl_singleton (e b) hr).image e.symm ?_
    exact e.continuousOn_symm.mono fun z hz ↦ (hball_sub hz.1).1
  have hb_cl : b ∈ closure D := by
    rw [mem_closure_iff]
    intro O hO hbO
    have hB₀_b : b ∈ B₀ := ⟨hbe, Metric.mem_ball_self hr⟩
    have hO' : e.symm ⁻¹' (O ∩ B₀) ∈ 𝓝 (e b) :=
      (e.continuousAt_symm (e.map_source hbe)).preimage_mem_nhds
        (by rw [e.left_inv hbe]; exact inter_mem (hO.mem_nhds hbO) (hB₀_open.mem_nhds hB₀_b))
    obtain ⟨δ, hδ, hδball⟩ := Metric.nhds_basis_ball.mem_iff.1 hO'
    let z := e b + (min (r / 2) (δ / 2) : ℝ)
    have hz_pos : 0 < min (r / 2) (δ / 2) := lt_min (half_pos hr) (half_pos hδ)
    have hz_ball : z ∈ Metric.ball (e b) r \ {e b} := by
      simp only [z, Set.mem_sdiff, Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hz_pos, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr), hz_pos.ne'⟩
    have hz_O : e.symm z ∈ O ∩ B₀ := hδball (by
      simp only [z, Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hz_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
    refine ⟨e.symm z, hz_O.1, ?_⟩
    rw [hD_eq]
    exact mem_image_of_mem _ hz_ball
  intro A B hA hB hUAB hneA hneB
  have hD_sub_U : D ⊆ U \ {b} := sdiff_subset_sdiff_left hB₀_sub
  have hDAB : D ⊆ A ∪ B := hD_sub_U.trans hUAB
  by_cases hDA : (D ∩ A).Nonempty
  · by_cases hDB : (D ∩ B).Nonempty
    · exact (hD_conn.isPreconnected A B hA hB hDAB hDA hDB).mono
        (inter_subset_inter_left _ hD_sub_U)
    · have hbB : b ∉ B := fun hbB ↦ by
        obtain ⟨y, hyB, hyD⟩ := mem_closure_iff.1 hb_cl B hB hbB
        exact hDB ⟨y, hyD, hyB⟩
      have hU_cov : U ⊆ (A ∪ B₀) ∪ B := fun y hy ↦ by
        by_cases hyb : y = b
        · exact Or.inl (Or.inr (hyb ▸ ⟨hbe, Metric.mem_ball_self hr⟩))
        · rcases hUAB ⟨hy, hyb⟩ with hyA | hyB
          · exact Or.inl (Or.inl hyA)
          · exact Or.inr hyB
      have hne1 : (U ∩ (A ∪ B₀)).Nonempty := by
        obtain ⟨y, hyU, hyA⟩ := hneA
        exact ⟨y, hyU.1, Or.inl hyA⟩
      have hne2 : (U ∩ B).Nonempty := by
        obtain ⟨y, hyU, hyB⟩ := hneB
        exact ⟨y, hyU.1, hyB⟩
      obtain ⟨y, hyU, hyAB₀, hyB⟩ :=
        hUconn (A ∪ B₀) B (hA.union hB₀_open) hB hU_cov hne1 hne2
      have hyb : y ≠ b := fun h ↦ hbB (h ▸ hyB)
      rcases hyAB₀ with hyA | hyB₀
      · exact ⟨y, ⟨hyU, hyb⟩, hyA, hyB⟩
      · exact False.elim (hDB ⟨y, ⟨hyB₀, hyb⟩, hyB⟩)
  · have hbA : b ∉ A := fun hbA ↦ by
      obtain ⟨y, hyA, hyD⟩ := mem_closure_iff.1 hb_cl A hA hbA
      exact hDA ⟨y, hyD, hyA⟩
    have hU_cov : U ⊆ A ∪ (B ∪ B₀) := fun y hy ↦ by
      by_cases hyb : y = b
      · exact Or.inr (Or.inr (hyb ▸ ⟨hbe, Metric.mem_ball_self hr⟩))
      · rcases hUAB ⟨hy, hyb⟩ with hyA | hyB
        · exact Or.inl hyA
        · exact Or.inr (Or.inl hyB)
    have hne1 : (U ∩ A).Nonempty := by
      obtain ⟨y, hyU, hyA⟩ := hneA
      exact ⟨y, hyU.1, hyA⟩
    have hne2 : (U ∩ (B ∪ B₀)).Nonempty := by
      obtain ⟨y, hyU, hyB⟩ := hneB
      exact ⟨y, hyU.1, Or.inl hyB⟩
    obtain ⟨y, hyU, hyA, hyBB₀⟩ :=
      hUconn A (B ∪ B₀) hA (hB.union hB₀_open) hU_cov hne1 hne2
    have hyb : y ≠ b := fun h ↦ hbA (h ▸ hyA)
    rcases hyBB₀ with hyB | hyB₀
    · exact ⟨y, ⟨hyU, hyb⟩, hyA, hyB⟩
    · exact False.elim (hDA ⟨y, ⟨hyB₀, hyb⟩, hyA⟩)

/-- Deleting a finite set from a connected Riemann surface leaves a preconnected subspace. -/
private theorem preconnectedSpace_compl_finite {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [PreconnectedSpace Y] {B : Set Y} (hB : B.Finite) :
    PreconnectedSpace ↥Bᶜ := by
  suffices h : IsPreconnected Bᶜ from Subtype.preconnectedSpace h
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    rw [compl_empty]
    exact isPreconnected_univ
  | @insert b B _ hBfin ih =>
    have heq : (insert b B)ᶜ = Bᶜ \ {b} := by
      ext y
      simp [and_comm]
    rw [heq]
    have hopen : IsOpen Bᶜ := by
      have : T1Space Y := ChartedSpace.t1Space ℂ Y
      exact hBfin.isClosed.isOpen_compl
    exact isPreconnected_open_diff_singleton hopen ih b

/-- Every open neighborhood of a point in a Riemann surface is infinite. -/
private theorem infinite_of_mem_nhds_riemannSurface {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {y : Y} {V : Set Y} (hV : V ∈ 𝓝 y) :
    V.Infinite := by
  let e := chartAt ℂ y
  have hy : y ∈ e.source := mem_chart_source ℂ y
  have hmem : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e y) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hy))
      ((e.continuousAt_symm (e.map_source hy)).preimage_mem_nhds (by rwa [e.left_inv hy]))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (e y)
    (mem_interior_iff_mem_nhds.2 hmem)
  have hball_sub : Metric.ball (e y) r ⊆ e.target ∩ e.symm ⁻¹' V :=
    hball.trans interior_subset
  have hinj : InjOn (fun t : ℝ ↦ e.symm (e y + (t : ℂ))) (Ioo 0 r) := by
    intro t₁ ht₁ t₂ ht₂ h
    have hz₁ : e y + (t₁ : ℂ) ∈ e.target := (hball_sub (by
      simp [Metric.mem_ball, dist_eq_norm, abs_of_pos ht₁.1, ht₁.2])).1
    have hz₂ : e y + (t₂ : ℂ) ∈ e.target := (hball_sub (by
      simp [Metric.mem_ball, dist_eq_norm, abs_of_pos ht₂.1, ht₂.2])).1
    have heq := e.symm.injOn hz₁ hz₂ h
    have hsub : (t₁ : ℂ) = (t₂ : ℂ) := add_left_cancel heq
    exact Complex.ofReal_injective hsub
  have himg : ((fun t : ℝ ↦ e.symm (e y + (t : ℂ))) '' Ioo 0 r) ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    have hz : e y + (t : ℂ) ∈ e.target ∩ e.symm ⁻¹' V := hball_sub (by
      simp [Metric.mem_ball, dist_eq_norm, abs_of_pos ht.1, ht.2])
    exact hz.2
  exact ((Ioo_infinite hr).image hinj).mono himg

end TopologyHelpers

section CommonFibresRigidity

variable {X Y Y' : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Y'] [ChartedSpace ℂ Y']
  [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℂ) 1 Y']
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
  [CompactSpace Y'] [ConnectedSpace Y'] [T2Space Y']

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
  [CompactSpace Y'] [ConnectedSpace Y'] [T2Space Y'] in
/-- Analyticity of `w ↦ c'(f'(e.symm (w ^ k)))` at `w` when `w ^ k ∈ e.target` and
`f'(e.symm (w ^ k)) ∈ c'.source`. -/
private theorem analyticAt_chart_comp_symm_pow
    (f' : FiniteHolomorphicMap X Y') (x₀ : X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (k : ℕ) {w : ℂ} (hw : w ^ k ∈ e.target)
    (hf' : f' (e.symm (w ^ k)) ∈ (chartAt ℂ (f' x₀)).source) :
    AnalyticAt ℂ (fun z ↦ chartAt ℂ (f' x₀) (f' (e.symm (z ^ k)))) w := by
  let c' := chartAt ℂ (f' x₀)
  have hc' : c' ∈ maximalAtlas 𝓘(ℂ) 1 Y' := chart_mem_maximalAtlas (f' x₀)
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ z ^ k) w := analyticAt_id.pow k
  have hcomp : AnalyticAt ℂ (fun u ↦ c' (f' (e.symm u))) (w ^ k) := by
    have h := analyticAt_chart_comp_comp_symm he hc' (e.map_target hw) hf'
      (Eventually.of_forall f'.holomorphic)
    rwa [e.right_inv hw] at h
  exact hcomp.comp (f := fun z : ℂ ↦ z ^ k) hpow

omit [CompactSpace X] [ConnectedSpace X] [T2Space X]
  [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
  [CompactSpace Y'] [ConnectedSpace Y'] in
/-- If `E ⊆ X` consists of points whose `f`-fibre equals an `f'`-fibre and `x₀` is a cluster
point of `E`, then for any chart `e₀` at `x₀` in local normal form `z ↦ z^{m₀}`, and any point
`x₁` in the same `f`-fibre with local normal form chart `e₁`, we have
`f'(e₀⁻¹(w^{m₁})) = f'(e₁⁻¹(w^{m₀}))` on a disc around `0`. -/
private theorem local_branch_eq_at_cluster
    (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y')
    {E : Set X} (hES : ∀ x ∈ E, ∃ y' : Y',
      divisorPullback f (WeilDivisor.ofPoint (f x)) = divisorPullback f' (WeilDivisor.ofPoint y'))
    {x₀ : X} (hx₀ : ∀ U ∈ 𝓝 x₀, (U ∩ E).Infinite)
    {e₀ : OpenPartialHomeomorph X ℂ} (he₀_mem : e₀ ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx₀_src : x₀ ∈ e₀.source) (he₀_zero : e₀ x₀ = 0)
    (hpow₀ : ∀ p ∈ e₀.source,
      f p ∈ (chartAt ℂ (f x₀)).source ∧
        chartAt ℂ (f x₀) (f p) - chartAt ℂ (f x₀) (f x₀) = e₀ p ^ localMultiplicity f x₀)
    (x₁ : X) (hx₁ : f x₁ = f x₀) :
    ∃ (e₁ : OpenPartialHomeomorph X ℂ) (r : ℝ),
      0 < r ∧ x₁ ∈ e₁.source ∧ e₁ x₁ = 0 ∧
      Metric.ball (0 : ℂ) r ⊆ e₁.target ∧
      (∀ p ∈ e₁.source,
        f p ∈ (chartAt ℂ (f x₀)).source ∧
          chartAt ℂ (f x₀) (f p) - chartAt ℂ (f x₀) (f x₀) =
            e₁ p ^ localMultiplicity f x₁) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r,
        f' (e₀.symm (w ^ localMultiplicity f x₁)) =
          f' (e₁.symm (w ^ localMultiplicity f x₀)) := by
  let y₀ := f x₀
  let eY := chartAt ℂ y₀
  have heY_mem : eY ∈ maximalAtlas 𝓘(ℂ) 1 Y := chart_mem_maximalAtlas y₀
  have hy₀ : y₀ ∈ eY.source := mem_chart_source ℂ y₀
  obtain ⟨e₁, he₁_mem, hx₁_src, he₁_zero, _, hpow₁⟩ := exists_chart_eq_pow_localMultiplicity
    (Eventually.of_forall f.holomorphic) (f.not_eventuallyConst x₁) heY_mem
    (hx₁.symm ▸ hy₀) univ_mem
  have hpow₁' : ∀ p ∈ e₁.source,
      f p ∈ eY.source ∧ eY (f p) - eY y₀ = e₁ p ^ localMultiplicity f x₁ := by
    intro p hp
    have h := hpow₁ p hp
    rwa [hx₁] at h
  let m₀ := localMultiplicity f x₀
  let m₁ := localMultiplicity f x₁
  have hm₀ : 0 < m₀ := localMultiplicity_pos f x₀
  have hm₁ : 0 < m₁ := localMultiplicity_pos f x₁
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.1 e₀.open_target 0 (he₀_zero ▸ e₀.map_source hx₀_src)
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.isOpen_iff.1 e₁.open_target 0 (he₁_zero ▸ e₁.map_source hx₁_src)
  let δ := min 1 (min (r₀ / 2) (r₁ / 2))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hr₀) (half_pos hr₁))
  have hpow_ball₀ : ∀ w ∈ Metric.ball (0 : ℂ) δ, w ^ m₁ ∈ Metric.ball (0 : ℂ) r₀ := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hle : ‖w ^ m₁‖ ≤ ‖w‖ := by
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg w) hw1.le hm₁.ne'
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hw
      ((min_le_right _ _).trans ((min_le_left _ _).trans (half_lt_self hr₀).le)))
  have hpow_ball₁ : ∀ w ∈ Metric.ball (0 : ℂ) δ, w ^ m₀ ∈ Metric.ball (0 : ℂ) r₁ := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hle : ‖w ^ m₀‖ ≤ ‖w‖ := by
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg w) hw1.le hm₀.ne'
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hw
      ((min_le_right _ _).trans ((min_le_right _ _).trans (half_lt_self hr₁).le)))
  let φ₀ : ℂ → X := fun w ↦ e₀.symm (w ^ m₁)
  let φ₁ : ℂ → X := fun w ↦ e₁.symm (w ^ m₀)
  have hf_eq : ∀ w ∈ Metric.ball (0 : ℂ) δ, f (φ₀ w) = f (φ₁ w) := by
    intro w hw
    have hw₀ : w ^ m₁ ∈ e₀.target := hball₀ (hpow_ball₀ w hw)
    have hw₁ : w ^ m₀ ∈ e₁.target := hball₁ (hpow_ball₁ w hw)
    have h0 := hpow₀ (φ₀ w) (e₀.map_target hw₀)
    have h1 := hpow₁' (φ₁ w) (e₁.map_target hw₁)
    rw [e₀.right_inv hw₀] at h0
    rw [e₁.right_inv hw₁] at h1
    have hc_eq : eY (f (φ₀ w)) = eY (f (φ₁ w)) := by
      have hm_comm : (w ^ m₁) ^ m₀ = (w ^ m₀) ^ m₁ := by ring
      linear_combination h0.2 - h1.2 + hm_comm
    exact eY.injOn h0.1 h1.1 hc_eq
  have hφ₀_zero : φ₀ 0 = x₀ := by
    simp only [φ₀]
    rw [zero_pow hm₁.ne', ← he₀_zero, e₀.left_inv hx₀_src]
  have hφ₁_zero : φ₁ 0 = x₁ := by
    simp only [φ₁]
    rw [zero_pow hm₀.ne', ← he₁_zero, e₁.left_inv hx₁_src]
  have hφ₀_cont : ContinuousAt φ₀ 0 := by
    have h0 : (0 : ℂ) ^ m₁ = 0 := zero_pow hm₁.ne'
    refine (e₀.continuousAt_symm (h0.symm ▸ (he₀_zero ▸ e₀.map_source hx₀_src))).comp ?_
    exact (continuous_pow m₁).continuousAt
  have hφ₁_cont : ContinuousAt φ₁ 0 := by
    have h0 : (0 : ℂ) ^ m₀ = 0 := zero_pow hm₀.ne'
    refine (e₁.continuousAt_symm (h0.symm ▸ (he₁_zero ▸ e₁.map_source hx₁_src))).comp ?_
    exact (continuous_pow m₀).continuousAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f' (φ₀ w) = f' (φ₁ w) := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let ε' := min ε δ
    have hε' : 0 < ε' := lt_min hε hδ
    let W := e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) (ε' ^ m₁)
    have hW_nhds : W ∈ 𝓝 x₀ :=
      inter_mem (e₀.open_source.mem_nhds hx₀_src)
        ((e₀.continuousAt hx₀_src).preimage_mem_nhds
          (by rw [he₀_zero]; exact Metric.ball_mem_nhds 0 (pow_pos hε' m₁)))
    obtain ⟨p, hpW, hpx₀⟩ := ((hx₀ W hW_nhds).sdiff (finite_singleton x₀)).nonempty
    simp only [mem_singleton_iff] at hpx₀
    obtain ⟨hp_src, hp_ball⟩ := hpW.1
    have hz_ne : e₀ p ≠ 0 := fun hz ↦ hpx₀ (e₀.injOn hp_src hx₀_src (hz.trans he₀_zero.symm))
    let w := Complex.exp (Complex.log (e₀ p) / (m₁ : ℂ))
    have hw_pow : w ^ m₁ = e₀ p := by
      simp only [w, ← Complex.exp_nat_mul]
      have hm1c : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm₁.ne'
      rw [mul_div_cancel₀ _ hm1c, Complex.exp_log hz_ne]
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw_norm : ‖w‖ < ε' := by
      refine lt_of_pow_lt_pow_left₀ m₁ hε'.le ?_
      rw [← norm_pow, hw_pow]
      simpa [Metric.mem_ball, dist_zero_right] using hp_ball
    have hw_δ : w ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hw_norm (min_le_right _ _)
    have hφ₀_eq : φ₀ w = p := by
      simp only [φ₀, hw_pow, e₀.left_inv hp_src]
    obtain ⟨y', hy'⟩ := hES p hpW.2
    have hmem_f : φ₁ w ∈ f ⁻¹' {f p} := by
      rw [mem_preimage, mem_singleton_iff, ← hf_eq w hw_δ, hφ₀_eq]
    have hsupp_eq : (f ⁻¹' {f p}) = (f' ⁻¹' {y'}) := by
      ext z
      have hcz := congrArg (fun D : WeilDivisor X ↦ WeilDivisor.coeff D z) hy'
      rw [coeff_divisorPullback, coeff_divisorPullback] at hcz
      simp only [mem_preimage, mem_singleton_iff]
      by_cases hfz : f z = f p <;> by_cases hf'z : f' z = y'
      · exact ⟨fun _ ↦ hf'z, fun _ ↦ hfz⟩
      · rw [hfz, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hf'z,
          mul_one, mul_zero] at hcz
        have := localMultiplicity_pos f z
        omega
      · rw [hf'z, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hfz,
          mul_one, mul_zero] at hcz
        have := localMultiplicity_pos f' z
        omega
      · exact ⟨fun h ↦ absurd h hfz, fun h ↦ absurd h hf'z⟩
    have hp_f' : f' p = y' := (Set.ext_iff.1 hsupp_eq p).1 rfl
    have hφ₁_f' : f' (φ₁ w) = y' := (Set.ext_iff.1 hsupp_eq (φ₁ w)).1 hmem_f
    refine ⟨w, ?_, ?_, hw_ne⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hw_norm (min_le_left _ _)
    · rw [hφ₀_eq, hp_f', hφ₁_f']
  have hy'_eq : f' x₀ = f' x₁ := by
    by_contra hne
    obtain ⟨U₀, U₁, hU₀, hU₁, hy'₀, hy'₁, hdisj⟩ := t2_separation hne
    have hev₀ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f' (φ₀ w) ∈ U₀ :=
      nhdsWithin_le_nhds ((f'.holomorphic.continuous.continuousAt.comp hφ₀_cont)
        (by simp only [Function.comp_apply, hφ₀_zero]; exact hU₀.mem_nhds hy'₀))
    have hev₁ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f' (φ₁ w) ∈ U₁ :=
      nhdsWithin_le_nhds ((f'.holomorphic.continuous.continuousAt.comp hφ₁_cont)
        (by simp only [Function.comp_apply, hφ₁_zero]; exact hU₁.mem_nhds hy'₁))
    obtain ⟨w, heq_w, hw₀, hw₁⟩ := (hfreq.and_eventually (hev₀.and hev₁)).exists
    exact Set.disjoint_left.1 hdisj hw₀ (heq_w ▸ hw₁)
  let c' := chartAt ℂ (f' x₀)
  have hc'_nhds : {w : ℂ | f' (φ₀ w) ∈ c'.source ∧ f' (φ₁ w) ∈ c'.source} ∈ 𝓝 (0 : ℂ) := by
    have h0 : ∀ᶠ w in 𝓝 (0 : ℂ), f' (φ₀ w) ∈ c'.source :=
      (f'.holomorphic.continuous.continuousAt.comp hφ₀_cont)
        (by simp only [Function.comp_apply, hφ₀_zero]
            exact c'.open_source.mem_nhds (mem_chart_source ℂ (f' x₀)))
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), f' (φ₁ w) ∈ c'.source :=
      (f'.holomorphic.continuous.continuousAt.comp hφ₁_cont)
        (by simp only [Function.comp_apply, hφ₁_zero, ← hy'_eq]
            exact c'.open_source.mem_nhds (mem_chart_source ℂ (f' x₀)))
    exact h0.and h1
  obtain ⟨r', hr', hball_r'⟩ := Metric.isOpen_iff.1 isOpen_interior 0
    (mem_interior_iff_mem_nhds.2 hc'_nhds)
  let r := min δ r'
  have hr : 0 < r := lt_min hδ hr'
  have hr_sub : Metric.ball (0 : ℂ) r ⊆ e₁.target := by
    have hle : r ≤ r₁ := (min_le_left _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (half_lt_self hr₁).le))
    exact (Metric.ball_subset_ball hle).trans hball₁
  have hana₀ : AnalyticOnNhd ℂ (fun w ↦ c' (f' (φ₀ w))) (Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hwδ : w ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hw
    have hwr' : w ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (min_le_right _ _) hw
    exact analyticAt_chart_comp_symm_pow f' x₀ he₀_mem m₁
      (hball₀ (hpow_ball₀ w hwδ)) (interior_subset (hball_r' hwr')).1
  have hana₁ : AnalyticOnNhd ℂ (fun w ↦ c' (f' (φ₁ w))) (Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hwδ : w ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hw
    have hwr' : w ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (min_le_right _ _) hw
    exact analyticAt_chart_comp_symm_pow f' x₀ he₁_mem m₀
      (hball₁ (hpow_ball₁ w hwδ)) (interior_subset (hball_r' hwr')).2
  have heq_ball : EqOn (fun w ↦ c' (f' (φ₀ w))) (fun w ↦ c' (f' (φ₁ w))) (Metric.ball (0 : ℂ) r) :=
    hana₀.eqOn_of_preconnected_of_frequently_eq hana₁ Metric.isPreconnected_ball
      (Metric.mem_ball_self hr) (hfreq.mono fun w hw ↦ congrArg c' hw)
  refine ⟨e₁, r, hr, hx₁_src, he₁_zero, hr_sub, hpow₁', fun w hw ↦ ?_⟩
  have hwr' : w ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (min_le_right _ _) hw
  exact c'.injOn (interior_subset (hball_r' hwr')).1 (interior_subset (hball_r' hwr')).2
    (heq_ball hw)

omit [CompactSpace X] [ConnectedSpace X] [T2Space X]
  [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
  [CompactSpace Y'] [ConnectedSpace Y'] [T2Space Y'] in
/-- Deck invariance of `f' ∘ e₀⁻¹` under `(localMultiplicity f x₀)`-th roots of unity near `x₀`. -/
private theorem deck_root_invariant_at_cluster
    (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y')
    {E : Set X} (hES : ∀ x ∈ E, ∃ y' : Y',
      divisorPullback f (WeilDivisor.ofPoint (f x)) = divisorPullback f' (WeilDivisor.ofPoint y'))
    {x₀ : X} (hx₀ : ∀ U ∈ 𝓝 x₀, (U ∩ E).Infinite)
    {e₀ : OpenPartialHomeomorph X ℂ} (he₀_mem : e₀ ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx₀_src : x₀ ∈ e₀.source) (he₀_zero : e₀ x₀ = 0)
    (hpow₀ : ∀ p ∈ e₀.source,
      f p ∈ (chartAt ℂ (f x₀)).source ∧
        chartAt ℂ (f x₀) (f p) - chartAt ℂ (f x₀) (f x₀) = e₀ p ^ localMultiplicity f x₀)
    {ζ : ℂ} (hζ : ζ ^ localMultiplicity f x₀ = 1) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ e₀.target ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, f' (e₀.symm (ζ * z)) = f' (e₀.symm z) := by
  let y₀ := f x₀
  let eY := chartAt ℂ y₀
  let m₀ := localMultiplicity f x₀
  have hm₀ : 0 < m₀ := localMultiplicity_pos f x₀
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.1 e₀.open_target 0 (he₀_zero ▸ e₀.map_source hx₀_src)
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ m₀ = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hm₀.ne').1 h1
  let c' := chartAt ℂ (f' x₀)
  have hcont₀ : ContinuousAt (fun z : ℂ ↦ f' (e₀.symm z)) 0 :=
    (f'.holomorphic.continuous.continuousAt.comp
      (e₀.continuousAt_symm (he₀_zero ▸ e₀.map_source hx₀_src)))
  have hcontζ : ContinuousAt (fun z : ℂ ↦ f' (e₀.symm (ζ * z))) 0 := by
    have h0 : ζ * (0 : ℂ) = 0 := mul_zero ζ
    refine (f'.holomorphic.continuous.continuousAt.comp
      (e₀.continuousAt_symm (h0.symm ▸ (he₀_zero ▸ e₀.map_source hx₀_src)))).comp ?_
    exact (continuous_const.mul continuous_id).continuousAt
  have hsrc_nhds : {z : ℂ | f' (e₀.symm (ζ * z)) ∈ c'.source ∧ f' (e₀.symm z) ∈ c'.source} ∈
      𝓝 (0 : ℂ) := by
    have hζ_mem : ∀ᶠ z in 𝓝 (0 : ℂ), f' (e₀.symm (ζ * z)) ∈ c'.source := by
      refine hcontζ (c'.open_source.mem_nhds ?_)
      dsimp only
      rw [mul_zero, ← he₀_zero, e₀.left_inv hx₀_src]
      exact mem_chart_source ℂ (f' x₀)
    have h0_mem : ∀ᶠ z in 𝓝 (0 : ℂ), f' (e₀.symm z) ∈ c'.source := by
      refine hcont₀ (c'.open_source.mem_nhds ?_)
      dsimp only
      rw [← he₀_zero, e₀.left_inv hx₀_src]
      exact mem_chart_source ℂ (f' x₀)
    exact hζ_mem.and h0_mem
  obtain ⟨r', hr', hball_r'⟩ := Metric.isOpen_iff.1 isOpen_interior 0
    (mem_interior_iff_mem_nhds.2 hsrc_nhds)
  let r := min r₀ r'
  have hr : 0 < r := lt_min hr₀ hr'
  have hr_sub : Metric.ball (0 : ℂ) r ⊆ e₀.target :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hζ_ball : ∀ z ∈ Metric.ball (0 : ℂ) r, ζ * z ∈ e₀.target := by
    intro z hz
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, hζ_norm, one_mul]
    exact hz
  have hana₀ : AnalyticOnNhd ℂ (fun z ↦ c' (f' (e₀.symm z))) (Metric.ball (0 : ℂ) r) := by
    intro z hz
    have hzr' : z ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (min_le_right _ _) hz
    have h1 := analyticAt_chart_comp_symm_pow f' x₀ he₀_mem 1 (by simpa using hr_sub hz)
      (by simpa using (interior_subset (hball_r' hzr')).2)
    simpa using h1
  have hanaζ : AnalyticOnNhd ℂ (fun z ↦ c' (f' (e₀.symm (ζ * z)))) (Metric.ball (0 : ℂ) r) := by
    intro z hz
    have hzr' : z ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (min_le_right _ _) hz
    have hc' : c' ∈ maximalAtlas 𝓘(ℂ) 1 Y' := chart_mem_maximalAtlas (f' x₀)
    have hcomp : AnalyticAt ℂ (fun u ↦ c' (f' (e₀.symm u))) (ζ * z) := by
      have h := analyticAt_chart_comp_comp_symm he₀_mem hc' (e₀.map_target (hζ_ball z hz))
        (interior_subset (hball_r' hzr')).1 (Eventually.of_forall f'.holomorphic)
      rwa [e₀.right_inv (hζ_ball z hz)] at h
    exact hcomp.comp (analyticAt_const.mul analyticAt_id)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f' (e₀.symm (ζ * z)) = f' (e₀.symm z) := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let ε' := min ε r
    have hε' : 0 < ε' := lt_min hε hr
    let W := e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) ε'
    have hW_nhds : W ∈ 𝓝 x₀ :=
      inter_mem (e₀.open_source.mem_nhds hx₀_src)
        ((e₀.continuousAt hx₀_src).preimage_mem_nhds
          (by rw [he₀_zero]; exact Metric.ball_mem_nhds 0 hε'))
    obtain ⟨p, hpW, hpx₀⟩ := ((hx₀ W hW_nhds).sdiff (finite_singleton x₀)).nonempty
    simp only [mem_singleton_iff] at hpx₀
    obtain ⟨hp_src, hp_ball⟩ := hpW.1
    have hz_ne : e₀ p ≠ 0 := fun hz ↦ hpx₀ (e₀.injOn hp_src hx₀_src (hz.trans he₀_zero.symm))
    have hz_r : e₀ p ∈ Metric.ball (0 : ℂ) r :=
      Metric.ball_subset_ball (min_le_right _ _) hp_ball
    have hf_eq : f (e₀.symm (ζ * e₀ p)) = f p := by
      have h0 := hpow₀ (e₀.symm (ζ * e₀ p)) (e₀.map_target (hζ_ball (e₀ p) hz_r))
      have h1 := hpow₀ p hp_src
      rw [e₀.right_inv (hζ_ball (e₀ p) hz_r)] at h0
      have hpow_eq : (ζ * e₀ p) ^ m₀ = e₀ p ^ m₀ := by
        rw [mul_pow, hζ, one_mul]
      have hc_eq : eY (f (e₀.symm (ζ * e₀ p))) = eY (f p) := by
        linear_combination h0.2 - h1.2 + hpow_eq
      exact eY.injOn h0.1 h1.1 hc_eq
    obtain ⟨y', hy'⟩ := hES p hpW.2
    have hsupp_eq : (f ⁻¹' {f p}) = (f' ⁻¹' {y'}) := by
      ext q
      have hcq := congrArg (fun D : WeilDivisor X ↦ WeilDivisor.coeff D q) hy'
      rw [coeff_divisorPullback, coeff_divisorPullback] at hcq
      simp only [mem_preimage, mem_singleton_iff]
      by_cases hfq : f q = f p <;> by_cases hf'q : f' q = y'
      · exact ⟨fun _ ↦ hf'q, fun _ ↦ hfq⟩
      · rw [hfq, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hf'q,
          mul_one, mul_zero] at hcq
        have := localMultiplicity_pos f q
        omega
      · rw [hf'q, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hfq,
          mul_one, mul_zero] at hcq
        have := localMultiplicity_pos f' q
        omega
      · exact ⟨fun h ↦ absurd h hfq, fun h ↦ absurd h hf'q⟩
    have hp_f' : f' p = y' := (Set.ext_iff.1 hsupp_eq p).1 rfl
    have hζ_f' : f' (e₀.symm (ζ * e₀ p)) = y' := (Set.ext_iff.1 hsupp_eq _).1 hf_eq
    have hp_norm : ‖e₀ p‖ < ε' := by
      simpa [Metric.mem_ball, dist_zero_right] using hp_ball
    refine ⟨e₀ p, ?_, ?_, hz_ne⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hp_norm (min_le_left _ _)
    · rw [e₀.left_inv hp_src, hp_f', hζ_f']
  have heq_ball := hanaζ.eqOn_of_preconnected_of_frequently_eq hana₀ Metric.isPreconnected_ball
    (Metric.mem_ball_self hr) (hfreq.mono fun z hz ↦ congrArg c' hz)
  refine ⟨r, hr, hr_sub, fun z hz ↦ ?_⟩
  have hzr' : z ∈ Metric.ball (0 : ℂ) r' := Metric.ball_subset_ball (min_le_right _ _) hz
  exact c'.injOn (interior_subset (hball_r' hzr')).1 (interior_subset (hball_r' hzr')).2
    (heq_ball hz)

omit [ConnectedSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
  [CompactSpace Y'] [ConnectedSpace Y'] in
/-- Existence of a nonempty open neighborhood `V₀` of `f x₀` over every point of which `f'` is
constant along the fibres of `f`. -/
private theorem exists_open_const_on_fiber
    (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y')
    {E : Set X} (hES : ∀ x ∈ E, ∃ y' : Y',
      divisorPullback f (WeilDivisor.ofPoint (f x)) = divisorPullback f' (WeilDivisor.ofPoint y'))
    {x₀ : X} (hx₀ : ∀ U ∈ 𝓝 x₀, (U ∩ E).Infinite) :
    ∃ V₀ : Set Y, IsOpen V₀ ∧ f x₀ ∈ V₀ ∧
      ∀ y ∈ V₀, ∀ z₁ z₂ : X, f z₁ = y → f z₂ = y → f' z₁ = f' z₂ := by
  let y₀ := f x₀
  let eY := chartAt ℂ y₀
  have heY_mem : eY ∈ maximalAtlas 𝓘(ℂ) 1 Y := chart_mem_maximalAtlas y₀
  have hy₀ : y₀ ∈ eY.source := mem_chart_source ℂ y₀
  obtain ⟨e₀, he₀_mem, hx₀_src, he₀_zero, _, hpow₀⟩ := exists_chart_eq_pow_localMultiplicity
    (Eventually.of_forall f.holomorphic) (f.not_eventuallyConst x₀) heY_mem hy₀ univ_mem
  let m₀ := localMultiplicity f x₀
  have hm₀ : 0 < m₀ := localMultiplicity_pos f x₀
  have : NeZero m₀ := ⟨hm₀.ne'⟩
  let _ : Fintype (rootsOfUnity m₀ ℂ) := Fintype.ofFinite (rootsOfUnity m₀ ℂ)
  let F₀ : Finset X := (f.finite_fiber y₀).toFinset
  have hbranch : ∀ x ∈ F₀, ∃ (e₁ : OpenPartialHomeomorph X ℂ) (r : ℝ),
      0 < r ∧ x ∈ e₁.source ∧ e₁ x = 0 ∧ Metric.ball (0 : ℂ) r ⊆ e₁.target ∧
      (∀ p ∈ e₁.source,
        f p ∈ eY.source ∧ eY (f p) - eY y₀ = e₁ p ^ localMultiplicity f x) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r,
        f' (e₀.symm (w ^ localMultiplicity f x)) = f' (e₁.symm (w ^ m₀)) := by
    intro x hx
    have hfx : f x = y₀ := (f.finite_fiber y₀).mem_toFinset.1 hx
    exact local_branch_eq_at_cluster f f' hES hx₀ he₀_mem hx₀_src he₀_zero hpow₀ x hfx
  choose e₁ r₁ hr₁ hx₁_src he₁_zero hr₁_sub hpow₁ hbr_eq using hbranch
  let Rset : Finset (rootsOfUnity m₀ ℂ) := Finset.univ
  have hdeck : ∀ ζ : rootsOfUnity m₀ ℂ, ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ e₀.target ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, f' (e₀.symm (((ζ : ℂˣ) : ℂ) * z)) = f' (e₀.symm z) := by
    intro ζ
    have hζ : ((ζ : ℂˣ) : ℂ) ^ m₀ = 1 := by
      have h1 := (mem_rootsOfUnity m₀ (ζ : ℂˣ)).1 ζ.2
      simpa using congrArg Units.val h1
    exact deck_root_invariant_at_cluster f f' hES hx₀ he₀_mem hx₀_src he₀_zero hpow₀ hζ
  choose rζ hrζ hrζ_sub hdeck_eq using hdeck
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.1 e₀.open_target 0 (he₀_zero ▸ e₀.map_source hx₀_src)
  have hx₀F : x₀ ∈ F₀ := (f.finite_fiber y₀).mem_toFinset.2 (show f x₀ = y₀ from rfl)
  have hF₀_ne : F₀.attach.Nonempty := ⟨⟨x₀, hx₀F⟩, Finset.mem_attach _ _⟩
  have hR_ne : Rset.Nonempty := ⟨1, Finset.mem_univ (1 : rootsOfUnity m₀ ℂ)⟩
  let r := min (min 1 r₀) (min (F₀.attach.inf' hF₀_ne fun p ↦ r₁ p.1 p.2) (Rset.inf' hR_ne rζ))
  have hr : 0 < r := by
    refine lt_min (lt_min zero_lt_one hr₀) (lt_min ?_ ?_)
    · rw [Finset.lt_inf'_iff]
      exact fun p _ ↦ hr₁ p.1 p.2
    · rw [Finset.lt_inf'_iff]
      exact fun ζ _ ↦ hrζ ζ
  have hr_le_one : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_sub₀ : Metric.ball (0 : ℂ) r ⊆ e₀.target :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hball₀
  have hr_le_r₁ : ∀ x (hx : x ∈ F₀), r ≤ r₁ x hx := fun x hx ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans
      (Finset.inf'_le (fun p : ↥F₀ ↦ r₁ p.1 p.2) (Finset.mem_attach F₀ ⟨x, hx⟩)))
  have hr_le_rζ : ∀ ζ : rootsOfUnity m₀ ℂ, r ≤ rζ ζ := fun ζ ↦
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le rζ (Finset.mem_univ ζ)))
  let W (x : X) (hx : x ∈ F₀) : Set X :=
    (e₁ x hx).source ∩ (e₁ x hx) ⁻¹' Metric.ball (0 : ℂ) (r ^ m₀)
  have hW_open : ∀ x (hx : x ∈ F₀), IsOpen (W x hx) := fun x hx ↦
    (e₁ x hx).isOpen_inter_preimage Metric.isOpen_ball
  let K : Set X := (⋃ x : X, ⋃ hx : x ∈ F₀, W x hx)ᶜ
  have hK_comp : IsCompact K :=
    (isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hW_open x hx).isClosed_compl.isCompact
  have hy₀_notMem : y₀ ∉ f '' K := by
    rintro ⟨x, hxK, hfx⟩
    have hxF : x ∈ F₀ := (f.finite_fiber y₀).mem_toFinset.2 hfx
    apply hxK
    refine mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hxF, hx₁_src x hxF, ?_⟩⟩
    rw [mem_preimage, he₁_zero x hxF]
    exact Metric.mem_ball_self (pow_pos hr m₀)
  let V₀ : Set Y := (f '' K)ᶜ ∩ (eY.source ∩ eY ⁻¹' Metric.ball (eY y₀) (r ^ m₀))
  have hV₀_open : IsOpen V₀ :=
    (hK_comp.image f.holomorphic.continuous).isClosed.isOpen_compl.inter
      (eY.isOpen_inter_preimage Metric.isOpen_ball)
  have hy₀_V₀ : y₀ ∈ V₀ :=
    ⟨hy₀_notMem, hy₀, by rw [mem_preimage]; exact Metric.mem_ball_self (pow_pos hr m₀)⟩
  have hrep : ∀ y ∈ V₀, ∀ z : X, f z = y → ∃ u ∈ Metric.ball (0 : ℂ) r,
      u ^ m₀ = eY y - eY y₀ ∧ f' z = f' (e₀.symm u) := by
    intro y hyV z hfz
    have hz_notK : z ∉ K := fun hzK ↦ hyV.1 ⟨z, hzK, hfz⟩
    have hz_mem : z ∈ ⋃ x : X, ⋃ hx : x ∈ F₀, W x hx := by
      simpa only [K, mem_compl_iff, not_not] using hz_notK
    obtain ⟨x, hxF, hz_src, hz_ball⟩ := by
      simpa only [mem_iUnion] using hz_mem
    let mx := localMultiplicity f x
    have hmx : 0 < mx := localMultiplicity_pos f x
    have hpowz := hpow₁ x hxF z hz_src
    rw [hfz] at hpowz
    by_cases hez0 : e₁ x hxF z = 0
    · refine ⟨0, Metric.mem_ball_self hr, ?_, ?_⟩
      · rw [zero_pow hm₀.ne', hpowz.2, hez0, zero_pow hmx.ne']
      · have hzx : z = x :=
          (e₁ x hxF).injOn hz_src (hx₁_src x hxF) (hez0.trans (he₁_zero x hxF).symm)
        have h0 := hbr_eq x hxF 0 (Metric.mem_ball_self (hr₁ x hxF))
        rw [zero_pow hmx.ne', zero_pow hm₀.ne'] at h0
        have hsymm1 : (e₁ x hxF).symm 0 = x := by
          rw [← he₁_zero x hxF, (e₁ x hxF).left_inv (hx₁_src x hxF)]
        rw [hsymm1] at h0
        rw [hzx]
        exact h0.symm
    · let w := Complex.exp (Complex.log (e₁ x hxF z) / (m₀ : ℂ))
      have hw_pow : w ^ m₀ = e₁ x hxF z := by
        simp only [w, ← Complex.exp_nat_mul]
        have hm0c : (m₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm₀.ne'
        rw [mul_div_cancel₀ _ hm0c, Complex.exp_log hez0]
      have hw_norm : ‖w‖ < r := by
        refine lt_of_pow_lt_pow_left₀ m₀ hr.le ?_
        rw [← norm_pow, hw_pow]
        simpa [Metric.mem_ball, dist_zero_right] using hz_ball
      have hw_r₁ : w ∈ Metric.ball (0 : ℂ) (r₁ x hxF) :=
        Metric.ball_subset_ball (hr_le_r₁ x hxF)
          (by simpa [Metric.mem_ball, dist_zero_right] using hw_norm)
      have hw_src : w ^ m₀ ∈ (e₁ x hxF).target :=
        hr₁_sub x hxF (Metric.ball_subset_ball (hr_le_r₁ x hxF) (by
          rw [Metric.mem_ball, dist_zero_right, norm_pow]
          exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg w)
            (hw_norm.le.trans hr_le_one) hm₀.ne') hw_norm))
      have hz_symm : (e₁ x hxF).symm (w ^ m₀) = z := by
        rw [hw_pow, (e₁ x hxF).left_inv hz_src]
      let u := w ^ mx
      have hu_norm : ‖u‖ < r := by
        rw [norm_pow]
        exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg w)
          (hw_norm.le.trans hr_le_one) hmx.ne') hw_norm
      refine ⟨u, by simpa [Metric.mem_ball, dist_zero_right] using hu_norm, ?_, ?_⟩
      · simp only [u]
        rw [← pow_mul, mul_comm mx m₀, pow_mul, hw_pow, ← hpowz.2]
      · have h0 := hbr_eq x hxF w hw_r₁
        rw [hz_symm] at h0
        exact h0.symm
  refine ⟨V₀, hV₀_open, hy₀_V₀, fun y hyV z₁ z₂ hfz₁ hfz₂ ↦ ?_⟩
  obtain ⟨u₁, hu₁_ball, hu₁_pow, hf'z₁⟩ := hrep y hyV z₁ hfz₁
  obtain ⟨u₂, hu₂_ball, hu₂_pow, hf'z₂⟩ := hrep y hyV z₂ hfz₂
  rw [hf'z₁, hf'z₂]
  by_cases hu₁0 : u₁ = 0
  · have hu₂0 : u₂ = 0 := by
      have : u₂ ^ m₀ = 0 := hu₂_pow.trans (hu₁_pow.symm.trans (by rw [hu₁0, zero_pow hm₀.ne']))
      exact pow_eq_zero_iff hm₀.ne' |>.1 this
    rw [hu₁0, hu₂0]
  · have hdiv_pow : (u₂ / u₁) ^ m₀ = 1 := by
      rw [div_pow, hu₂_pow, hu₁_pow, div_self]
      intro h0
      exact hu₁0 (pow_eq_zero_iff hm₀.ne' |>.1 (hu₁_pow.trans h0))
    let ζ : rootsOfUnity m₀ ℂ := ⟨Units.mk0 (u₂ / u₁) (div_ne_zero
      (fun h0 ↦ hu₁0 (pow_eq_zero_iff hm₀.ne' |>.1
        (hu₁_pow.trans (hu₂_pow.symm.trans (by rw [h0, zero_pow hm₀.ne']))))) hu₁0),
      (mem_rootsOfUnity m₀ _).2 (Units.ext hdiv_pow)⟩
    have hζ_mul : ((ζ : ℂˣ) : ℂ) * u₁ = u₂ := by
      simp only [ζ, Units.val_mk0, div_mul_cancel₀ _ hu₁0]
    rw [← hζ_mul]
    exact (hdeck_eq ζ u₁ (Metric.ball_subset_ball (hr_le_rζ ζ) hu₁_ball)).symm

omit [CompactSpace X] [ConnectedSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
  [T2Space Y] in
/-- Local holomorphic section of a finite holomorphic map at an unramified point. -/
private theorem exists_local_holomorphic_section
    (f : FiniteHolomorphicMap X Y) {x : X} (hmult : localMultiplicity f x = 1) :
    ∃ (W : Set Y) (s : Y → X), IsOpen W ∧ f x ∈ W ∧ s (f x) = x ∧
      (∀ y ∈ W, f (s y) = y) ∧
      (∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y) ∧
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, f z ∈ W → s (f z) = z := by
  let eY := chartAt ℂ (f x)
  have heY_mem : eY ∈ maximalAtlas 𝓘(ℂ) 1 Y := chart_mem_maximalAtlas (f x)
  have hfx_src : f x ∈ eY.source := mem_chart_source ℂ (f x)
  obtain ⟨eX, heX_mem, hx_src, heX_zero, _, hpow⟩ := exists_chart_eq_pow_localMultiplicity
    (Eventually.of_forall f.holomorphic) (f.not_eventuallyConst x) heY_mem hfx_src univ_mem
  rw [hmult] at hpow
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 eX.open_target 0 (heX_zero ▸ eX.map_source hx_src)
  let s : Y → X := fun y ↦ eX.symm (eY y - eY (f x))
  let W : Set Y := eY.source ∩ eY ⁻¹' Metric.ball (eY (f x)) r
  have hW_open : IsOpen W := eY.isOpen_inter_preimage Metric.isOpen_ball
  have hfx_W : f x ∈ W := ⟨hfx_src, by rw [mem_preimage]; exact Metric.mem_ball_self hr⟩
  have hs_fx : s (f x) = x := by
    simp only [s, sub_self, ← heX_zero, eX.left_inv hx_src]
  have hs_target : ∀ y ∈ W, eY y - eY (f x) ∈ eX.target := by
    intro y hy
    apply hball
    simpa [W, Metric.mem_ball, dist_eq_norm] using hy.2
  have hfs : ∀ y ∈ W, f (s y) = y := by
    intro y hy
    have h1 := hpow (s y) (eX.map_target (hs_target y hy))
    rw [eX.right_inv (hs_target y hy), pow_one] at h1
    exact eY.injOn h1.1 hy.1 (sub_left_inj.1 h1.2)
  have hs_mdiff : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y := by
    intro y hy
    have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - eY (f x)) (eY y) :=
      analyticAt_id.sub analyticAt_const
    have heY_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eY y :=
      mdifferentiableAt_of_mem_maximalAtlas heY_mem hy.1
    have heX_symm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eX.symm (eY y - eY (f x)) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas heX_mem (hs_target y hy)
    exact heX_symm.comp y (hsub.differentiableAt.mdifferentiableAt.comp y heY_mdiff)
  refine ⟨W, s, hW_open, hfx_W, hs_fx, hfs, hs_mdiff, eX.source, eX.open_source, hx_src, ?_⟩
  intro z hz _
  have h1 := hpow z hz
  rw [pow_one] at h1
  simp only [s, h1.2, eX.left_inv hz]

/-- Identity theorem for pairs of holomorphic maps into a Hausdorff Riemann surface: if two
holomorphic maps `g₁, g₂ : Z → W` on a connected Riemann surface agree on a neighborhood of
one point, they agree everywhere. -/
private theorem mdifferentiable_eq_of_eventuallyEq
    {Z W : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
    [PreconnectedSpace Z] [TopologicalSpace W] [ChartedSpace ℂ W] [IsManifold 𝓘(ℂ) 1 W]
    [T2Space W] {g₁ g₂ : Z → W}
    (hg₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hg₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂)
    {z₀ : Z} (hev : g₁ =ᶠ[𝓝 z₀] g₂) (z : Z) : g₁ z = g₂ z := by
  let S : Set Z := { w | g₁ w = g₂ w }
  have hint_ne : (interior S).Nonempty := ⟨z₀, mem_interior_iff_mem_nhds.2 hev⟩
  have hint_closed : IsClosed (interior S) := by
    rw [isClosed_iff_clusterPt]
    intro w₀ hw₀
    have hw₀_eq : g₁ w₀ = g₂ w₀ := by
      have hcl : IsClosed S := isClosed_eq hg₁.continuous hg₂.continuous
      have hmem_cl : w₀ ∈ closure S :=
        closure_mono interior_subset (mem_closure_iff_clusterPt.2 hw₀)
      rwa [hcl.closure_eq] at hmem_cl
    let e := chartAt ℂ w₀
    let c' := chartAt ℂ (g₁ w₀)
    have hw₀_e : w₀ ∈ e.source := mem_chart_source ℂ w₀
    have hgw₀_c' : g₁ w₀ ∈ c'.source := mem_chart_source ℂ (g₁ w₀)
    have hmem : e.target ∩ e.symm ⁻¹' (g₁ ⁻¹' c'.source ∩ g₂ ⁻¹' c'.source) ∈ 𝓝 (e w₀) := by
      refine inter_mem (e.open_target.mem_nhds (e.map_source hw₀_e)) ?_
      refine (e.continuousAt_symm (e.map_source hw₀_e)).preimage_mem_nhds ?_
      rw [e.left_inv hw₀_e]
      refine inter_mem (hg₁.continuous.continuousAt (c'.open_source.mem_nhds hgw₀_c')) ?_
      refine hg₂.continuous.continuousAt ?_
      rw [← hw₀_eq]
      exact c'.open_source.mem_nhds hgw₀_c'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (e w₀)
      (mem_interior_iff_mem_nhds.2 hmem)
    have hball_sub : Metric.ball (e w₀) r ⊆
        e.target ∩ e.symm ⁻¹' (g₁ ⁻¹' c'.source ∩ g₂ ⁻¹' c'.source) :=
      hball.trans interior_subset
    let B₀ := e.source ∩ e ⁻¹' Metric.ball (e w₀) r
    have hB₀_open : IsOpen B₀ := e.isOpen_inter_preimage Metric.isOpen_ball
    have hw₀_B₀ : w₀ ∈ B₀ := ⟨hw₀_e, by rw [mem_preimage]; exact Metric.mem_ball_self hr⟩
    obtain ⟨w₁, hw₁_B₀, hw₁_int⟩ :=
      mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hw₀) B₀ hB₀_open hw₀_B₀
    have hana₁ : AnalyticOnNhd ℂ (fun u ↦ c' (g₁ (e.symm u))) (Metric.ball (e w₀) r) := by
      intro u hu
      have hu' := hball_sub hu
      have h := analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas w₀)
        (chart_mem_maximalAtlas (g₁ w₀)) (e.map_target hu'.1) hu'.2.1 (Eventually.of_forall hg₁)
      rwa [e.right_inv hu'.1] at h
    have hana₂ : AnalyticOnNhd ℂ (fun u ↦ c' (g₂ (e.symm u))) (Metric.ball (e w₀) r) := by
      intro u hu
      have hu' := hball_sub hu
      have h := analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas w₀)
        (chart_mem_maximalAtlas (g₁ w₀)) (e.map_target hu'.1) hu'.2.2 (Eventually.of_forall hg₂)
      rwa [e.right_inv hu'.1] at h
    have hev_u : (fun u ↦ c' (g₁ (e.symm u))) =ᶠ[𝓝 (e w₁)] (fun u ↦ c' (g₂ (e.symm u))) := by
      have hnhds : e.target ∩ e.symm ⁻¹' interior S ∈ 𝓝 (e w₁) :=
        inter_mem (e.open_target.mem_nhds (e.map_source hw₁_B₀.1))
          ((e.continuousAt_symm (e.map_source hw₁_B₀.1)).preimage_mem_nhds
            (by rw [e.left_inv hw₁_B₀.1]; exact isOpen_interior.mem_nhds hw₁_int))
      filter_upwards [hnhds] with u hu
      have heq : g₁ (e.symm u) = g₂ (e.symm u) := interior_subset hu.2
      exact congrArg c' heq
    have heq_ball := hana₁.eqOn_of_preconnected_of_frequently_eq hana₂ Metric.isPreconnected_ball
      hw₁_B₀.2 (hev_u.filter_mono nhdsWithin_le_nhds).frequently
    refine mem_interior.2 ⟨B₀, ?_, hB₀_open, hw₀_B₀⟩
    intro w hw
    have hu' := hball_sub hw.2
    have hc_eq := heq_ball hw.2
    simp only [mem_inter_iff, mem_preimage, e.left_inv hw.1] at hu' hc_eq
    exact c'.injOn hu'.2.1 hu'.2.2 hc_eq
  have huniv : interior S = univ :=
    (isClopen_iff.1 ⟨hint_closed, isOpen_interior⟩).resolve_left hint_ne.ne_empty
  exact interior_subset (huniv ▸ mem_univ z)

omit [ConnectedSpace X] [T2Space X] [CompactSpace Y] [CompactSpace Y'] [ConnectedSpace Y'] in
/-- Propagation of fibre-constancy of `f'` from a nonempty open subset of `Y \ f.branchValues`
to all of `Y \ f.branchValues`. -/
private theorem const_on_fiber_compl_branchValues
    (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y')
    {V₀ : Set Y} (hV₀_open : IsOpen V₀) (hV₀_ne : V₀.Nonempty)
    (hV₀_const : ∀ y ∈ V₀, ∀ z₁ z₂ : X, f z₁ = y → f z₂ = y → f' z₁ = f' z₂) :
    ∀ y ∈ f.branchValuesᶜ, ∀ z₁ z₂ : X, f z₁ = y → f z₂ = y → f' z₁ = f' z₂ := by
  have : PreconnectedSpace ↥f.branchValuesᶜ :=
    preconnectedSpace_compl_finite f.finite_branchValues
  have : T1Space Y := ChartedSpace.t1Space ℂ Y
  let A : Set ↥f.branchValuesᶜ :=
    { y | ∀ z₁ z₂ : X, f z₁ = y.1 → f z₂ = y.1 → f' z₁ = f' z₂ }
  have hV₀_sub_A : { y : ↥f.branchValuesᶜ | y.1 ∈ V₀ } ⊆ A := fun y hy ↦ hV₀_const y.1 hy
  have hV₀_sub_ne : { y : ↥f.branchValuesᶜ | y.1 ∈ V₀ }.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hV₀_ne
    obtain ⟨y₁, hy₁V, hy₁B⟩ := ((infinite_of_mem_nhds_riemannSurface
      (hV₀_open.mem_nhds hy₀)).sdiff f.finite_branchValues).nonempty
    exact ⟨⟨y₁, hy₁B⟩, hy₁V⟩
  have hV₀_sub_open : IsOpen { y : ↥f.branchValuesᶜ | y.1 ∈ V₀ } :=
    hV₀_open.preimage continuous_subtype_val
  have hint_ne : (interior A).Nonempty :=
    hV₀_sub_ne.mono (interior_maximal hV₀_sub_A hV₀_sub_open)
  have hint_closed : IsClosed (interior A) := by
    rw [isClosed_iff_clusterPt]
    intro y₀ hy₀
    let F₀ : Finset X := (f.finite_fiber y₀.1).toFinset
    have hloc : ∀ x ∈ F₀, ∃ (W : Set Y) (s : Y → X), IsOpen W ∧ y₀.1 ∈ W ∧ s y₀.1 = x ∧
        (∀ y ∈ W, f (s y) = y) ∧
        (∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y) ∧
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, f z ∈ W → s (f z) = z := by
      intro x hx
      have hfx : f x = y₀.1 := (f.finite_fiber y₀.1).mem_toFinset.1 hx
      have hmult : localMultiplicity f x = 1 :=
        (f.notMem_branchValues_iff y₀.1).1 y₀.2 x hfx
      obtain ⟨W, s, hW_op, hfxW, hsfx, hfs, hsmd, U, hU_op, hxU, hsf⟩ :=
        exists_local_holomorphic_section f hmult
      rw [hfx] at hfxW hsfx
      exact ⟨W, s, hW_op, hfxW, hsfx, hfs, hsmd, U, hU_op, hxU, hsf⟩
    choose W s hW_open hy₀W hs_y₀ hfs hs_mdiff U hU_open hxU hsf using hloc
    let K : Set X := (⋃ p : ↥F₀, U p.1 p.2)ᶜ
    have hK_comp : IsCompact K :=
      (isOpen_iUnion fun p : ↥F₀ ↦ hU_open p.1 p.2).isClosed_compl.isCompact
    have hy₀_notK : y₀.1 ∉ f '' K := by
      rintro ⟨x, hxK, hfx⟩
      have hxF : x ∈ F₀ := (f.finite_fiber y₀.1).mem_toFinset.2 hfx
      exact hxK (mem_iUnion.2 ⟨⟨x, hxF⟩, hxU x hxF⟩)
    let eY := chartAt ℂ y₀.1
    have hy₀_eY : y₀.1 ∈ eY.source := mem_chart_source ℂ y₀.1
    let W₁ : Set Y := f.branchValuesᶜ ∩ (f '' K)ᶜ ∩
      (⋂ p : ↥F₀, W p.1 p.2) ∩ eY.source
    have hW₁_open : IsOpen W₁ :=
      ((f.isOpen_branchValues_compl.inter
        (hK_comp.image f.holomorphic.continuous).isClosed.isOpen_compl).inter
        (isOpen_iInter_of_finite fun p : ↥F₀ ↦ hW_open p.1 p.2)).inter
        eY.open_source
    have hy₀_W₁ : y₀.1 ∈ W₁ :=
      ⟨⟨⟨y₀.2, hy₀_notK⟩, mem_iInter.2 fun p : ↥F₀ ↦ hy₀W p.1 p.2⟩, hy₀_eY⟩
    have hmem_ball : eY.target ∩ eY.symm ⁻¹' W₁ ∈ 𝓝 (eY y₀.1) :=
      inter_mem (eY.open_target.mem_nhds (eY.map_source hy₀_eY))
        ((eY.continuousAt_symm (eY.map_source hy₀_eY)).preimage_mem_nhds
          (by rw [eY.left_inv hy₀_eY]; exact hW₁_open.mem_nhds hy₀_W₁))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (eY y₀.1)
      (mem_interior_iff_mem_nhds.2 hmem_ball)
    have hball_sub : Metric.ball (eY y₀.1) r ⊆ eY.target ∩ eY.symm ⁻¹' W₁ :=
      hball.trans interior_subset
    let W₀ : Set Y := eY.source ∩ eY ⁻¹' Metric.ball (eY y₀.1) r
    have hW₀_open : IsOpen W₀ := eY.isOpen_inter_preimage Metric.isOpen_ball
    have hy₀_W₀ : y₀.1 ∈ W₀ := ⟨hy₀_eY, by rw [mem_preimage]; exact Metric.mem_ball_self hr⟩
    have hW₀_sub_W₁ : W₀ ⊆ W₁ := by
      intro y hy
      have h1 := (hball_sub hy.2).2
      rwa [mem_preimage, eY.left_inv hy.1] at h1
    have hW₀_conn : IsPreconnected W₀ := by
      have heq : W₀ = eY.symm '' Metric.ball (eY y₀.1) r := by
        ext y
        simp only [W₀, mem_inter_iff, mem_preimage, mem_image]
        refine ⟨fun ⟨hye, hyb⟩ ↦ ⟨eY y, hyb, eY.left_inv hye⟩, ?_⟩
        rintro ⟨z, hzb, rfl⟩
        have hzt : z ∈ eY.target := (hball_sub hzb).1
        exact ⟨eY.map_target hzt, by rwa [eY.right_inv hzt]⟩
      rw [heq]
      exact Metric.isPreconnected_ball.image eY.symm
        (eY.continuousOn_symm.mono fun z hz ↦ (hball_sub hz).1)
    let W₀_op : TopologicalSpace.Opens Y := ⟨W₀, hW₀_open⟩
    have : PreconnectedSpace W₀_op := Subtype.preconnectedSpace hW₀_conn
    have hW₀_sub_A : { y : ↥f.branchValuesᶜ | y.1 ∈ W₀ } ⊆ A := by
      intro y hyW₀ z₁ z₂ hfz₁ hfz₂
      have hyW₁ : y.1 ∈ W₁ := hW₀_sub_W₁ hyW₀
      have hz₁_mem : z₁ ∈ ⋃ p : ↥F₀, U p.1 p.2 := by_contra fun h ↦ hyW₁.1.1.2 ⟨z₁, h, hfz₁⟩
      have hz₂_mem : z₂ ∈ ⋃ p : ↥F₀, U p.1 p.2 := by_contra fun h ↦ hyW₁.1.1.2 ⟨z₂, h, hfz₂⟩
      obtain ⟨⟨x₁, hx₁F⟩, hz₁U⟩ := mem_iUnion.1 hz₁_mem
      obtain ⟨⟨x₂, hx₂F⟩, hz₂U⟩ := mem_iUnion.1 hz₂_mem
      have hyW_x₁ : y.1 ∈ W x₁ hx₁F := mem_iInter.1 hyW₁.1.2 ⟨x₁, hx₁F⟩
      have hyW_x₂ : y.1 ∈ W x₂ hx₂F := mem_iInter.1 hyW₁.1.2 ⟨x₂, hx₂F⟩
      have hz₁_eq : s x₁ hx₁F y.1 = z₁ := hfz₁ ▸ hsf x₁ hx₁F z₁ hz₁U (hfz₁.symm ▸ hyW_x₁)
      have hz₂_eq : s x₂ hx₂F y.1 = z₂ := hfz₂ ▸ hsf x₂ hx₂F z₂ hz₂U (hfz₂.symm ▸ hyW_x₂)
      rw [← hz₁_eq, ← hz₂_eq]
      let g₁ : W₀_op → Y' := fun w ↦ f' (s x₁ hx₁F w.1)
      let g₂ : W₀_op → Y' := fun w ↦ f' (s x₂ hx₂F w.1)
      have hg₁_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁ := by
        intro w
        have hwW : w.1 ∈ W x₁ hx₁F := mem_iInter.1 (hW₀_sub_W₁ w.2).1.2 ⟨x₁, hx₁F⟩
        have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : W₀_op → Y) w :=
          (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (f := id)).2 mdifferentiableAt_id
        exact (f'.holomorphic _).comp w ((hs_mdiff x₁ hx₁F w.1 hwW).comp w hval)
      have hg₂_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂ := by
        intro w
        have hwW : w.1 ∈ W x₂ hx₂F := mem_iInter.1 (hW₀_sub_W₁ w.2).1.2 ⟨x₂, hx₂F⟩
        have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : W₀_op → Y) w :=
          (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (f := id)).2 mdifferentiableAt_id
        exact (f'.holomorphic _).comp w ((hs_mdiff x₂ hx₂F w.1 hwW).comp w hval)
      let O_int : Set ↥f.branchValuesᶜ :=
        { w : ↥f.branchValuesᶜ | w.1 ∈ W₀ } ∩ interior A
      have hO_open : IsOpen O_int :=
        (hW₀_open.preimage continuous_subtype_val).inter isOpen_interior
      have hy₀_O : y₀ ∈ { w : ↥f.branchValuesᶜ | w.1 ∈ W₀ } := hy₀_W₀
      obtain ⟨w_int, hw_W₀, hw_int⟩ :=
        mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hy₀) _
          (hW₀_open.preimage continuous_subtype_val) hy₀_O
      have hw_O_nhds : { w : W₀_op | (⟨w.1, (hW₀_sub_W₁ w.2).1.1.1⟩ : ↥f.branchValuesᶜ) ∈ O_int } ∈
          𝓝 (⟨w_int.1, hw_W₀⟩ : W₀_op) := by
        refine (hO_open.preimage ?_).mem_nhds ⟨hw_W₀, hw_int⟩
        exact Continuous.subtype_mk continuous_subtype_val _
      have hev_eq : g₁ =ᶠ[𝓝 (⟨w_int.1, hw_W₀⟩ : W₀_op)] g₂ := by
        filter_upwards [hw_O_nhds] with w hw
        have hwA : (⟨w.1, (hW₀_sub_W₁ w.2).1.1.1⟩ : ↥f.branchValuesᶜ) ∈ A :=
          interior_subset hw.2
        have hwW₁ : w.1 ∈ W x₁ hx₁F := mem_iInter.1 (hW₀_sub_W₁ w.2).1.2 ⟨x₁, hx₁F⟩
        have hwW₂ : w.1 ∈ W x₂ hx₂F := mem_iInter.1 (hW₀_sub_W₁ w.2).1.2 ⟨x₂, hx₂F⟩
        exact hwA (s x₁ hx₁F w.1) (s x₂ hx₂F w.1) (hfs x₁ hx₁F w.1 hwW₁) (hfs x₂ hx₂F w.1 hwW₂)
      exact mdifferentiable_eq_of_eventuallyEq hg₁_mdiff hg₂_mdiff hev_eq ⟨y.1, hyW₀⟩
    exact mem_interior.2 ⟨{ y : ↥f.branchValuesᶜ | y.1 ∈ W₀ }, hW₀_sub_A,
      hW₀_open.preimage continuous_subtype_val, hy₀_W₀⟩
  have huniv : interior A = univ :=
    (isClopen_iff.1 ⟨hint_closed, isOpen_interior⟩).resolve_left hint_ne.ne_empty
  intro y hy z₁ z₂ hfz₁ hfz₂
  have hyA : (⟨y, hy⟩ : ↥f.branchValuesᶜ) ∈ A :=
    interior_subset (huniv ▸ mem_univ _)
  exact hyA z₁ z₂ hfz₁ hfz₂

omit [IsManifold 𝓘(ℂ) 1 Y'] [ConnectedSpace X] [T2Space X]
  [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [CompactSpace Y'] [ConnectedSpace Y'] in
/-- Extension of fibre-constancy of `f'` from `Y \ f.branchValues` to all of `X`. -/
private theorem const_on_fiber_all
    (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y')
    (hcompl : ∀ y ∈ f.branchValuesᶜ, ∀ z₁ z₂ : X, f z₁ = y → f z₂ = y → f' z₁ = f' z₂) :
    ∀ x₁ x₂ : X, f x₁ = f x₂ → f' x₁ = f' x₂ := by
  intro x₁ x₂ hfx
  by_contra hne
  obtain ⟨O₁, O₂, hO₁, hO₂, hx₁O, hx₂O, hdisj⟩ := t2_separation hne
  have hV₁ : f' ⁻¹' O₁ ∈ 𝓝 x₁ := f'.holomorphic.continuous.continuousAt (hO₁.mem_nhds hx₁O)
  have hV₂ : f' ⁻¹' O₂ ∈ 𝓝 x₂ := f'.holomorphic.continuous.continuousAt (hO₂.mem_nhds hx₂O)
  have hfV₁ : f '' (f' ⁻¹' O₁) ∈ 𝓝 (f x₁) :=
    nhds_le_map_nhds_of_not_eventuallyConst (Eventually.of_forall f.holomorphic)
      (f.not_eventuallyConst x₁) (Filter.image_mem_map hV₁)
  have hfV₂ : f '' (f' ⁻¹' O₂) ∈ 𝓝 (f x₁) :=
    hfx ▸ nhds_le_map_nhds_of_not_eventuallyConst (Eventually.of_forall f.holomorphic)
      (f.not_eventuallyConst x₂) (Filter.image_mem_map hV₂)
  obtain ⟨y, ⟨⟨z₁, hz₁O, hfz₁⟩, ⟨z₂, hz₂O, hfz₂⟩⟩, hyB⟩ :=
    ((infinite_of_mem_nhds_riemannSurface (inter_mem hfV₁ hfV₂)).sdiff
      f.finite_branchValues).nonempty
  have heq := hcompl y hyB z₁ z₂ hfz₁ hfz₂
  exact Set.disjoint_left.1 hdisj hz₁O (heq ▸ hz₂O)

omit [ConnectedSpace X] [CompactSpace Y'] in
/-- If two finite holomorphic maps `f : X → Y` and `f' : X → Y'` of the same degree `d` have
infinitely many common fibres `f^*(y) = f'^*(y')`, then there exists a biholomorphic isomorphism
`g : Y ≃ₘ Y'` such that `f' = g ∘ f`. -/
theorem exists_biholomorph_of_infinite_common_fibres
    (f : FiniteHolomorphicMap X Y) (f' : FiniteHolomorphicMap X Y')
    (hdeg : degree f = degree f')
    (hinf : { p : Y × Y' | divisorPullback f (WeilDivisor.ofPoint p.1) =
      divisorPullback f' (WeilDivisor.ofPoint p.2) }.Infinite) :
    ∃ g : Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y', ∀ x : X, g (f x) = f' x := by
  let S : Set Y := { y : Y | ∃ y' : Y',
    divisorPullback f (WeilDivisor.ofPoint y) = divisorPullback f' (WeilDivisor.ofPoint y') }
  have hS_inf : S.Infinite := commonFibre_left_infinite f f' hinf
  let E : Set X := f ⁻¹' S
  have hE_inf : E.Infinite := by
    intro hfin
    have himg : f '' E = S := Set.image_preimage_eq S f.surjective
    exact hS_inf (himg ▸ hfin.image f)
  obtain ⟨x₀, hx₀⟩ := exists_clusterPoint_of_infinite hE_inf
  obtain ⟨V₀, hV₀_open, hx₀_V₀, hV₀_const⟩ :=
    exists_open_const_on_fiber f f' (fun x hx ↦ hx) hx₀
  have hcompl := const_on_fiber_compl_branchValues f f' hV₀_open ⟨f x₀, hx₀_V₀⟩ hV₀_const
  have hall := const_on_fiber_all f f' hcompl
  let gFun : Y → Y' := fun y ↦ f' (Classical.choose (f.surjective y))
  have hgf : ∀ x : X, gFun (f x) = f' x := fun x ↦
    hall _ x (Classical.choose_spec (f.surjective (f x)))
  have hg_cont : Continuous gFun := by
    have hq : IsQuotientMap f :=
      f.holomorphic.continuous.isClosedMap.isQuotientMap f.holomorphic.continuous f.surjective
    rw [hq.continuous_iff]
    have hcomp : gFun ∘ f = f' := funext hgf
    rw [hcomp]
    exact f'.holomorphic.continuous
  have hg_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) gFun := by
    intro y
    have : T1Space Y := ChartedSpace.t1Space ℂ Y
    have haway : ∀ y₁ ∈ f.branchValuesᶜ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) gFun y₁ := by
      intro y₁ hy₁
      obtain ⟨x₁, hfx₁⟩ := f.surjective y₁
      have hmult : localMultiplicity f x₁ = 1 :=
        (f.notMem_branchValues_iff y₁).1 hy₁ x₁ hfx₁
      obtain ⟨W, s, hW_open, hfxW, _, hfs, hs_mdiff, _⟩ :=
        exists_local_holomorphic_section f hmult
      rw [hfx₁] at hfxW
      have hev : gFun =ᶠ[𝓝 y₁] f' ∘ s := by
        filter_upwards [hW_open.mem_nhds hfxW] with z hz
        calc
          gFun z = gFun (f (s z)) := by rw [hfs z hz]
          _ = f' (s z) := hgf (s z)
          _ = (f' ∘ s) z := rfl
      exact ((f'.holomorphic _).comp y₁ (hs_mdiff y₁ hfxW)).congr_of_eventuallyEq hev
    by_cases hyB : y ∈ f.branchValues
    · have hpunc : ∀ᶠ z in 𝓝[≠] y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) gFun z := by
        have hfin : (f.branchValues \ {y}).Finite := f.finite_branchValues.sdiff
        have hopen : IsOpen (f.branchValues \ {y})ᶜ := hfin.isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
          with z hz hzy
        apply haway z
        intro hzB
        exact hz ⟨hzB, hzy⟩
      let eY := chartAt ℂ y
      let eY' := chartAt ℂ (gFun y)
      have hy_src : y ∈ eY.source := mem_chart_source ℂ y
      have hgy_src : gFun y ∈ eY'.source := mem_chart_source ℂ (gFun y)
      let ψ : ℂ → ℂ := eY' ∘ gFun ∘ eY.symm
      have hcomp_cont : ContinuousAt (gFun ∘ eY.symm) (eY y) :=
        hg_cont.continuousAt.comp (eY.continuousAt_symm (eY.map_source hy_src))
      have hcomp_val : (gFun ∘ eY.symm) (eY y) ∈ eY'.source := by
        simp only [Function.comp_apply, eY.left_inv hy_src]
        exact hgy_src
      have hψ_cont : ContinuousAt ψ (eY y) :=
        (eY'.continuousAt hcomp_val).comp hcomp_cont
      have hψ_diff : ∀ᶠ w in 𝓝[≠] (eY y), DifferentiableAt ℂ ψ w := by
        have htend_nhds : Tendsto eY.symm (𝓝 (eY y)) (𝓝 y) := by
          have ht := eY.continuousAt_symm (eY.map_source hy_src)
          rw [ContinuousAt, eY.left_inv hy_src] at ht
          exact ht
        have htend : Tendsto eY.symm (𝓝[≠] (eY y)) (𝓝[≠] y) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨htend_nhds.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [nhdsWithin_le_nhds (eY.open_target.mem_nhds (eY.map_source hy_src)),
            self_mem_nhdsWithin] with w hw_tgt hw_ne
          simp only [mem_compl_singleton_iff] at hw_ne ⊢
          intro hsymm
          exact hw_ne (by rw [← hsymm, eY.right_inv hw_tgt])
        filter_upwards [htend.eventually hpunc,
          nhdsWithin_le_nhds (eY.open_target.mem_nhds (eY.map_source hy_src)),
          nhdsWithin_le_nhds (hcomp_cont (eY'.open_source.mem_nhds hcomp_val))]
          with w hw_mdiff hw_tgt hw_src
        have heY_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eY' (gFun (eY.symm w)) :=
          mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hw_src
        have heX_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eY.symm w :=
          mdifferentiableAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas y) hw_tgt
        exact (heY_mdiff.comp w (hw_mdiff.comp w heX_mdiff)).differentiableAt
      have hψ_ana : AnalyticAt ℂ ψ (eY y) :=
        Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hψ_diff hψ_cont
      have hψ_val : (ψ ∘ eY) y = eY' (gFun y) := by
        simp only [ψ, Function.comp_apply, eY.left_inv hy_src]
      have hsymm_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) eY'.symm ((ψ ∘ eY) y) := by
        rw [hψ_val]
        exact mdifferentiableAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _)
          (eY'.map_source hgy_src)
      have hcomp := hsymm_md.comp y
        (hψ_ana.differentiableAt.mdifferentiableAt.comp y
          (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas y) hy_src))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [eY.open_source.mem_nhds hy_src,
        hg_cont.continuousAt (eY'.open_source.mem_nhds hgy_src)] with z hz1 hz2
      simp only [ψ, Function.comp_apply, eY.left_inv hz1, eY'.left_inv hz2]
    · exact haway y hyB
  have hg_ne : ∃ y₁ y₂ : Y, gFun y₁ ≠ gFun y₂ := by
    obtain ⟨x₁, x₂, hx⟩ := f'.nonconstant
    exact ⟨f x₁, f x₂, by simpa only [hgf] using hx⟩
  let gFin : FiniteHolomorphicMap Y Y' := FiniteHolomorphicMap.ofMDifferentiable hg_mdiff hg_ne
  have hgFin_comp : gFin.comp f = f' := FiniteHolomorphicMap.ext fun x ↦ by simp [gFin, hgf x]
  have hdeg_g : degree gFin = 1 := by
    have hcomp_deg := degree_comp gFin f
    rw [hgFin_comp, ← hdeg] at hcomp_deg
    have hdpos : 0 < degree f := TauCeti.RiemannSurface.degree_pos f
    nlinarith
  exact ⟨biholomorphOfDegreeEqOne gFin hdeg_g, fun x ↦ by simp [gFin, hgf x]⟩

end CommonFibresRigidity

end Papers.arxiv_2201_09289

end
