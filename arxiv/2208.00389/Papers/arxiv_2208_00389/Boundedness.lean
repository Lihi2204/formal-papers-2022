module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2208_00389.Constructions
public import Papers.arxiv_2208_00389.Separation

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Bounded Sets and Extended Normability in Extended Locally Convex Spaces

This module formalizes the boundedness and extended-normability theory from Section 5 of Kumar and
Jindal: bounded sets in extended locally convex spaces (Definitions 5.1--5.2, Remarks 5.3--5.4,
facts (a)--(g), and Example 5.5 on $c_{00}$), Minkowski extended norms of bounded neighborhoods
(Proposition 5.6), coincidence of topologies agreeing on an open subspace (Lemma 5.7), and the
extended normability theorem (Theorem 5.8).

## Main declarations

- `ExtendedLocallyConvex.IsElcsBounded`: Definition 5.2.
- `ExtendedLocallyConvex.isElcsBounded_iff_isVonNBounded`: Remark 5.3 (coincidence with von Neumann
  boundedness on a locally convex space).
- `ExtendedLocallyConvex.isElcsBounded_of_finite`, `ExtendedLocallyConvex.IsElcsBounded.subset`,
  `ExtendedLocallyConvex.IsElcsBounded.image_linearMap`,
  `ExtendedLocallyConvex.eq_bot_of_isElcsBounded_submodule`,
  `ExtendedLocallyConvex.isElcsBounded_range_of_tendsto`,
  `ExtendedLocallyConvex.IsElcsBounded.flc`: facts (a)--(g) following Remark 5.3.
- `ExtendedLocallyConvex.IsElcsBounded.exists_finite_subset_add_finiteSubmodule`: Remark 5.4.
- `ExtendedLocallyConvex.example55Seminorm`,
  `ExtendedLocallyConvex.example55_bounded_not_finite_add`: Example 5.5 on $c_{00}$.
- `ExtendedLocallyConvex.subset_finiteSubspace_of_absConvex_isElcsBounded`,
  `ExtendedLocallyConvex.minkowskiExtendedNorm_of_isElcsBounded_nhds`: Proposition 5.6.
- `ExtendedLocallyConvex.eq_of_eq_on_open_submodule`: Lemma 5.7.
- `ExtendedLocallyConvex.exists_extendedNorm_of_isElcsBounded_nhds`: Theorem 5.8.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 5, Definitions 5.1--5.2,
  Remarks 5.3--5.4, facts (a)--(g), Example 5.5: `IsElcsBounded`, `isElcsBounded_iff_isVonNBounded`,
  `isElcsBounded_of_finite`--`IsElcsBounded.flc`,
  `IsElcsBounded.exists_finite_subset_add_finiteSubmodule`, `example55_bounded_not_finite_add`.
- Section 5, Proposition 5.6:
  `subset_finiteSubspace_of_absConvex_isElcsBounded`,
  `minkowskiExtendedNorm_of_isElcsBounded_nhds`.
- Section 5, Lemma 5.7: `eq_of_eq_on_open_submodule`.
- Section 5, Theorem 5.8:
  `exists_extendedNorm_of_isElcsBounded_nhds`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped ComplexOrder ENNReal Pointwise

namespace Papers.arxiv_2208_00389

namespace ExtendedLocallyConvex

section BoundedSets

variable {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]

/-- A subset `A` of a topological vector space candidate `(X, τ)` is elcs-bounded if for every
neighborhood `U` of `0` in `(X, τ)` there exist a scalar `c > 0` and a finite subset `P ⊆ A` such
that `A ⊆ P + c • U`. -/
def IsElcsBounded [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ U ∈ 𝓝 (0 : X), ∃ (c : ℝ) (P : Set X), 0 < c ∧ P.Finite ∧ P ⊆ A ∧ A ⊆ P + c • U

theorem isElcsBounded_def [TopologicalSpace X] (A : Set X) :
    IsElcsBounded A =
      ∀ U ∈ 𝓝 (0 : X), ∃ (c : ℝ) (P : Set X), 0 < c ∧ P.Finite ∧ P ⊆ A ∧ A ⊆ P + c • U :=
  rfl

/-- On a locally convex space with continuous scalar multiplication, `IsElcsBounded` coincides
with von Neumann boundedness (`Bornology.IsVonNBounded 𝕜`). -/
theorem isElcsBounded_iff_isVonNBounded [TopologicalSpace X]
    [ContinuousSMul 𝕜 X] [LocallyConvexSpace ℝ X] (A : Set X) :
    IsElcsBounded A ↔ IsVonNBounded 𝕜 A := by
  have _ : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace 𝕜 X := by
    rw [locallyConvexSpace_iff_exists_convex_subset]
    intro x V hV
    obtain ⟨S, hS, hSc, hSV⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ X).mp inferInstance x V hV
    exact ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSV⟩
  constructor
  · intro hA U hU
    obtain ⟨V, ⟨hV_nhds, hV_bal, hV_conv⟩, hVU⟩ := (nhds_hasBasis_absConvex 𝕜 X).mem_iff.mp hU
    have hV_convR : Convex ℝ V := convex_RCLike_iff_convex_real.mp hV_conv
    obtain ⟨c, P, hc_pos, hP_fin, _, hAP⟩ := hA V hV_nhds
    have hV_abs : Absorbent ℝ V := absorbent_nhds_zero hV_nhds
    have hP_abs : ∃ r : ℝ, 0 < r ∧ P ⊆ r • V := by
      have hchoice : ∀ x : P, ∃ r : ℝ, 0 < r ∧ x.1 ∈ r • V := fun x ↦ by
        obtain ⟨r, hr_pos, hr⟩ := (hV_abs x.1).exists_pos
        exact ⟨r, hr_pos, hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton x.1)⟩
      choose r hr_pos hr_mem using hchoice
      classical
      let s : Finset X := hP_fin.toFinset
      let R' : ℝ := 1 + ∑ x ∈ s, if hx : x ∈ P then r ⟨x, hx⟩ else 0
      have hR'_pos : 0 < R' := by
        have hsum_nonneg : 0 ≤ ∑ x ∈ s, if hx : x ∈ P then r ⟨x, hx⟩ else 0 :=
          Finset.sum_nonneg fun x _ ↦ by
            split_ifs with hx
            · exact (hr_pos ⟨x, hx⟩).le
            · exact le_rfl
        linarith
      refine ⟨R', hR'_pos, fun x hxP ↦ ?_⟩
      have hxs : x ∈ s := hP_fin.mem_toFinset.mpr hxP
      have hrx_le : r ⟨x, hxP⟩ ≤ R' := by
        have h1 : (if hx : x ∈ P then r ⟨x, hx⟩ else 0) ≤
            ∑ y ∈ s, if hy : y ∈ P then r ⟨y, hy⟩ else 0 :=
          Finset.single_le_sum (f := fun y ↦ if hy : y ∈ P then r ⟨y, hy⟩ else 0) (fun y _ ↦ by
            split_ifs with hy
            · exact (hr_pos ⟨y, hy⟩).le
            · exact le_rfl) hxs
        simp only [hxP, ↓reduceDIte] at h1
        linarith
      rcases hr_mem ⟨x, hxP⟩ with ⟨v, hvV, hv_eq⟩
      have hratio_le : ‖((r ⟨x, hxP⟩ / R' : ℝ) : 𝕜)‖ ≤ 1 := by
        rw [RCLike.norm_ofReal, abs_of_pos (div_pos (hr_pos ⟨x, hxP⟩) hR'_pos),
          div_le_one hR'_pos]
        exact hrx_le
      have hv'_mem : ((r ⟨x, hxP⟩ / R' : ℝ) : 𝕜) • v ∈ V :=
        hV_bal _ hratio_le (smul_mem_smul_set hvV)
      refine ⟨((r ⟨x, hxP⟩ / R' : ℝ) : 𝕜) • v, hv'_mem, ?_⟩
      change R' • (((r ⟨x, hxP⟩ / R' : ℝ) : 𝕜) • v) = x
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
        mul_div_cancel₀ _ hR'_pos.ne']
      exact hv_eq
    rcases hP_abs with ⟨r, hr_pos, hPr⟩
    have hA_sub : A ⊆ (r + c) • V := by
      intro x hxA
      rcases hAP hxA with ⟨p, hpP, q, hqV, rfl⟩
      rcases hPr hpP with ⟨v₁, hv₁, rfl⟩
      rcases hqV with ⟨v₂, hv₂, rfl⟩
      have hrc : 0 < r + c := by linarith
      refine ⟨(r / (r + c)) • v₁ + (c / (r + c)) • v₂, ?_, ?_⟩
      · exact hV_convR hv₁ hv₂ (div_nonneg hr_pos.le hrc.le) (div_nonneg hc_pos.le hrc.le)
          (by field_simp [hrc.ne'])
      · change (r + c) • ((r / (r + c)) • v₁ + (c / (r + c)) • v₂) = r • v₁ + c • v₂
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hrc.ne', mul_div_cancel₀ _ hrc.ne']
    refine Absorbs.of_norm ⟨r + c, fun a ha x hxA ↦ ?_⟩
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) ha
    have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
    rcases hA_sub hxA with ⟨v, hvV, rfl⟩
    refine ⟨((r + c : ℝ) : 𝕜) • a⁻¹ • v, hVU ?_, ?_⟩
    · rw [← smul_assoc]
      have hnorm : ‖((r + c : ℝ) : 𝕜) * a⁻¹‖ ≤ 1 := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by linarith), norm_inv,
          ← div_eq_mul_inv, div_le_one ha_pos]
        exact ha
      have h1 : (((r + c : ℝ) : 𝕜) * a⁻¹) • v ∈ V := hV_bal _ hnorm (smul_mem_smul_set hvV)
      simpa [mul_smul] using h1
    · change a • (((r + c : ℝ) : 𝕜) • a⁻¹ • v) = (r + c) • v
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm a ((r + c : ℝ) : 𝕜),
        smul_inv_smul₀ ha_ne]
  · intro hA U hU
    obtain ⟨V, ⟨hV_nhds, hV_bal, hV_conv⟩, hVU⟩ := (nhds_hasBasis_absConvex 𝕜 X).mem_iff.mp hU
    have hV_convR : Convex ℝ V := convex_RCLike_iff_convex_real.mp hV_conv
    obtain ⟨r, hr_pos, hr⟩ := (hA hV_nhds).exists_pos
    by_cases hAne : A.Nonempty
    · rcases hAne with ⟨a₀, ha₀⟩
      have hA_rV : A ⊆ r • V := fun x hxA ↦ by
        have hnorm_r : r ≤ ‖(r : 𝕜)‖ := by
          rw [RCLike.norm_ofReal, abs_of_pos hr_pos]
        obtain ⟨v, hvV, hv_eq⟩ := hr (r : 𝕜) hnorm_r hxA
        refine ⟨v, hvV, ?_⟩
        change r • v = x
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        exact hv_eq
      have hA_sub : A ⊆ ({a₀} : Set X) + (2 * r) • U := by
        intro x hxA
        rcases hA_rV hxA with ⟨v₁, hv₁, hx_eq⟩
        rcases hA_rV ha₀ with ⟨v₂, hv₂, ha₀_eq⟩
        have hv₁_eq : r • v₁ = x := hx_eq
        have hv₂_eq : r • v₂ = a₀ := ha₀_eq
        have hneg : -v₂ ∈ V := by
          have := hV_bal (-1 : 𝕜) (by simp) (smul_mem_smul_set hv₂)
          simpa using this
        have hv_sub : (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • (-v₂) ∈ V :=
          hV_convR hv₁ hneg (by norm_num) (by norm_num) (by norm_num)
        refine ⟨a₀, mem_singleton a₀, x - a₀, ?_, by abel_nf⟩
        refine ⟨(1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • (-v₂), hVU hv_sub, ?_⟩
        change (2 * r) • ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • (-v₂)) = x - a₀
        rw [smul_add, smul_smul, smul_smul, smul_neg]
        have hmul : 2 * r * (1 / 2 : ℝ) = r := by ring
        rw [hmul, hv₁_eq, hv₂_eq]
        abel
      exact ⟨2 * r, {a₀}, by positivity, finite_singleton a₀, singleton_subset_iff.mpr ha₀, hA_sub⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      exact ⟨1, ∅, one_pos, finite_empty, Subset.rfl, empty_subset _⟩

/-- Every finite subset of a topological additive group is elcs-bounded. -/
theorem isElcsBounded_of_finite [TopologicalSpace X] {A : Set X} (hA : A.Finite) :
    IsElcsBounded A := by
  intro U hU
  refine ⟨1, A, one_pos, hA, Subset.rfl, fun x hx ↦ ⟨x, hx, 0, ?_, by simp⟩⟩
  exact ⟨0, mem_of_mem_nhds hU, by simp⟩

/-- Every subset of an elcs-bounded set in an elcs is elcs-bounded. -/
theorem IsElcsBounded.subset [TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    {A B : Set X} (hB : IsElcsBounded B) (hAB : A ⊆ B) :
    IsElcsBounded A := by
  have _ : IsTopologicalAddGroup X := he.1
  intro U hU
  obtain ⟨V, ⟨hV_nhds, hV_bal, hV_conv⟩, hVU⟩ := he.hasBasis_absConvex.mem_iff.mp hU
  obtain ⟨c, P, hc_pos, hP_fin, _, hBP⟩ := hB V hV_nhds
  let Q : Set X := {p ∈ P | (A ∩ ((fun x ↦ p + x) '' (c • V))).Nonempty}
  have hQ_fin : Q.Finite := hP_fin.subset fun _ h ↦ h.1
  have hchoice : ∀ q : Q, ∃ a : X, a ∈ A ∧ a ∈ (fun x ↦ q.1 + x) '' (c • V) := fun q ↦ q.2.2
  choose f hfA hfq using hchoice
  let P' : Set X := range f
  have hP'_fin : P'.Finite :=
    have : Finite Q := hQ_fin.to_subtype
    finite_range f
  have hP'_sub : P' ⊆ A := by
    rintro _ ⟨q, rfl⟩
    exact hfA q
  refine ⟨2 * c, P', by positivity, hP'_fin, hP'_sub, fun a haA ↦ ?_⟩
  rcases hBP (hAB haA) with ⟨p, hpP, v₁, hv₁, ha_eq⟩
  have ha_eq' : p + v₁ = a := ha_eq
  have hpQ : p ∈ Q := ⟨hpP, a, haA, v₁, hv₁, ha_eq'⟩
  let q : Q := ⟨p, hpQ⟩
  rcases hfq q with ⟨v₂, hv₂, hfq_eq⟩
  rcases hv₁ with ⟨w₁, hw₁V, hv₁_eq⟩
  rcases hv₂ with ⟨w₂, hw₂V, hv₂_eq⟩
  have hw_neg : -w₂ ∈ V := by
    have := hV_bal (-1 : 𝕜) (by simp) (smul_mem_smul_set hw₂V)
    simpa using this
  have hmid : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • (-w₂) ∈ V :=
    hV_conv hw₁V hw_neg (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f q, mem_range_self q, (2 * c) • ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • (-w₂)),
    ⟨_, hVU hmid, rfl⟩, ?_⟩
  change f q + (2 * c) • ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • (-w₂)) = a
  have hfq_eq' : p + c • w₂ = f q := by simpa [q, ← hv₂_eq] using hfq_eq
  have ha_eq'' : p + c • w₁ = a := by simpa [← hv₁_eq] using ha_eq'
  rw [smul_add, smul_smul, smul_smul, smul_neg]
  have hmul : 2 * c * (1 / 2 : ℝ) = c := by ring
  rw [hmul, ← hfq_eq', ← ha_eq'']
  abel

/-- The image of an elcs-bounded set under a continuous linear map is elcs-bounded. -/
theorem IsElcsBounded.image_linearMap [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : IsElcsBounded A) (T : X →ₗ[𝕜] Y) (hT : Continuous T) :
    IsElcsBounded (T '' A) := by
  intro V hV
  have hpre : T ⁻¹' V ∈ 𝓝 (0 : X) := hT.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨c, P, hc_pos, hP_fin, hPA, hAP⟩ := hA (T ⁻¹' V) hpre
  refine ⟨c, T '' P, hc_pos, hP_fin.image T, image_mono hPA, ?_⟩
  rintro _ ⟨x, hxA, rfl⟩
  rcases hAP hxA with ⟨p, hpP, u, ⟨w, hw, hu_eq⟩, hx_eq⟩
  have hu_eq' : c • w = u := hu_eq
  have hx_eq' : p + c • w = x := by simpa [← hu_eq'] using hx_eq
  refine ⟨T p, mem_image_of_mem T hpP, c • T w, ⟨T w, hw, rfl⟩, ?_⟩
  change T p + c • T w = T x
  rw [← hx_eq', map_add]
  congr 1
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), T.map_smul]

/-- In a Hausdorff elcs `(X, τ)`, the only elcs-bounded submodule is `{0}`. -/
theorem eq_bot_of_isElcsBounded_submodule [TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    [T2Space X] (M : Submodule 𝕜 X) (hM : IsElcsBounded (M : Set X)) :
    M = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hxM
  by_contra hx0
  obtain ⟨f, hf_cont, hfx⟩ := exists_continuous_linearMap_ne_zero he hx0
  have hfM : IsElcsBounded (f '' (M : Set X)) := hM.image_linearMap f hf_cont
  have hfM_vn : IsVonNBounded 𝕜 (f '' (M : Set X)) :=
    (isElcsBounded_iff_isVonNBounded (f '' (M : Set X))).mp hfM
  obtain ⟨R, hR⟩ := ((NormedSpace.isVonNBounded_iff 𝕜).mp hfM_vn).exists_norm_le
  have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
  let t : ℝ := (max R 0 + 1) / ‖f x‖
  have ht_pos : 0 < t := div_pos (by positivity) hfx_pos
  have htx : f ((t : 𝕜) • x) ∈ f '' (M : Set X) :=
    mem_image_of_mem f (M.smul_mem (t : 𝕜) hxM)
  have hle : ‖f ((t : 𝕜) • x)‖ ≤ R := hR _ htx
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos] at hle
  have heq : t * ‖f x‖ = max R 0 + 1 := div_mul_cancel₀ _ hfx_pos.ne'
  linarith [le_max_left R 0]

/-- The range of any convergent sequence in an elcs is elcs-bounded. -/
theorem isElcsBounded_range_of_tendsto [TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    {x : ℕ → X} {a : X} (hx : Tendsto x atTop (𝓝 a)) :
    IsElcsBounded (range x) := by
  have _ : IsTopologicalAddGroup X := he.1
  intro U hU
  obtain ⟨V, ⟨hV_nhds, hV_bal, hV_conv⟩, hVU⟩ := he.hasBasis_absConvex.mem_iff.mp hU
  have hVa : (fun z ↦ z - a) ⁻¹' V ∈ 𝓝 a :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hV_nhds)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx hVa)
  let P : Set X := x '' ({n : ℕ | n ≤ N})
  have hP_fin : P.Finite := (finite_le_nat N).image x
  have hP_sub : P ⊆ range x := by
    rintro _ ⟨n, _, rfl⟩
    exact mem_range_self n
  refine ⟨2, P, by norm_num, hP_fin, hP_sub, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · refine ⟨x n, ⟨n, hn, rfl⟩, 0, ⟨0, mem_of_mem_nhds hU, by simp⟩, by simp⟩
  · have hnN : N ≤ n := le_of_not_ge hn
    have h1 : x n - a ∈ V := hN n hnN
    have h2 : x N - a ∈ V := hN N le_rfl
    have h2neg : -(x N - a) ∈ V := by
      have := hV_bal (-1 : 𝕜) (by simp) (smul_mem_smul_set h2)
      simpa using this
    have hmid : (1 / 2 : ℝ) • (x n - a) + (1 / 2 : ℝ) • (-(x N - a)) ∈ V :=
      hV_conv h1 h2neg (by norm_num) (by norm_num) (by norm_num)
    refine ⟨x N, ⟨N, Nat.le_refl N, rfl⟩,
      (2 : ℝ) • ((1 / 2 : ℝ) • (x n - a) + (1 / 2 : ℝ) • (-(x N - a))),
      ⟨_, hVU hmid, rfl⟩, ?_⟩
    change x N + (2 : ℝ) • ((1 / 2 : ℝ) • (x n - a) + (1 / 2 : ℝ) • (-(x N - a))) = x n
    rw [smul_add, smul_smul, smul_smul]
    norm_num

/-- Every elcs-bounded subset of an elcs `(X, τ)` is elcs-bounded in `(X, τ_F)`. -/
theorem IsElcsBounded.flc [t : TopologicalSpace X] (he : IsExtendedLocallyConvex 𝕜 X)
    {A : Set X} (hA : @IsElcsBounded X _ _ t A) :
    @IsElcsBounded X _ _ (@flcTopology 𝕜 X _ _ _ t) A := by
  have hadd : IsTopologicalAddGroup X := he.1
  intro U hU
  exact hA U (nhds_mono (@le_flcTopology 𝕜 X _ _ _ _ _ t hadd) hU)

/-- If `A` is elcs-bounded in `(X, τ)` and `ρ` is a continuous extended seminorm on `(X, τ)`,
then there exists a finite subset `P ⊆ A` with `A ⊆ P + X_{fin}^ρ`. -/
theorem IsElcsBounded.exists_finite_subset_add_finiteSubmodule [TopologicalSpace X]
    {A : Set X} (hA : IsElcsBounded A) {ρ : ExtendedSeminorm 𝕜 X} (hρ : Continuous ρ) :
    ∃ P : Set X, P.Finite ∧ P ⊆ A ∧ A ⊆ P + (ρ.finiteSubmodule : Set X) := by
  have hball_nhds : ρ.ball 0 1 ∈ 𝓝 (0 : X) := by
    have hopen : IsOpen (ρ.ball 0 1) := by
      have heq : ρ.ball 0 1 = ρ ⁻¹' Iio 1 := by ext x; simp
      rw [heq]
      exact hρ.isOpen_preimage (Iio 1) isOpen_Iio
    exact hopen.mem_nhds (by simp)
  obtain ⟨c, P, _, hP_fin, hPA, hAP⟩ := hA (ρ.ball 0 1) hball_nhds
  refine ⟨P, hP_fin, hPA, fun x hxA ↦ ?_⟩
  rcases hAP hxA with ⟨p, hpP, u, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨p, hpP, c • w, ?_, rfl⟩
  change ρ (c • w) < ⊤
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ρ.map_smul_eq_mul]
  have hw_lt : ρ w < 1 := by simpa [ExtendedSeminorm.mem_ball_zero] using hw
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hw_lt.trans ENNReal.one_lt_top)

end BoundedSets

section Example55

/-- The extended seminorm `ρ_n` on `c₀₀ = ℕ →₀ ℝ` given by `ρ_n(x) = ∞` if `x n ≠ 0`, and
`sup_i |x i|` if `x n = 0`. -/
noncomputable def example55Seminorm (n : ℕ) : ExtendedSeminorm ℝ (ℕ →₀ ℝ) where
  toFun x :=
    if x n ≠ 0 then ⊤
    else ((x.support.sup fun i ↦ ‖x i‖₊ : NNReal) : ℝ≥0∞)
  map_smul' a x := by
    by_cases ha : a = 0
    · subst ha
      simp
    · by_cases hxn : x n = 0
      · have haxn : (a • x) n = 0 := by simp [hxn]
        simp only [hxn, haxn, ne_eq, not_true_eq_false, ↓reduceIte]
        have hsup : ((a • x).support.sup fun i ↦ ‖(a • x) i‖₊) =
            ‖a‖₊ * (x.support.sup fun i ↦ ‖x i‖₊) := by
          have hsupp : (a • x).support = x.support := Finsupp.support_smul_eq ha
          rw [hsupp]
          apply le_antisymm
          · refine Finset.sup_le fun i hi ↦ ?_
            rw [Finsupp.smul_apply, smul_eq_mul, nnNorm_mul]
            exact mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun j ↦ ‖x j‖₊) hi) bot_le
          · by_cases hs : x.support.Nonempty
            · have ha_pos : (0 : NNReal) < ‖a‖₊ := nnNorm_pos.mpr ha
              have hinv : (x.support.sup fun j ↦ ‖x j‖₊) ≤
                  (x.support.sup fun j ↦ ‖(a • x) j‖₊) / ‖a‖₊ := by
                refine Finset.sup_le fun i hi ↦ ?_
                rw [le_div_iff₀ ha_pos, mul_comm]
                have h1 : ‖a‖₊ * ‖x i‖₊ = ‖(a • x) i‖₊ := by
                  rw [Finsupp.smul_apply, smul_eq_mul, nnNorm_mul]
                rw [h1]
                exact Finset.le_sup (f := fun j ↦ ‖(a • x) j‖₊) hi
              rwa [le_div_iff₀ ha_pos, mul_comm] at hinv
            · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
              simp
        rw [hsup, ENNReal.coe_mul, eNorm_eq_nnNorm]
      · have haxn : (a • x) n ≠ 0 := by
          rw [Finsupp.smul_apply, smul_eq_mul]
          exact mul_ne_zero ha hxn
        simp only [hxn, haxn, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [ENNReal.mul_top (by simpa [eNorm_eq_zero] using ha)]
  map_add_le' x y := by
    by_cases hxn : x n ≠ 0
    · simp [hxn]
    · by_cases hyn : y n ≠ 0
      · simp [hyn]
      · push Not at hxn hyn
        have hxy : (x + y) n = 0 := by simp [hxn, hyn]
        simp only [hxn, hyn, hxy, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
        refine Finset.sup_le fun i _ ↦ ?_
        have h1 : ‖(x + y) i‖₊ ≤ ‖x i‖₊ + ‖y i‖₊ := nnNorm_add_le (x i) (y i)
        have hx_le : ‖x i‖₊ ≤ x.support.sup fun j ↦ ‖x j‖₊ := by
          by_cases hi : i ∈ x.support
          · exact Finset.le_sup (f := fun j ↦ ‖x j‖₊) hi
          · rw [Finsupp.notMem_support_iff.mp hi, nnNorm_zero]
            exact bot_le
        have hy_le : ‖y i‖₊ ≤ y.support.sup fun j ↦ ‖y j‖₊ := by
          by_cases hi : i ∈ y.support
          · exact Finset.le_sup (f := fun j ↦ ‖y j‖₊) hi
          · rw [Finsupp.notMem_support_iff.mp hi, nnNorm_zero]
            exact bot_le
        exact h1.trans (add_le_add hx_le hy_le)

/-- On `c₀₀ = ℕ →₀ ℝ` with the elcs topology `τ = ⨅ n, (example55Seminorm n).topology`,
`X_{fin} = {0}` and `A = {e_n : n ∈ ℕ}` is elcs-bounded in `(X, τ)`, yet `A ⊈ P + X_{fin}` for
every finite subset `P`. -/
theorem example55_bounded_not_finite_add :
    let τ : TopologicalSpace (ℕ →₀ ℝ) := ⨅ n : ℕ, (example55Seminorm n).topology
    let A : Set (ℕ →₀ ℝ) := range fun n : ℕ ↦ Finsupp.single n (1 : ℝ)
    @IsExtendedLocallyConvex ℝ (ℕ →₀ ℝ) _ _ _ _ _ τ ∧
      @ExtendedLocallyConvex.finiteSubspace ℝ (ℕ →₀ ℝ) _ _ _ τ = ⊥ ∧
      @IsElcsBounded (ℕ →₀ ℝ) _ _ τ A ∧
      ∀ P : Set (ℕ →₀ ℝ), P.Finite →
        ¬ (A ⊆ P + (@ExtendedLocallyConvex.finiteSubspace ℝ (ℕ →₀ ℝ) _ _ _ τ : Set (ℕ →₀ ℝ))) := by
  intro τ A
  have hτ_eq : τ = ⨅ p ∈ range example55Seminorm, p.topology := by
    rw [iInf_range]
  have hadd : @IsTopologicalAddGroup (ℕ →₀ ℝ) τ _ :=
    hτ_eq.symm ▸ isTopologicalAddGroup_iInf_extendedSeminorm (range example55Seminorm)
  let _ : TopologicalSpace (ℕ →₀ ℝ) := τ
  have he : IsExtendedLocallyConvex ℝ (ℕ →₀ ℝ) :=
    (isExtendedLocallyConvex_iff_isExtendedSeminormedSpace (𝕜 := ℝ) (X := ℕ →₀ ℝ)).mpr
      ⟨range example55Seminorm, hτ_eq⟩
  have hfin_bot : ExtendedLocallyConvex.finiteSubspace ℝ (ℕ →₀ ℝ) = ⊥ := by
    rw [finiteSubspace_eq_iInf_of_eq_iInf hτ_eq, Submodule.eq_bot_iff]
    intro x hx
    ext n
    have hxn : x ∈ (example55Seminorm n).finiteSubmodule := by
      have h1 : ∀ p ∈ range example55Seminorm, x ∈ p.finiteSubmodule := by
        simpa [Submodule.mem_iInf] using hx
      exact h1 (example55Seminorm n) ⟨n, rfl⟩
    change example55Seminorm n x < ⊤ at hxn
    by_contra hne
    have hne' : x n ≠ 0 := hne
    have htop : example55Seminorm n x = ⊤ := by simp [example55Seminorm, hne']
    exact hxn.ne htop
  have hA_bdd : IsElcsBounded A := by
    intro U hU
    have hU' : U ∈ @nhds (ℕ →₀ ℝ) (⨅ n : ℕ, (example55Seminorm n).topology) 0 := hU
    rw [nhds_iInf, Filter.mem_iInf] at hU'
    rcases hU' with ⟨I, hIfin, V, hV, hVU⟩
    have hrad : ∀ i : I, ∃ r : ℝ≥0∞, 0 < r ∧ (example55Seminorm i.1).ball 0 r ⊆ V i := fun i ↦
      (example55Seminorm i.1).hasBasis_nhds_zero.mem_iff.mp (hV i)
    choose r hr_pos hr_sub using hrad
    classical
    let s : Finset ℕ := hIfin.toFinset
    let rmin : ℝ≥0∞ := min 1 (s.inf fun n ↦ if hn : n ∈ I then r ⟨n, hn⟩ else 1)
    have hrmin_pos : 0 < rmin := by
      rw [lt_min_iff]
      refine ⟨zero_lt_one, (Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun n hn ↦ ?_⟩
      have hnI : n ∈ I := hIfin.mem_toFinset.mp hn
      simp only [hnI, ↓reduceDIte]
      exact hr_pos ⟨n, hnI⟩
    have hrmin_ne_top : rmin ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
    have hrmin_real_pos : 0 < rmin.toReal := ENNReal.toReal_pos hrmin_pos.ne' hrmin_ne_top
    let c : ℝ := 2 / rmin.toReal
    have hc_pos : 0 < c := div_pos (by norm_num) hrmin_real_pos
    obtain ⟨m₀, hm₀⟩ := Infinite.exists_notMem_finset s
    have hm₀_I : m₀ ∉ I := fun h ↦ hm₀ (hIfin.mem_toFinset.mpr h)
    let P : Set (ℕ →₀ ℝ) := (fun n : ℕ ↦ Finsupp.single n (1 : ℝ)) '' (insert m₀ I)
    have hP_fin : P.Finite := (hIfin.insert m₀).image _
    have hP_sub : P ⊆ A := by
      rintro _ ⟨n, _, rfl⟩
      exact mem_range_self n
    have h0U : (0 : ℕ →₀ ℝ) ∈ U := by
      rw [hVU]
      refine mem_iInter.mpr fun i ↦ hr_sub i ?_
      simpa [ExtendedSeminorm.mem_ball_zero] using hr_pos i
    refine ⟨c, P, hc_pos, hP_fin, hP_sub, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ∈ I
    · refine ⟨Finsupp.single m 1, ⟨m, mem_insert_of_mem m₀ hm, rfl⟩, 0,
        ⟨0, h0U, by simp⟩, by simp⟩
    · let w : ℕ →₀ ℝ := c⁻¹ • (Finsupp.single m (1 : ℝ) - Finsupp.single m₀ (1 : ℝ))
      have hwU : w ∈ U := by
        rw [hVU]
        refine mem_iInter.mpr fun i ↦ hr_sub i ?_
        rw [ExtendedSeminorm.mem_ball_zero]
        have hnm : i.1 ≠ m := fun h ↦ hm (h ▸ i.2)
        have hnm₀ : i.1 ≠ m₀ := fun h ↦ hm₀_I (h ▸ i.2)
        have hwn : w i.1 = 0 := by
          simp [w, Finsupp.single_eq_of_ne hnm, Finsupp.single_eq_of_ne hnm₀]
        let c_nn : NNReal := ⟨c⁻¹, (inv_pos.mpr hc_pos).le⟩
        have hsup_le : (w.support.sup fun j ↦ ‖w j‖₊) ≤ c_nn := by
          refine Finset.sup_le fun j _ ↦ ?_
          change (‖w j‖ : ℝ) ≤ c⁻¹
          rw [Finsupp.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hc_pos)]
          have hdiff_le : ‖(Finsupp.single m (1 : ℝ) - Finsupp.single m₀ (1 : ℝ)) j‖ ≤ 1 := by
            simp only [Finsupp.coe_sub, Pi.sub_apply]
            by_cases hjm : j = m
            · subst hjm
              by_cases hmm₀ : j = m₀
              · subst hmm₀; simp
              · simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hmm₀]
            · by_cases hjm₀ : j = m₀
              · subst hjm₀
                simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjm]
              · simp [Finsupp.single_eq_of_ne hjm, Finsupp.single_eq_of_ne hjm₀]
          nlinarith [inv_pos.mpr hc_pos]
        have hρw : example55Seminorm i.1 w ≤ ENNReal.ofReal c⁻¹ := by
          have hval : example55Seminorm i.1 w =
              ((w.support.sup fun j ↦ ‖w j‖₊ : NNReal) : ℝ≥0∞) := by
            simp [example55Seminorm, hwn]
          rw [hval]
          have hcoe : ENNReal.ofReal c⁻¹ = (c_nn : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            rfl
          rw [hcoe]
          exact ENNReal.coe_le_coe.mpr hsup_le
        have hcinv_lt : ENNReal.ofReal c⁻¹ < r i := by
          have hcinv_eq : c⁻¹ = rmin.toReal / 2 := by
            dsimp [c]
            field_simp [hrmin_real_pos.ne']
          have hlt_rmin : ENNReal.ofReal c⁻¹ < rmin := by
            have h1 : ENNReal.ofReal c⁻¹ < ENNReal.ofReal rmin.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hrmin_real_pos).mpr (by linarith)
            rwa [ENNReal.ofReal_toReal hrmin_ne_top] at h1
          have hrmin_le : rmin ≤ r i := by
            refine (min_le_right _ _).trans ?_
            have hns : i.1 ∈ s := hIfin.mem_toFinset.mpr i.2
            have hle := Finset.inf_le (f := fun k ↦ if hk : k ∈ I then r ⟨k, hk⟩ else 1) hns
            simpa [i.2] using hle
          exact hlt_rmin.trans_le hrmin_le
        exact hρw.trans_lt hcinv_lt
      refine ⟨Finsupp.single m₀ 1, ⟨m₀, mem_insert m₀ I, rfl⟩, c • w, ⟨w, hwU, rfl⟩, ?_⟩
      change Finsupp.single m₀ 1 + c • w = Finsupp.single m 1
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      abel
  refine ⟨he, hfin_bot, hA_bdd, fun P hP_fin hsub ↦ ?_⟩
  rw [hfin_bot] at hsub
  have hsub' : A ⊆ P := by
    intro x hx
    rcases hsub hx with ⟨p, hpP, z, hz0, rfl⟩
    have hz : z = 0 := hz0
    simpa [hz] using hpP
  have hA_inf : A.Infinite := by
    refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have h1 := DFunLike.congr_fun hmn m
    by_contra hne
    simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
  exact hA_inf (hP_fin.subset hsub')

end Example55

section ExtendedNormability

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
  [IsScalarTower ℝ 𝕜 X]

/-- Every balanced, convex, elcs-bounded subset `A` of an elcs `(X, τ)` is contained in the
finite subspace `X_{fin}`. -/
theorem subset_finiteSubspace_of_absConvex_isElcsBounded [TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) {A : Set X} (hA_bal : Balanced 𝕜 A)
    (hA_conv : Convex ℝ A) (hA_bdd : IsElcsBounded A) :
    A ⊆ (ExtendedLocallyConvex.finiteSubspace 𝕜 X : Set X) := by
  have _ : IsTopologicalAddGroup X := he.1
  intro x hxA
  change x ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X
  rw [mem_finiteSubspace_iff_forall_continuous_extendedSeminorm he]
  intro ρ hρ
  by_contra htop
  have hρx : ρ x = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
  have h0A : (0 : X) ∈ A := by
    have := hA_bal (0 : 𝕜) (by simp) (smul_mem_smul_set hxA)
    simpa using this
  let seg : Set X := (fun t : ℝ ↦ t • x) '' Icc (0 : ℝ) 1
  have hseg_sub : seg ⊆ A := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    change t • x ∈ A
    have hcomb : t • x = (1 - t) • (0 : X) + t • x := by simp
    rw [hcomb]
    exact hA_conv h0A hxA (by linarith) ht0 (by ring)
  have hseg_bdd : IsElcsBounded seg := hA_bdd.subset he hseg_sub
  have hball_nhds : ρ.ball 0 1 ∈ 𝓝 (0 : X) := by
    have hopen : IsOpen (ρ.ball 0 1) := by
      have heq : ρ.ball 0 1 = ρ ⁻¹' Iio 1 := by ext y; simp
      rw [heq]
      exact hρ.isOpen_preimage (Iio 1) isOpen_Iio
    exact hopen.mem_nhds (by simp)
  obtain ⟨c, P, _, hP_fin, hP_seg, hseg_cov⟩ := hseg_bdd (ρ.ball 0 1) hball_nhds
  have hseg_sub_P : seg ⊆ P := by
    rintro _ ⟨t, ht, rfl⟩
    rcases hseg_cov ⟨t, ht, rfl⟩ with ⟨p, hpP, u, ⟨w, hw, hu_eq⟩, hpeq⟩
    rcases hP_seg hpP with ⟨s, hs, hs_eq⟩
    by_cases hst : t = s
    · subst hst
      exact hs_eq.symm ▸ hpP
    · exfalso
      have hdiff : (t - s) • x = c • w := by
        rw [sub_smul]
        have hpeq' : s • x + c • w = t • x := by
          have h1 : p + u = t • x := hpeq
          have h2 : s • x = p := hs_eq
          have h3 : c • w = u := hu_eq
          rw [← h2, ← h3] at h1
          exact h1
        have h1 := congrArg (· - s • x) hpeq'
        simpa [add_sub_cancel_left] using h1.symm
      have hts_ne : (((t - s : ℝ) : 𝕜)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hst
      have hρ_lhs : ρ ((t - s) • x) = ⊤ := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ρ.map_smul_eq_mul, hρx,
          ENNReal.mul_top (by simpa [eNorm_eq_zero] using hts_ne)]
      have hρ_rhs : ρ (c • w) < ⊤ := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ρ.map_smul_eq_mul]
        have hw_lt : ρ w < 1 := by simpa [ExtendedSeminorm.mem_ball_zero] using hw
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hw_lt.trans ENNReal.one_lt_top)
      rw [hdiff] at hρ_lhs
      exact hρ_rhs.ne hρ_lhs
  have hseg_fin : seg.Finite := hP_fin.subset hseg_sub_P
  have hIcc_inf : (Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  have hinj : InjOn (fun t : ℝ ↦ t • x) (Icc (0 : ℝ) 1) := by
    intro s _ t _ hst
    by_contra hne
    have hst' : s • x = t • x := hst
    have hdiff : (s - t) • x = 0 := by rw [sub_smul, hst', sub_self]
    have h0 : ρ ((s - t) • x) = 0 := by rw [hdiff, ρ.map_zero]
    have hst_ne : (((s - t : ℝ) : 𝕜)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ρ.map_smul_eq_mul, hρx,
      ENNReal.mul_top (by simpa [eNorm_eq_zero] using hst_ne)] at h0
    exact ENNReal.top_ne_zero h0
  exact (hIcc_inf.image hinj) hseg_fin

/-- In a Hausdorff elcs `(X, τ)`, if `U` is a balanced, convex, elcs-bounded neighborhood of `0`,
then its Minkowski functional `ρ_U` is a continuous extended norm on `X` whose finite subspace is
`X_{fin}`. -/
theorem minkowskiExtendedNorm_of_isElcsBounded_nhds [TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) [T2Space X] {U : Set X} (hU_nhds : U ∈ 𝓝 (0 : X))
    (hU_bal : Balanced 𝕜 U) (hU_conv : Convex ℝ U) (hU_bdd : IsElcsBounded U) :
    ∃ N : ExtendedNorm 𝕜 X,
      (∀ x : X, N x = minkowskiExtendedSeminorm (mem_of_mem_nhds hU_nhds) hU_bal hU_conv x) ∧
      Continuous (N : X → ℝ≥0∞) ∧
      N.toExtendedSeminorm.finiteSubmodule = ExtendedLocallyConvex.finiteSubspace 𝕜 X := by
  have hadd : IsTopologicalAddGroup X := he.1
  have h0U : (0 : X) ∈ U := mem_of_mem_nhds hU_nhds
  let ρU : ExtendedSeminorm 𝕜 X := minkowskiExtendedSeminorm h0U hU_bal hU_conv
  have hρU_cont : Continuous ρU :=
    (continuous_minkowskiExtendedSeminorm_iff h0U hU_bal hU_conv).mpr hU_nhds
  have hsep : ∀ x : X, ρU x = 0 → x = 0 := by
    intro x hx0
    by_contra hne
    obtain ⟨f, hf_cont, hfx⟩ := exists_continuous_linearMap_ne_zero he hne
    have hfU_bdd : IsVonNBounded 𝕜 (f '' U) :=
      (isElcsBounded_iff_isVonNBounded (f '' U)).mp (hU_bdd.image_linearMap f hf_cont)
    obtain ⟨R, hR⟩ := ((NormedSpace.isVonNBounded_iff 𝕜).mp hfU_bdd).exists_norm_le
    have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    let t : ℝ := (max R 0 + 1) / ‖f x‖
    have ht_pos : 0 < t := div_pos (by positivity) hfx_pos
    have htx_U : t • x ∈ U := by
      refine mem_of_extendedGauge_lt_one hU_bal ?_
      change ρU (t • x) < 1
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ρU.map_smul_eq_mul, hx0, mul_zero]
      exact zero_lt_one
    have hle : ‖f (t • x)‖ ≤ R := hR _ (mem_image_of_mem f htx_U)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_pos ht_pos] at hle
    have heq : t * ‖f x‖ = max R 0 + 1 := div_mul_cancel₀ _ hfx_pos.ne'
    linarith [le_max_left R 0]
  let N : ExtendedNorm 𝕜 X := { toExtendedSeminorm := ρU, eq_zero_of_map_eq_zero' := hsep }
  refine ⟨N, fun _ ↦ rfl, hρU_cont, ?_⟩
  apply le_antisymm
  · intro x hx
    change ρU x < ⊤ at hx
    obtain ⟨t, _, _, htx⟩ := exists_lt_of_extendedGauge_lt hx
    rcases htx with ⟨u, huU, htu_eq⟩
    have hu_fin : u ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X :=
      subset_finiteSubspace_of_absConvex_isElcsBounded he hU_bal hU_conv hU_bdd huU
    have hx_eq : x = (t : 𝕜) • u := by
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact htu_eq.symm
    rw [hx_eq]
    exact (ExtendedLocallyConvex.finiteSubspace 𝕜 X).smul_mem (t : 𝕜) hu_fin
  · intro x hx
    have hopen : IsOpen (ρU.finiteSubmodule : Set X) :=
      ((ρU.continuous_iff_le_topology hadd).mp hρU_cont) _ ρU.isOpen_finiteSubmodule
    exact (ExtendedLocallyConvex.mem_finiteSubspace 𝕜 X).mp hx ρU.finiteSubmodule hopen

/-- Extended normability criterion: if a Hausdorff elcs `(X, τ)` has an elcs-bounded neighborhood
of `0`, then there exists an extended norm `N` on `X` whose finite subspace equals `X_{fin}` and
whose induced topology equals `τ`. -/
theorem exists_extendedNorm_of_isElcsBounded_nhds [t : TopologicalSpace X]
    (he : IsExtendedLocallyConvex 𝕜 X) [T2Space X]
    {U : Set X} (hU_nhds : U ∈ 𝓝 (0 : X)) (hU_bdd : IsElcsBounded U) :
    ∃ N : ExtendedNorm 𝕜 X,
      N.toExtendedSeminorm.finiteSubmodule = ExtendedLocallyConvex.finiteSubspace 𝕜 X ∧
      N.topology = t := by
  have hadd : IsTopologicalAddGroup X := he.1
  obtain ⟨V, ⟨hV_nhds, hV_bal, hV_conv⟩, hVU⟩ := he.hasBasis_absConvex.mem_iff.mp hU_nhds
  have hV_bdd : IsElcsBounded V := hU_bdd.subset he hVU
  obtain ⟨N, hN_eq, hN_cont, hN_fin⟩ :=
    minkowskiExtendedNorm_of_isElcsBounded_nhds he hV_nhds hV_bal hV_conv hV_bdd
  refine ⟨N, hN_fin, ?_⟩
  have hle_tN : t ≤ N.topology :=
    (N.toExtendedSeminorm.continuous_iff_le_topology hadd).mp hN_cont
  refine le_antisymm ?_ hle_tN
  refine topologicalSpace_le_of_nhds_zero N.toExtendedSeminorm.isTopologicalAddGroup hadd
    fun W hW ↦ ?_
  obtain ⟨W₀, ⟨hW₀_nhds, hW₀_bal, hW₀_conv⟩, hW₀W⟩ := he.hasBasis_absConvex.mem_iff.mp hW
  have hV_sub_fin : V ⊆ (ExtendedLocallyConvex.finiteSubspace 𝕜 X : Set X) :=
    subset_finiteSubspace_of_absConvex_isElcsBounded he hV_bal hV_conv hV_bdd
  have hW₀_sub : Subtype.val ⁻¹' W₀ ∈
      @nhds (ExtendedLocallyConvex.finiteSubspace 𝕜 X)
        (@instTopologicalSpaceSubtype X (· ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X) t) 0 := by
    rw [nhds_induced]
    exact Filter.mem_comap.mpr ⟨W₀, hW₀_nhds, Subset.rfl⟩
  have hV_pre_bdd : @IsElcsBounded (ExtendedLocallyConvex.finiteSubspace 𝕜 X) _ _
      (@instTopologicalSpaceSubtype X (· ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X) t)
      (Subtype.val ⁻¹' V) := by
    intro A hA
    rw [nhds_induced, Filter.mem_comap] at hA
    rcases hA with ⟨B, hB, hBA⟩
    obtain ⟨c, P, hc_pos, hP_fin, hPV, hVP⟩ := hV_bdd B hB
    let P' : Set (ExtendedLocallyConvex.finiteSubspace 𝕜 X) := Subtype.val ⁻¹' P
    have hP'_fin : P'.Finite := hP_fin.preimage Subtype.val_injective.injOn
    refine ⟨c, P', hc_pos, hP'_fin, preimage_mono hPV, fun y hy ↦ ?_⟩
    rcases hVP hy with ⟨p, hpP, u, ⟨b, hbB, hu_eq⟩, hpeq⟩
    have hpeq' : p + c • b = y.1 := by
      have h1 : p + u = y.1 := hpeq
      have h2 : c • b = u := hu_eq
      rw [← h2] at h1
      exact h1
    have hp_fin : p ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X := hV_sub_fin (hPV hpP)
    have hb_fin : b ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X := by
      have hcb_fin : c • b ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X := by
        have h1 : c • b = y.1 - p := by
          have := congrArg (· - p) hpeq'
          simpa [add_sub_cancel_left] using this
        rw [h1]
        exact (ExtendedLocallyConvex.finiteSubspace 𝕜 X).sub_mem y.2 hp_fin
      have hb_eq : b = ((c⁻¹ : ℝ) : 𝕜) • (c • b) := by
        rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
          inv_mul_cancel₀ hc_pos.ne', one_smul]
      rw [hb_eq]
      exact (ExtendedLocallyConvex.finiteSubspace 𝕜 X).smul_mem _ hcb_fin
    refine ⟨⟨p, hp_fin⟩, hpP, c • ⟨b, hb_fin⟩, ⟨⟨b, hb_fin⟩, hBA hbB, rfl⟩, Subtype.ext hpeq'⟩
  have hlc_fin := locallyConvexSpace_finiteSubspace he
  have hV_vn : @IsVonNBounded 𝕜 (ExtendedLocallyConvex.finiteSubspace 𝕜 X) _ _ _
      (@instTopologicalSpaceSubtype X (· ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X) t)
      (Subtype.val ⁻¹' V) := by
    have _ : ContinuousSMul 𝕜 (ExtendedLocallyConvex.finiteSubspace 𝕜 X) := hlc_fin.1
    have _ : LocallyConvexSpace ℝ (ExtendedLocallyConvex.finiteSubspace 𝕜 X) := hlc_fin.2
    exact (isElcsBounded_iff_isVonNBounded (Subtype.val ⁻¹' V)).mp hV_pre_bdd
  obtain ⟨r, hr_pos, hr⟩ := (hV_vn hW₀_sub).exists_pos
  have hV_rW₀ : V ⊆ r • W₀ := by
    intro x hxV
    have hx_fin : x ∈ ExtendedLocallyConvex.finiteSubspace 𝕜 X := hV_sub_fin hxV
    have hx_pre : (⟨x, hx_fin⟩ : ExtendedLocallyConvex.finiteSubspace 𝕜 X) ∈ Subtype.val ⁻¹' V :=
      hxV
    have hnorm_r : r ≤ ‖(r : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos hr_pos]
    obtain ⟨w, hw, hw_eq⟩ := hr (r : 𝕜) hnorm_r hx_pre
    refine ⟨w.1, hw, ?_⟩
    have hval := congrArg Subtype.val hw_eq
    change r • w.1 = x
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hval
  have hrad_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / r) :=
    ENNReal.ofReal_pos.mpr (div_pos one_pos hr_pos)
  have hball_nhds : N.toExtendedSeminorm.ball 0 (ENNReal.ofReal (1 / r)) ∈
      @nhds X N.topology 0 :=
    N.toExtendedSeminorm.hasBasis_nhds_zero.mem_of_mem hrad_pos
  refine Filter.mem_of_superset hball_nhds fun x hx ↦ hW₀W ?_
  rw [ExtendedSeminorm.mem_ball_zero] at hx
  have hrx_lt :
      minkowskiExtendedSeminorm (mem_of_mem_nhds hV_nhds) hV_bal hV_conv (r • x) < 1 := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ExtendedSeminorm.map_smul_eq_mul, ← ofReal_norm, RCLike.norm_ofReal, abs_of_pos hr_pos,
      ← hN_eq x]
    calc ENNReal.ofReal r * N x < ENNReal.ofReal r * ENNReal.ofReal (1 / r) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hx
      _ = ENNReal.ofReal (r * (1 / r)) := (ENNReal.ofReal_mul hr_pos.le).symm
      _ = 1 := by rw [mul_one_div_cancel hr_pos.ne', ENNReal.ofReal_one]
  have hrx_V : r • x ∈ V := mem_of_extendedGauge_lt_one hV_bal hrx_lt
  rcases hV_rW₀ hrx_V with ⟨w, hwW₀, hw_eq⟩
  have hxw : x = w := by
    have hw_eq' : r • w = r • x := hw_eq
    have h1 := congrArg ((r⁻¹ : ℝ) • ·) hw_eq'
    simpa [smul_smul, inv_mul_cancel₀ hr_pos.ne'] using h1.symm
  exact hxw ▸ hwW₀

end ExtendedNormability

section OpenSubmoduleEquality

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Two topological additive group topologies `τ₁` and `τ₂` on `X` that admit a common open
submodule `M` on which their subspace topologies coincide are equal on `X`. -/
theorem eq_of_eq_on_open_submodule {τ₁ τ₂ : TopologicalSpace X}
    (hadd₁ : @IsTopologicalAddGroup X τ₁ _) (hadd₂ : @IsTopologicalAddGroup X τ₂ _)
    (M : Submodule 𝕜 X) (hM₁ : @IsOpen X τ₁ (M : Set X)) (hM₂ : @IsOpen X τ₂ (M : Set X))
    (heq : @instTopologicalSpaceSubtype X (· ∈ M) τ₁ =
      @instTopologicalSpaceSubtype X (· ∈ M) τ₂) :
    τ₁ = τ₂ := by
  have hle : ∀ (σ₁ σ₂ : TopologicalSpace X),
      @IsTopologicalAddGroup X σ₁ _ → @IsTopologicalAddGroup X σ₂ _ →
      @IsOpen X σ₁ (M : Set X) →
      @instTopologicalSpaceSubtype X (· ∈ M) σ₁ ≤ @instTopologicalSpaceSubtype X (· ∈ M) σ₂ →
      σ₁ ≤ σ₂ := fun σ₁ σ₂ ha₁ ha₂ hopen₁ hsub ↦ by
    refine topologicalSpace_le_of_nhds_zero ha₁ ha₂ fun U hU ↦ ?_
    have hpre₂ : Subtype.val ⁻¹' U ∈ @nhds M (@instTopologicalSpaceSubtype X (· ∈ M) σ₂) 0 := by
      rw [@nhds_induced X M σ₂ Subtype.val 0]
      exact Filter.mem_comap.mpr ⟨U, hU, Subset.rfl⟩
    have hpre₁ : Subtype.val ⁻¹' U ∈ @nhds M (@instTopologicalSpaceSubtype X (· ∈ M) σ₁) 0 :=
      nhds_mono hsub hpre₂
    rw [@nhds_induced X M σ₁ Subtype.val 0, Filter.mem_comap] at hpre₁
    rcases hpre₁ with ⟨W, hW, hWU⟩
    have hM_nhds : (M : Set X) ∈ @nhds X σ₁ 0 :=
      @IsOpen.mem_nhds X σ₁ 0 (M : Set X) hopen₁ M.zero_mem
    refine Filter.mem_of_superset (Filter.inter_mem hW hM_nhds) fun x ⟨hxW, hxM⟩ ↦ ?_
    exact hWU (show (⟨x, hxM⟩ : M) ∈ Subtype.val ⁻¹' W from hxW)
  exact le_antisymm (hle τ₁ τ₂ hadd₁ hadd₂ hM₁ heq.le) (hle τ₂ τ₁ hadd₂ hadd₁ hM₂ heq.ge)

end OpenSubmoduleEquality

end ExtendedLocallyConvex

end Papers.arxiv_2208_00389
