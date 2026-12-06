module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youchan Kim, Pilsoo Shin, "A geometric
   result for composite materials with $C^{1,\gamma}$-boundaries", arXiv:2206.08291 (v1),
   https://arxiv.org/abs/2206.08291. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2206_08291.Defs

/-!
# Section 3 Composite Domain Decomposition via Reifenberg Flatness

This module formalizes the geometric decomposition theory for nested and disjoint families of
Reifenberg flat subdomains on balls `B_R = ball 0 R` in `ℝⁿ` (`2 ≤ n`), establishing the core
combinatorial-geometric engine of Section 3 of Kim and Shin (`arXiv:2206.08291v1`):

1. **Exterior ball nonemptiness and three-domain overlap**:
   `exists_mem_ball_compl_closure_of_not_subset` and
   `three_reif_intersect_ball_imp_inter_nonempty`.
2. **Composite Reifenberg families**: `IsCompositeReifenbergFamily` together with component
   disjointness, ambient partition `U = ⋃ j, W_j`, and concrete multi-layer half-space witnesses
   `isCompositeReifenbergFamily_twoHalfSpaces`.
3. **Single-step proper-subdomain ball decomposition**:
   `composite_proper_subset_decomp_reif`, decomposing `U_j ∩ B_R = (W_j ⊔ U_k) ∩ B_R` whenever
   `U_j ∩ B_R ≠ ∅` and `U ∩ B_R ⊈ U_j`.
4. **Minimal ball-cover two-branch decomposition**:
   `composite_minimal_cover_decomp_reif`, constructing the minimal `U_j ∈ S` satisfying
   `U_j ∩ B_R = U ∩ B_R` and two disjoint proper subdomains `U_k, U_l ∈ S` with
   `U_j ∩ B_R = (W_j ⊔ U_k ⊔ U_l) ∩ B_R`.
5. **Two-sided strictly descending chain decomposition and indicator splitting**:
   `CompositeChainDecomp`, `composite_chain_decomp_reif` (including `m = 0` when
   `∂U ∩ B_R ≠ ∅`), and `piecewise_coeff_eq_on_chain_decomp`.

## Main declarations

* `Papers.arxiv_2206_08291.exists_mem_ball_compl_closure_of_not_subset`
* `Papers.arxiv_2206_08291.three_reif_intersect_ball_imp_inter_nonempty`
* `Papers.arxiv_2206_08291.IsCompositeReifenbergFamily`,
  `Papers.arxiv_2206_08291.isCompositeReifenbergFamily_twoHalfSpaces`
* `Papers.arxiv_2206_08291.composite_proper_subset_decomp_reif`
* `Papers.arxiv_2206_08291.composite_minimal_cover_decomp_reif`
* `Papers.arxiv_2206_08291.CompositeChainDecomp`,
  `Papers.arxiv_2206_08291.composite_chain_decomp_reif`
* `Papers.arxiv_2206_08291.CompositeChainDecomp.piecewise_coeff_eq`,
  `Papers.arxiv_2206_08291.piecewise_coeff_eq_on_chain_decomp`

## Source correspondence

* `arXiv:2206.08291v1` (Section 3):
  * Lemma 3.8: `three_reif_intersect_ball_imp_inter_nonempty`,
    `IsCompositeReifenbergFamily.inter_nonempty_of_disjoint`.
  * Lemma 3.10: `composite_proper_subset_decomp_reif`.
  * Lemma 3.11: `composite_minimal_cover_decomp_reif`.
  * Lemma 3.12: `CompositeChainDecomp`, `composite_chain_decomp_reif`.
  * Remark 3.13: `CompositeChainDecomp.piecewise_coeff_eq`,
    `piecewise_coeff_eq_on_chain_decomp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08291

open Metric Set EuclideanGeometry
open scoped BigOperators

/-! ### 1. Exterior Closure Intersection and Three-Domain Ball Overlap -/

/-- If a `(δ, r₀)`-Reifenberg flat domain `V ⊆ ℝⁿ` (`0 < n`) omits at least one point of
`ball x₀ R`, then `ball x₀ R` intersects the exterior `(closure V)ᶜ`. -/
theorem exists_mem_ball_compl_closure_of_not_subset {n : ℕ} (hn : 0 < n)
    {V : Set (EuclideanSpace ℝ (Fin n))} {δ r₀ R : ℝ}
    (hV : IsReifenbergFlatDomain V δ r₀) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : ∃ x ∈ ball x₀ R, x ∉ V) :
    (ball x₀ R ∩ (closure V)ᶜ).Nonempty := by
  rcases hx with ⟨x, hxB, hxV⟩
  by_contra hne
  have hsub : ball x₀ R ⊆ closure V := fun y hy ↦ by_contra fun hyc ↦ hne ⟨y, hy, hyc⟩
  have hx_int_cl : x ∈ interior (closure V) := interior_maximal hsub isOpen_ball hxB
  have hx_fr : x ∈ frontier V := ⟨hsub hxB, fun hx_int ↦ hxV (interior_subset hx_int)⟩
  rw [← hV.frontier_closure_eq hn] at hx_fr
  exact hx_fr.2 hx_int_cl

/-- If `U₁, U₂, U₃ ⊆ ℝⁿ` are `(δ, 10 * R)`-Reifenberg flat domains with `δ ≤ reifDeltaOne n`,
each intersecting `ball x₀ R`, and `U₁` is disjoint from both `U₂` and `U₃`, then `U₂ ∩ U₃` is
nonempty. -/
theorem three_reif_intersect_ball_imp_inter_nonempty {n : ℕ}
    {U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin n))} {δ R : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hδ1 : δ ≤ reifDeltaOne n)
    (hU₁ : IsReifenbergFlatDomain U₁ δ (10 * R))
    (hU₂ : IsReifenbergFlatDomain U₂ δ (10 * R))
    (hU₃ : IsReifenbergFlatDomain U₃ δ (10 * R))
    (hB₁ : (U₁ ∩ ball x₀ R).Nonempty) (hB₂ : (U₂ ∩ ball x₀ R).Nonempty)
    (hB₃ : (U₃ ∩ ball x₀ R).Nonempty)
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) :
    (U₂ ∩ U₃).Nonempty := by
  by_contra h23
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h23
  rcases exists_disjoint_ball_of_three_reifenberg x₀ hδ1 hU₁ hU₂ hU₃ h12 h23 h13.symm with
    he₁ | he₂ | he₃
  · exact hB₁.ne_empty he₁
  · exact hB₂.ne_empty he₂
  · exact hB₃.ne_empty he₃

/-! ### 2. Composite Reifenberg Flat Families and Finite Nesting Helpers -/

/-- A composite `(δ, 10 * R)`-Reifenberg flat family on `U ⊆ ℝⁿ` with subdomains `U₁, ..., U_K ⊆ U`
consists of open `(δ, 10 * R)`-Reifenberg flat domains `U₀ := U, U₁, ..., U_K` such that any two
distinct members are either strictly nested or disjoint. -/
def IsCompositeReifenbergFamily (n K : ℕ) (δ R : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i : Fin (K + 1),
    IsOpen (compositeFamily U U_sub i) ∧
      IsReifenbergFlatDomain (compositeFamily U U_sub i) δ (10 * R)) ∧
    (∀ k : Fin K, U_sub k ⊆ U) ∧
    (∀ i j : Fin (K + 1), i ≠ j →
      compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∨
        compositeFamily U U_sub j ⊂ compositeFamily U U_sub i ∨
        compositeFamily U U_sub i ∩ compositeFamily U U_sub j = ∅)

theorem isCompositeReifenbergFamily_def (n K : ℕ) (δ R : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) :
    IsCompositeReifenbergFamily n K δ R U U_sub ↔
      (∀ i : Fin (K + 1),
        IsOpen (compositeFamily U U_sub i) ∧
          IsReifenbergFlatDomain (compositeFamily U U_sub i) δ (10 * R)) ∧
        (∀ k : Fin K, U_sub k ⊆ U) ∧
        (∀ i j : Fin (K + 1), i ≠ j →
          compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∨
            compositeFamily U U_sub j ⊂ compositeFamily U U_sub i ∨
            compositeFamily U U_sub i ∩ compositeFamily U U_sub j = ∅) :=
  Iff.rfl

namespace IsCompositeReifenbergFamily

variable {n K : ℕ} {δ R : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}

/-- Every member `U_i` (`0 ≤ i ≤ K`) of `IsCompositeReifenbergFamily` is open. -/
theorem isOpen (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) (i : Fin (K + 1)) :
    IsOpen (compositeFamily U U_sub i) :=
  (hcomp.1 i).1

/-- The ambient domain `U = U₀` of `IsCompositeReifenbergFamily` is open. -/
theorem isOpen_top (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) : IsOpen U := by
  simpa using hcomp.isOpen 0

/-- Every member `U_i` (`0 ≤ i ≤ K`) is a `(δ, 10 * R)`-Reifenberg flat domain. -/
theorem isReifenbergFlatDomain (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (i : Fin (K + 1)) :
    IsReifenbergFlatDomain (compositeFamily U U_sub i) δ (10 * R) :=
  (hcomp.1 i).2

/-- Positivity `0 < δ` extracted from `U₀`. -/
theorem delta_pos (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) : 0 < δ :=
  (hcomp.isReifenbergFlatDomain 0).delta_pos

/-- Upper flatness bound `δ < 1` extracted from `U₀`. -/
theorem delta_lt_one (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) : δ < 1 :=
  (hcomp.isReifenbergFlatDomain 0).delta_lt_one

/-- Positivity `0 < R` extracted from `0 < 10 * R`. -/
theorem radius_pos (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) : 0 < R := by
  have h10 : 0 < 10 * R := (hcomp.isReifenbergFlatDomain 0).radius_pos
  linarith

/-- Every extended member `U_a` (`a : Fin (K + 2)`, including `U_{K+1} = ∅`) is a
`(δ, 10 * R)`-Reifenberg flat domain. -/
theorem isReifenbergFlatDomain_extended (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (a : Fin (K + 2)) :
    IsReifenbergFlatDomain (compositeExtendedFamily U U_sub a) δ (10 * R) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · rw [compositeExtendedFamily_last]
    exact isReifenbergFlatDomain_empty hcomp.delta_pos hcomp.delta_lt_one
      (hcomp.isReifenbergFlatDomain 0).radius_pos
  · rw [compositeExtendedFamily_castSucc]
    exact hcomp.isReifenbergFlatDomain i

/-- Every member `U_j` (`0 ≤ j ≤ K`) is contained in `U`. -/
theorem family_subset_top (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (j : Fin (K + 1)) : compositeFamily U U_sub j ⊆ U := by
  refine Fin.cases ?_ (fun k ↦ by simpa using hcomp.2.1 k) j
  simp

/-- Every extended member `U_a` (`a : Fin (K + 2)`) is contained in `U`. -/
theorem extended_subset_top (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (a : Fin (K + 2)) : compositeExtendedFamily U U_sub a ⊆ U := by
  refine Fin.lastCases (by simp) (fun i ↦ ?_) a
  rw [compositeExtendedFamily_castSucc]
  exact hcomp.family_subset_top i

/-- Any two overlapping members of `compositeExtendedFamily U U_sub` are comparable under `⊆`. -/
theorem subset_or_subset_of_inter_nonempty
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) {a b : Fin (K + 2)}
    (hne : (compositeExtendedFamily U U_sub a ∩ compositeExtendedFamily U U_sub b).Nonempty) :
    compositeExtendedFamily U U_sub a ⊆ compositeExtendedFamily U U_sub b ∨
      compositeExtendedFamily U U_sub b ⊆ compositeExtendedFamily U U_sub a := by
  induction a using Fin.lastCases with
  | last => simp at hne
  | cast i =>
    induction b using Fin.lastCases with
    | last => simp at hne
    | cast j =>
      simp only [compositeExtendedFamily_castSucc] at hne ⊢
      by_cases hij : i = j
      · subst hij; exact Or.inl Subset.rfl
      · rcases hcomp.2.2 i j hij with h1 | h2 | hdisj
        · exact Or.inl h1.subset
        · exact Or.inr h2.subset
        · exact False.elim (hne.ne_empty hdisj)

/-- Any two overlapping members of `compositeFamily U U_sub` are comparable under `⊆`. -/
theorem family_subset_or_subset_of_inter_nonempty
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) {i j : Fin (K + 1)}
    (hne : (compositeFamily U U_sub i ∩ compositeFamily U U_sub j).Nonempty) :
    compositeFamily U U_sub i ⊆ compositeFamily U U_sub j ∨
      compositeFamily U U_sub j ⊆ compositeFamily U U_sub i := by
  simpa using hcomp.subset_or_subset_of_inter_nonempty (a := i.castSucc) (b := j.castSucc)
    (by simpa using hne)

/-- The individual material components `W₀, ..., W_K` are pairwise disjoint. -/
theorem pairwise_disjoint_component (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) :
    Pairwise fun i j ↦ Disjoint (compositeComponent U U_sub i) (compositeComponent U U_sub j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hyi hyj
  rw [compositeComponent_def] at hyi hyj
  rcases hcomp.2.2 i j hij with hsub | hsup | hdisj
  · exact hyj.2 (mem_iUnion₂.mpr ⟨i, hsub, hyi.1⟩)
  · exact hyi.2 (mem_iUnion₂.mpr ⟨j, hsup, hyj.1⟩)
  · have hy_inter : y ∈ compositeFamily U U_sub i ∩ compositeFamily U U_sub j := ⟨hyi.1, hyj.1⟩
    rw [hdisj] at hy_inter
    exact hy_inter

/-- The components `W₀, ..., W_K` partition `U`: `⋃ j, W_j = U`. -/
theorem iUnion_component_eq (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) :
    (⋃ j : Fin (K + 1), compositeComponent U U_sub j) = U := by
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hyW⟩
    exact hcomp.family_subset_top j (compositeComponent_subset_family U U_sub j hyW)
  · intro hyU
    classical
    let A : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ y ∈ compositeFamily U U_sub i
    have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hyU⟩⟩
    obtain ⟨k, hkA, hkmin⟩ := A.exists_min_image
      (fun k ↦ (A.filter fun i ↦ compositeFamily U U_sub i ⊂ compositeFamily U U_sub k).card) hA_ne
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [compositeComponent_def]
    refine ⟨(Finset.mem_filter.mp hkA).2, fun hy_union ↦ ?_⟩
    rcases mem_iUnion₂.mp hy_union with ⟨j, hjk, hyj⟩
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩
    have hssub : (A.filter fun i ↦ compositeFamily U U_sub i ⊂ compositeFamily U U_sub j) ⊂
        (A.filter fun i ↦ compositeFamily U U_sub i ⊂ compositeFamily U U_sub k) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hjk⟩,
          fun hj_in ↦ (Finset.mem_filter.mp hj_in).2.ne rfl⟩
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hi'.1, hi'.2.trans hjk⟩
    exact Nat.not_lt.mpr (hkmin j hjA) (Finset.card_lt_card hssub)

/-- Three-subdomain overlap within a composite Reifenberg flat family: if `U_k`, `U_l`, `U_m` all
intersect `ball 0 R` (`δ ≤ reifDeltaOne n`) and `U_k` is disjoint from `U_l` and `U_m`, then
`U_l ∩ U_m` is nonempty. -/
theorem inter_nonempty_of_disjoint (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (hδ : δ ≤ reifDeltaOne n) {k l m : Fin (K + 1)}
    (hkB : (compositeFamily U U_sub k ∩ ball 0 R).Nonempty)
    (hlB : (compositeFamily U U_sub l ∩ ball 0 R).Nonempty)
    (hmB : (compositeFamily U U_sub m ∩ ball 0 R).Nonempty)
    (hkl : Disjoint (compositeFamily U U_sub k) (compositeFamily U U_sub l))
    (hkm : Disjoint (compositeFamily U U_sub k) (compositeFamily U U_sub m)) :
    (compositeFamily U U_sub l ∩ compositeFamily U U_sub m).Nonempty :=
  three_reif_intersect_ball_imp_inter_nonempty hδ
    (hcomp.isReifenbergFlatDomain k) (hcomp.isReifenbergFlatDomain l)
    (hcomp.isReifenbergFlatDomain m) hkB hlB hmB hkl hkm

end IsCompositeReifenbergFamily

/-- Concrete non-vacuity benchmark: for `2 ≤ n` and `0 < R`, the nested open half-spaces
`U = {x | -R / 2 < x¹}` and `U₁ = {x | 0 < x¹}` form a composite `(reifDeltaOne n, 10 * R)`
Reifenberg flat family whose ambient domain and frontier both intersect `ball 0 R`. -/
theorem isCompositeReifenbergFamily_twoHalfSpaces {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    IsCompositeReifenbergFamily n 1 (reifDeltaOne n) R
      (upperHalfSpaceFirst n (-R / 2)) (fun _ ↦ upperHalfSpaceFirst n 0) ∧
      (upperHalfSpaceFirst n (-R / 2) ∩ ball 0 R).Nonempty ∧
      (frontier (upperHalfSpaceFirst n (-R / 2)) ∩ ball 0 R).Nonempty := by
  have hn0 : 0 < n := by omega
  have hδ0 : 0 < reifDeltaOne n := reifDeltaOne_pos n
  have hδ1 : reifDeltaOne n < 1 := (reifDeltaOne_lt_one_div_sixteen n).trans (by norm_num)
  have h10R : 0 < 10 * R := by positivity
  let U₀ := upperHalfSpaceFirst n (-R / 2)
  let U₁ := upperHalfSpaceFirst n 0
  have hsub01 : U₁ ⊂ U₀ := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · rw [mem_upperHalfSpaceFirst] at hx ⊢; linarith
    · let p : EuclideanSpace ℝ (Fin n) := (-R / 4) • EuclideanSpace.single ⟨0, hn0⟩ 1
      have hp_head : headCoord p = -R / 4 := by
        rw [headCoord_smul, headCoord_apply_of_pos hn0]; simp
      have hp0 : p ∈ U₀ := by rw [mem_upperHalfSpaceFirst, hp_head]; linarith
      have hp1 : p ∉ U₁ := by rw [mem_upperHalfSpaceFirst, hp_head]; linarith
      exact hp1 (heq ▸ hp0)
  refine ⟨⟨fun i ↦ ?_, fun _ ↦ hsub01.subset, ?_⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun _ ↦ ?_) i
    · rw [compositeFamily_zero]
      exact ⟨isOpen_upperHalfSpaceFirst n (-R / 2),
        isReifenbergFlatDomain_upperHalfSpaceFirst hn0 (-R / 2) hδ0 hδ1 h10R⟩
    · rw [compositeFamily_succ]
      exact ⟨isOpen_upperHalfSpaceFirst n 0,
        isReifenbergFlatDomain_upperHalfSpaceFirst hn0 0 hδ0 hδ1 h10R⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact False.elim (hij rfl)
      | succ _ => rw [compositeFamily_zero, compositeFamily_succ]; exact Or.inr (Or.inl hsub01)
    | succ a =>
      induction j using Fin.cases with
      | zero => rw [compositeFamily_succ, compositeFamily_zero]; exact Or.inl hsub01
      | succ b => exact False.elim (hij (congrArg Fin.succ (Subsingleton.elim a b)))
  · exact ⟨0, by rw [mem_upperHalfSpaceFirst, headCoord_zero]; linarith, mem_ball_self hR⟩
  · let q : EuclideanSpace ℝ (Fin n) := (-R / 2) • EuclideanSpace.single ⟨0, hn0⟩ 1
    refine ⟨q, ?_, ?_⟩
    · rw [frontier_upperHalfSpaceFirst hn0, mem_ofPred_eq, headCoord_smul,
        headCoord_apply_of_pos hn0]; simp
    · have h1 : ‖(EuclideanSpace.single ⟨0, hn0⟩ 1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, h1, mul_one, abs_of_neg (by linarith)]
      linarith

/-- Any extended member `U_a ⊂ U_j` is disjoint from the component `W_j`. -/
private lemma disjoint_compositeComponent_of_ssubset {n K : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    {j : Fin (K + 1)} {a : Fin (K + 2)}
    (h : compositeExtendedFamily U U_sub a ⊂ compositeFamily U U_sub j) :
    Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub a) := by
  induction a using Fin.lastCases with
  | last => simp
  | cast i =>
    rw [compositeExtendedFamily_castSucc] at h ⊢
    rw [Set.disjoint_left, compositeComponent_def]
    exact fun x hxW hxi ↦ hxW.2 (mem_iUnion₂.mpr ⟨i, h, hxi⟩)

/-- Every point `x ∈ U_j \ W_j` lies in some strict subdomain `U_i ⊂ U_j`. -/
private lemma exists_ssubset_mem_of_notMem_component {n K : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    {j : Fin (K + 1)} {x : EuclideanSpace ℝ (Fin n)}
    (hxj : x ∈ compositeFamily U U_sub j) (hxW : x ∉ compositeComponent U U_sub j) :
    ∃ i : Fin (K + 1),
      compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∧ x ∈ compositeFamily U U_sub i := by
  rw [compositeComponent_def] at hxW
  have hx_un : x ∈ ⋃ (i : Fin (K + 1)) (_ : compositeFamily U U_sub i ⊂ compositeFamily U U_sub j),
      compositeFamily U U_sub i := by_contra fun hni ↦ hxW ⟨hxj, hni⟩
  rcases mem_iUnion₂.mp hx_un with ⟨i, hij, hxi⟩
  exact ⟨i, hij, hxi⟩

/-- Every nonempty `Finset` whose set images `A i` are pairwise comparable under `⊆` contains a
maximum element. -/
private lemma exists_max_subset_of_finset {ι α : Type*} {s : Finset ι} (hs : s.Nonempty)
    (A : ι → Set α) (hcomp : ∀ i ∈ s, ∀ j ∈ s, A i ⊆ A j ∨ A j ⊆ A i) :
    ∃ m ∈ s, ∀ i ∈ s, A i ⊆ A m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_insert_self a ∅, fun i hi ↦ by
        rcases Finset.mem_singleton.mp hi with rfl; exact Subset.rfl⟩
    · obtain ⟨m₀, hm₀t, hm₀⟩ := ih ht fun i hi j hj ↦
        hcomp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      rcases hcomp a (Finset.mem_insert_self a t) m₀ (Finset.mem_insert_of_mem hm₀t) with
        ham₀ | hm₀a
      · refine ⟨m₀, Finset.mem_insert_of_mem hm₀t, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact ham₀
        · exact hm₀ i hit
      · refine ⟨a, Finset.mem_insert_self a t, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact Subset.rfl
        · exact (hm₀ i hit).trans hm₀a

/-- Every nonempty `Finset` whose set images `A i` are pairwise comparable under `⊆` contains a
minimum element. -/
private lemma exists_min_subset_of_finset {ι α : Type*} {s : Finset ι} (hs : s.Nonempty)
    (A : ι → Set α) (hcomp : ∀ i ∈ s, ∀ j ∈ s, A i ⊆ A j ∨ A j ⊆ A i) :
    ∃ m ∈ s, ∀ i ∈ s, A m ⊆ A i := by
  obtain ⟨m, hm, hmax⟩ := exists_max_subset_of_finset hs (fun i ↦ (A i)ᶜ) fun i hi j hj ↦
    (hcomp i hi j hj).symm.imp compl_subset_compl.mpr compl_subset_compl.mpr
  exact ⟨m, hm, fun i hi ↦ compl_subset_compl.mp (hmax i hi)⟩

/-- Any pairwise-comparable subcollection of `compositeFamily U U_sub` strictly contained in a
nonempty set `V` has union equal to `compositeExtendedFamily U U_sub k` for some `k : Fin (K + 2)`
satisfying `U_k ⊂ V`. -/
private lemma exists_extended_eq_biUnion_of_directed {n K : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    {P : Fin (K + 1) → Prop} {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V.Nonempty)
    (hssub : ∀ i : Fin (K + 1), P i → compositeFamily U U_sub i ⊂ V)
    (hdir : ∀ i₁ i₂ : Fin (K + 1), P i₁ → P i₂ →
      compositeFamily U U_sub i₁ ⊆ compositeFamily U U_sub i₂ ∨
        compositeFamily U U_sub i₂ ⊆ compositeFamily U U_sub i₁) :
    ∃ k : Fin (K + 2),
      compositeExtendedFamily U U_sub k =
        (⋃ (i : Fin (K + 1)) (_ : P i), compositeFamily U U_sub i) ∧
      compositeExtendedFamily U U_sub k ⊂ V ∧
      ((∃ i, P i) → ∃ m : Fin (K + 1), P m ∧ k = m.castSucc) := by
  classical
  let F : Finset (Fin (K + 1)) := Finset.univ.filter P
  rcases F.eq_empty_or_nonempty with hF | hF
  · have hnotP : ∀ i, ¬ P i := fun i hPi ↦
      Finset.notMem_empty i (hF ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPi⟩)
    refine ⟨Fin.last (K + 1), ?_, ?_, fun ⟨i, hPi⟩ ↦ False.elim (hnotP i hPi)⟩
    · rw [compositeExtendedFamily_last]; ext x; simp [hnotP]
    · rw [compositeExtendedFamily_last]; exact empty_ssubset.mpr hV
  · obtain ⟨m, hmF, hm_max⟩ := exists_max_subset_of_finset hF (compositeFamily U U_sub)
      fun i₁ hi₁ i₂ hi₂ ↦ hdir i₁ i₂ (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    have hPm : P m := (Finset.mem_filter.mp hmF).2
    refine ⟨m.castSucc, ?_, by rw [compositeExtendedFamily_castSucc]; exact hssub m hPm,
      fun _ ↦ ⟨m, hPm, rfl⟩⟩
    rw [compositeExtendedFamily_castSucc]
    exact Subset.antisymm (fun x hxm ↦ mem_iUnion₂.mpr ⟨m, hPm, hxm⟩)
      (iUnion₂_subset fun i hPi ↦ hm_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPi⟩))

/-! ### 3. Single-Step Proper-Subdomain Decomposition (`KKK3000`) -/

/-- If `U_j` (`0 ≤ j ≤ K`) in a composite `(δ, 10 * R)`-Reifenberg flat family (`2 ≤ n`,
`δ ≤ reifDeltaOne n`) intersects `ball 0 R` without containing `U ∩ ball 0 R`, then the union `S_j`
of all strict subdomains `U_i ⊂ U_j` intersecting `ball 0 R` belongs to the extended family `S`,
satisfies `S_j ⊂ U_j` and `Disjoint W_j S_j`, and decomposes
`U_j ∩ ball 0 R = (W_j ∪ S_j) ∩ ball 0 R`. -/
theorem composite_proper_subset_decomp_reif {n K : ℕ} {δ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hn : 2 ≤ n) (hδ : δ ≤ reifDeltaOne n)
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (j : Fin (K + 1))
    (hj_ne : (compositeFamily U U_sub j ∩ ball 0 R).Nonempty)
    (hj_not_sup : ¬ (U ∩ ball 0 R ⊆ compositeFamily U U_sub j)) :
    ∃ k : Fin (K + 2),
      compositeExtendedFamily U U_sub k =
        (⋃ (i : Fin (K + 1))
          (_ : compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∧
            (compositeFamily U U_sub i ∩ ball 0 R).Nonempty),
          compositeFamily U U_sub i) ∧
      compositeExtendedFamily U U_sub k ⊂ compositeFamily U U_sub j ∧
      Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub k) ∧
      compositeFamily U U_sub j ∩ ball 0 R =
        (compositeComponent U U_sub j ∪ compositeExtendedFamily U U_sub k) ∩ ball 0 R := by
  have hn0 : 0 < n := by omega
  obtain ⟨y₀, ⟨_, hy₀B⟩, hy₀_not⟩ := Set.not_subset.mp hj_not_sup
  let V_ext : Set (EuclideanSpace ℝ (Fin n)) := (closure (compositeFamily U U_sub j))ᶜ
  have hV_reif : IsReifenbergFlatDomain V_ext δ (10 * R) :=
    (hcomp.isReifenbergFlatDomain j).compl_closure hn
  have hV_ball : (V_ext ∩ ball 0 R).Nonempty := by
    rw [inter_comm]
    exact exists_mem_ball_compl_closure_of_not_subset hn0
      (hcomp.isReifenbergFlatDomain j) ⟨y₀, hy₀B, hy₀_not⟩
  let P : Fin (K + 1) → Prop := fun i ↦
    compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∧
      (compositeFamily U U_sub i ∩ ball 0 R).Nonempty
  have hdir : ∀ α β : Fin (K + 1), P α → P β →
      compositeFamily U U_sub α ⊆ compositeFamily U U_sub β ∨
        compositeFamily U U_sub β ⊆ compositeFamily U U_sub α := by
    rintro α β ⟨hαj, hαB⟩ ⟨hβj, hβB⟩
    have hdisj_α : Disjoint V_ext (compositeFamily U U_sub α) :=
      Set.disjoint_left.mpr fun x hxV hxα ↦ hxV (subset_closure (hαj.subset hxα))
    have hdisj_β : Disjoint V_ext (compositeFamily U U_sub β) :=
      Set.disjoint_left.mpr fun x hxV hxβ ↦ hxV (subset_closure (hβj.subset hxβ))
    exact hcomp.family_subset_or_subset_of_inter_nonempty
      (three_reif_intersect_ball_imp_inter_nonempty hδ hV_reif
        (hcomp.isReifenbergFlatDomain α) (hcomp.isReifenbergFlatDomain β)
        hV_ball hαB hβB hdisj_α hdisj_β)
  obtain ⟨k, hk_eq, hk_ssub, _⟩ :=
    exists_extended_eq_biUnion_of_directed hj_ne.left (fun i hi ↦ hi.1) hdir
  refine ⟨k, hk_eq, hk_ssub, disjoint_compositeComponent_of_ssubset hk_ssub, ?_⟩
  ext x
  constructor
  · rintro ⟨hxj, hxB⟩
    refine ⟨?_, hxB⟩
    by_cases hxW : x ∈ compositeComponent U U_sub j
    · exact Or.inl hxW
    · right
      rw [hk_eq]
      obtain ⟨i, hij, hxi⟩ := exists_ssubset_mem_of_notMem_component hxj hxW
      exact mem_iUnion₂.mpr ⟨i, ⟨hij, ⟨x, hxi, hxB⟩⟩, hxi⟩
  · rintro ⟨hxW | hxk, hxB⟩
    · exact ⟨compositeComponent_subset_family U U_sub j hxW, hxB⟩
    · exact ⟨hk_ssub.subset hxk, hxB⟩

/-! ### 4. Minimal Ball-Cover Two-Branch Decomposition (`KKK5000`) -/

/-- Filtered union helper for `composite_minimal_cover_decomp_reif`: if `U_α` does not contain
`U ∩ ball 0 R`, then the union of all `U_i ⊂ U_j` meeting both `U_α` and `ball 0 R` belongs to the
extended family `S` and is strictly contained in `U_j` both globally and on `ball 0 R`. -/
private lemma exists_filtered_proper_subset_in_ball {n K : ℕ} {δ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hn : 2 ≤ n) (hδ : δ ≤ reifDeltaOne n)
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) (hU_ne : (U ∩ ball 0 R).Nonempty)
    {j : Fin (K + 1)} (hj_ball : compositeFamily U U_sub j ∩ ball 0 R = U ∩ ball 0 R)
    (hj_min : ∀ i : Fin (K + 1), U ∩ ball 0 R ⊆ compositeFamily U U_sub i →
      compositeFamily U U_sub j ⊆ compositeFamily U U_sub i)
    {α : Fin (K + 1)} (hα_not_sup : ¬ (U ∩ ball 0 R ⊆ compositeFamily U U_sub α)) :
    let P_α : Fin (K + 1) → Prop := fun i ↦
      compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∧
        (compositeFamily U U_sub i ∩ compositeFamily U U_sub α).Nonempty ∧
        (compositeFamily U U_sub i ∩ ball 0 R).Nonempty
    ∃ k : Fin (K + 2),
      compositeExtendedFamily U U_sub k = (⋃ (i : Fin (K + 1)) (_ : P_α i),
        compositeFamily U U_sub i) ∧
      compositeExtendedFamily U U_sub k ⊂ compositeFamily U U_sub j ∧
      compositeExtendedFamily U U_sub k ∩ ball 0 R ⊂ compositeFamily U U_sub j ∩ ball 0 R ∧
      ((∃ i, P_α i) → ∃ m : Fin (K + 1), P_α m ∧ k = m.castSucc) := by
  intro P_α
  have hn0 : 0 < n := by omega
  have hj_ne : (compositeFamily U U_sub j).Nonempty := (hj_ball.symm ▸ hU_ne).left
  obtain ⟨y₀, ⟨_, hy₀B⟩, hy₀_not⟩ := Set.not_subset.mp hα_not_sup
  let V_α : Set (EuclideanSpace ℝ (Fin n)) := (closure (compositeFamily U U_sub α))ᶜ
  have hV_reif : IsReifenbergFlatDomain V_α δ (10 * R) :=
    (hcomp.isReifenbergFlatDomain α).compl_closure hn
  have hV_ball : (V_α ∩ ball 0 R).Nonempty := by
    rw [inter_comm]
    exact exists_mem_ball_compl_closure_of_not_subset hn0
      (hcomp.isReifenbergFlatDomain α) ⟨y₀, hy₀B, hy₀_not⟩
  have hdir : ∀ i₁ i₂ : Fin (K + 1), P_α i₁ → P_α i₂ →
      compositeFamily U U_sub i₁ ⊆ compositeFamily U U_sub i₂ ∨
        compositeFamily U U_sub i₂ ⊆ compositeFamily U U_sub i₁ := by
    rintro i₁ i₂ ⟨_, hi₁α, hi₁B⟩ ⟨_, hi₂α, hi₂B⟩
    apply hcomp.family_subset_or_subset_of_inter_nonempty
    by_contra h12_not
    have h12_eq : compositeFamily U U_sub i₁ ∩ compositeFamily U U_sub i₂ = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h12_not
    have h12_disj : Disjoint (compositeFamily U U_sub i₁) (compositeFamily U U_sub i₂) :=
      Set.disjoint_iff_inter_eq_empty.mpr h12_eq
    have hi₁_sub_α : compositeFamily U U_sub i₁ ⊆ compositeFamily U U_sub α := by
      rcases hcomp.family_subset_or_subset_of_inter_nonempty hi₁α with h1 | h2
      · exact h1
      · rcases hi₂α with ⟨z, hz₂, hzα⟩; exact False.elim (h12_disj.le_bot ⟨h2 hzα, hz₂⟩)
    have hi₂_sub_α : compositeFamily U U_sub i₂ ⊆ compositeFamily U U_sub α := by
      rcases hcomp.family_subset_or_subset_of_inter_nonempty hi₂α with h1 | h2
      · exact h1
      · rcases hi₁α with ⟨z, hz₁, hzα⟩; exact False.elim (h12_disj.le_bot ⟨hz₁, h2 hzα⟩)
    have hdisj₁ : Disjoint V_α (compositeFamily U U_sub i₁) :=
      Set.disjoint_left.mpr fun x hxV hx₁ ↦ hxV (subset_closure (hi₁_sub_α hx₁))
    have hdisj₂ : Disjoint V_α (compositeFamily U U_sub i₂) :=
      Set.disjoint_left.mpr fun x hxV hx₂ ↦ hxV (subset_closure (hi₂_sub_α hx₂))
    exact (three_reif_intersect_ball_imp_inter_nonempty hδ hV_reif
      (hcomp.isReifenbergFlatDomain i₁) (hcomp.isReifenbergFlatDomain i₂)
      hV_ball hi₁B hi₂B hdisj₁ hdisj₂).ne_empty h12_eq
  obtain ⟨k, hk_eq, hk_ssub, hk_wit⟩ :=
    exists_extended_eq_biUnion_of_directed hj_ne (fun i hi ↦ hi.1) hdir
  refine ⟨k, hk_eq, hk_ssub, ?_, hk_wit⟩
  rw [ssubset_iff_subset_not_subset]
  refine ⟨inter_subset_inter_left _ hk_ssub.subset, fun hsup ↦ ?_⟩
  rw [hj_ball] at hsup
  have hk_ne : (compositeExtendedFamily U U_sub k).Nonempty := (hU_ne.mono hsup).left
  induction k using Fin.lastCases with
  | last => simp at hk_ne
  | cast m =>
    rw [compositeExtendedFamily_castSucc] at hsup hk_ssub
    exact not_le_of_gt hk_ssub (hj_min m fun x hx ↦ (hsup hx).1)

/-- Single-anchor Case 2 helper for `composite_minimal_cover_decomp_reif`: when a single
non-covering `U_α` meets every `U_i ⊂ U_j` that intersects `ball 0 R`, `U_j ∩ ball 0 R` decomposes
into `(W_j ⊔ U_k ⊔ ∅) ∩ ball 0 R`. -/
private lemma minimal_cover_case_two {n K : ℕ} {δ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hn : 2 ≤ n) (hδ : δ ≤ reifDeltaOne n)
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub) (hU_ne : (U ∩ ball 0 R).Nonempty)
    {j : Fin (K + 1)} (hj_ball : compositeFamily U U_sub j ∩ ball 0 R = U ∩ ball 0 R)
    (hj_min : ∀ i : Fin (K + 1), U ∩ ball 0 R ⊆ compositeFamily U U_sub i →
      compositeFamily U U_sub j ⊆ compositeFamily U U_sub i)
    {α : Fin (K + 1)} (hα_not_sup : ¬ (U ∩ ball 0 R ⊆ compositeFamily U U_sub α))
    (hα_hit : ∀ i : Fin (K + 1), compositeFamily U U_sub i ⊂ compositeFamily U U_sub j →
      (compositeFamily U U_sub i ∩ ball 0 R).Nonempty →
      (compositeFamily U U_sub i ∩ compositeFamily U U_sub α).Nonempty) :
    ∃ k l : Fin (K + 2),
      compositeExtendedFamily U U_sub k ⊂ compositeFamily U U_sub j ∧
      compositeExtendedFamily U U_sub l ⊂ compositeFamily U U_sub j ∧
      compositeExtendedFamily U U_sub k ∩ ball 0 R ⊂ compositeFamily U U_sub j ∩ ball 0 R ∧
      compositeExtendedFamily U U_sub l ∩ ball 0 R ⊂ compositeFamily U U_sub j ∩ ball 0 R ∧
      Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub k) ∧
      Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub l) ∧
      Disjoint (compositeExtendedFamily U U_sub k) (compositeExtendedFamily U U_sub l) ∧
      compositeFamily U U_sub j ∩ ball 0 R =
        (compositeComponent U U_sub j ∪ compositeExtendedFamily U U_sub k ∪
          compositeExtendedFamily U U_sub l) ∩ ball 0 R := by
  obtain ⟨k, hk_eq, hk_ssub, hk_ball_ssub, _⟩ :=
    exists_filtered_proper_subset_in_ball hn hδ hcomp hU_ne hj_ball hj_min hα_not_sup
  have hj_ball_ne : (compositeFamily U U_sub j ∩ ball 0 R).Nonempty := hj_ball.symm ▸ hU_ne
  refine ⟨k, Fin.last (K + 1), hk_ssub, ?_, hk_ball_ssub, ?_,
    disjoint_compositeComponent_of_ssubset hk_ssub, by simp, by simp, ?_⟩
  · rw [compositeExtendedFamily_last]; exact empty_ssubset.mpr hj_ball_ne.left
  · rw [compositeExtendedFamily_last, empty_inter]; exact empty_ssubset.mpr hj_ball_ne
  · rw [compositeExtendedFamily_last, union_empty]
    ext x
    constructor
    · rintro ⟨hxj, hxB⟩
      refine ⟨?_, hxB⟩
      by_cases hxW : x ∈ compositeComponent U U_sub j
      · exact Or.inl hxW
      · right
        rw [hk_eq]
        obtain ⟨i, hij, hxi⟩ := exists_ssubset_mem_of_notMem_component hxj hxW
        have hiB : (compositeFamily U U_sub i ∩ ball 0 R).Nonempty := ⟨x, hxi, hxB⟩
        exact mem_iUnion₂.mpr ⟨i, ⟨hij, hα_hit i hij hiB, hiB⟩, hxi⟩
    · rintro ⟨hxW | hxk, hxB⟩
      · exact ⟨compositeComponent_subset_family U U_sub j hxW, hxB⟩
      · exact ⟨hk_ssub.subset hxk, hxB⟩

/-- If `U ∩ ball 0 R` is nonempty in a composite `(δ, 10 * R)`-Reifenberg flat family (`2 ≤ n`,
`δ ≤ reifDeltaOne n`), then the intersection `U_cap` of all members `U_i` containing `U ∩ ball 0 R`
equals `U_j` for some `j : Fin (K + 1)` with `U_j ∩ ball 0 R = U ∩ ball 0 R`, and there exist two
extended members `U_k, U_l ⊂ U_j` strictly smaller on `ball 0 R` such that `W_j`, `U_k`, `U_l` are
pairwise disjoint and `U_j ∩ ball 0 R = (W_j ∪ U_k ∪ U_l) ∩ ball 0 R`. -/
theorem composite_minimal_cover_decomp_reif {n K : ℕ} {δ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hn : 2 ≤ n) (hδ : δ ≤ reifDeltaOne n)
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (hU_ne : (U ∩ ball 0 R).Nonempty) :
    ∃ j : Fin (K + 1),
      compositeFamily U U_sub j =
        (⋂ (i : Fin (K + 1)) (_ : U ∩ ball 0 R ⊆ compositeFamily U U_sub i ∩ ball 0 R),
          compositeFamily U U_sub i) ∧
      compositeFamily U U_sub j ∩ ball 0 R = U ∩ ball 0 R ∧
      ∃ k l : Fin (K + 2),
        compositeExtendedFamily U U_sub k ⊂ compositeFamily U U_sub j ∧
        compositeExtendedFamily U U_sub l ⊂ compositeFamily U U_sub j ∧
        compositeExtendedFamily U U_sub k ∩ ball 0 R ⊂ compositeFamily U U_sub j ∩ ball 0 R ∧
        compositeExtendedFamily U U_sub l ∩ ball 0 R ⊂ compositeFamily U U_sub j ∩ ball 0 R ∧
        Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub k) ∧
        Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub l) ∧
        Disjoint (compositeExtendedFamily U U_sub k) (compositeExtendedFamily U U_sub l) ∧
        compositeFamily U U_sub j ∩ ball 0 R =
          (compositeComponent U U_sub j ∪ compositeExtendedFamily U U_sub k ∪
            compositeExtendedFamily U U_sub l) ∩ ball 0 R := by
  classical
  let F : Finset (Fin (K + 1)) :=
    Finset.univ.filter fun i ↦ U ∩ ball 0 R ⊆ compositeFamily U U_sub i ∩ ball 0 R
  have h0F : (0 : Fin (K + 1)) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩
  have hF_dir : ∀ i₁ ∈ F, ∀ i₂ ∈ F,
      compositeFamily U U_sub i₁ ⊆ compositeFamily U U_sub i₂ ∨
        compositeFamily U U_sub i₂ ⊆ compositeFamily U U_sub i₁ := by
    intro i₁ hi₁ i₂ hi₂
    rcases hU_ne with ⟨x, hxUB⟩
    exact hcomp.family_subset_or_subset_of_inter_nonempty
      ⟨x, ((Finset.mem_filter.mp hi₁).2 hxUB).1, ((Finset.mem_filter.mp hi₂).2 hxUB).1⟩
  obtain ⟨j, hjF, hj_le⟩ := exists_min_subset_of_finset ⟨0, h0F⟩ (compositeFamily U U_sub) hF_dir
  have hj_eq : compositeFamily U U_sub j =
      ⋂ (i : Fin (K + 1)) (_ : U ∩ ball 0 R ⊆ compositeFamily U U_sub i ∩ ball 0 R),
        compositeFamily U U_sub i :=
    Subset.antisymm
      (subset_iInter₂ fun i hi ↦ hj_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      (iInter₂_subset j (Finset.mem_filter.mp hjF).2)
  have hj_ball : compositeFamily U U_sub j ∩ ball 0 R = U ∩ ball 0 R :=
    Subset.antisymm (inter_subset_inter_left _ (hcomp.family_subset_top j))
      (Finset.mem_filter.mp hjF).2
  have hj_min : ∀ i : Fin (K + 1), U ∩ ball 0 R ⊆ compositeFamily U U_sub i →
      compositeFamily U U_sub j ⊆ compositeFamily U U_sub i := fun i hi ↦
    hj_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun x hx ↦ ⟨hi hx, hx.2⟩⟩)
  refine ⟨j, hj_eq, hj_ball, ?_⟩
  have hj_ball_ne : (compositeFamily U U_sub j ∩ ball 0 R).Nonempty := hj_ball.symm ▸ hU_ne
  let Q : Fin (K + 1) → Prop := fun i ↦
    (compositeFamily U U_sub i ∩ ball 0 R).Nonempty ∧ ¬ (U ∩ ball 0 R ⊆ compositeFamily U U_sub i)
  have hQ_of_ssub : ∀ i : Fin (K + 1), compositeFamily U U_sub i ⊂ compositeFamily U U_sub j →
      (compositeFamily U U_sub i ∩ ball 0 R).Nonempty → Q i := fun i hij hiB ↦
    ⟨hiB, fun hsup ↦ not_le_of_gt hij (hj_min i hsup)⟩
  by_cases hCase1 : ¬ ∃ α, Q α
  · refine ⟨Fin.last (K + 1), Fin.last (K + 1), ?_, ?_, ?_, ?_, by simp, by simp, by simp, ?_⟩
    · rw [compositeExtendedFamily_last]; exact empty_ssubset.mpr hj_ball_ne.left
    · rw [compositeExtendedFamily_last]; exact empty_ssubset.mpr hj_ball_ne.left
    · rw [compositeExtendedFamily_last, empty_inter]; exact empty_ssubset.mpr hj_ball_ne
    · rw [compositeExtendedFamily_last, empty_inter]; exact empty_ssubset.mpr hj_ball_ne
    · rw [compositeExtendedFamily_last, union_empty, union_empty]
      ext x
      constructor
      · rintro ⟨hxj, hxB⟩
        refine ⟨?_, hxB⟩
        rw [compositeComponent_def]
        refine ⟨hxj, fun hx_un ↦ ?_⟩
        rcases mem_iUnion₂.mp hx_un with ⟨i, hij, hxi⟩
        exact hCase1 ⟨i, hQ_of_ssub i hij ⟨x, hxi, hxB⟩⟩
      · exact fun ⟨hxW, hxB⟩ ↦ ⟨compositeComponent_subset_family U U_sub j hxW, hxB⟩
  · push Not at hCase1
    rcases hCase1 with ⟨α, hQα⟩
    by_cases hCase2 : ∀ β : Fin (K + 1), Q β →
        (compositeFamily U U_sub β ∩ compositeFamily U U_sub α).Nonempty
    · exact minimal_cover_case_two hn hδ hcomp hU_ne hj_ball hj_min hQα.2
        fun i hij hiB ↦ hCase2 i (hQ_of_ssub i hij hiB)
    · push Not at hCase2
      rcases hCase2 with ⟨β, hQβ, hβα_empty⟩
      have hαβ_empty : compositeFamily U U_sub α ∩ compositeFamily U U_sub β = ∅ := by
        rwa [inter_comm]
      have hαβ_disj : Disjoint (compositeFamily U U_sub α) (compositeFamily U U_sub β) :=
        Set.disjoint_iff_inter_eq_empty.mpr hαβ_empty
      have hhit_αβ : ∀ i : Fin (K + 1), Q i →
          (compositeFamily U U_sub i ∩ compositeFamily U U_sub α).Nonempty ∨
            (compositeFamily U U_sub i ∩ compositeFamily U U_sub β).Nonempty := by
        intro i hQi
        by_contra hneither
        push Not at hneither
        exact (hcomp.inter_nonempty_of_disjoint hδ hQi.1 hQα.1 hQβ.1
          (Set.disjoint_iff_inter_eq_empty.mpr hneither.1)
          (Set.disjoint_iff_inter_eq_empty.mpr hneither.2)).ne_empty hαβ_empty
      obtain ⟨k, hk_eq, hk_ssub, hk_ball_ssub, hk_wit⟩ :=
        exists_filtered_proper_subset_in_ball hn hδ hcomp hU_ne hj_ball hj_min hQα.2
      obtain ⟨l, hl_eq, hl_ssub, hl_ball_ssub, hl_wit⟩ :=
        exists_filtered_proper_subset_in_ball hn hδ hcomp hU_ne hj_ball hj_min hQβ.2
      by_cases hkl_disj :
          Disjoint (compositeExtendedFamily U U_sub k) (compositeExtendedFamily U U_sub l)
      · refine ⟨k, l, hk_ssub, hl_ssub, hk_ball_ssub, hl_ball_ssub,
          disjoint_compositeComponent_of_ssubset hk_ssub,
          disjoint_compositeComponent_of_ssubset hl_ssub, hkl_disj, ?_⟩
        ext x
        constructor
        · rintro ⟨hxj, hxB⟩
          refine ⟨?_, hxB⟩
          by_cases hxW : x ∈ compositeComponent U U_sub j
          · exact Or.inl (Or.inl hxW)
          · obtain ⟨i, hij, hxi⟩ := exists_ssubset_mem_of_notMem_component hxj hxW
            have hiB : (compositeFamily U U_sub i ∩ ball 0 R).Nonempty := ⟨x, hxi, hxB⟩
            rcases hhit_αβ i (hQ_of_ssub i hij hiB) with hiα | hiβ
            · refine Or.inl (Or.inr ?_); rw [hk_eq]; exact mem_iUnion₂.mpr ⟨i, ⟨hij, hiα, hiB⟩, hxi⟩
            · refine Or.inr ?_; rw [hl_eq]; exact mem_iUnion₂.mpr ⟨i, ⟨hij, hiβ, hiB⟩, hxi⟩
        · rintro ⟨(hxW | hxk) | hxl, hxB⟩
          · exact ⟨compositeComponent_subset_family U U_sub j hxW, hxB⟩
          · exact ⟨hk_ssub.subset hxk, hxB⟩
          · exact ⟨hl_ssub.subset hxl, hxB⟩
      · -- When `U_k ∩ U_l ≠ ∅`, reduce to Case 2 on the larger of `U_k` and `U_l`.
        rw [Set.disjoint_iff_inter_eq_empty, ← ne_eq, ← Set.nonempty_iff_ne_empty] at hkl_disj
        have hex_α : ∃ i : Fin (K + 1),
            compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∧
              (compositeFamily U U_sub i ∩ compositeFamily U U_sub α).Nonempty ∧
              (compositeFamily U U_sub i ∩ ball 0 R).Nonempty := by
          rcases hkl_disj.left with ⟨z, hzk⟩
          rw [hk_eq] at hzk
          rcases mem_iUnion₂.mp hzk with ⟨i, hi, _⟩
          exact ⟨i, hi⟩
        have hex_β : ∃ i : Fin (K + 1),
            compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∧
              (compositeFamily U U_sub i ∩ compositeFamily U U_sub β).Nonempty ∧
              (compositeFamily U U_sub i ∩ ball 0 R).Nonempty := by
          rcases hkl_disj.right with ⟨z, hzl⟩
          rw [hl_eq] at hzl
          rcases mem_iUnion₂.mp hzl with ⟨i, hi, _⟩
          exact ⟨i, hi⟩
        obtain ⟨k₀, ⟨hk₀_ssub, hk₀α, _⟩, rfl⟩ := hk_wit hex_α
        obtain ⟨l₀, ⟨hl₀_ssub, hl₀β, _⟩, rfl⟩ := hl_wit hex_β
        simp only [compositeExtendedFamily_castSucc] at hkl_disj
        obtain ⟨γ, hγ_ssub, hk₀_le, hl₀_le⟩ :
            ∃ γ : Fin (K + 1),
              compositeFamily U U_sub γ ⊂ compositeFamily U U_sub j ∧
              compositeFamily U U_sub k₀ ⊆ compositeFamily U U_sub γ ∧
              compositeFamily U U_sub l₀ ⊆ compositeFamily U U_sub γ := by
          rcases hcomp.family_subset_or_subset_of_inter_nonempty hkl_disj with hkl | hlk
          · exact ⟨l₀, hl₀_ssub, hkl, Subset.rfl⟩
          · exact ⟨k₀, hk₀_ssub, Subset.rfl, hlk⟩
        have hγα : (compositeFamily U U_sub γ ∩ compositeFamily U U_sub α).Nonempty :=
          hk₀α.mono (inter_subset_inter_left _ hk₀_le)
        have hγβ : (compositeFamily U U_sub γ ∩ compositeFamily U U_sub β).Nonempty :=
          hl₀β.mono (inter_subset_inter_left _ hl₀_le)
        have hα_sub_γ : compositeFamily U U_sub α ⊆ compositeFamily U U_sub γ := by
          rcases hcomp.family_subset_or_subset_of_inter_nonempty hγα with h1 | h2
          · rcases hγβ with ⟨w, hwγ, hwβ⟩
            exact False.elim (hαβ_disj.le_bot ⟨h1 hwγ, hwβ⟩)
          · exact h2
        have hβ_sub_γ : compositeFamily U U_sub β ⊆ compositeFamily U U_sub γ := by
          rcases hcomp.family_subset_or_subset_of_inter_nonempty hγβ with h1 | h2
          · rcases hγα with ⟨w, hwγ, hwα⟩
            exact False.elim (hαβ_disj.le_bot ⟨hwα, h1 hwγ⟩)
          · exact h2
        have hγ_not_sup : ¬ (U ∩ ball 0 R ⊆ compositeFamily U U_sub γ) :=
          fun hsup ↦ not_le_of_gt hγ_ssub (hj_min γ hsup)
        refine minimal_cover_case_two hn hδ hcomp hU_ne hj_ball hj_min hγ_not_sup
          fun i hij hiB ↦ ?_
        rcases hhit_αβ i (hQ_of_ssub i hij hiB) with hiα | hiβ
        · exact hiα.mono (inter_subset_inter_right _ hα_sub_γ)
        · exact hiβ.mono (inter_subset_inter_right _ hβ_sub_γ)

/-! ### 5. Two-Sided Chain Decomposition (`MMM1000`) and Piecewise Coefficients (`MMM2000`) -/

/-- Replace any extended index whose `ball 0 R` slice is empty with the canonical empty sentinel
`Fin.last (K + 1)`, preserving the `ball 0 R` slice and strict upper bounds. -/
private lemma exists_normalized_extended_idx {n K : ℕ} {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (a : Fin (K + 2)) :
    ∃ a' : Fin (K + 2),
      compositeExtendedFamily U U_sub a' ∩ ball 0 R =
        compositeExtendedFamily U U_sub a ∩ ball 0 R ∧
      compositeExtendedFamily U U_sub a' ⊆ compositeExtendedFamily U U_sub a ∧
      (∀ {V : Set (EuclideanSpace ℝ (Fin n))}, V.Nonempty →
        compositeExtendedFamily U U_sub a ⊂ V → compositeExtendedFamily U U_sub a' ⊂ V) ∧
      (a' = Fin.last (K + 1) ↔ compositeExtendedFamily U U_sub a' ∩ ball 0 R = ∅) := by
  by_cases hne : (compositeExtendedFamily U U_sub a ∩ ball 0 R).Nonempty
  · refine ⟨a, rfl, Subset.rfl, fun _ h ↦ h, ?_⟩
    exact ⟨fun h ↦ by rw [h, compositeExtendedFamily_last, empty_inter],
      fun hemp ↦ False.elim (hne.ne_empty hemp)⟩
  · refine ⟨Fin.last (K + 1), ?_, by simp, fun hV _ ↦ ?_, by simp⟩
    · rw [compositeExtendedFamily_last, empty_inter, Set.not_nonempty_iff_eq_empty.mp hne]
    · rw [compositeExtendedFamily_last]; exact empty_ssubset.mpr hV

/-- One-sided strictly descending inductive branch decomposition starting from a normalized
extended member `start` with `start ⊂ U_{j₀}` and `start ∩ B_R ⊂ U_{j₀} ∩ B_R = U ∩ B_R`. -/
private lemma exists_branch_chain_reif {n K : ℕ} {δ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hn : 2 ≤ n) (hδ : δ ≤ reifDeltaOne n)
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (j₀ : Fin (K + 1)) (hj₀_ball : compositeFamily U U_sub j₀ ∩ ball 0 R = U ∩ ball 0 R)
    (start : Fin (K + 2))
    (hstart_ssub : compositeExtendedFamily U U_sub start ⊂ compositeFamily U U_sub j₀)
    (hstart_ball : compositeExtendedFamily U U_sub start ∩ ball 0 R ⊂
      compositeFamily U U_sub j₀ ∩ ball 0 R)
    (hstart_norm : start = Fin.last (K + 1) ↔
      compositeExtendedFamily U U_sub start ∩ ball 0 R = ∅) :
    ∃ (len : ℕ) (bIdx : ℕ → Fin (K + 2)) (bComp : ℕ → Fin (K + 1)),
      bIdx 0 = start ∧ bIdx len = Fin.last (K + 1) ∧ (start = Fin.last (K + 1) → len = 0) ∧
      (∀ t < len, bIdx t = (bComp t).castSucc) ∧
      (∀ t < len, compositeExtendedFamily U U_sub (bIdx (t + 1)) ⊂
        compositeExtendedFamily U U_sub (bIdx t)) ∧
      (∀ t < len, (compositeExtendedFamily U U_sub (bIdx t) ∩ ball 0 R).Nonempty ∧
        ¬ (U ∩ ball 0 R ⊆ compositeExtendedFamily U U_sub (bIdx t))) ∧
      (∀ t < len,
        Disjoint (compositeComponent U U_sub (bComp t))
          (compositeExtendedFamily U U_sub (bIdx (t + 1))) ∧
        compositeExtendedFamily U U_sub (bIdx t) ∩ ball 0 R =
          (compositeComponent U U_sub (bComp t) ∪
            compositeExtendedFamily U U_sub (bIdx (t + 1))) ∩ ball 0 R) ∧
      compositeExtendedFamily U U_sub start ∩ ball 0 R =
        (⋃ (t : ℕ) (_ : t < len), compositeComponent U U_sub (bComp t)) ∩ ball 0 R := by
  classical
  let meas : Fin (K + 2) → ℕ := fun s ↦
    (Finset.univ.filter fun i : Fin (K + 1) ↦
      compositeFamily U U_sub i ⊆ compositeExtendedFamily U U_sub s).card
  suffices hrec : ∀ (N : ℕ) (s : Fin (K + 2)), meas s ≤ N →
      compositeExtendedFamily U U_sub s ⊂ compositeFamily U U_sub j₀ →
      compositeExtendedFamily U U_sub s ∩ ball 0 R ⊂ compositeFamily U U_sub j₀ ∩ ball 0 R →
      (s = Fin.last (K + 1) ↔ compositeExtendedFamily U U_sub s ∩ ball 0 R = ∅) →
      ∃ (len : ℕ) (bIdx : ℕ → Fin (K + 2)) (bComp : ℕ → Fin (K + 1)),
        bIdx 0 = s ∧ bIdx len = Fin.last (K + 1) ∧ (s = Fin.last (K + 1) → len = 0) ∧
        (∀ t < len, bIdx t = (bComp t).castSucc) ∧
        (∀ t < len, compositeExtendedFamily U U_sub (bIdx (t + 1)) ⊂
          compositeExtendedFamily U U_sub (bIdx t)) ∧
        (∀ t < len, (compositeExtendedFamily U U_sub (bIdx t) ∩ ball 0 R).Nonempty ∧
          ¬ (U ∩ ball 0 R ⊆ compositeExtendedFamily U U_sub (bIdx t))) ∧
        (∀ t < len,
          Disjoint (compositeComponent U U_sub (bComp t))
            (compositeExtendedFamily U U_sub (bIdx (t + 1))) ∧
          compositeExtendedFamily U U_sub (bIdx t) ∩ ball 0 R =
            (compositeComponent U U_sub (bComp t) ∪
              compositeExtendedFamily U U_sub (bIdx (t + 1))) ∩ ball 0 R) ∧
        compositeExtendedFamily U U_sub s ∩ ball 0 R =
          (⋃ (t : ℕ) (_ : t < len), compositeComponent U U_sub (bComp t)) ∩ ball 0 R from
    hrec (meas start) start le_rfl hstart_ssub hstart_ball hstart_norm
  intro N
  induction N with
  | zero =>
    intro s hcard _ _ _
    have hlast : s = Fin.last (K + 1) := by
      induction s using Fin.lastCases with
      | last => rfl
      | cast c =>
        have hc : c ∈ Finset.univ.filter (fun i : Fin (K + 1) ↦
            compositeFamily U U_sub i ⊆ compositeExtendedFamily U U_sub c.castSucc) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, by simp⟩
        have hpos : 0 < meas c.castSucc := Finset.card_pos.mpr ⟨c, hc⟩
        omega
    subst hlast
    exact ⟨0, fun _ ↦ Fin.last (K + 1), fun _ ↦ j₀, rfl, rfl, fun _ ↦ rfl,
      by simp, by simp, by simp, by simp, by simp⟩
  | succ N ih =>
    intro s hcard hs_ssub hs_ball hnorm
    induction s using Fin.lastCases with
    | last =>
      exact ⟨0, fun _ ↦ Fin.last (K + 1), fun _ ↦ j₀, rfl, rfl, fun _ ↦ rfl,
        by simp, by simp, by simp, by simp, by simp⟩
    | cast c₀ =>
      have hc₀_ne_last : c₀.castSucc ≠ Fin.last (K + 1) := Fin.castSucc_ne_last c₀
      have hc₀_ball_ne : (compositeFamily U U_sub c₀ ∩ ball 0 R).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hc₀_ne_last (hnorm.mpr (by simpa using hemp))
      have hc₀_not_sup : ¬ (U ∩ ball 0 R ⊆ compositeFamily U U_sub c₀) := fun hsup ↦ by
        refine not_le_of_gt hs_ball ?_
        rw [hj₀_ball, compositeExtendedFamily_castSucc]; exact fun x hx ↦ ⟨hsup hx, hx.2⟩
      obtain ⟨k', _, hk'_ssub, _, hk'_ball_eq⟩ :=
        composite_proper_subset_decomp_reif hn hδ hcomp c₀ hc₀_ball_ne hc₀_not_sup
      obtain ⟨next, hnext_ball_eq, _, hnext_ssub_fn, hnext_norm⟩ :=
        exists_normalized_extended_idx (R := R) (U := U) (U_sub := U_sub) k'
      have hnext_ssub_c₀ : compositeExtendedFamily U U_sub next ⊂ compositeFamily U U_sub c₀ :=
        hnext_ssub_fn hc₀_ball_ne.left hk'_ssub
      have hnext_disj :
          Disjoint (compositeComponent U U_sub c₀) (compositeExtendedFamily U U_sub next) :=
        disjoint_compositeComponent_of_ssubset hnext_ssub_c₀
      have hnext_decomp :
          compositeFamily U U_sub c₀ ∩ ball 0 R =
            (compositeComponent U U_sub c₀ ∪ compositeExtendedFamily U U_sub next) ∩ ball 0 R := by
        rw [union_inter_distrib_right, hnext_ball_eq, ← union_inter_distrib_right, hk'_ball_eq]
      have hcard_lt : meas next < meas c₀.castSucc := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, by simp⟩, fun hc₀_in ↦ ?_⟩
          exact not_le_of_gt hnext_ssub_c₀ (Finset.mem_filter.mp hc₀_in).2
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2.trans (by simpa using hnext_ssub_c₀.subset)⟩
      obtain ⟨len', bIdx', bComp', hb0, hblen, _, hbcast, hbssub, hbact, hbstep, hbcover⟩ :=
        ih next (by omega) (hnext_ssub_c₀.trans (by simpa using hs_ssub))
          ((inter_subset_inter_left _ hnext_ssub_c₀.subset).trans_ssubset
            (by simpa using hs_ball)) hnext_norm
      let bIdx : ℕ → Fin (K + 2) := fun t ↦ Nat.casesOn t c₀.castSucc bIdx'
      let bComp : ℕ → Fin (K + 1) := fun t ↦ Nat.casesOn t c₀ bComp'
      refine ⟨len' + 1, bIdx, bComp, rfl, hblen,
        fun h ↦ False.elim (hc₀_ne_last h), ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht; cases t with | zero => rfl | succ t' => exact hbcast t' (by omega)
      · intro t ht; cases t with
        | zero =>
          change compositeExtendedFamily U U_sub (bIdx' 0) ⊂
            compositeExtendedFamily U U_sub c₀.castSucc
          rw [hb0, compositeExtendedFamily_castSucc]; exact hnext_ssub_c₀
        | succ t' => exact hbssub t' (by omega)
      · intro t ht; cases t with
        | zero => simpa [bIdx] using And.intro hc₀_ball_ne hc₀_not_sup
        | succ t' => exact hbact t' (by omega)
      · intro t ht; cases t with
        | zero =>
          change Disjoint (compositeComponent U U_sub c₀)
              (compositeExtendedFamily U U_sub (bIdx' 0)) ∧
            compositeExtendedFamily U U_sub c₀.castSucc ∩ ball 0 R =
              (compositeComponent U U_sub c₀ ∪
                compositeExtendedFamily U U_sub (bIdx' 0)) ∩ ball 0 R
          rw [hb0, compositeExtendedFamily_castSucc]; exact ⟨hnext_disj, hnext_decomp⟩
        | succ t' => exact hbstep t' (by omega)
      · rw [compositeExtendedFamily_castSucc, hnext_decomp, union_inter_distrib_right, hbcover]
        ext x
        constructor
        · rintro (⟨hxW, hxB⟩ | ⟨hxU, hxB⟩)
          · exact ⟨mem_iUnion₂.mpr ⟨0, Nat.succ_pos len', hxW⟩, hxB⟩
          · rcases mem_iUnion₂.mp hxU with ⟨t', ht', hxW'⟩
            exact ⟨mem_iUnion₂.mpr ⟨t' + 1, Nat.succ_lt_succ ht', hxW'⟩, hxB⟩
        · rintro ⟨hxU, hxB⟩
          rcases mem_iUnion₂.mp hxU with ⟨t, ht, hxW⟩
          cases t with
          | zero => exact Or.inl ⟨hxW, hxB⟩
          | succ t' => exact Or.inr ⟨mem_iUnion₂.mpr ⟨t', by omega, hxW⟩, hxB⟩

/-- Bundled two-sided descending chain decomposition of `U ∩ ball 0 R` into pairwise-indexed
components `W_{i_{-m}}, ..., W_{i_0}, ..., W_{i_l}` with terminal empty sets `U_{i_{-m-1}} = ∅`
and `U_{i_{l+1}} = ∅`. -/
structure CompositeChainDecomp {n K : ℕ} (R : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))) where
  /-- Negative-branch length `m ≥ 0`. -/
  m : ℕ
  /-- Positive-branch length `l ≥ 0`. -/
  l : ℕ
  /-- Extended-family index map `d ↦ i_d ∈ Fin (K + 2)`. -/
  idx : ℤ → Fin (K + 2)
  /-- Component-family index map `d ↦ i_d ∈ Fin (K + 1)` on active indices `-m ≤ d ≤ l`. -/
  compIdx : ℤ → Fin (K + 1)
  /-- Every index in `[-m, l]` lies in `Fin (K + 1)` via `compIdx`. -/
  idx_eq_castSucc : ∀ d : ℤ, -(m : ℤ) ≤ d → d ≤ l → idx d = (compIdx d).castSucc
  /-- Left terminal sentinel `U_{i_{-m-1}} = ∅`. -/
  idx_neg_end : idx (-(m : ℤ) - 1) = Fin.last (K + 1)
  /-- Right terminal sentinel `U_{i_{l+1}} = ∅`. -/
  idx_pos_end : idx ((l : ℤ) + 1) = Fin.last (K + 1)
  /-- Strict set descent `U_{i_{k+1}} ⊂ U_{i_k}` along the positive branch `0 ≤ k ≤ l`. -/
  ssubset_pos : ∀ k : ℤ, 0 ≤ k → k ≤ l →
    compositeExtendedFamily U U_sub (idx (k + 1)) ⊂ compositeExtendedFamily U U_sub (idx k)
  /-- Strict set descent `U_{i_{k-1}} ⊂ U_{i_k}` along the negative branch `-m ≤ k ≤ 0`. -/
  ssubset_neg : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
    compositeExtendedFamily U U_sub (idx (k - 1)) ⊂ compositeExtendedFamily U U_sub (idx k)
  /-- Minimal-cover agreement `U ∩ B_R = U_{i_0} ∩ B_R`. -/
  top_inter_ball_eq : U ∩ ball 0 R = compositeExtendedFamily U U_sub (idx 0) ∩ ball 0 R
  /-- Three-way center splitting `U_{i_0} ∩ B_R = (W_{i_0} ∪ U_{i_1} ∪ U_{i_{-1}}) ∩ B_R`. -/
  center_inter_ball_eq :
    compositeExtendedFamily U U_sub (idx 0) ∩ ball 0 R =
      (compositeComponent U U_sub (compIdx 0) ∪ compositeExtendedFamily U U_sub (idx 1) ∪
        compositeExtendedFamily U U_sub (idx (-1))) ∩ ball 0 R
  /-- Disjointness of `W_{i_0}` and `U_{i_1}`. -/
  disjoint_center_pos :
    Disjoint (compositeComponent U U_sub (compIdx 0)) (compositeExtendedFamily U U_sub (idx 1))
  /-- Disjointness of `W_{i_0}` and `U_{i_{-1}}`. -/
  disjoint_center_neg :
    Disjoint (compositeComponent U U_sub (compIdx 0)) (compositeExtendedFamily U U_sub (idx (-1)))
  /-- Disjointness of the positive and negative branches `U_{i_1}` and `U_{i_{-1}}`. -/
  disjoint_pos_neg :
    Disjoint (compositeExtendedFamily U U_sub (idx 1)) (compositeExtendedFamily U U_sub (idx (-1)))
  /-- Strict ball inclusion `U_{i_1} ∩ B_R ⊂ U_{i_0} ∩ B_R`. -/
  ssubset_ball_pos :
    compositeExtendedFamily U U_sub (idx 1) ∩ ball 0 R ⊂
      compositeExtendedFamily U U_sub (idx 0) ∩ ball 0 R
  /-- Strict ball inclusion `U_{i_{-1}} ∩ B_R ⊂ U_{i_0} ∩ B_R`. -/
  ssubset_ball_neg :
    compositeExtendedFamily U U_sub (idx (-1)) ∩ ball 0 R ⊂
      compositeExtendedFamily U U_sub (idx 0) ∩ ball 0 R
  /-- Positive-branch step decomposition `U_{i_k} ∩ B_R = (W_{i_k} ⊔ U_{i_{k+1}}) ∩ B_R` for
  `1 ≤ k ≤ l`. -/
  pos_step : ∀ k : ℤ, 1 ≤ k → k ≤ l →
    Disjoint (compositeComponent U U_sub (compIdx k))
      (compositeExtendedFamily U U_sub (idx (k + 1))) ∧
    compositeExtendedFamily U U_sub (idx k) ∩ ball 0 R =
      (compositeComponent U U_sub (compIdx k) ∪
        compositeExtendedFamily U U_sub (idx (k + 1))) ∩ ball 0 R
  /-- Negative-branch step decomposition `U_{i_k} ∩ B_R = (W_{i_k} ⊔ U_{i_{k-1}}) ∩ B_R` for
  `-m ≤ k ≤ -1`. -/
  neg_step : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ -1 →
    Disjoint (compositeComponent U U_sub (compIdx k))
      (compositeExtendedFamily U U_sub (idx (k - 1))) ∧
    compositeExtendedFamily U U_sub (idx k) ∩ ball 0 R =
      (compositeComponent U U_sub (compIdx k) ∪
        compositeExtendedFamily U U_sub (idx (k - 1))) ∩ ball 0 R
  /-- Every positive-branch member (`1 ≤ k ≤ l`) meets `ball 0 R` without covering
  `U ∩ ball 0 R`. -/
  pos_active : ∀ k : ℤ, 1 ≤ k → k ≤ l →
    (compositeExtendedFamily U U_sub (idx k) ∩ ball 0 R).Nonempty ∧
      ¬ (U ∩ ball 0 R ⊆ compositeExtendedFamily U U_sub (idx k))
  /-- Every negative-branch member (`-m ≤ k ≤ -1`) meets `ball 0 R` without covering
  `U ∩ ball 0 R`. -/
  neg_active : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ -1 →
    (compositeExtendedFamily U U_sub (idx k) ∩ ball 0 R).Nonempty ∧
      ¬ (U ∩ ball 0 R ⊆ compositeExtendedFamily U U_sub (idx k))
  /-- Component cover `U ∩ B_R = (⋃_{-m ≤ d ≤ l} W_{i_d}) ∩ B_R`. -/
  cover_ball_eq :
    U ∩ ball 0 R =
      (⋃ (d : ℤ) (_ : -(m : ℤ) ≤ d ∧ d ≤ l), compositeComponent U U_sub (compIdx d)) ∩ ball 0 R
  /-- Injectivity of `compIdx` on `[-m, l]`, ensuring pairwise distinctness of `W_{i_d}`. -/
  injOn_compIdx : Set.InjOn compIdx (Icc (-(m : ℤ)) l)
  /-- Boundary one-sidedness: if `frontier U ∩ ball 0 R` is nonempty, then `m = 0`. -/
  m_eq_zero_of_frontier : (frontier U ∩ ball 0 R).Nonempty → m = 0

/-- Strict transitivity along the positive branch: for `0 ≤ a < b ≤ l + 1`, `U_{i_b} ⊂ U_{i_a}`. -/
private lemma pos_branch_ssubset_of_lt {α : Type*} (E : ℤ → Set α) {l : ℕ}
    (hstep : ∀ k : ℤ, 0 ≤ k → k ≤ l → E (k + 1) ⊂ E k)
    {a b : ℤ} (ha0 : 0 ≤ a) (hab : a < b) (hbl : b ≤ (l : ℤ) + 1) : E b ⊂ E a := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + (d + 1 : ℕ) := ⟨(b - a - 1).toNat, by omega⟩
  induction d with
  | zero => simpa using hstep a ha0 (by omega)
  | succ d ih =>
    have heq : a + ((d + 1 + 1 : ℕ) : ℤ) = (a + ((d + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
    rw [heq]
    exact (hstep (a + ((d + 1 : ℕ) : ℤ)) (by omega) (by omega)).trans (ih (by omega) (by omega))

/-- Strict transitivity along the negative branch: for `-m - 1 ≤ a < b ≤ 0`, `U_{i_a} ⊂ U_{i_b}`. -/
private lemma neg_branch_ssubset_of_lt {α : Type*} (E : ℤ → Set α) {m : ℕ}
    (hstep : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → E (k - 1) ⊂ E k)
    {a b : ℤ} (ham : -(m : ℤ) - 1 ≤ a) (hab : a < b) (hb0 : b ≤ 0) : E a ⊂ E b := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = b - (d + 1 : ℕ) := ⟨(b - a - 1).toNat, by omega⟩
  induction d with
  | zero => simpa using hstep b (by omega) hb0
  | succ d ih =>
    have heq : b - ((d + 1 + 1 : ℕ) : ℤ) = (b - ((d + 1 : ℕ) : ℤ)) - 1 := by push_cast; ring
    rw [heq]
    exact (hstep (b - ((d + 1 : ℕ) : ℤ)) (by omega) (by omega)).trans (ih (by omega) (by omega))

/-- Existence of a two-sided descending chain decomposition `CompositeChainDecomp R U U_sub` for
every composite `(δ, 10 * R)`-Reifenberg flat family (`2 ≤ n`, `δ ≤ reifDeltaOne n`) meeting
`ball 0 R`, with `m = 0` whenever `frontier U ∩ ball 0 R` is nonempty. -/
theorem composite_chain_decomp_reif {n K : ℕ} {δ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hn : 2 ≤ n) (hδ : δ ≤ reifDeltaOne n)
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (hU_ne : (U ∩ ball 0 R).Nonempty) :
    Nonempty (CompositeChainDecomp R U U_sub) := by
  classical
  obtain ⟨j₀, _, hj₀_ball, k₁, k₂, hk₁_ssub, hk₂_ssub, hk₁_ball, hk₂_ball,
      _, _, hk₁_k₂_disj, hj₀_decomp⟩ :=
    composite_minimal_cover_decomp_reif hn hδ hcomp hU_ne
  have hj₀_ne : (compositeFamily U U_sub j₀).Nonempty := (hj₀_ball.symm ▸ hU_ne).left
  obtain ⟨k₁', hk₁'_ball_eq, hk₁'_sub, hk₁'_ssub_fn, hk₁'_norm⟩ :=
    exists_normalized_extended_idx (R := R) (U := U) (U_sub := U_sub) k₁
  obtain ⟨k₂', hk₂'_ball_eq, hk₂'_sub, hk₂'_ssub_fn, hk₂'_norm⟩ :=
    exists_normalized_extended_idx (R := R) (U := U) (U_sub := U_sub) k₂
  have hk₁'_ssub : compositeExtendedFamily U U_sub k₁' ⊂ compositeFamily U U_sub j₀ :=
    hk₁'_ssub_fn hj₀_ne hk₁_ssub
  have hk₂'_ssub : compositeExtendedFamily U U_sub k₂' ⊂ compositeFamily U U_sub j₀ :=
    hk₂'_ssub_fn hj₀_ne hk₂_ssub
  let k_pos : Fin (K + 2) := if k₁' = Fin.last (K + 1) then k₂' else k₁'
  let k_neg : Fin (K + 2) := if k₁' = Fin.last (K + 1) then k₁' else k₂'
  have hpos_ssub : compositeExtendedFamily U U_sub k_pos ⊂ compositeFamily U U_sub j₀ := by
    dsimp [k_pos]; split_ifs <;> assumption
  have hneg_ssub : compositeExtendedFamily U U_sub k_neg ⊂ compositeFamily U U_sub j₀ := by
    dsimp [k_neg]; split_ifs <;> assumption
  have hpos_ball :
      compositeExtendedFamily U U_sub k_pos ∩ ball 0 R ⊂ compositeFamily U U_sub j₀ ∩ ball 0 R := by
    dsimp [k_pos]; split_ifs
    · rwa [hk₂'_ball_eq]
    · rwa [hk₁'_ball_eq]
  have hneg_ball :
      compositeExtendedFamily U U_sub k_neg ∩ ball 0 R ⊂ compositeFamily U U_sub j₀ ∩ ball 0 R := by
    dsimp [k_neg]; split_ifs
    · rwa [hk₁'_ball_eq]
    · rwa [hk₂'_ball_eq]
  have hpos_norm :
      k_pos = Fin.last (K + 1) ↔ compositeExtendedFamily U U_sub k_pos ∩ ball 0 R = ∅ := by
    dsimp [k_pos]; split_ifs
    · exact hk₂'_norm
    · exact hk₁'_norm
  have hneg_norm :
      k_neg = Fin.last (K + 1) ↔ compositeExtendedFamily U U_sub k_neg ∩ ball 0 R = ∅ := by
    dsimp [k_neg]; split_ifs
    · exact hk₁'_norm
    · exact hk₂'_norm
  have hpos_neg_disj :
      Disjoint (compositeExtendedFamily U U_sub k_pos)
        (compositeExtendedFamily U U_sub k_neg) := by
    dsimp [k_pos, k_neg]; split_ifs
    · exact (hk₁_k₂_disj.mono hk₁'_sub hk₂'_sub).symm
    · exact hk₁_k₂_disj.mono hk₁'_sub hk₂'_sub
  have hj₀_center_eq :
      compositeFamily U U_sub j₀ ∩ ball 0 R =
        (compositeComponent U U_sub j₀ ∪ compositeExtendedFamily U U_sub k_pos ∪
          compositeExtendedFamily U U_sub k_neg) ∩ ball 0 R := by
    have h12 :
        (compositeComponent U U_sub j₀ ∪ compositeExtendedFamily U U_sub k₁' ∪
          compositeExtendedFamily U U_sub k₂') ∩ ball 0 R =
        (compositeComponent U U_sub j₀ ∪ compositeExtendedFamily U U_sub k₁ ∪
          compositeExtendedFamily U U_sub k₂) ∩ ball 0 R := by
      simp only [union_inter_distrib_right, hk₁'_ball_eq, hk₂'_ball_eq]
    have hswap :
        compositeComponent U U_sub j₀ ∪ compositeExtendedFamily U U_sub k_pos ∪
          compositeExtendedFamily U U_sub k_neg =
        compositeComponent U U_sub j₀ ∪ compositeExtendedFamily U U_sub k₁' ∪
          compositeExtendedFamily U U_sub k₂' := by
      dsimp [k_pos, k_neg]; split_ifs
      · simp only [union_assoc, union_comm (compositeExtendedFamily U U_sub k₂')]
      · rfl
    rw [hswap, h12, ← hj₀_decomp]
  obtain ⟨l, posIdx, posComp, hpos0, hpos_end, _, hpos_cast, hpos_step_ssub,
      hpos_act, hpos_step, hpos_cover⟩ :=
    exists_branch_chain_reif hn hδ hcomp j₀ hj₀_ball k_pos hpos_ssub hpos_ball hpos_norm
  obtain ⟨m, negIdx, negComp, hneg0, hneg_end, hneg_zero_of_last, hneg_cast, hneg_step_ssub,
      hneg_act, hneg_step, hneg_cover⟩ :=
    exists_branch_chain_reif hn hδ hcomp j₀ hj₀_ball k_neg hneg_ssub hneg_ball hneg_norm
  let idx : ℤ → Fin (K + 2) := fun d ↦
    if d = 0 then j₀.castSucc else if 0 < d then posIdx (d - 1).toNat else negIdx (-d - 1).toNat
  let compIdx : ℤ → Fin (K + 1) := fun d ↦
    if d = 0 then j₀ else if 0 < d then posComp (d - 1).toNat else negComp (-d - 1).toNat
  have hidx0 : idx 0 = j₀.castSucc := by simp [idx]
  have hcomp0 : compIdx 0 = j₀ := by simp [compIdx]
  have hidx1 : idx 1 = k_pos := by simp [idx, hpos0]
  have hidx_neg1 : idx (-1) = k_neg := by simp [idx, hneg0]
  have hidx_pos : ∀ k : ℤ, 1 ≤ k → idx k = posIdx (k - 1).toNat := fun k hk ↦ by
    simp [idx, show k ≠ 0 by omega, show 0 < k by omega]
  have hcomp_pos : ∀ k : ℤ, 1 ≤ k → compIdx k = posComp (k - 1).toNat := fun k hk ↦ by
    simp [compIdx, show k ≠ 0 by omega, show 0 < k by omega]
  have hidx_neg : ∀ k : ℤ, k ≤ -1 → idx k = negIdx (-k - 1).toNat := fun k hk ↦ by
    simp [idx, show k ≠ 0 by omega, show ¬ 0 < k by omega]
  have hcomp_neg : ∀ k : ℤ, k ≤ -1 → compIdx k = negComp (-k - 1).toNat := fun k hk ↦ by
    simp [compIdx, show k ≠ 0 by omega, show ¬ 0 < k by omega]
  have hssub_pos : ∀ k : ℤ, 0 ≤ k → k ≤ l →
      compositeExtendedFamily U U_sub (idx (k + 1)) ⊂ compositeExtendedFamily U U_sub (idx k) := by
    intro k hk0 hkl
    rcases eq_or_lt_of_le hk0 with rfl | hk_pos
    · simpa [hidx0, hidx1] using hpos_ssub
    · rw [hidx_pos k (by omega), hidx_pos (k + 1) (by omega),
        show (k + 1 - 1).toNat = (k - 1).toNat + 1 by omega]
      exact hpos_step_ssub (k - 1).toNat (by omega)
  have hssub_neg : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 →
      compositeExtendedFamily U U_sub (idx (k - 1)) ⊂ compositeExtendedFamily U U_sub (idx k) := by
    intro k hkm hk0
    rcases eq_or_lt_of_le hk0 with rfl | hk_neg
    · simpa [hidx0, hidx_neg1] using hneg_ssub
    · rw [hidx_neg k (by omega), hidx_neg (k - 1) (by omega),
        show (-(k - 1) - 1).toNat = (-k - 1).toNat + 1 by omega]
      exact hneg_step_ssub (-k - 1).toNat (by omega)
  have hcast_all : ∀ d : ℤ, -(m : ℤ) ≤ d → d ≤ l → idx d = (compIdx d).castSucc := by
    intro d hdm hdl
    rcases lt_trichotomy d 0 with hd_neg | rfl | hd_pos
    · rw [hidx_neg d (by omega), hcomp_neg d (by omega)]; exact hneg_cast (-d - 1).toNat (by omega)
    · simp [hidx0, hcomp0]
    · rw [hidx_pos d (by omega), hcomp_pos d (by omega)]; exact hpos_cast (d - 1).toNat (by omega)
  refine ⟨{
    m := m
    l := l
    idx := idx
    compIdx := compIdx
    idx_eq_castSucc := hcast_all
    idx_neg_end := by
      rw [hidx_neg (-(m : ℤ) - 1) (by omega), show (-(-(m : ℤ) - 1) - 1).toNat = m by omega,
        hneg_end]
    idx_pos_end := by
      rw [hidx_pos ((l : ℤ) + 1) (by omega), show ((l : ℤ) + 1 - 1).toNat = l by omega, hpos_end]
    ssubset_pos := hssub_pos
    ssubset_neg := hssub_neg
    top_inter_ball_eq := by simpa [hidx0] using hj₀_ball.symm
    center_inter_ball_eq := by simpa [hidx0, hcomp0, hidx1, hidx_neg1] using hj₀_center_eq
    disjoint_center_pos := by
      rw [hcomp0, hidx1]; exact disjoint_compositeComponent_of_ssubset hpos_ssub
    disjoint_center_neg := by
      rw [hcomp0, hidx_neg1]; exact disjoint_compositeComponent_of_ssubset hneg_ssub
    disjoint_pos_neg := by rwa [hidx1, hidx_neg1]
    ssubset_ball_pos := by simpa [hidx0, hidx1] using hpos_ball
    ssubset_ball_neg := by simpa [hidx0, hidx_neg1] using hneg_ball
    pos_step := fun k hk1 hkl ↦ by
      rw [hcomp_pos k hk1, hidx_pos k hk1, hidx_pos (k + 1) (by omega),
        show (k + 1 - 1).toNat = (k - 1).toNat + 1 by omega]
      exact hpos_step (k - 1).toNat (by omega)
    neg_step := fun k hkm hk1 ↦ by
      rw [hcomp_neg k hk1, hidx_neg k hk1, hidx_neg (k - 1) (by omega),
        show (-(k - 1) - 1).toNat = (-k - 1).toNat + 1 by omega]
      exact hneg_step (-k - 1).toNat (by omega)
    pos_active := fun k hk1 hkl ↦ by rw [hidx_pos k hk1]; exact hpos_act (k - 1).toNat (by omega)
    neg_active := fun k hkm hk1 ↦ by rw [hidx_neg k hk1]; exact hneg_act (-k - 1).toNat (by omega)
    cover_ball_eq := by
      rw [← hj₀_ball, hj₀_center_eq, union_inter_distrib_right, union_inter_distrib_right,
        hpos_cover, hneg_cover]
      ext x
      constructor
      · rintro ((⟨hx0, hxB⟩ | ⟨hxpos, hxB⟩) | ⟨hxneg, hxB⟩)
        · exact ⟨mem_iUnion₂.mpr ⟨0, ⟨by omega, by omega⟩, by simpa [hcomp0] using hx0⟩, hxB⟩
        · rcases mem_iUnion₂.mp hxpos with ⟨t, ht, hxt⟩
          refine ⟨mem_iUnion₂.mpr ⟨(t : ℤ) + 1, ⟨by omega, by omega⟩, ?_⟩, hxB⟩
          rwa [hcomp_pos ((t : ℤ) + 1) (by omega), show ((t : ℤ) + 1 - 1).toNat = t by omega]
        · rcases mem_iUnion₂.mp hxneg with ⟨t, ht, hxt⟩
          refine ⟨mem_iUnion₂.mpr ⟨-((t : ℤ) + 1), ⟨by omega, by omega⟩, ?_⟩, hxB⟩
          rwa [hcomp_neg (-((t : ℤ) + 1)) (by omega),
            show (-(-((t : ℤ) + 1)) - 1).toNat = t by omega]
      · rintro ⟨hxU, hxB⟩
        rcases mem_iUnion₂.mp hxU with ⟨d, ⟨hdm, hdl⟩, hxd⟩
        rcases lt_trichotomy d 0 with hd_neg | rfl | hd_pos
        · exact Or.inr ⟨mem_iUnion₂.mpr ⟨(-d - 1).toNat, by omega,
            by rwa [← hcomp_neg d (by omega)]⟩, hxB⟩
        · exact Or.inl (Or.inl ⟨by simpa [hcomp0] using hxd, hxB⟩)
        · exact Or.inl (Or.inr ⟨mem_iUnion₂.mpr ⟨(d - 1).toNat, by omega,
            by rwa [← hcomp_pos d (by omega)]⟩, hxB⟩)
    injOn_compIdx := by
      let E : ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun d ↦
        compositeExtendedFamily U U_sub (idx d)
      have hne_set : ∀ {a b : ℤ}, a ∈ Icc (-(m : ℤ)) l → b ∈ Icc (-(m : ℤ)) l →
          a < b → E a ≠ E b := by
        rintro a b ⟨ham, hal⟩ ⟨hbm, hbl⟩ hab heq
        by_cases ha0 : 0 ≤ a
        · exact (pos_branch_ssubset_of_lt E hssub_pos ha0 hab (by omega)).ne heq.symm
        · by_cases hb0 : b ≤ 0
          · exact (neg_branch_ssubset_of_lt E hssub_neg (by omega) hab hb0).ne heq
          · have ha_sub : E a ⊆ E (-1) := by
              rcases eq_or_lt_of_le (show a ≤ -1 by omega) with rfl | halt
              · exact Subset.rfl
              · exact (neg_branch_ssubset_of_lt E hssub_neg (by omega) halt (by omega)).subset
            have hb_sub : E b ⊆ E 1 := by
              rcases eq_or_lt_of_le (show 1 ≤ b by omega) with rfl | h1lt
              · exact Subset.rfl
              · exact (pos_branch_ssubset_of_lt E hssub_pos (by omega) h1lt (by omega)).subset
            have hdisj_ab : Disjoint (E b) (E a) :=
              (by rwa [← hidx1, ← hidx_neg1] at hpos_neg_disj : Disjoint (E 1) (E (-1))).mono
                hb_sub ha_sub
            have hb_ne : (E b).Nonempty := by
              rw [show E b = compositeExtendedFamily U U_sub (posIdx (b - 1).toNat) by
                dsimp [E]; rw [hidx_pos b (by omega)]]
              exact (hpos_act (b - 1).toNat (by omega)).1.left
            rw [heq] at hdisj_ab
            exact hb_ne.ne_empty (disjoint_self.mp hdisj_ab)
      intro a ha b hb hcomp_eq
      have hE_eq : E a = E b := by
        dsimp [E]; rw [hcast_all a ha.1 ha.2, hcast_all b hb.1 hb.2, hcomp_eq]
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact False.elim (hne_set ha hb hab hE_eq)
      · rfl
      · exact False.elim (hne_set hb ha hba hE_eq.symm)
    m_eq_zero_of_frontier := fun ⟨p, hp_fr, hpB⟩ ↦ by
      have hn0 : 0 < n := by omega
      have hp_notU : p ∉ U := by
        have hp_nint := hp_fr.2
        rwa [hcomp.isOpen_top.interior_eq] at hp_nint
      have hU_reif : IsReifenbergFlatDomain U δ (10 * R) := by
        have h0 := hcomp.isReifenbergFlatDomain 0
        rwa [compositeFamily_zero] at h0
      let V_U : Set (EuclideanSpace ℝ (Fin n)) := (closure U)ᶜ
      have hVU_reif : IsReifenbergFlatDomain V_U δ (10 * R) := hU_reif.compl_closure hn
      have hVU_ball : (V_U ∩ ball 0 R).Nonempty := by
        rw [inter_comm]
        exact exists_mem_ball_compl_closure_of_not_subset hn0 hU_reif ⟨p, hpB, hp_notU⟩
      have hone_last : k₁' = Fin.last (K + 1) ∨ k₂' = Fin.last (K + 1) := by
        by_contra hboth
        push Not at hboth
        have hk₁'_ne : (compositeExtendedFamily U U_sub k₁' ∩ ball 0 R).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun he ↦ hboth.1 (hk₁'_norm.mpr he)
        have hk₂'_ne : (compositeExtendedFamily U U_sub k₂' ∩ ball 0 R).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun he ↦ hboth.2 (hk₂'_norm.mpr he)
        have hdisj₁ : Disjoint V_U (compositeExtendedFamily U U_sub k₁') :=
          Set.disjoint_left.mpr fun x hxV hx₁ ↦
            hxV (subset_closure (hcomp.extended_subset_top k₁' hx₁))
        have hdisj₂ : Disjoint V_U (compositeExtendedFamily U U_sub k₂') :=
          Set.disjoint_left.mpr fun x hxV hx₂ ↦
            hxV (subset_closure (hcomp.extended_subset_top k₂' hx₂))
        exact (three_reif_intersect_ball_imp_inter_nonempty hδ hVU_reif
          (hcomp.isReifenbergFlatDomain_extended k₁')
          (hcomp.isReifenbergFlatDomain_extended k₂')
          hVU_ball hk₁'_ne hk₂'_ne hdisj₁ hdisj₂).ne_empty
          (Set.disjoint_iff_inter_eq_empty.mp (hk₁_k₂_disj.mono hk₁'_sub hk₂'_sub))
      have hk_neg_last : k_neg = Fin.last (K + 1) := by
        dsimp [k_neg]
        rcases hone_last with h1 | h2
        · simp [h1]
        · split_ifs with h1 <;> assumption
      exact hneg_zero_of_last hk_neg_last
  }⟩

namespace CompositeChainDecomp

variable {n K : ℕ} {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}

/-- Center component slice identity on `ball 0 R`:
`W_{i_0} ∩ B_R = (U_{i_0} \ (U_{i_1} ∪ U_{i_{-1}})) ∩ B_R`. -/
theorem component_zero_inter_ball_eq (D : CompositeChainDecomp R U U_sub) :
    compositeComponent U U_sub (D.compIdx 0) ∩ ball 0 R =
      (compositeExtendedFamily U U_sub (D.idx 0) \
        (compositeExtendedFamily U U_sub (D.idx 1) ∪
          compositeExtendedFamily U U_sub (D.idx (-1)))) ∩ ball 0 R := by
  ext x
  constructor
  · rintro ⟨hxW, hxB⟩
    refine ⟨⟨?_, ?_⟩, hxB⟩
    · rw [D.idx_eq_castSucc 0 (by omega) (by omega), compositeExtendedFamily_castSucc]
      exact compositeComponent_subset_family U U_sub (D.compIdx 0) hxW
    · rintro (hx1 | hx_1)
      · exact D.disjoint_center_pos.le_bot ⟨hxW, hx1⟩
      · exact D.disjoint_center_neg.le_bot ⟨hxW, hx_1⟩
  · rintro ⟨⟨hx0, hx_not⟩, hxB⟩
    have hx_in : x ∈ (compositeComponent U U_sub (D.compIdx 0) ∪
        compositeExtendedFamily U U_sub (D.idx 1) ∪
        compositeExtendedFamily U U_sub (D.idx (-1))) ∩ ball 0 R := by
      rw [← D.center_inter_ball_eq]; exact ⟨hx0, hxB⟩
    rcases hx_in.1 with (hxW | hx1) | hx_1
    · exact ⟨hxW, hxB⟩
    · exact False.elim (hx_not (Or.inl hx1))
    · exact False.elim (hx_not (Or.inr hx_1))

/-- Positive-branch component slice identity on `ball 0 R` (`1 ≤ k ≤ l`):
`W_{i_k} ∩ B_R = (U_{i_k} \ U_{i_{k+1}}) ∩ B_R`. -/
theorem component_pos_inter_ball_eq (D : CompositeChainDecomp R U U_sub)
    {k : ℤ} (hk1 : 1 ≤ k) (hkl : k ≤ D.l) :
    compositeComponent U U_sub (D.compIdx k) ∩ ball 0 R =
      (compositeExtendedFamily U U_sub (D.idx k) \
        compositeExtendedFamily U U_sub (D.idx (k + 1))) ∩ ball 0 R := by
  obtain ⟨hdisj, hstep⟩ := D.pos_step k hk1 hkl
  ext x
  constructor
  · rintro ⟨hxW, hxB⟩
    refine ⟨⟨?_, fun hx_next ↦ hdisj.le_bot ⟨hxW, hx_next⟩⟩, hxB⟩
    rw [D.idx_eq_castSucc k (by omega) hkl, compositeExtendedFamily_castSucc]
    exact compositeComponent_subset_family U U_sub (D.compIdx k) hxW
  · rintro ⟨⟨hxk, hx_not⟩, hxB⟩
    have hx_in : x ∈ (compositeComponent U U_sub (D.compIdx k) ∪
        compositeExtendedFamily U U_sub (D.idx (k + 1))) ∩ ball 0 R := by
      rw [← hstep]; exact ⟨hxk, hxB⟩
    rcases hx_in.1 with hxW | hx_next
    · exact ⟨hxW, hxB⟩
    · exact False.elim (hx_not hx_next)

/-- Negative-branch component slice identity on `ball 0 R` (`-m ≤ k ≤ -1`):
`W_{i_k} ∩ B_R = (U_{i_k} \ U_{i_{k-1}}) ∩ B_R`. -/
theorem component_neg_inter_ball_eq (D : CompositeChainDecomp R U U_sub)
    {k : ℤ} (hkm : -(D.m : ℤ) ≤ k) (hk1 : k ≤ -1) :
    compositeComponent U U_sub (D.compIdx k) ∩ ball 0 R =
      (compositeExtendedFamily U U_sub (D.idx k) \
        compositeExtendedFamily U U_sub (D.idx (k - 1))) ∩ ball 0 R := by
  obtain ⟨hdisj, hstep⟩ := D.neg_step k hkm hk1
  ext x
  constructor
  · rintro ⟨hxW, hxB⟩
    refine ⟨⟨?_, fun hx_prev ↦ hdisj.le_bot ⟨hxW, hx_prev⟩⟩, hxB⟩
    rw [D.idx_eq_castSucc k hkm (by omega), compositeExtendedFamily_castSucc]
    exact compositeComponent_subset_family U U_sub (D.compIdx k) hxW
  · rintro ⟨⟨hxk, hx_not⟩, hxB⟩
    have hx_in : x ∈ (compositeComponent U U_sub (D.compIdx k) ∪
        compositeExtendedFamily U U_sub (D.idx (k - 1))) ∩ ball 0 R := by
      rw [← hstep]; exact ⟨hxk, hxB⟩
    rcases hx_in.1 with hxW | hx_prev
    · exact ⟨hxW, hxB⟩
    · exact False.elim (hx_not hx_prev)

/-- Pointwise piecewise-coefficient expansion on `U ∩ ball 0 R` along a `CompositeChainDecomp`:
any sum `∑ j, χ_{W_j}(x) a_j(x)` over pairwise disjoint components `W_j` rewrites as the sum of
annular difference indicators along the positive and negative chain branches. -/
theorem piecewise_coeff_eq (D : CompositeChainDecomp R U U_sub)
    (hdisj : Pairwise fun i j ↦
      Disjoint (compositeComponent U U_sub i) (compositeComponent U U_sub j))
    {E : Type*} [AddCommMonoid E]
    (a : Fin (K + 1) → EuclideanSpace ℝ (Fin n) → E)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U ∩ ball 0 R) :
    (∑ j : Fin (K + 1), (compositeComponent U U_sub j).indicator (a j) x) =
      (compositeExtendedFamily U U_sub (D.idx 0) \
        (compositeExtendedFamily U U_sub (D.idx 1) ∪
          compositeExtendedFamily U U_sub (D.idx (-1)))).indicator (a (D.compIdx 0)) x +
      (∑ k ∈ Finset.Icc 1 (D.l : ℤ),
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k + 1))).indicator (a (D.compIdx k)) x) +
      (∑ k ∈ Finset.Icc (-(D.m : ℤ)) (-1),
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k - 1))).indicator (a (D.compIdx k)) x) := by
  classical
  let f : Fin (K + 1) → E := fun j ↦ (compositeComponent U U_sub j).indicator (a j) x
  have hx_cov : x ∈ (⋃ (d : ℤ) (_ : -(D.m : ℤ) ≤ d ∧ d ≤ D.l),
      compositeComponent U U_sub (D.compIdx d)) ∩ ball 0 R := by
    rw [← D.cover_ball_eq]; exact hx
  rcases mem_iUnion₂.mp hx_cov.1 with ⟨d₀, hd₀, hxd₀⟩
  let I : Finset ℤ := Finset.Icc (-(D.m : ℤ)) (D.l : ℤ)
  have hd₀I : d₀ ∈ I := Finset.mem_Icc.mpr hd₀
  have hsum_univ : (∑ j : Fin (K + 1), f j) = ∑ j ∈ I.image D.compIdx, f j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    have hj_ne : j ≠ D.compIdx d₀ := fun heq ↦
      hj_not (heq ▸ Finset.mem_image_of_mem D.compIdx hd₀I)
    have hx_not : x ∉ compositeComponent U U_sub j := fun hxj ↦
      (hdisj hj_ne).le_bot ⟨hxj, hxd₀⟩
    exact Set.indicator_of_notMem hx_not (a j)
  have hsum_img : (∑ j ∈ I.image D.compIdx, f j) = ∑ d ∈ I, f (D.compIdx d) :=
    Finset.sum_image fun _ hd₁ _ hd₂ heq ↦
      D.injOn_compIdx (Finset.mem_Icc.mp hd₁) (Finset.mem_Icc.mp hd₂) heq
  let I_pos : Finset ℤ := Finset.Icc 1 (D.l : ℤ)
  let I_neg : Finset ℤ := Finset.Icc (-(D.m : ℤ)) (-1)
  have hdisj_pn : Disjoint I_pos I_neg := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have h1 := Finset.mem_Icc.mp hd₁
    have h2 := Finset.mem_Icc.mp hd₂
    omega
  have h0_not : (0 : ℤ) ∉ I_pos ∪ I_neg := by
    simp only [I_pos, I_neg, Finset.mem_union, Finset.mem_Icc]; omega
  have hI_split : I = insert (0 : ℤ) (I_pos ∪ I_neg) := by
    ext d; simp only [I, I_pos, I_neg, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hsum_split : (∑ d ∈ I, f (D.compIdx d)) =
      f (D.compIdx 0) + (∑ k ∈ I_pos, f (D.compIdx k)) + (∑ k ∈ I_neg, f (D.compIdx k)) := by
    rw [hI_split, Finset.sum_insert h0_not, Finset.sum_union hdisj_pn, add_assoc]
  rw [show (∑ j : Fin (K + 1), (compositeComponent U U_sub j).indicator (a j) x) =
      ∑ j : Fin (K + 1), f j from rfl,
    hsum_univ, hsum_img, hsum_split]
  have h0_eq : f (D.compIdx 0) =
      (compositeExtendedFamily U U_sub (D.idx 0) \
        (compositeExtendedFamily U U_sub (D.idx 1) ∪
          compositeExtendedFamily U U_sub (D.idx (-1)))).indicator (a (D.compIdx 0)) x := by
    refine Set.indicator_eq_indicator ?_ rfl
    have hext := Set.ext_iff.mp D.component_zero_inter_ball_eq x
    simpa [hx.2] using hext
  have hpos_eq : (∑ k ∈ I_pos, f (D.compIdx k)) =
      ∑ k ∈ I_pos,
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k + 1))).indicator (a (D.compIdx k)) x := by
    refine Finset.sum_congr rfl fun k hk ↦ Set.indicator_eq_indicator ?_ rfl
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkl⟩
    simpa [hx.2] using Set.ext_iff.mp (D.component_pos_inter_ball_eq hk1 hkl) x
  have hneg_eq : (∑ k ∈ I_neg, f (D.compIdx k)) =
      ∑ k ∈ I_neg,
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k - 1))).indicator (a (D.compIdx k)) x := by
    refine Finset.sum_congr rfl fun k hk ↦ Set.indicator_eq_indicator ?_ rfl
    rcases Finset.mem_Icc.mp hk with ⟨hkm, hk1⟩
    simpa [hx.2] using Set.ext_iff.mp (D.component_neg_inter_ball_eq hkm hk1) x
  rw [h0_eq, hpos_eq, hneg_eq]

end CompositeChainDecomp

/-- Piecewise-coefficient decomposition on `U ∩ ball 0 R` for any composite `(δ, 10 * R)`
Reifenberg flat family and chain decomposition `D : CompositeChainDecomp R U U_sub`. -/
theorem piecewise_coeff_eq_on_chain_decomp {n K : ℕ} {δ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeReifenbergFamily n K δ R U U_sub)
    (D : CompositeChainDecomp R U U_sub)
    {E : Type*} [AddCommMonoid E]
    (a : Fin (K + 1) → EuclideanSpace ℝ (Fin n) → E)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U ∩ ball 0 R) :
    (∑ j : Fin (K + 1), (compositeComponent U U_sub j).indicator (a j) x) =
      (compositeExtendedFamily U U_sub (D.idx 0) \
        (compositeExtendedFamily U U_sub (D.idx 1) ∪
          compositeExtendedFamily U U_sub (D.idx (-1)))).indicator (a (D.compIdx 0)) x +
      (∑ k ∈ Finset.Icc 1 (D.l : ℤ),
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k + 1))).indicator (a (D.compIdx k)) x) +
      (∑ k ∈ Finset.Icc (-(D.m : ℤ)) (-1),
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k - 1))).indicator (a (D.compIdx k)) x) :=
  D.piecewise_coeff_eq hcomp.pairwise_disjoint_component a hx

end Papers.arxiv_2206_08291
