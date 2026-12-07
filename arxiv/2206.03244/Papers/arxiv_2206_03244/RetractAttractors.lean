module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.HyperspaceIFS
public import Papers.arxiv_2206_03244.ALRConstructions
public import Papers.arxiv_2206_03244.CircleDiscALR

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pointwise Non-Strict Attractors via Attracting Maps, Local Repellors, and Retracts

This module formalizes the dynamical bridge theorems from Section 3 (Theorems 3.2 and 3.5,
Corollaries 3.3 and 3.6) and the retract-based construction and geometric examples from Section 4
(Lemma 4.1, Theorem 4.2, Examples 4.3, 4.5, 4.7, and Remarks 4.4, 4.6) of Magdalena Nowak,
*Pointwise attractors which are not strict* (`arXiv:2206.03244v3`), under standard Lean axioms:

1. **Local repellors and non-strictness, attracting maps and pointwise preservation** (Section 3):
   - `not_isStrictAttractor_of_isLocalRepellor` (Theorem 3.2 `\label{thm_rep}`).
   - `not_isStrictAttractor_fixedPoints_of_hasLocalRepellor` (Corollary 3.3 `\label{col_rep}`).
   - `pointwiseBasin_subset_insert_of_isAttractingMap` and
     `isPointwiseAttractor_insert_of_isAttractingMap` (Theorem 3.5).
   - `isPointwiseAttractor_and_not_isStrictAttractor_insert_of_isALRMap` (Corollary 3.6
     `\label{col_main}`).
2. **Retract-based construction** (Section 4, Lemma 4.1 & Theorem 4.2):
   - `IsContinuousRetractionOnto` and `retractUnionIFS` (Lemma 4.1 `\label{lem_retr}`):
     `isPointwiseAttractor_retractUnionIFS`.
   - `exists_ifs_isPointwiseAttractor_and_not_isStrictAttractor_of_retract_union` (Theorem 4.2
     `\label{main_thm}`).
3. **Geometric examples on `Circle`, `ℝ`, and `ℂ` / `OnePoint ℂ`** (Examples 4.3, 4.5, 4.7;
   Remarks 4.4, 4.6):
   - `exists_ifs_circle_arc_singleton_union` (Example 4.3 `\label{ex_R}`): every nonempty finite
     disjoint union of closed arcs and singletons on `Circle` is a pointwise, non-strict
     attractor of a finite IFS on `Circle`.
   - `exists_two_map_ifs_circle_finite_ge_two` (Remark 4.4): explicit two-map IFS `{φ, ψ}`
     for finite subsets of `Circle` of cardinality `≥ 2`, together with
     `exists_single_map_ifs_circle_singleton` covering the `m = 1` case.
   - `exists_ifs_real_interval_singleton_union` (Example 4.5 `\label{ex_RR}`): every finite
     union of `m ≥ 2` disjoint closed intervals/singletons in `ℝ` is a pointwise, non-strict
     attractor on `ℝ`, together with the simplified clamping remark
     (`realClampALR`, `exists_ifs_real_clamped_interval_union`, Remark 4.6).
   - `exists_ifs_complex_retract_union` and `exists_ifs_onePointComplex_retract_union`
     (Example 4.7): finite unions of singletons, closed arcs, and topological closed balls in `ℂ`
     or `OnePoint ℂ` admit a finite IFS for which the union is a pointwise, non-strict attractor.

## Main declarations

- `Papers.arxiv_2206_03244.not_isStrictAttractor_of_isLocalRepellor`
- `Papers.arxiv_2206_03244.not_isStrictAttractor_fixedPoints_of_hasLocalRepellor`
- `Papers.arxiv_2206_03244.isPointwiseAttractor_insert_of_isAttractingMap`
- `Papers.arxiv_2206_03244.isPointwiseAttractor_and_not_isStrictAttractor_insert_of_isALRMap`
- `Papers.arxiv_2206_03244.IsContinuousRetractionOnto`,
  `Papers.arxiv_2206_03244.retractUnionIFS`,
  `Papers.arxiv_2206_03244.isPointwiseAttractor_retractUnionIFS`
- `Papers.arxiv_2206_03244.exists_ifs_of_retract_union`
- `Papers.arxiv_2206_03244.exists_ifs_circle_arc_singleton_union`,
  `Papers.arxiv_2206_03244.exists_two_map_ifs_circle_finite_ge_two`
- `Papers.arxiv_2206_03244.exists_ifs_real_interval_singleton_union`,
  `Papers.arxiv_2206_03244.realClampALR`,
  `Papers.arxiv_2206_03244.exists_ifs_real_clamped_interval_union`
- `Papers.arxiv_2206_03244.exists_ifs_complex_retract_union`,
  `Papers.arxiv_2206_03244.exists_ifs_onePointComplex_retract_union`

## Source correspondence

- `arXiv:2206.03244v3`, Section 3:
  - Theorem 3.2: `not_isStrictAttractor_of_isLocalRepellor`.
  - Corollary 3.3: `not_isStrictAttractor_fixedPoints_of_hasLocalRepellor`.
  - Theorem 3.5: `pointwiseBasin_subset_insert_of_isAttractingMap`,
    `isPointwiseAttractor_insert_of_isAttractingMap`.
  - Corollary 3.6:
    `isPointwiseAttractor_and_not_isStrictAttractor_insert_of_isALRMap`.
- `arXiv:2206.03244v3`, Section 4:
  - Lemma 4.1: `IsContinuousRetractionOnto`, `retractUnionIFS`,
    `ifsSetOp_retractUnionIFS_univ_subset`, `isPointwiseAttractor_retractUnionIFS`.
  - Theorem 4.2: `exists_ifs_of_retract_union`.
  - Example 4.3 & Remark 4.4: `exists_ifs_circle_arc_singleton_union`,
    `exists_two_map_ifs_circle_finite_ge_two`, `exists_single_map_ifs_circle_singleton`.
  - Example 4.5 & Remark 4.6: `exists_ifs_real_interval_singleton_union`,
    `realClampALR`, `exists_ifs_real_clamped_interval_union`.
  - Example 4.7: `exists_ifs_complex_retract_union`,
    `exists_ifs_onePointComplex_retract_union`.

## Formalization Notes

- **Remark 4.4**: when `m = 1` (`A = {a_0} ⊂ S^1`), the piecewise-linear arc-ratio map `w`
  mapping `I_0 = S^1 \ {a_0}` to `I_{0 + 1 mod 1} = I_0` is the identity, so `ψ = φ ∘ w = φ` and
  `{φ, ψ} = {φ}` collapses to a one-map IFS (`exists_single_map_ifs_circle_singleton`), whereas
  for `m ≥ 2` the two maps `φ` and `ψ` are distinct (`exists_two_map_ifs_circle_finite_ge_two`).
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped OnePoint Topology

namespace Papers.arxiv_2206_03244

/-! ### Section 3 Dynamical Bridge Theorems (Theorems 3.2, 3.5; Corollaries 3.3, 3.6) -/

section DynamicalBridge

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Theorem 3.2**: If `φ ∈ F` has a local repellor `a ∈ A` with a
witnessing sequence `x` satisfying `x 0 ∉ A`, then `A` cannot be a strict attractor of `(X, F)`. -/
theorem not_isStrictAttractor_of_isLocalRepellor
    {F : Finset C(X, X)} {φ : C(X, X)} (hφF : φ ∈ F)
    {A : NonemptyCompacts X} {a : X} (haA : a ∈ A)
    {x : ℕ → X} (hx : IsWitnessingSeq (⇑φ) a x) (hx0 : x 0 ∉ A) :
    ¬ IsStrictAttractor F A := by
  intro hstrict
  rw [isStrictAttractor_def] at hstrict
  rcases hstrict with ⟨hF, U, hU, hAU, hconv⟩
  have hUa : U ∈ 𝓝 a := hU.mem_nhds (hAU haA)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.2.1.eventually hUa)
  let K_set : Set X := {a} ∪ range (fun k : ℕ ↦ x (k + N))
  have hK_tend : Tendsto (fun k : ℕ ↦ x (k + N)) atTop (𝓝 a) :=
    hx.2.1.comp (tendsto_add_atTop_nat N)
  have hK_comp : IsCompact K_set := hK_tend.isCompact_insert_range
  let K : NonemptyCompacts X :=
    { carrier := K_set
      isCompact' := hK_comp
      nonempty' := ⟨a, Or.inl rfl⟩ }
  have hKU : (K : Set X) ⊆ U := by
    rintro y (rfl | ⟨k, rfl⟩)
    · exact hAU haA
    · exact hN (k + N) (Nat.le_add_left N k)
  have htend := hconv K hKU
  have hx0_mem : ∀ n ≥ N, x 0 ∈ (ifsOp hF)^[n] K := by
    intro n hn
    rw [← SetLike.mem_coe, coe_ifsOp_iterate]
    have hsub : ((⇑φ)^[n] '' (K : Set X)) ⊆ (ifsSetOp F)^[n] (K : Set X) := by
      have hsub1 : (ifsSetOp {φ})^[n] (K : Set X) ⊆ (ifsSetOp F)^[n] (K : Set X) :=
        ifsSetOp_iterate_mono_family (Finset.singleton_subset_iff.mpr hφF) n (K : Set X)
      simpa only [ifsSetOp_iterate_singleton_map] using hsub1
    refine hsub ⟨x n, Or.inr ⟨n - N, ?_⟩, hx.iterate_apply_eq_zero n⟩
    dsimp only
    rw [Nat.sub_add_cancel hn]
  exact hx0 (mem_of_eventually_mem_of_tendsto htend (eventually_atTop.mpr ⟨N, hx0_mem⟩))

/-- **Corollary 3.3**: If `φ ∈ F` has a local repellor and `A` is a nonempty
compact set with `(A : Set X) = fixedPoints φ`, then `A` is not a strict attractor of `(X, F)`. -/
theorem not_isStrictAttractor_fixedPoints_of_hasLocalRepellor
    {F : Finset C(X, X)} {φ : C(X, X)} (hφF : φ ∈ F)
    {A : NonemptyCompacts X} (hfix : (A : Set X) = fixedPoints (⇑φ))
    (hrep : HasLocalRepellor (⇑φ)) :
    ¬ IsStrictAttractor F A := by
  obtain ⟨a, x, hx⟩ := hrep
  have haA : a ∈ A := by rw [← SetLike.mem_coe, hfix]; exact hx.1
  have hx0 : x 0 ∉ A := by rw [← SetLike.mem_coe, hfix]; exact hx.2.2.1
  exact not_isStrictAttractor_of_isLocalRepellor hφF haA hx hx0

omit [T2Space X] in
/-- **Theorem 3.5 (basin monotonicity)**: if `φ` is an attracting map, `W` is a nonempty finite
IFS with `ifsSetOp W univ ⊆ fixedPoints φ`, and `A = fixedPoints φ`, then
`pointwiseBasin W A ⊆ pointwiseBasin (insert φ W) A`. -/
theorem pointwiseBasin_subset_insert_of_isAttractingMap [DecidableEq C(X, X)]
    {W : Finset C(X, X)} (hW : W.Nonempty) {φ : C(X, X)}
    (hatt : IsAttractingMap (⇑φ))
    {A : NonemptyCompacts X} (hfix : (A : Set X) = fixedPoints (⇑φ))
    (hW_im : ifsSetOp W univ ⊆ (A : Set X)) :
    pointwiseBasin W A ⊆ pointwiseBasin (insert φ W) A := by
  intro x hx
  have hF : (insert φ W).Nonempty := Finset.insert_nonempty φ W
  rw [mem_pointwiseBasin_iff_of_nonempty hF]
  rw [mem_pointwiseBasin_iff_of_nonempty hW] at hx
  have hsub_all : ∀ n : ℕ,
      ((ifsPointOrbit hW x n : NonemptyCompacts X) : Set X) ⊆
        (ifsPointOrbit hF x n : Set X) ∧
      (ifsPointOrbit hF x n : Set X) ⊆
        ((A ⊔ ({(⇑φ)^[n] x} : NonemptyCompacts X) : NonemptyCompacts X) : Set X) := by
    intro n
    refine ⟨?_, ?_⟩
    · simp only [coe_ifsPointOrbit]
      exact ifsSetOp_iterate_mono_family (Finset.subset_insert φ W) n {x}
    · induction n with
      | zero => simp
      | succ n ih =>
        rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_insert]
        rintro y (⟨z, hz, rfl⟩ | hyW)
        · have hz' : z ∈ (A : Set X) ∨ z = (⇑φ)^[n] x := by
            have := ih (by rw [coe_ifsPointOrbit]; exact hz)
            simpa only [NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton,
              mem_union, mem_singleton_iff] using this
          rcases hz' with hzA | rfl
          · have hz_fix : z ∈ fixedPoints (⇑φ) := hfix ▸ hzA
            left
            change φ z ∈ (A : Set X)
            rwa [hz_fix.eq]
          · right
            change φ ((⇑φ)^[n] x) ∈ ({(⇑φ)^[n + 1] x} : Set X)
            rw [iterate_succ_apply']
            rfl
        · left
          exact hW_im (ifsSetOp_mono (subset_univ _) hyW)
  obtain ⟨g, hg_fix, hg_tend⟩ := hatt.2 x
  have hgA : ({g} : NonemptyCompacts X) ≤ A := by
    rw [← SetLike.coe_subset_coe, NonemptyCompacts.coe_singleton, singleton_subset_iff, hfix]
    exact hg_fix
  have hsup_tend : Tendsto (fun n ↦ A ⊔ ({(⇑φ)^[n] x} : NonemptyCompacts X)) atTop
      (𝓝 (A ⊔ ({g} : NonemptyCompacts X))) :=
    tendsto_sup_nonemptyCompacts tendsto_const_nhds
      (NonemptyCompacts.continuous_singleton.continuousAt.tendsto.comp hg_tend)
  rw [sup_of_le_left hgA] at hsup_tend
  exact tendsto_nonemptyCompacts_squeeze
    (fun n ↦ (hsub_all n).1) (fun n ↦ (hsub_all n).2) hx hsup_tend

omit [T2Space X] in
/-- **Theorem 3.5**: If `φ` is an attracting map on `X` and `A = fixedPoints φ` is a pointwise
attractor of `(X, W)` with `ifsSetOp W univ ⊆ fixedPoints φ`, then `A` is a pointwise attractor of
`(X, insert φ W)`. -/
theorem isPointwiseAttractor_insert_of_isAttractingMap [DecidableEq C(X, X)]
    {W : Finset C(X, X)} {φ : C(X, X)}
    (hatt : IsAttractingMap (⇑φ))
    {A : NonemptyCompacts X} (hA : IsPointwiseAttractor W A)
    (hfix : (A : Set X) = fixedPoints (⇑φ))
    (hW_im : ifsSetOp W univ ⊆ (A : Set X)) :
    IsPointwiseAttractor (insert φ W) A := by
  have hW : W.Nonempty := hA.nonempty
  have hsub := pointwiseBasin_subset_insert_of_isAttractingMap hW hatt hfix hW_im
  rw [isPointwiseAttractor_iff] at hA ⊢
  exact hA.trans (interior_mono hsub)

/-- **Corollary 3.6**: If `φ` is an ALR-map on `X` and `A = fixedPoints φ` is
a pointwise attractor of `(X, W)` with `ifsSetOp W univ ⊆ fixedPoints φ`, then `A` is a pointwise
attractor but NOT a strict attractor of `(X, insert φ W)`. -/
theorem isPointwiseAttractor_and_not_isStrictAttractor_insert_of_isALRMap [DecidableEq C(X, X)]
    {W : Finset C(X, X)} {φ : C(X, X)}
    (halr : IsALRMap (⇑φ))
    {A : NonemptyCompacts X} (hA : IsPointwiseAttractor W A)
    (hfix : (A : Set X) = fixedPoints (⇑φ))
    (hW_im : ifsSetOp W univ ⊆ (A : Set X)) :
    IsPointwiseAttractor (insert φ W) A ∧ ¬ IsStrictAttractor (insert φ W) A :=
  ⟨isPointwiseAttractor_insert_of_isAttractingMap halr.isAttractingMap hA hfix hW_im,
    not_isStrictAttractor_fixedPoints_of_hasLocalRepellor (Finset.mem_insert_self φ W)
      hfix halr.hasLocalRepellor⟩

end DynamicalBridge

/-! ### Section 4: Retract Union Lemma (Lemma 4.1) and Main Theorem (Theorem 4.2) -/

section RetractConstruction

variable {X : Type*} [TopologicalSpace X]

/-- A continuous retraction `r : C(X, X)` onto a nonempty subset `A ⊆ X`, i.e., `r x ∈ A` for
all `x` and `r x = x` for every `x ∈ A`. -/
def IsContinuousRetractionOnto (r : C(X, X)) (A : Set X) : Prop :=
  (∀ x : X, r x ∈ A) ∧ ∀ x ∈ A, r x = x

lemma isContinuousRetractionOnto_def (r : C(X, X)) (A : Set X) :
    IsContinuousRetractionOnto r A ↔ (∀ x : X, r x ∈ A) ∧ ∀ x ∈ A, r x = x :=
  Iff.rfl

@[simp, grind =]
lemma isContinuousRetractionOnto_iff {r : C(X, X)} {A : Set X} :
    IsContinuousRetractionOnto r A ↔ (∀ x : X, r x ∈ A) ∧ ∀ x ∈ A, r x = x :=
  Iff.rfl

theorem IsContinuousRetractionOnto.range_eq {r : C(X, X)} {A : Set X}
    (hr : IsContinuousRetractionOnto r A) : range r = A := by
  ext y
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hr.1 x, fun hy ↦ ⟨y, hr.2 y hy⟩⟩

/-- For a finite index set `s`, retract family `r : ι → C(X, X)`, and finite IFSs
`W : ι → Finset C(X, X)`, `retractUnionIFS r W` is `⋃ k ∈ s, {w ∘ r k | w ∈ W k}` as a
`Finset`. -/
def retractUnionIFS [DecidableEq C(X, X)] {ι : Type*} (s : Finset ι)
    (r : ι → C(X, X)) (W : ι → Finset C(X, X)) : Finset C(X, X) :=
  s.biUnion fun k ↦ (W k).image fun w ↦ w.comp (r k)

@[simp]
lemma mem_retractUnionIFS_iff [DecidableEq C(X, X)] {ι : Type*} {s : Finset ι}
    {r : ι → C(X, X)} {W : ι → Finset C(X, X)} {f : C(X, X)} :
    f ∈ retractUnionIFS s r W ↔ ∃ k ∈ s, ∃ w ∈ W k, w.comp (r k) = f := by
  simp [retractUnionIFS]

lemma retractUnionIFS_nonempty [DecidableEq C(X, X)] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {r : ι → C(X, X)} {W : ι → Finset C(X, X)}
    (hW : ∀ k ∈ s, (W k).Nonempty) :
    (retractUnionIFS s r W).Nonempty := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨w, hw⟩ := hW k hk
  exact ⟨w.comp (r k), mem_retractUnionIFS_iff.mpr ⟨k, hk, w, hw, rfl⟩⟩

theorem ifsSetOp_retractUnionIFS_univ_subset [DecidableEq C(X, X)] {ι : Type*} {s : Finset ι}
    {r : ι → C(X, X)} {W : ι → Finset C(X, X)} {A : ι → Set X}
    (hW_im : ∀ k ∈ s, ifsSetOp (W k) (A k) ⊆ A k)
    (hr_range : ∀ k ∈ s, ∀ x : X, r k x ∈ A k) :
    ifsSetOp (retractUnionIFS s r W) univ ⊆ ⋃ k ∈ s, A k := by
  intro y hy
  rw [mem_ifsSetOp_iff] at hy
  obtain ⟨f, hf, x, _, rfl⟩ := hy
  rw [mem_retractUnionIFS_iff] at hf
  obtain ⟨k, hk, w, hw, rfl⟩ := hf
  exact mem_biUnion hk (hW_im k hk (mem_ifsSetOp_iff.mpr ⟨w, hw, r k x, hr_range k hk x, rfl⟩))

private lemma ifsSetOp_iterate_retract_step [DecidableEq C(X, X)] {ι : Type*} {s : Finset ι}
    (r : ι → C(X, X)) (W : ι → Finset C(X, X)) (A : ι → Set X)
    (hr : ∀ k ∈ s, IsContinuousRetractionOnto (r k) (A k))
    (hW_im : ∀ k ∈ s, ifsSetOp (W k) (A k) ⊆ A k)
    {k : ι} (hk : k ∈ s) (x : X) (n : ℕ) :
    (ifsSetOp (W k))^[n + 1] {r k x} ⊆ (ifsSetOp (retractUnionIFS s r W))^[n + 1] {x} := by
  induction n with
  | zero =>
    rw [ifsSetOp_iterate_succ, ifsSetOp_iterate_zero, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero]
    rintro y hy
    rw [mem_ifsSetOp_iff] at hy
    obtain ⟨w, hw, z, hz, rfl⟩ := hy
    rw [mem_singleton_iff] at hz
    subst hz
    exact mem_ifsSetOp_iff.mpr
      ⟨w.comp (r k), mem_retractUnionIFS_iff.mpr ⟨k, hk, w, hw, rfl⟩, x, mem_singleton x, rfl⟩
  | succ n ih =>
    rw [ifsSetOp_iterate_succ (W k), ifsSetOp_iterate_succ (retractUnionIFS s r W)]
    rintro y hy
    rw [mem_ifsSetOp_iff] at hy
    obtain ⟨w, hw, z, hz, rfl⟩ := hy
    have hz_Ak : z ∈ A k := by
      have hsub : (ifsSetOp (W k))^[n + 1] {r k x} ⊆ A k :=
        ifsSetOp_iterate_subset_of_subset (hW_im k hk) (singleton_subset_iff.mpr ((hr k hk).1 x))
          (n + 1)
      exact hsub hz
    refine mem_ifsSetOp_iff.mpr
      ⟨w.comp (r k), mem_retractUnionIFS_iff.mpr ⟨k, hk, w, hw, rfl⟩, z, ih hz, ?_⟩
    simp [(hr k hk).2 z hz_Ak]

/-- **Lemma 4.1**: Suppose `A k` (`k ∈ s`, `s` finite nonempty) are nonempty
compact sets, each `r k` is a continuous retraction onto `A k`, and each `A k` is a pointwise
attractor of `W k`. Then `A_union = ⋃ k ∈ s, A k` is a pointwise attractor of
`F = retractUnionIFS s r W` with global pointwise basin `pointwiseBasin F A_union = univ` and
`ifsSetOp F univ ⊆ A_union`. -/
theorem isPointwiseAttractor_retractUnionIFS [T2Space X] [DecidableEq C(X, X)]
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (r : ι → C(X, X)) (W : ι → Finset C(X, X)) (A : ι → NonemptyCompacts X)
    (hr : ∀ k ∈ s, IsContinuousRetractionOnto (r k) (A k : Set X))
    (hW : ∀ k ∈ s, IsPointwiseAttractor (W k) (A k)) :
    let A_union : NonemptyCompacts X := s.sup' hs A
    let F := retractUnionIFS s r W
    pointwiseBasin F A_union = univ ∧ IsPointwiseAttractor F A_union ∧
      ifsSetOp F univ ⊆ (A_union : Set X) := by
  classical
  intro A_union F
  have hW_ne : ∀ k ∈ s, (W k).Nonempty := fun k hk ↦ (hW k hk).nonempty
  have hW_im : ∀ k ∈ s, ifsSetOp (W k) (A k : Set X) ⊆ (A k : Set X) :=
    fun k hk ↦ (hW k hk).ifsSetOp_eq.subset
  have hF_ne : F.Nonempty := retractUnionIFS_nonempty hs hW_ne
  have hF_im : ifsSetOp F univ ⊆ (A_union : Set X) := by
    have hA_coe : (A_union : Set X) = ⋃ k ∈ s, (A k : Set X) := coe_finset_sup' hs A
    rw [hA_coe]
    exact ifsSetOp_retractUnionIFS_univ_subset hW_im (fun k hk x ↦ (hr k hk).1 x)
  have hF_basin : pointwiseBasin F A_union = univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [mem_pointwiseBasin_iff_of_nonempty hF_ne, ← tendsto_add_atTop_iff_nat 1]
    have hsub1 : ∀ n : ℕ,
        ((s.sup' hs (fun k ↦ if hk : k ∈ s then
            ifsPointOrbit (hW_ne k hk) (r k x) (n + 1) else A_union) : NonemptyCompacts X) :
          Set X) ⊆ (ifsPointOrbit hF_ne x (n + 1) : Set X) := by
      intro n
      rw [coe_finset_sup']
      refine iUnion₂_subset fun k hk ↦ ?_
      split_ifs
      rw [coe_ifsPointOrbit, coe_ifsPointOrbit]
      exact ifsSetOp_iterate_retract_step r W (fun j ↦ (A j : Set X)) hr hW_im hk x n
    have hsub2 : ∀ n : ℕ, (ifsPointOrbit hF_ne x (n + 1) : Set X) ⊆ (A_union : Set X) := by
      intro n
      rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ]
      exact (ifsSetOp_mono (subset_univ _)).trans hF_im
    have hlim_left : Tendsto (fun n : ℕ ↦ s.sup' hs (fun k ↦
        if hk : k ∈ s then ifsPointOrbit (hW_ne k hk) (r k x) (n + 1) else A_union))
        atTop (𝓝 A_union) := by
      have hconv_k : ∀ k ∈ s,
          Tendsto (fun n : ℕ ↦
              if hk : k ∈ s then ifsPointOrbit (hW_ne k hk) (r k x) (n + 1) else A_union)
            atTop (𝓝 (A k)) := by
        intro k hk
        have heq_k : (fun n : ℕ ↦
            if hk : k ∈ s then ifsPointOrbit (hW_ne k hk) (r k x) (n + 1) else A_union) =
            fun n ↦ ifsPointOrbit (hW_ne k hk) (r k x) (n + 1) := by
          ext1 n
          split_ifs
          rfl
        rw [heq_k]
        have hx_in : r k x ∈ pointwiseBasin (W k) (A k) :=
          (hW k hk).subset_pointwiseBasin ((hr k hk).1 x)
        have hlim := (mem_pointwiseBasin_iff_of_nonempty (hW_ne k hk)).mp hx_in
        exact hlim.comp (tendsto_add_atTop_nat 1)
      have hsup := tendsto_finset_sup' hs hconv_k
      simpa only [A_union] using hsup
    exact tendsto_nonemptyCompacts_squeeze hsub1 hsub2 hlim_left tendsto_const_nhds
  exact ⟨hF_basin, isPointwiseAttractor_of_pointwiseBasin_eq_univ hF_basin, hF_im⟩

/-- **Theorem 4.2**: Let `φ : C(X, X)` be an ALR-map on a Hausdorff space
`X` such that `fixedPoints φ` is a finite union of nonempty compact sets `A k`, each of which is
a continuous retract of `X` and a pointwise attractor on `X`. Then there exists a finite IFS `F`
containing `φ` such that `fixedPoints φ` is a pointwise attractor of `(X, F)` with global
pointwise basin `Set.univ`, yet `fixedPoints φ` is not a strict attractor of `(X, F)`. -/
theorem exists_ifs_of_retract_union
    [T2Space X]
    (φ : C(X, X)) (halr : IsALRMap (⇑φ))
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (A : ι → NonemptyCompacts X)
    (hfix : (⋃ k ∈ s, (A k : Set X)) = fixedPoints (⇑φ))
    (hr : ∀ k ∈ s, ∃ r : C(X, X), IsContinuousRetractionOnto r (A k : Set X))
    (hW : ∀ k ∈ s, ∃ W : Finset C(X, X), IsPointwiseAttractor W (A k)) :
    ∃ F : Finset C(X, X), φ ∈ F ∧
      pointwiseBasin F (s.sup' hs A) = univ ∧
      IsPointwiseAttractor F (s.sup' hs A) ∧
      ¬ IsStrictAttractor F (s.sup' hs A) := by
  classical
  let r : ι → C(X, X) := fun k ↦
    if hk : k ∈ s then (hr k hk).choose else ContinuousMap.id X
  have hr_onto : ∀ k ∈ s, IsContinuousRetractionOnto (r k) (A k : Set X) := fun k hk ↦ by
    dsimp only [r]
    split_ifs
    exact (hr k hk).choose_spec
  let W : ι → Finset C(X, X) := fun k ↦
    if hk : k ∈ s then (hW k hk).choose else ∅
  have hW_att : ∀ k ∈ s, IsPointwiseAttractor (W k) (A k) := fun k hk ↦ by
    dsimp only [W]
    split_ifs
    exact (hW k hk).choose_spec
  let W_tot := retractUnionIFS s r W
  have hlem := isPointwiseAttractor_retractUnionIFS hs r W A hr_onto hW_att
  have hfix_union : ((s.sup' hs A : NonemptyCompacts X) : Set X) = fixedPoints (⇑φ) := by
    rw [coe_finset_sup' hs A, hfix]
  have hmain := isPointwiseAttractor_and_not_isStrictAttractor_insert_of_isALRMap
    halr hlem.2.1 hfix_union hlem.2.2
  have hbasin : pointwiseBasin (insert φ W_tot) (s.sup' hs A) = univ := by
    apply subset_antisymm (subset_univ _)
    rw [← hlem.1]
    exact pointwiseBasin_subset_insert_of_isAttractingMap
      (retractUnionIFS_nonempty hs fun k hk ↦ (hW_att k hk).nonempty)
      halr.isAttractingMap hfix_union hlem.2.2
  exact ⟨insert φ W_tot, Finset.mem_insert_self φ W_tot, hbasin, hmain.1, hmain.2⟩

/-- Helper lemma: every singleton `{c}` is a continuous retract via the constant map `c`. -/
lemma isContinuousRetractionOnto_const (c : X) :
    IsContinuousRetractionOnto (ContinuousMap.const X c) ({c} : Set X) :=
  ⟨fun _ ↦ mem_singleton c, fun _ hx ↦ (mem_singleton_iff.mp hx).symm⟩

lemma isPointwiseAttractor_singleton_const (c : X) :
    IsPointwiseAttractor ({ContinuousMap.const X c} : Finset C(X, X))
      ({c} : NonemptyCompacts X) := by
  apply isPointwiseAttractor_of_pointwiseBasin_eq_univ
  ext x
  simp only [mem_univ, iff_true]
  rw [mem_pointwiseBasin_iff_of_nonempty (Finset.singleton_nonempty _)]
  have hconst : ∀ n ≥ 1, ifsPointOrbit (Finset.singleton_nonempty (ContinuousMap.const X c)) x n =
      ({c} : NonemptyCompacts X) := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      ext y
      simp [ifsPointOrbit_singleton, iterate_succ_apply']
  exact tendsto_atTop_of_eventually_const hconst

end RetractConstruction

/-! ### Section 4 Examples: Circle (`Example 4.3`, `Remark 4.4`), Real Line (`Example 4.5`,
`Remark 4.6`), and `ℂ` / `S^2` (`Example 4.7`) -/

section GeometricExamples

private lemma circle_exp_union_arcs (α β : ℝ) :
    arcSet α β ∪ arcSet β (α + 2 * Real.pi) = univ := by
  ext z
  simp only [mem_union, mem_univ, iff_true]
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  let m : ℤ := ⌊(θ - α) / (2 * Real.pi)⌋
  have hm1 : 0 ≤ θ - α - (m : ℝ) * (2 * Real.pi) := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - α) / (2 * Real.pi)))
    linarith
  have hm2 : θ - α - (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - α) / (2 * Real.pi)))
    linarith
  have hθ' : Circle.exp (θ - m * (2 * Real.pi)) = Circle.exp θ := by
    rw [Circle.exp_eq_exp]
    exact ⟨-m, by push_cast; ring⟩
  rcases le_or_gt (θ - m * (2 * Real.pi)) β with hle | hgt
  · left; exact ⟨θ - m * (2 * Real.pi), ⟨by linarith, hle⟩, hθ'⟩
  · right; exact ⟨θ - m * (2 * Real.pi), ⟨hgt.le, by linarith⟩, hθ'⟩

private lemma arcSet_inter_endpoints {α β : ℝ} :
    arcSet α β ∩ arcSet β (α + 2 * Real.pi) ⊆ {Circle.exp α, Circle.exp β} := by
  rintro x ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, ht₂_eq⟩⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp ht₂_eq.symm
  have hk_gt : -2 < (k : ℝ) := by
    have : -(2 * Real.pi) ≤ t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
    have : -(2 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
      linarith [Real.two_pi_pos]
    exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
  have hk_lt : (k : ℝ) < 1 := by
    have : t₁ - t₂ ≤ 0 := by linarith [ht₁.2, ht₂.1]
    have : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      linarith [Real.two_pi_pos]
    exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
  have hk01 : k = 0 ∨ k = -1 := by
    have h1 : (-2 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rcases hk01 with rfl | rfl
  · right
    have ht_eq : t₁ = β := by
      have : t₁ = t₂ := by simpa using hk
      linarith [ht₁.2, ht₂.1]
    rw [ht_eq, mem_singleton_iff]
  · left
    have ht_eq : t₁ = α := by
      rw [Int.cast_neg, Int.cast_one] at hk
      linarith [ht₁.1, ht₂.2]
    rw [ht_eq]

/-- Continuous retraction of `Circle` onto a closed arc `arcSet α β` (`α < β`, `β - α < 2π`):
points in `arcSet α β` are fixed, and points in the complementary arc `arcSet β (α + 2π)` are
folded continuously across `[β, α + 2π]` back onto `[α, β]`. -/
noncomputable def circleArcRetraction (α β : ℝ) (hab : α < β) (h2pi : β - α < 2 * Real.pi) :
    C(Circle, Circle) :=
  let L := β - α
  let L1 := α + 2 * Real.pi - β
  have hL1_pos : 0 < L1 := by dsimp only [L1]; linarith
  let h1 : Icc β (α + 2 * Real.pi) ≃ₜ arcSet β (α + 2 * Real.pi) :=
    arcHomeomorphIcc β (α + 2 * Real.pi) (by linarith [hab, Real.two_pi_pos])
  let fold : Icc β (α + 2 * Real.pi) → Circle := fun u ↦
    Circle.exp (β - L / L1 * (u.1 - β))
  have hcont_fold : Continuous fold :=
    Circle.exp.continuous.comp
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.sub continuous_const)))
  have hagree : ∀ z (hz0 : z ∈ arcSet α β) (hz1 : z ∈ arcSet β (α + 2 * Real.pi)),
      z = fold (h1.symm ⟨z, hz1⟩) := by
    intro z hz0 hz1
    have hend := arcSet_inter_endpoints ⟨hz0, hz1⟩
    rcases hend with rfl | rfl
    · have h1_end : h1 ⟨α + 2 * Real.pi, by linarith, le_rfl⟩ = ⟨Circle.exp α, hz1⟩ := by
        apply Subtype.ext
        change Circle.exp (α + 2 * Real.pi) = Circle.exp α
        exact Circle.exp_add_two_pi α
      have hsymm : h1.symm ⟨Circle.exp α, hz1⟩ = ⟨α + 2 * Real.pi, by linarith, le_rfl⟩ :=
        h1.symm_apply_eq.mpr h1_end.symm
      rw [hsymm]
      dsimp only [fold, L, L1]
      have hval : β - (β - α) / (α + 2 * Real.pi - β) * (α + 2 * Real.pi - β) = α := by
        rw [div_mul_cancel₀ _ hL1_pos.ne']; ring
      rw [hval]
    · have h1_end : h1 ⟨β, le_rfl, by linarith [Real.two_pi_pos]⟩ = ⟨Circle.exp β, hz1⟩ := rfl
      have hsymm : h1.symm ⟨Circle.exp β, hz1⟩ = ⟨β, le_rfl, by linarith [Real.two_pi_pos]⟩ :=
        h1.symm_apply_eq.mpr h1_end.symm
      rw [hsymm]
      dsimp only [fold]
      simp
  let X_fam : Fin 2 → Set Circle := ![arcSet α β, arcSet β (α + 2 * Real.pi)]
  have hcov : (⋃ i, X_fam i) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    have hz : z ∈ arcSet α β ∪ arcSet β (α + 2 * Real.pi) := by
      rw [circle_exp_union_arcs]; exact mem_univ z
    rcases hz with hz | hz
    · exact ⟨0, hz⟩
    · exact ⟨1, hz⟩
  let φ_raw : Circle → Circle :=
    let := Classical.propDecidable
    fun z ↦ if z ∈ arcSet α β then z
      else if hz1 : z ∈ arcSet β (α + 2 * Real.pi) then fold (h1.symm ⟨z, hz1⟩) else z
  have hφ_eq0 : ∀ z ∈ arcSet α β, φ_raw z = z := fun z hz ↦ by
    classical
    dsimp only [φ_raw]
    split_ifs
    rfl
  have hφ_eq1 : ∀ z (hz1 : z ∈ arcSet β (α + 2 * Real.pi)),
      φ_raw z = fold (h1.symm ⟨z, hz1⟩) := fun z hz1 ↦ by
    classical
    dsimp only [φ_raw]
    split_ifs with h0
    · exact hagree z h0 hz1
    · rfl
  { toFun := φ_raw
    continuous_toFun := by
      have hcl : ∀ i : Fin 2, IsClosed (X_fam i) := fun i ↦ by
        fin_cases i <;> exact (isCompact_Icc.image Circle.exp.continuous).isClosed
      refine (locallyFinite_of_finite X_fam).continuous hcov hcl fun i ↦ ?_
      fin_cases i
      · exact continuousOn_id.congr fun z hz ↦ hφ_eq0 z hz
      · rw [continuousOn_iff_continuous_domRestrict]
        have heq : (X_fam 1).domRestrict φ_raw = fun z : X_fam 1 ↦ fold (h1.symm z) := by
          ext1 z
          exact hφ_eq1 z.1 z.2
        change Continuous ((X_fam 1).domRestrict φ_raw)
        rw [heq]
        exact hcont_fold.comp h1.symm.continuous }

lemma isContinuousRetractionOnto_circleArcRetraction (α β : ℝ) (hab : α < β)
    (h2pi : β - α < 2 * Real.pi) :
    IsContinuousRetractionOnto (circleArcRetraction α β hab h2pi) (arcSet α β) := by
  classical
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have hz_cov : z ∈ arcSet α β ∪ arcSet β (α + 2 * Real.pi) := by
      rw [circle_exp_union_arcs]; exact mem_univ z
    change (if z ∈ arcSet α β then z
      else if hz1 : z ∈ arcSet β (α + 2 * Real.pi) then
        Circle.exp (β - (β - α) / (α + 2 * Real.pi - β) *
          (((arcHomeomorphIcc β (α + 2 * Real.pi)
            (by linarith [hab, Real.two_pi_pos])).symm ⟨z, hz1⟩).1 - β))
      else z) ∈ arcSet α β
    split_ifs with h0 h1
    · exact h0
    · set u := (arcHomeomorphIcc β (α + 2 * Real.pi)
        (by linarith [hab, Real.two_pi_pos])).symm ⟨z, h1⟩
      have hL1 : 0 < α + 2 * Real.pi - β := by linarith
      have hu1 : u.1 - β ≤ α + 2 * Real.pi - β := by linarith [u.2.2]
      have hdiv : (u.1 - β) / (α + 2 * Real.pi - β) ≤ 1 := (div_le_one hL1).mpr hu1
      have hnn : 0 ≤ (β - α) / (α + 2 * Real.pi - β) * (u.1 - β) :=
        mul_nonneg (div_nonneg (by linarith) hL1.le) (by linarith [u.2.1])
      have hmul : (β - α) / (α + 2 * Real.pi - β) * (u.1 - β) ≤ β - α := by
        calc (β - α) / (α + 2 * Real.pi - β) * (u.1 - β)
            = (β - α) * ((u.1 - β) / (α + 2 * Real.pi - β)) := by ring
          _ ≤ (β - α) * 1 := mul_le_mul_of_nonneg_left hdiv (by linarith)
          _ = β - α := mul_one _
      refine ⟨β - (β - α) / (α + 2 * Real.pi - β) * (u.1 - β), ⟨by linarith, by linarith⟩, rfl⟩
    · exact False.elim (hz_cov.elim h0 h1)
  · change (if z ∈ arcSet α β then z else _) = z
    split_ifs
    rfl

lemma isPointwiseAttractor_Icc (a b : ℝ) (hab : a < b) :
    let A : NonemptyCompacts (Icc a b) :=
      ⟨⟨univ, isCompact_univ⟩, ⟨⟨a, left_mem_Icc.mpr hab.le⟩, mem_univ _⟩⟩
    ∃ W : Finset C(Icc a b, Icc a b), IsStrictAttractor W A ∧ strictBasin W A = univ := by
  classical
  intro A
  let f₀ : C(Icc a b, Icc a b) :=
    ⟨fun x ↦ ⟨(x.1 + a) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩,
      ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _⟩
  let f₁ : C(Icc a b, Icc a b) :=
    ⟨fun x ↦ ⟨(x.1 + b) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩,
      ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _⟩
  let W : Finset C(Icc a b, Icc a b) := {f₀, f₁}
  have hW_ne : W.Nonempty := Finset.insert_nonempty _ _
  have hcontr : ∀ f ∈ W, ∃ r : NNReal, ContractingWith r f := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨(1 / 2 : NNReal), ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩
      change |(x.1 + a) / 2 - (y.1 + a) / 2| ≤ ((1 / 2 : NNReal) : ℝ) * |x.1 - y.1|
      rw [show (x.1 + a) / 2 - (y.1 + a) / 2 = (x.1 - y.1) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      linarith
    · refine ⟨(1 / 2 : NNReal), ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩
      change |(x.1 + b) / 2 - (y.1 + b) / 2| ≤ ((1 / 2 : NNReal) : ℝ) * |x.1 - y.1|
      rw [show (x.1 + b) / 2 - (y.1 + b) / 2 = (x.1 - y.1) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      linarith
  have hinv : ifsSetOp W (A : Set (Icc a b)) = (A : Set (Icc a b)) := by
    ext x
    constructor
    · intro _; exact mem_univ x
    · intro _
      rw [mem_ifsSetOp_iff]
      rcases le_or_gt x.1 ((a + b) / 2) with hle | hgt
      · refine ⟨f₀, Finset.mem_insert_self _ _, ⟨2 * x.1 - a, ⟨by linarith [x.2.1], by linarith⟩⟩,
          mem_univ _, Subtype.ext ?_⟩
        change (2 * x.1 - a + a) / 2 = x.1; ring
      · refine ⟨f₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          ⟨2 * x.1 - b, ⟨by linarith, by linarith [x.2.2]⟩⟩, mem_univ _, Subtype.ext ?_⟩
        change (2 * x.1 - b + b) / 2 = x.1; ring
  have h := isStrictAttractor_of_contracting_of_ifsSetOp_eq hW_ne hcontr hinv
  exact ⟨W, h.1, h.2.1⟩

lemma isPointwiseAttractor_arcSet (α β : ℝ) (hab : α < β) (h2pi : β - α < 2 * Real.pi) :
    let A : NonemptyCompacts Circle :=
      ⟨⟨arcSet α β, isCompact_Icc.image Circle.exp.continuous⟩,
        ⟨Circle.exp α, α, left_mem_Icc.mpr hab.le, rfl⟩⟩
    ∃ W : Finset C(Circle, Circle), IsPointwiseAttractor W A := by
  intro A
  obtain ⟨W₀, hW₀, _⟩ := isPointwiseAttractor_Icc α β hab
  let h := arcHomeomorphIcc α β h2pi
  let r := circleArcRetraction α β hab h2pi
  have hr : IsContinuousRetractionOnto r (arcSet α β) :=
    isContinuousRetractionOnto_circleArcRetraction α β hab h2pi
  let e_sub : Icc α β ≃ₜ arcSet α β := h
  have hI_comp : IsCompact (arcSet α β) := isCompact_Icc.image Circle.exp.continuous
  let : CompactSpace (arcSet α β) := isCompact_iff_compactSpace.mp hI_comp
  let A_icc : NonemptyCompacts (Icc α β) :=
    ⟨⟨univ, isCompact_univ⟩, ⟨⟨α, left_mem_Icc.mpr hab.le⟩, mem_univ _⟩⟩
  have hA_conj : A_icc.map e_sub e_sub.continuous =
      (⟨⟨univ, isCompact_univ⟩, ⟨⟨Circle.exp α, α, left_mem_Icc.mpr hab.le, rfl⟩,
        mem_univ _⟩⟩ : NonemptyCompacts (arcSet α β)) := by
    ext z
    simp only [NonemptyCompacts.coe_map]
    change z ∈ e_sub '' univ ↔ z ∈ univ
    rw [Set.image_univ, e_sub.surjective.range_eq]
  let W_arc := ifsConj e_sub W₀
  have hW_arc : IsStrictAttractor W_arc (A_icc.map e_sub e_sub.continuous) :=
    (isStrictAttractor_ifsConj_iff e_sub).mpr hW₀
  classical
  let ι_incl : C(arcSet α β, Circle) := ⟨Subtype.val, continuous_subtype_val⟩
  let r_to_arc : C(Circle, arcSet α β) :=
    ⟨fun z ↦ ⟨r z, hr.1 z⟩, r.continuous.subtype_mk _⟩
  let W : Finset C(Circle, Circle) :=
    W_arc.image fun w ↦ (ι_incl.comp w).comp r_to_arc
  refine ⟨W, ?_⟩
  apply isPointwiseAttractor_of_pointwiseBasin_eq_univ
  ext z
  simp only [mem_univ, iff_true]
  have hW_ne : W.Nonempty := by
    obtain ⟨w, hw⟩ := hW_arc.nonempty
    exact ⟨_, Finset.mem_image_of_mem _ hw⟩
  rw [mem_pointwiseBasin_iff_of_nonempty hW_ne, ← tendsto_add_atTop_iff_nat 1]
  have hW_arc_ne : W_arc.Nonempty := hW_arc.nonempty
  have hconv_arc : Tendsto (fun n : ℕ ↦ ifsPointOrbit hW_arc_ne (r_to_arc z) (n + 1))
      atTop (𝓝 (A_icc.map e_sub e_sub.continuous)) := by
    have hmem_basin : r_to_arc z ∈ pointwiseBasin W_arc (A_icc.map e_sub e_sub.continuous) := by
      rw [pointwiseBasin_ifsConj]
      have hz_mem : e_sub.symm (r_to_arc z) ∈ pointwiseBasin W₀ A_icc := by
        rw [mem_pointwiseBasin_iff_of_nonempty hW₀.nonempty]
        rw [isStrictAttractor_def] at hW₀
        rcases hW₀ with ⟨hW₀', U, hU, hAU, hconvU⟩
        have hconv_pt := hconvU ({e_sub.symm (r_to_arc z)}) (fun y _ ↦ hAU (mem_univ y))
        refine hconv_pt.congr fun n ↦ NonemptyCompacts.ext ?_
        rw [coe_ifsOp_iterate, coe_ifsPointOrbit]
        rfl
      exact ⟨e_sub.symm (r_to_arc z), hz_mem, by simp⟩
    exact ((mem_pointwiseBasin_iff_of_nonempty hW_arc_ne).mp hmem_basin).comp
      (tendsto_add_atTop_nat 1)
  have hmap_conv : Tendsto (fun n : ℕ ↦
      (ifsPointOrbit hW_arc_ne (r_to_arc z) (n + 1)).map ι_incl ι_incl.continuous)
      atTop (𝓝 ((A_icc.map e_sub e_sub.continuous).map ι_incl ι_incl.continuous)) :=
    (ι_incl.continuous.nonemptyCompacts_map.tendsto _).comp hconv_arc
  have hA_eq : (A_icc.map e_sub e_sub.continuous).map ι_incl ι_incl.continuous = A := by
    rw [hA_conj]
    ext y
    simp only [NonemptyCompacts.coe_map]
    change y ∈ Subtype.val '' (univ : Set (arcSet α β)) ↔ y ∈ arcSet α β
    simp
  have horb_eq : ∀ n : ℕ,
      (ifsPointOrbit hW_ne z (n + 1) : Set Circle) =
        ((ifsPointOrbit hW_arc_ne (r_to_arc z) (n + 1)).map
          ι_incl ι_incl.continuous : Set Circle) := by
    intro n
    induction n with
    | zero =>
      ext y
      simp only [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero,
        NonemptyCompacts.coe_map, mem_image]
      rw [mem_ifsSetOp_iff]
      constructor
      · rintro ⟨f, hf, x', hx', rfl⟩
        rw [mem_singleton_iff] at hx'
        rw [Finset.mem_image] at hf
        obtain ⟨w, hw, rfl⟩ := hf
        rw [hx']
        refine ⟨w (r_to_arc z), mem_ifsSetOp_iff.mpr ⟨w, hw, r_to_arc z, mem_singleton _, rfl⟩,
          rfl⟩
      · rintro ⟨a, ha, rfl⟩
        rw [mem_ifsSetOp_iff] at ha
        obtain ⟨w, hw, b, hb, rfl⟩ := ha
        rw [mem_singleton_iff] at hb
        rw [hb]
        refine ⟨(ι_incl.comp w).comp r_to_arc, Finset.mem_image_of_mem _ hw, z, mem_singleton _,
          rfl⟩
    | succ n ih =>
      ext y
      simp only [coe_ifsPointOrbit, ifsSetOp_iterate_succ, NonemptyCompacts.coe_map,
        mem_image] at ih ⊢
      rw [mem_ifsSetOp_iff]
      constructor
      · rintro ⟨f, hf, x', hx', rfl⟩
        rw [Finset.mem_image] at hf
        obtain ⟨w, hw, rfl⟩ := hf
        rw [ih] at hx'
        obtain ⟨a, ha, rfl⟩ := hx'
        have hr_eq : r_to_arc (ι_incl a) = a := Subtype.ext (hr.2 a.1 a.2)
        refine ⟨w a, mem_ifsSetOp_iff.mpr ⟨w, hw, a, ha, rfl⟩, ?_⟩
        dsimp only [ContinuousMap.comp_apply]
        rw [hr_eq]
      · rintro ⟨a, ha, rfl⟩
        rw [mem_ifsSetOp_iff] at ha
        obtain ⟨w, hw, b, hb, rfl⟩ := ha
        have hb_mem : ι_incl b ∈ ifsSetOp W ((ifsSetOp W)^[n] {z}) := by
          rw [ih]
          exact ⟨b, hb, rfl⟩
        have hr_eq : r_to_arc (ι_incl b) = b := Subtype.ext (hr.2 b.1 b.2)
        refine ⟨_, Finset.mem_image_of_mem _ hw, ι_incl b, hb_mem, ?_⟩
        dsimp only [ContinuousMap.comp_apply]
        rw [hr_eq]
  rw [hA_eq] at hmap_conv
  refine hmap_conv.congr fun n ↦ ?_
  exact (NonemptyCompacts.ext (horb_eq n)).symm

/-- **Example 4.3**: Given a nonempty finite union `A` of disjoint closed arcs
and singletons on `Circle`, specified by `m ≥ 1` sorted angles `α 0 ≤ β 0 < α 1 ≤ β 1 < ...`
with `β (m - 1) < α 0 + 2π` (so the complementary open arcs are nonempty), there exists a finite
IFS `F : Finset C(Circle, Circle)` for which `A` is a pointwise attractor with global pointwise
basin `Set.univ`, yet `A` is not a strict attractor. -/
theorem exists_ifs_circle_arc_singleton_union
    {m : ℕ} (hm : 1 ≤ m) (α β : Fin m → ℝ)
    (hle : ∀ k : Fin m, α k ≤ β k)
    (hlt : ∀ k : Fin m, (hk : k.1 + 1 < m) → β k < α ⟨k.1 + 1, hk⟩)
    (hwrap : β ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < α ⟨0, hm⟩ + 2 * Real.pi) :
    let A_set : Set Circle := ⋃ k : Fin m, arcSet (α k) (β k)
    have hA_comp : IsCompact A_set :=
      isCompact_iUnion fun _ ↦ isCompact_Icc.image Circle.exp.continuous
    have hA_ne : A_set.Nonempty :=
      ⟨Circle.exp (α ⟨0, hm⟩), mem_iUnion.mpr ⟨⟨0, hm⟩, α ⟨0, hm⟩, left_mem_Icc.mpr (hle _), rfl⟩⟩
    let A : NonemptyCompacts Circle := ⟨⟨A_set, hA_comp⟩, hA_ne⟩
    ∃ F : Finset C(Circle, Circle),
      pointwiseBasin F A = univ ∧ IsPointwiseAttractor F A ∧ ¬ IsStrictAttractor F A := by
  classical
  intro A_set hA_comp hA_ne A
  by_cases hm1 : m = 1
  · subst hm1
    rcases eq_or_lt_of_le (hle 0) with heq | hlt0
    · -- Single point `A = {Circle.exp (α 0)}`
      let φ : C(Circle, Circle) := ⟨circleFullALR (α 0), (isALRMap_circleFullALR (α 0)).continuous⟩
      have hA_eq : A = ({Circle.exp (α 0)} : NonemptyCompacts Circle) := by
        ext z
        change z ∈ (⋃ k : Fin 1, arcSet (α k) (β k)) ↔ z = Circle.exp (α 0)
        simp only [mem_iUnion, mem_arcSet_iff, mem_Icc, Fin.exists_fin_one, heq]
        constructor
        · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
          rw [le_antisymm h2 h1]
        · rintro rfl
          exact ⟨β 0, ⟨le_rfl, le_rfl⟩, rfl⟩
      have hbasin_sing : pointwiseBasin {φ} A = univ := by
        ext z
        simp only [mem_univ, iff_true,
          mem_pointwiseBasin_iff_of_nonempty (Finset.singleton_nonempty _)]
        have horb_eq : ifsPointOrbit (Finset.singleton_nonempty φ) z =
            fun n ↦ ({(⇑φ)^[n] z} : NonemptyCompacts Circle) := by
          ext1 n
          exact ifsPointOrbit_singleton φ z n
        rw [hA_eq, horb_eq]
        obtain ⟨g, hg, hlim⟩ := (isALRMap_circleFullALR (α 0)).isAttractingMap.2 z
        have hg' : g = Circle.exp (α 0) := by
          have : g ∈ fixedPoints (circleFullALR (α 0)) := hg
          rwa [fixedPoints_circleFullALR, mem_singleton_iff] at this
        rw [hg'] at hlim
        exact NonemptyCompacts.continuous_singleton.continuousAt.tendsto.comp hlim
      refine ⟨{φ}, hbasin_sing, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin_sing, ?_⟩
      · rw [hA_eq]
        have hfix : (({Circle.exp (α 0)} : NonemptyCompacts Circle) : Set Circle) =
            fixedPoints (⇑φ) := by
          rw [NonemptyCompacts.coe_singleton]
          exact (fixedPoints_circleFullALR (α 0)).symm
        exact not_isStrictAttractor_fixedPoints_of_hasLocalRepellor (Finset.mem_singleton_self φ)
          hfix (isALRMap_circleFullALR (α 0)).hasLocalRepellor
    · -- Single closed arc `arcSet (α 0) (β 0)` with `α 0 < β 0` and `β 0 - α 0 < 2π`
      have h2pi_c : (α 0 + 2 * Real.pi) - β 0 < 2 * Real.pi := by linarith
      have hwrap0 : β 0 < α 0 + 2 * Real.pi := hwrap
      have h2pi_a : β 0 - α 0 < 2 * Real.pi := by linarith
      let X_fam : Fin 2 → Set Circle := ![arcSet (α 0) (β 0), arcSet (β 0) (α 0 + 2 * Real.pi)]
      let φ_fam : ∀ i : Fin 2, X_fam i → X_fam i := fun
        | 0 => id
        | 1 => arcQuadALR (β 0) (α 0 + 2 * Real.pi) hwrap0 h2pi_c
      have hcov : (⋃ i, X_fam i) = univ := by
        ext z
        simp only [mem_iUnion, mem_univ, iff_true]
        have hz : z ∈ arcSet (α 0) (β 0) ∪ arcSet (β 0) (α 0 + 2 * Real.pi) := by
          rw [circle_exp_union_arcs]; exact mem_univ z
        rcases hz with hz | hz
        · exact ⟨0, hz⟩
        · exact ⟨1, hz⟩
      let e : (⋃ i, X_fam i) ≃ₜ Circle :=
        (Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Circle)
      have hcl : ∀ i : Fin 2, IsClosed (((↑) : ⋃ k, X_fam k → Circle) ⁻¹' X_fam i) := fun i ↦ by
        fin_cases i <;> exact (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
          continuous_subtype_val
      have hatt : ∀ i : Fin 2, IsAttractingMap (φ_fam i) := fun i ↦ by
        fin_cases i
        · exact isAttractingMap_id
        · exact (isALRMap_arcQuadALR (β 0) (α 0 + 2 * Real.pi) hwrap0 h2pi_c).isAttractingMap
      have hinter : ∀ i j : Fin 2, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
          (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
            (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j) := by
        intro i j hij x hi hj
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · refine ⟨rfl, ?_⟩
          change (⟨x, hj⟩ : arcSet (β 0) (α 0 + 2 * Real.pi)) ∈
            fixedPoints (arcQuadALR (β 0) (α 0 + 2 * Real.pi) _ _)
          rw [fixedPoints_arcQuadALR]
          rcases arcSet_inter_endpoints ⟨hi, hj⟩ with h_eq | h_eq
          · right; apply Subtype.ext; exact h_eq.trans (Circle.exp_add_two_pi (α 0)).symm
          · left; exact Subtype.ext h_eq
        · refine ⟨?_, rfl⟩
          change (⟨x, hi⟩ : arcSet (β 0) (α 0 + 2 * Real.pi)) ∈
            fixedPoints (arcQuadALR (β 0) (α 0 + 2 * Real.pi) _ _)
          rw [fixedPoints_arcQuadALR]
          rcases arcSet_inter_endpoints ⟨hj, hi⟩ with h_eq | h_eq
          · right; apply Subtype.ext; exact h_eq.trans (Circle.exp_add_two_pi (α 0)).symm
          · left; exact Subtype.ext h_eq
        · exact False.elim (hij rfl)
      have halr_raw := isALRMap_gluedMap_of_finite_isClosed X_fam φ_fam hcl hatt hinter (i₀ := 1)
        (isALRMap_arcQuadALR (β 0) (α 0 + 2 * Real.pi) hwrap0 h2pi_c).hasLocalRepellor
      have halr := (isALRMap_conj_iff e).mpr halr_raw
      let φ : C(Circle, Circle) := ⟨e ∘ gluedMap X_fam φ_fam ∘ e.symm, halr.continuous⟩
      have hfix_φ : fixedPoints (⇑φ) = arcSet (α 0) (β 0) := by
        change fixedPoints (e ∘ gluedMap X_fam φ_fam ∘ e.symm) = arcSet (α 0) (β 0)
        rw [fixedPoints_conj, gluedMap_fixedPoints X_fam φ_fam hinter]
        ext z
        simp only [mem_image, mem_iUnion, mem_ofPred_eq, Subtype.exists]
        constructor
        · rintro ⟨w, hw, ⟨i, hi, hfix_i⟩, rfl⟩
          have he_w : e ⟨w, mem_iUnion.mpr hw⟩ = w := rfl
          rw [he_w]
          fin_cases i
          · exact hi
          · change (⟨w, hi⟩ : arcSet (β 0) (α 0 + 2 * Real.pi)) ∈
              fixedPoints (arcQuadALR (β 0) (α 0 + 2 * Real.pi) _ _) at hfix_i
            rw [fixedPoints_arcQuadALR] at hfix_i
            rcases hfix_i with h_eq | h_eq
            · have hw_eq : w = Circle.exp (β 0) := congrArg Subtype.val h_eq
              rw [hw_eq]
              exact ⟨β 0, right_mem_Icc.mpr hlt0.le, rfl⟩
            · have hw_eq : w = Circle.exp (α 0 + 2 * Real.pi) := congrArg Subtype.val h_eq
              rw [hw_eq, Circle.exp_add_two_pi]
              exact ⟨α 0, left_mem_Icc.mpr hlt0.le, rfl⟩
        · intro hz
          have hzm : z ∈ ⋃ i, X_fam i := by rw [hcov]; exact mem_univ z
          exact ⟨z, mem_iUnion.mp hzm, ⟨0, hz, rfl⟩, rfl⟩
      have hA_eq : A = (⟨⟨arcSet (α 0) (β 0), isCompact_Icc.image Circle.exp.continuous⟩,
          ⟨Circle.exp (α 0), α 0, left_mem_Icc.mpr hlt0.le, rfl⟩⟩ :
            NonemptyCompacts Circle) := by
        ext z
        change z ∈ (⋃ k : Fin 1, arcSet (α k) (β k)) ↔ z ∈ arcSet (α 0) (β 0)
        simp only [mem_iUnion, Fin.exists_fin_one]
      obtain ⟨F, _, hbasin, hpt, hnot⟩ := exists_ifs_of_retract_union φ halr
        (s := ({0} : Finset (Fin 1))) (Finset.singleton_nonempty 0) (fun _ ↦ A)
        (by
          rw [hfix_φ]
          ext z
          simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
          change z ∈ (⋃ k : Fin 1, arcSet (α k) (β k)) ↔ z ∈ arcSet (α 0) (β 0)
          simp only [mem_iUnion, Fin.exists_fin_one])
        (fun _ _ ↦ ⟨circleArcRetraction (α 0) (β 0) hlt0 h2pi_a, by
          rw [hA_eq]; exact isContinuousRetractionOnto_circleArcRetraction (α 0) (β 0) hlt0 h2pi_a⟩)
        (fun _ _ ↦ by rw [hA_eq]; exact isPointwiseAttractor_arcSet (α 0) (β 0) hlt0 h2pi_a)
      have hsup : ({0} : Finset (Fin 1)).sup' (Finset.singleton_nonempty 0) (fun _ ↦ A) = A := by
        simp
      rw [hsup] at hbasin hpt hnot
      exact ⟨F, hbasin, hpt, hnot⟩
  · -- General case `m ≥ 2`
    have hm2 : 2 ≤ m := by omega
    let nextα : Fin m → ℝ := fun k ↦
      if hk : k.1 + 1 < m then α ⟨k.1 + 1, hk⟩ else α ⟨0, hm⟩ + 2 * Real.pi
    have hgap : ∀ k : Fin m, β k < nextα k := fun k ↦ by
      dsimp only [nextα]
      split_ifs with hk
      · exact hlt k hk
      · have hk_eq : k = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
          apply Fin.ext; exact Nat.eq_sub_of_add_eq (Nat.le_antisymm k.2 (Nat.not_lt.mp hk))
        rw [hk_eq]; exact hwrap
    have hgap_2pi : ∀ k : Fin m, nextα k - β k < 2 * Real.pi := fun k ↦ by
      have h_le : α ⟨0, hm⟩ ≤ β k := by
        have h_mono : ∀ j : ℕ, (hj : j < m) → α ⟨0, hm⟩ ≤ α ⟨j, hj⟩ := fun j hj ↦ by
          induction j with
          | zero => exact le_rfl
          | succ j ih =>
            have hj' : j < m := Nat.lt_of_succ_lt hj
            exact (ih hj').trans ((hle ⟨j, hj'⟩).trans (hlt ⟨j, hj'⟩ hj).le)
        exact (h_mono k.1 k.2).trans (hle k)
      dsimp only [nextα]
      split_ifs with hk
      · have h_upper : α ⟨k.1 + 1, hk⟩ ≤ β ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
          have h_mono : ∀ j : ℕ, (hj : j < m) → k.1 + 1 ≤ j →
              α ⟨k.1 + 1, hk⟩ ≤ β ⟨j, hj⟩ := fun j hj hkj ↦ by
            induction j with
            | zero => omega
            | succ j ih =>
              rcases eq_or_lt_of_le hkj with heq | hltj
              · have : (⟨k.1 + 1, hk⟩ : Fin m) = ⟨j + 1, hj⟩ := by ext; exact heq
                rw [this]; exact hle _
              · have hj' : j < m := Nat.lt_of_succ_lt hj
                have h_le_j : k.1 + 1 ≤ j := Nat.le_of_lt_succ hltj
                exact (ih hj' h_le_j).trans ((hlt ⟨j, hj'⟩ hj).le.trans (hle ⟨j + 1, hj⟩))
          exact h_mono (m - 1) (Nat.sub_lt hm zero_lt_one) (Nat.le_pred_of_lt hk)
        linarith [hwrap]
      · have hk_eq : k = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
          apply Fin.ext; exact Nat.eq_sub_of_add_eq (Nat.le_antisymm k.2 (Nat.not_lt.mp hk))
        have hk0 : α ⟨0, hm⟩ < β k := by
          have h01 : α ⟨0, hm⟩ ≤ β ⟨0, hm⟩ := hle ⟨0, hm⟩
          have h12 : β ⟨0, hm⟩ < α ⟨1, hm2⟩ := hlt ⟨0, hm⟩ hm2
          have h_mono : ∀ j : ℕ, (hj : j < m) → 1 ≤ j → α ⟨1, hm2⟩ ≤ β ⟨j, hj⟩ := fun j hj h1j ↦ by
            induction j with
            | zero => omega
            | succ j ih =>
              rcases eq_or_lt_of_le h1j with heq | hltj
              · have : (⟨1, hm2⟩ : Fin m) = ⟨j + 1, hj⟩ := by ext; exact heq
                rw [this]; exact hle _
              · have hj' : j < m := Nat.lt_of_succ_lt hj
                have h_le_j : 1 ≤ j := Nat.le_of_lt_succ hltj
                exact (ih hj' h_le_j).trans ((hlt ⟨j, hj'⟩ hj).le.trans (hle ⟨j + 1, hj⟩))
          have h_last := h_mono (m - 1) (Nat.sub_lt hm zero_lt_one) (by omega)
          rw [hk_eq]
          linarith
        linarith
    let X_fam : Fin m ⊕ Fin m → Set Circle := Sum.elim
      (fun k ↦ arcSet (α k) (β k))
      (fun k ↦ arcSet (β k) (nextα k))
    let φ_fam : ∀ i : Fin m ⊕ Fin m, X_fam i → X_fam i := fun
      | Sum.inl _ => id
      | Sum.inr k => arcQuadALR (β k) (nextα k) (hgap k) (hgap_2pi k)
    have hcov : (⋃ i, X_fam i) = univ := by
      ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      let a0 := α ⟨0, hm⟩
      let q : ℤ := ⌊(θ - a0) / (2 * Real.pi)⌋
      let θ' := θ - (q : ℝ) * (2 * Real.pi)
      have hθ'1 : a0 ≤ θ' := by
        have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - a0) / (2 * Real.pi)))
        dsimp only [θ', a0]; linarith
      have hθ'2 : θ' < a0 + 2 * Real.pi := by
        have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - a0) / (2 * Real.pi)))
        dsimp only [θ', a0]; linarith
      have hexp : Circle.exp θ' = Circle.exp θ := by
        rw [Circle.exp_eq_exp]
        exact ⟨-q, by dsimp only [θ']; push_cast; ring⟩
      have h_cover_Icc : ∃ i : Fin m ⊕ Fin m, θ' ∈ Sum.elim
          (fun k ↦ Icc (α k) (β k)) (fun k ↦ Icc (β k) (nextα k)) i := by
        have hstep : ∀ j : ℕ, (hj : j < m) → θ' ≤ nextα ⟨j, hj⟩ →
            ∃ k : Fin m, θ' ∈ Icc (α k) (β k) ∨ θ' ∈ Icc (β k) (nextα k) := by
          intro j hj hle_j
          induction j with
          | zero =>
            rcases le_or_gt θ' (β ⟨0, hm⟩) with h1 | h1
            · exact ⟨⟨0, hm⟩, Or.inl ⟨hθ'1, h1⟩⟩
            · exact ⟨⟨0, hm⟩, Or.inr ⟨h1.le, hle_j⟩⟩
          | succ j ih =>
            have hj' : j < m := Nat.lt_of_succ_lt hj
            have hnext_j : nextα ⟨j, hj'⟩ = α ⟨j + 1, hj⟩ := by
              dsimp only [nextα]
              split_ifs
              rfl
            rcases le_or_gt θ' (nextα ⟨j, hj'⟩) with h_prev | h_gt
            · exact ih hj' h_prev
            · rw [hnext_j] at h_gt
              rcases le_or_gt θ' (β ⟨j + 1, hj⟩) with h1 | h1
              · exact ⟨⟨j + 1, hj⟩, Or.inl ⟨h_gt.le, h1⟩⟩
              · exact ⟨⟨j + 1, hj⟩, Or.inr ⟨h1.le, hle_j⟩⟩
        have hlast_eq : nextα ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = a0 + 2 * Real.pi := by
          dsimp only [nextα]
          have hnot : ¬ ((m - 1) + 1 < m) := by omega
          exact dite_eq_right (fun h' ↦ absurd h' hnot)
        obtain ⟨k, hk_or⟩ := hstep (m - 1) (Nat.sub_lt hm zero_lt_one) (hlast_eq ▸ hθ'2.le)
        rcases hk_or with hk | hk
        · exact ⟨Sum.inl k, hk⟩
        · exact ⟨Sum.inr k, hk⟩
      obtain ⟨i, hi⟩ := h_cover_Icc
      rcases i with k | k
      · exact ⟨Sum.inl k, θ', hi, hexp⟩
      · exact ⟨Sum.inr k, θ', hi, hexp⟩
    have hcl : ∀ i : Fin m ⊕ Fin m,
        IsClosed (((↑) : ⋃ j, X_fam j → Circle) ⁻¹' X_fam i) := fun i ↦ by
      rcases i with k | k <;> exact (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
        continuous_subtype_val
    have hatt : ∀ i : Fin m ⊕ Fin m, IsAttractingMap (φ_fam i) := fun i ↦ by
      rcases i with k | k
      · exact isAttractingMap_id
      · exact (isALRMap_arcQuadALR (β k) (nextα k) (hgap k) (hgap_2pi k)).isAttractingMap
    have h_all_in_Ico : ∀ j : Fin m, α ⟨0, hm⟩ ≤ α j ∧ β j < α ⟨0, hm⟩ + 2 * Real.pi ∧
        nextα j ≤ α ⟨0, hm⟩ + 2 * Real.pi := by
      intro j
      have h_mono_a : ∀ n : ℕ, (hn : n < m) → α ⟨0, hm⟩ ≤ α ⟨n, hn⟩ := fun n hn ↦ by
        induction n with
        | zero => exact le_rfl
        | succ n ih =>
          have hn' := Nat.lt_of_succ_lt hn
          exact (ih hn').trans ((hle ⟨n, hn'⟩).trans (hlt ⟨n, hn'⟩ hn).le)
      have h_mono_b : ∀ n : ℕ, (hn : n < m) → β ⟨n, hn⟩ ≤ β ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
        intro n hn
        have h_up : ∀ p : ℕ, (hp : p < m) → n ≤ p → β ⟨n, hn⟩ ≤ β ⟨p, hp⟩ := fun p hp hnp ↦ by
          induction p with
          | zero =>
            have hn0 : n = 0 := by omega
            subst hn0; exact le_rfl
          | succ p ih =>
            rcases eq_or_lt_of_le hnp with rfl | hltp
            · exact le_rfl
            · have hp' := Nat.lt_of_succ_lt hp
              exact (ih hp' (by omega)).trans ((hlt ⟨p, hp'⟩ hp).le.trans (hle ⟨p + 1, hp⟩))
        exact h_up (m - 1) (Nat.sub_lt hm zero_lt_one) (by omega)
      refine ⟨h_mono_a j.1 j.2, (h_mono_b j.1 j.2).trans_lt hwrap, ?_⟩
      dsimp only [nextα]
      split_ifs with hj
      · exact ((hle ⟨j.1 + 1, hj⟩).trans (h_mono_b (j.1 + 1) hj)).trans hwrap.le
      · exact le_rfl
    have h_inter_end : ∀ (i₁ i₂ : Fin m ⊕ Fin m), i₁ ≠ i₂ →
        ∀ x ∈ X_fam i₁, x ∈ X_fam i₂ →
        (∀ k, i₁ = Sum.inl k → x = Circle.exp (α k) ∨ x = Circle.exp (β k)) ∧
        (∀ k, i₁ = Sum.inr k → x = Circle.exp (β k) ∨ x = Circle.exp (nextα k)) ∧
        (∀ k, i₂ = Sum.inl k → x = Circle.exp (α k) ∨ x = Circle.exp (β k)) ∧
        (∀ k, i₂ = Sum.inr k → x = Circle.exp (β k) ∨ x = Circle.exp (nextα k)) := by
      let paramI : Fin m ⊕ Fin m → Set ℝ := Sum.elim
        (fun k ↦ Icc (α k) (β k)) (fun k ↦ Icc (β k) (nextα k))
      have h_endpoint_of_two : ∀ (j₁ j₂ : Fin m ⊕ Fin m), j₁ ≠ j₂ → ∀ t,
          t ∈ paramI j₁ → t ∈ paramI j₂ →
          (∀ k, j₁ = Sum.inl k → t = α k ∨ t = β k) ∧
          (∀ k, j₁ = Sum.inr k → t = β k ∨ t = nextα k) ∧
          (∀ k, j₂ = Sum.inl k → t = α k ∨ t = β k) ∧
          (∀ k, j₂ = Sum.inr k → t = β k ∨ t = nextα k) := by
        have h_nextα_le_α : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → nextα k₁ ≤ α k₂ := fun k₁ k₂ h12 ↦ by
          have hk1 : k₁.1 + 1 < m := lt_of_le_of_lt h12 k₂.2
          dsimp only [nextα]
          split_ifs
          have h_mono : ∀ n : ℕ, (hn : n < m) → k₁.1 + 1 ≤ n →
              α ⟨k₁.1 + 1, hk1⟩ ≤ α ⟨n, hn⟩ := fun n hn hkn ↦ by
            induction n with
            | zero => omega
            | succ n ih =>
              rcases eq_or_lt_of_le hkn with heq | hltn
              · have : (⟨k₁.1 + 1, hk1⟩ : Fin m) = ⟨n + 1, hn⟩ := by ext; exact heq
                rw [this]
              · have hn' := Nat.lt_of_succ_lt hn
                have h_le_n : k₁.1 + 1 ≤ n := Nat.le_of_lt_succ hltn
                exact (ih hn' h_le_n).trans ((hle ⟨n, hn'⟩).trans (hlt ⟨n, hn'⟩ hn).le)
          exact h_mono k₂.1 k₂.2 h12
        have h_β_lt_α : ∀ k₁ k₂ : Fin m, k₁.1 < k₂.1 → β k₁ < α k₂ := fun k₁ k₂ h12 ↦
          (hgap k₁).trans_le (h_nextα_le_α k₁ k₂ h12)
        have h_half : ∀ (j₁ j₂ : Fin m ⊕ Fin m), j₁ ≠ j₂ → ∀ t,
            t ∈ paramI j₁ → t ∈ paramI j₂ →
            (∀ k, j₁ = Sum.inl k → t = α k ∨ t = β k) ∧
            (∀ k, j₁ = Sum.inr k → t = β k ∨ t = nextα k) := by
          intro j₁ j₂ hne t ht₁ ht₂
          refine ⟨?_, ?_⟩
          · rintro k rfl
            rcases j₂ with k₂ | k₂
            · have hk_ne : k ≠ k₂ := fun h ↦ hne (congrArg Sum.inl h)
              rcases Nat.lt_trichotomy k.1 k₂.1 with hlt' | heq | hgt'
              · have := h_β_lt_α k k₂ hlt'
                linarith [ht₁.2, ht₂.1]
              · exact False.elim (hk_ne (Fin.ext heq))
              · have := h_β_lt_α k₂ k hgt'
                linarith [ht₁.1, ht₂.2]
            · rcases Nat.lt_trichotomy k.1 k₂.1 with hlt' | heq | hgt'
              · have := h_β_lt_α k k₂ hlt'
                linarith [ht₁.2, ht₂.1, hle k₂]
              · have : k = k₂ := Fin.ext heq; subst this
                right; linarith [ht₁.2, ht₂.1]
              · have := h_nextα_le_α k₂ k hgt'
                left; linarith [ht₁.1, ht₂.2]
          · rintro k rfl
            rcases j₂ with k₂ | k₂
            · rcases Nat.lt_trichotomy k.1 k₂.1 with hlt' | heq | hgt'
              · have := h_nextα_le_α k k₂ hlt'
                right; linarith [ht₁.2, ht₂.1]
              · have : k = k₂ := Fin.ext heq; subst this
                left; linarith [ht₁.1, ht₂.2]
              · have := h_β_lt_α k₂ k hgt'
                linarith [ht₁.1, ht₂.2, hle k]
            · have hk_ne : k ≠ k₂ := fun h ↦ hne (congrArg Sum.inr h)
              rcases Nat.lt_trichotomy k.1 k₂.1 with hlt' | heq | hgt'
              · have h1 := h_nextα_le_α k k₂ hlt'
                have h2 := hle k₂
                right; linarith [ht₁.2, ht₂.1]
              · exact False.elim (hk_ne (Fin.ext heq))
              · have h1 := h_nextα_le_α k₂ k hgt'
                have h2 := hle k
                left; linarith [ht₁.1, ht₂.2]
        intro j₁ j₂ hne t ht₁ ht₂
        have hA := h_half j₁ j₂ hne t ht₁ ht₂
        have hB := h_half j₂ j₁ hne.symm t ht₂ ht₁
        exact ⟨hA.1, hA.2, hB.1, hB.2⟩
      intro i₁ i₂ hne x hx₁ hx₂
      have hx₁' : ∃ t₁ ∈ paramI i₁, Circle.exp t₁ = x := by
        rcases i₁ with k | k <;> exact hx₁
      have hx₂' : ∃ t₂ ∈ paramI i₂, Circle.exp t₂ = x := by
        rcases i₂ with k | k <;> exact hx₂
      obtain ⟨t₁, ht₁, rfl⟩ := hx₁'
      obtain ⟨t₂, ht₂, ht₂_eq⟩ := hx₂'
      have h_param_sub : ∀ i, paramI i ⊆ Icc (α ⟨0, hm⟩) (α ⟨0, hm⟩ + 2 * Real.pi) := fun i ↦ by
        rcases i with k | k
        · exact fun t ht ↦ ⟨(h_all_in_Ico k).1.trans ht.1, ht.2.trans (h_all_in_Ico k).2.1.le⟩
        · exact fun t ht ↦ ⟨((h_all_in_Ico k).1.trans (hle k)).trans ht.1,
            ht.2.trans (h_all_in_Ico k).2.2⟩
      have ht₁_b := h_param_sub i₁ ht₁
      have ht₂_b := h_param_sub i₂ ht₂
      obtain ⟨q, hq⟩ := Circle.exp_eq_exp.mp ht₂_eq.symm
      have hq_gt : -2 < (q : ℝ) := by
        have : -(2 * Real.pi) ≤ t₁ - t₂ := by linarith [ht₁_b.1, ht₂_b.2]
        have : -(2 : ℝ) * (2 * Real.pi) < (q : ℝ) * (2 * Real.pi) := by
          linarith [Real.two_pi_pos]
        exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
      have hq_lt : (q : ℝ) < 2 := by
        have : t₁ - t₂ ≤ 2 * Real.pi := by linarith [ht₁_b.2, ht₂_b.1]
        have : (q : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by
          linarith [Real.two_pi_pos]
        exact (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp this
      have hq_vals : q = -1 ∨ q = 0 ∨ q = 1 := by
        have h1 : (-2 : ℤ) < q := by exact_mod_cast hq_gt
        have h2 : q < (2 : ℤ) := by exact_mod_cast hq_lt
        omega
      rcases hq_vals with rfl | rfl | rfl
      · -- `q = -1`: `t₁ = α ⟨0, hm⟩` and `t₂ = α ⟨0, hm⟩ + 2π`
        have ht_eq : t₁ = α ⟨0, hm⟩ ∧ t₂ = α ⟨0, hm⟩ + 2 * Real.pi := by
          rw [Int.cast_neg, Int.cast_one] at hq
          constructor <;> linarith [ht₁_b.1, ht₁_b.2, ht₂_b.1, ht₂_b.2]
        have h_end1 : (∀ k, i₁ = Sum.inl k → Circle.exp t₁ = Circle.exp (α k) ∨
            Circle.exp t₁ = Circle.exp (β k)) ∧
            (∀ k, i₁ = Sum.inr k → Circle.exp t₁ = Circle.exp (β k) ∨
            Circle.exp t₁ = Circle.exp (nextα k)) := by
          refine ⟨?_, ?_⟩
          · rintro k rfl
            left; congr 1
            have h1 : α k ≤ t₁ := ht₁.1
            have h2 : α ⟨0, hm⟩ ≤ α k := (h_all_in_Ico k).1
            linarith [ht_eq.1]
          · rintro k rfl
            left; congr 1
            have h1 : β k ≤ t₁ := ht₁.1
            have h2 : α ⟨0, hm⟩ ≤ β k := (h_all_in_Ico k).1.trans (hle k)
            linarith [ht_eq.1]
        have h_end2 : (∀ k, i₂ = Sum.inl k → Circle.exp t₁ = Circle.exp (α k) ∨
            Circle.exp t₁ = Circle.exp (β k)) ∧
            (∀ k, i₂ = Sum.inr k → Circle.exp t₁ = Circle.exp (β k) ∨
            Circle.exp t₁ = Circle.exp (nextα k)) := by
          refine ⟨?_, ?_⟩
          · rintro k rfl
            exfalso
            have h1 : t₂ ≤ β k := ht₂.2
            have h2 : β k < α ⟨0, hm⟩ + 2 * Real.pi := (h_all_in_Ico k).2.1
            linarith [ht_eq.2]
          · rintro k rfl
            right
            have h1 : t₂ ≤ nextα k := ht₂.2
            have h2 : nextα k ≤ α ⟨0, hm⟩ + 2 * Real.pi := (h_all_in_Ico k).2.2
            have ht2_next : t₂ = nextα k := by linarith [ht_eq.2]
            rw [← ht2_next]
            exact ht₂_eq.symm
        exact ⟨h_end1.1, h_end1.2, h_end2.1, h_end2.2⟩
      · -- `q = 0`: `t₁ = t₂`
        have ht_eq : t₁ = t₂ := by simpa using hq
        rw [← ht_eq] at ht₂
        have h2 := h_endpoint_of_two i₁ i₂ hne t₁ ht₁ ht₂
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk; rcases h2.1 k hk with rfl | rfl <;> [left; right] <;> rfl
        · intro k hk; rcases h2.2.1 k hk with rfl | rfl <;> [left; right] <;> rfl
        · intro k hk; rcases h2.2.2.1 k hk with rfl | rfl <;> [left; right] <;> rfl
        · intro k hk; rcases h2.2.2.2 k hk with rfl | rfl <;> [left; right] <;> rfl
      · -- `q = 1`: `t₂ = α ⟨0, hm⟩` and `t₁ = α ⟨0, hm⟩ + 2π`
        have ht_eq : t₂ = α ⟨0, hm⟩ ∧ t₁ = α ⟨0, hm⟩ + 2 * Real.pi := by
          rw [Int.cast_one] at hq
          constructor <;> linarith [ht₁_b.1, ht₁_b.2, ht₂_b.1, ht₂_b.2]
        have h_end2 : (∀ k, i₂ = Sum.inl k → Circle.exp t₁ = Circle.exp (α k) ∨
            Circle.exp t₁ = Circle.exp (β k)) ∧
            (∀ k, i₂ = Sum.inr k → Circle.exp t₁ = Circle.exp (β k) ∨
            Circle.exp t₁ = Circle.exp (nextα k)) := by
          refine ⟨?_, ?_⟩
          · rintro k rfl
            left
            have h1 : α k ≤ t₂ := ht₂.1
            have h2 : α ⟨0, hm⟩ ≤ α k := (h_all_in_Ico k).1
            have ht2_a : t₂ = α k := by linarith [ht_eq.1]
            rw [← ht₂_eq, ht2_a]
          · rintro k rfl
            left
            have h1 : β k ≤ t₂ := ht₂.1
            have h2 : α ⟨0, hm⟩ ≤ β k := (h_all_in_Ico k).1.trans (hle k)
            have ht2_b : t₂ = β k := by linarith [ht_eq.1]
            rw [← ht₂_eq, ht2_b]
        have h_end1 : (∀ k, i₁ = Sum.inl k → Circle.exp t₁ = Circle.exp (α k) ∨
            Circle.exp t₁ = Circle.exp (β k)) ∧
            (∀ k, i₁ = Sum.inr k → Circle.exp t₁ = Circle.exp (β k) ∨
            Circle.exp t₁ = Circle.exp (nextα k)) := by
          refine ⟨?_, ?_⟩
          · rintro k rfl
            exfalso
            have h1 : t₁ ≤ β k := ht₁.2
            have h2 : β k < α ⟨0, hm⟩ + 2 * Real.pi := (h_all_in_Ico k).2.1
            linarith [ht_eq.2]
          · rintro k rfl
            right; congr 1
            have h1 : t₁ ≤ nextα k := ht₁.2
            have h2 : nextα k ≤ α ⟨0, hm⟩ + 2 * Real.pi := (h_all_in_Ico k).2.2
            linarith [ht_eq.2]
        exact ⟨h_end1.1, h_end1.2, h_end2.1, h_end2.2⟩
    have hinter : ∀ i j : Fin m ⊕ Fin m, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
        (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
          (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j) := by
      intro i j hij x hi hj
      have h_ends := h_inter_end i j hij x hi hj
      refine ⟨?_, ?_⟩
      · cases i with
        | inl k => rfl
        | inr k =>
          change (⟨x, hi⟩ : arcSet (β k) (nextα k)) ∈
            fixedPoints (arcQuadALR (β k) (nextα k) _ _)
          rw [fixedPoints_arcQuadALR]
          rcases h_ends.2.1 k rfl with h1 | h1
          · left; exact Subtype.ext h1
          · right; exact Subtype.ext h1
      · cases j with
        | inl k => rfl
        | inr k =>
          change (⟨x, hj⟩ : arcSet (β k) (nextα k)) ∈
            fixedPoints (arcQuadALR (β k) (nextα k) _ _)
          rw [fixedPoints_arcQuadALR]
          rcases h_ends.2.2.2 k rfl with h1 | h1
          · left; exact Subtype.ext h1
          · right; exact Subtype.ext h1
    let e : (⋃ i, X_fam i) ≃ₜ Circle :=
      (Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Circle)
    have halr_raw := isALRMap_gluedMap_of_finite_isClosed X_fam φ_fam hcl hatt hinter
      (i₀ := Sum.inr ⟨0, hm⟩)
      (isALRMap_arcQuadALR (β ⟨0, hm⟩) (nextα ⟨0, hm⟩) (hgap ⟨0, hm⟩)
        (hgap_2pi ⟨0, hm⟩)).hasLocalRepellor
    have halr := (isALRMap_conj_iff e).mpr halr_raw
    let φ : C(Circle, Circle) := ⟨e ∘ gluedMap X_fam φ_fam ∘ e.symm, halr.continuous⟩
    have hfix_φ : fixedPoints (⇑φ) = A_set := by
      change fixedPoints (e ∘ gluedMap X_fam φ_fam ∘ e.symm) = A_set
      rw [fixedPoints_conj, gluedMap_fixedPoints X_fam φ_fam hinter]
      ext z
      simp only [mem_image, mem_iUnion, mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨w, hw, ⟨i, hi, hfix_i⟩, rfl⟩
        have he_w : e ⟨w, mem_iUnion.mpr hw⟩ = w := rfl
        rw [he_w]
        rcases i with k | k
        · exact mem_iUnion.mpr ⟨k, hi⟩
        · change (⟨w, hi⟩ : arcSet (β k) (nextα k)) ∈
            fixedPoints (arcQuadALR (β k) (nextα k) _ _) at hfix_i
          rw [fixedPoints_arcQuadALR] at hfix_i
          rcases hfix_i with h_eq | h_eq
          · have hw_eq : w = Circle.exp (β k) := congrArg Subtype.val h_eq
            rw [hw_eq]
            exact mem_iUnion.mpr ⟨k, β k, right_mem_Icc.mpr (hle k), rfl⟩
          · have hw_eq : w = Circle.exp (nextα k) := congrArg Subtype.val h_eq
            rw [hw_eq]
            dsimp only [nextα]
            split_ifs with hk
            · exact mem_iUnion.mpr ⟨⟨k.1 + 1, hk⟩, α ⟨k.1 + 1, hk⟩, left_mem_Icc.mpr (hle _), rfl⟩
            · rw [Circle.exp_add_two_pi]
              exact mem_iUnion.mpr ⟨⟨0, hm⟩, α ⟨0, hm⟩, left_mem_Icc.mpr (hle _), rfl⟩
      · intro hz
        obtain ⟨k, hk⟩ := mem_iUnion.mp hz
        have hzm : z ∈ ⋃ i, X_fam i := by rw [hcov]; exact mem_univ z
        exact ⟨z, mem_iUnion.mp hzm, ⟨Sum.inl k, hk, rfl⟩, rfl⟩
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let A_comp : Fin m → NonemptyCompacts Circle := fun k ↦
      ⟨⟨arcSet (α k) (β k), isCompact_Icc.image Circle.exp.continuous⟩,
        ⟨Circle.exp (α k), α k, left_mem_Icc.mpr (hle k), rfl⟩⟩
    have hA_eq : (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty A_comp = A := by
      apply NonemptyCompacts.ext
      rw [coe_finset_sup']
      ext z
      simp only [Finset.mem_univ, iUnion_true]
      rfl
    have hfix_union : (⋃ k ∈ (Finset.univ : Finset (Fin m)), (A_comp k : Set Circle)) =
        fixedPoints (⇑φ) := by
      rw [hfix_φ]
      ext z
      simp only [Finset.mem_univ, iUnion_true]
      rfl
    have hr_all : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        ∃ r : C(Circle, Circle), IsContinuousRetractionOnto r (A_comp k : Set Circle) := by
      intro k _
      rcases eq_or_lt_of_le (hle k) with heq | hlt_k
      · have h_sing : (A_comp k : Set Circle) = {Circle.exp (α k)} := by
          ext z
          change z ∈ arcSet (α k) (β k) ↔ z = Circle.exp (α k)
          simp only [mem_arcSet_iff, mem_Icc, heq]
          constructor
          · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
            rw [le_antisymm h2 h1]
          · rintro rfl
            exact ⟨β k, ⟨le_rfl, le_rfl⟩, rfl⟩
        rw [h_sing]
        exact ⟨_, isContinuousRetractionOnto_const _⟩
      · have h2pi_k : β k - α k < 2 * Real.pi := by
          have := (h_all_in_Ico k).2.1
          have := (h_all_in_Ico k).1
          linarith
        exact ⟨circleArcRetraction (α k) (β k) hlt_k h2pi_k,
          isContinuousRetractionOnto_circleArcRetraction (α k) (β k) hlt_k h2pi_k⟩
    have hW_all : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        ∃ W : Finset C(Circle, Circle), IsPointwiseAttractor W (A_comp k) := by
      intro k _
      rcases eq_or_lt_of_le (hle k) with heq | hlt_k
      · have h_sing : A_comp k = ({Circle.exp (α k)} : NonemptyCompacts Circle) := by
          ext z
          change z ∈ arcSet (α k) (β k) ↔ z = Circle.exp (α k)
          simp only [mem_arcSet_iff, mem_Icc, heq]
          constructor
          · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
            rw [le_antisymm h2 h1]
          · rintro rfl
            exact ⟨β k, ⟨le_rfl, le_rfl⟩, rfl⟩
        rw [h_sing]
        exact ⟨_, isPointwiseAttractor_singleton_const _⟩
      · have h2pi_k : β k - α k < 2 * Real.pi := by
          have := (h_all_in_Ico k).2.1
          have := (h_all_in_Ico k).1
          linarith
        exact isPointwiseAttractor_arcSet (α k) (β k) hlt_k h2pi_k
    obtain ⟨F, _, hbasin, hpt, hnot⟩ := exists_ifs_of_retract_union φ halr
      Finset.univ_nonempty A_comp hfix_union hr_all hW_all
    rw [hA_eq] at hbasin hpt hnot
    exact ⟨F, hbasin, hpt, hnot⟩

end GeometricExamples

end Papers.arxiv_2206_03244

