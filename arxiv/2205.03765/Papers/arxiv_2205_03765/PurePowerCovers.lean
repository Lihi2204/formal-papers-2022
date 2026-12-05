module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.MinimalGenerators

import Mathlib.Data.Set.Card

/-!
# Pure-Weight Ideal Characterizations of Maximal Strong Vertex Covers

Pure vertex-weight monomial ideals `weightPurePowerIdeal R w C` and inclusion-minimal /
minimum-cardinality criteria characterizing maximal strong vertex covers when every vertex has
in-degree at most one and vertices of undirected degree at least two have nontrivial weight.

## Main declarations

- `weightPurePowerIdeal`, `isMonomialIdeal_weightPurePowerIdeal`,
  `isMaximalStrongVertexCover_of_minimal_weightPurePowerIdeal`,
  `isMaximalStrongVertexCover_of_min_ncard_weightPurePowerIdeal`, `purePowerCounterexampleWeights`,
  `purePowerCounterexampleCover`, `isMaximalStrongVertexCover_purePowerCounterexample`,
  `not_weightedEdgeIdeal_le_weightPurePowerIdeal_purePowerCounterexample`.
- `IsStrongVertexCover.exists_ssubset_of_mem_coverL1_of_subsingleton`,
  `IsStrongVertexCover.exists_ssubset_of_mem_coverL1`, `ncard_eq_of_minimal_weightPurePowerIdeal`,
  `isMaximalStrongVertexCover_iff_minimal_weightPurePowerIdeal`,
  `IsMaximalStrongVertexCover.ncard_eq_of_inDegree_le_one`,
  `isMaximalStrongVertexCover_iff_min_ncard_weightPurePowerIdeal`.

## Source correspondence

Formalizes Section 6 cover characterizations (`\label{v.c}`, and `\label{maximal2}`) of Mousumi
Mandal and Dipak Kumar Pradhan,
*Properties of symbolic powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 1. Pure vertex-weight ideals and minimal containment -/

section PureWeightIdeals
variable {V : Type*}

/-- Pure vertex-weight monomial ideal `(X x ^ w x | x ∈ C)` associated to a vertex subset `C`. -/
noncomputable def weightPurePowerIdeal (R : Type*) [CommSemiring R] (w : V → ℕ) (C : Set V) :
    Ideal (MvPolynomial V R) :=
  Ideal.span {m : MvPolynomial V R | ∃ x ∈ C, m = MvPolynomial.X x ^ w x}

lemma weightPurePowerIdeal_def (R : Type*) [CommSemiring R] (w : V → ℕ) (C : Set V) :
    weightPurePowerIdeal R w C =
      Ideal.span {m : MvPolynomial V R | ∃ x ∈ C, m = MvPolynomial.X x ^ w x} := Eq.refl _

private lemma weightPurePowerIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (w : V → ℕ)
    (C : Set V) : weightPurePowerIdeal R w C =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        ((fun x : V ↦ Finsupp.single x (w x)) '' C)) := by
  rw [weightPurePowerIdeal_def]; congr 1; ext m; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨x, hx, hm⟩ ↦ ⟨Finsupp.single x (w x), ⟨x, hx, rfl⟩,
      hm ▸ MvPolynomial.X_pow_eq_monomial.symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hm⟩ ↦ ⟨x, hx, hm.symm.trans MvPolynomial.X_pow_eq_monomial.symm⟩⟩

/-- Every `weightPurePowerIdeal R w C` is a monomial ideal. -/
theorem isMonomialIdeal_weightPurePowerIdeal (R : Type*) [CommSemiring R] (w : V → ℕ) (C : Set V) :
    MvPolynomial.IsMonomialIdeal (weightPurePowerIdeal R w C) :=
  weightPurePowerIdeal_eq_span_monomial R w C ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

@[grind =] theorem mem_weightPurePowerIdeal_iff {R : Type*} [CommSemiring R] {w : V → ℕ}
    {C : Set V} {f : MvPolynomial V R} :
    f ∈ weightPurePowerIdeal R w C ↔ ∀ m ∈ f.support, ∃ x ∈ C, w x ≤ m x := by
  classical
  rw [weightPurePowerIdeal_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ ↦
    ⟨fun ⟨_, ⟨x, hx, rfl⟩, hle⟩ ↦ ⟨x, hx, Finsupp.single_le_iff.mp hle⟩,
     fun ⟨x, hx, hle⟩ ↦ ⟨Finsupp.single x (w x), ⟨x, hx, rfl⟩, Finsupp.single_le_iff.mpr hle⟩⟩

@[simp, grind =] theorem monomial_one_mem_weightPurePowerIdeal_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] {w : V → ℕ} {C : Set V} {β : V →₀ ℕ} :
    MvPolynomial.monomial β (1 : R) ∈ weightPurePowerIdeal R w C ↔ ∃ x ∈ C, w x ≤ β x := by
  classical
  rw [mem_weightPurePowerIdeal_iff, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp

theorem weightedEdgeIdeal_le_weightPurePowerIdeal_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    {C : Set V} : MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C ↔
      ∀ ⦃u v : V⦄, D.Adj u v → v ∈ C ∨ (u ∈ C ∧ w u = 1) := by
  rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.span_le]; constructor
  · intro h u v huv
    have hmem := h (show MvPolynomial.weightedEdgeMonomial R w u v ∈ _ from ⟨u, v, huv, rfl⟩)
    rw [SetLike.mem_coe, MvPolynomial.weightedEdgeMonomial_eq_monomial,
      monomial_one_mem_weightPurePowerIdeal_iff] at hmem
    obtain ⟨x, hxC, hwx⟩ := hmem; have hne := hloop.ne_of_adj huv
    by_cases hxv : x = v
    · exact .inl (hxv ▸ hxC)
    · by_cases hxu : x = u
      · subst hxu; rw [MvPolynomial.weightedEdgeExponent_apply_left hne] at hwx
        have := hw x; exact .inr ⟨hxC, by omega⟩
      · rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w hxu hxv] at hwx; have := hw x; omega
  · rintro h _ ⟨u, v, huv, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.weightedEdgeMonomial_eq_monomial,
      monomial_one_mem_weightPurePowerIdeal_iff]
    have hne := hloop.ne_of_adj huv; rcases h huv with hv | ⟨hu, hwu⟩
    · exact ⟨v, hv, (MvPolynomial.weightedEdgeExponent_apply_right hne).ge⟩
    · exact ⟨u, hu, by rw [MvPolynomial.weightedEdgeExponent_apply_left hne, hwu]⟩

/-- If `C` is inclusion-minimal among vertex subsets satisfying
`MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C`, then `C` is a maximal strong
vertex cover of `(D, w)`. -/
theorem isMaximalStrongVertexCover_of_minimal_weightPurePowerIdeal (R : Type*) [CommSemiring R]
    [Nontrivial R] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w) {C : Set V}
    (hmin : Minimal (fun C' : Set V ↦
      MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C') C) :
    IsMaximalStrongVertexCover D w C := by
  have hcov := (weightedEdgeIdeal_le_weightPurePowerIdeal_iff hD.isLoopless hD.one_le_weight).mp
    hmin.prop
  have hvc : IsVertexCover D C := isVertexCover_iff.mpr fun u v huv ↦
    (hcov huv).elim Or.inr (fun hu ↦ Or.inl hu.1)
  have hstrong : IsStrongVertexCover D w C := by
    rw [isStrongVertexCover_iff]; refine ⟨hvc, fun x hx₃ ↦ isSVCSupported_iff.mpr ?_⟩
    have hex : ∃ y : V, D.Adj y x ∧ 2 ≤ w y := by
      by_contra hno; push Not at hno
      have hall : ∀ y : V, D.Adj y x → w y = 1 := fun y hyx ↦ by
        have := hno y hyx; have := hD.one_le_weight y; omega
      have hle_sdiff : MvPolynomial.weightedEdgeIdeal R D w ≤
          weightPurePowerIdeal R w (C \ {x}) := by
        rw [weightedEdgeIdeal_le_weightPurePowerIdeal_iff hD.isLoopless hD.one_le_weight]
        intro u v huv; have hne := hD.isLoopless.ne_of_adj huv
        by_cases hvx : v = x
        · subst hvx; exact .inr ⟨⟨(mem_coverL3_iff.mp hx₃).2.2 u huv, hne⟩, hall u huv⟩
        · by_cases hux : u = x
          · subst hux; exact .inl ⟨(mem_coverL3_iff.mp hx₃).2.1 v huv, Ne.symm hne⟩
          · exact (hcov huv).imp (fun hv ↦ ⟨hv, hvx⟩) (fun ⟨hu, hwu⟩ ↦ ⟨⟨hu, hux⟩, hwu⟩)
      exact (hmin.le_of_le hle_sdiff Set.sdiff_subset (coverL3_subset D C hx₃)).2 rfl
    obtain ⟨y, hyx, hwy⟩ := hex; refine ⟨y, hyx, ?_, hwy⟩
    rw [coverL2_union_coverL3_eq]; refine ⟨(mem_coverL3_iff.mp hx₃).2.2 y hyx, fun hy₁ ↦ ?_⟩
    obtain ⟨_, z, hyz, hzC⟩ := mem_coverL1_iff.mp hy₁
    rcases hcov hyz with hz | ⟨_, hwy1⟩
    · exact hzC hz
    · omega
  rw [isMaximalStrongVertexCover_iff]
  refine ⟨hstrong, fun C' hC' hsub q hqC' ↦ by_contra fun hqC ↦ ?_⟩
  have hq₃ : q ∈ coverL3 D C' := coverL3_eq D C' ▸
    ⟨hqC', ((isVertexCover_iff_undirectedNeighborSet_subset.mp hvc) q hqC).trans hsub⟩
  obtain ⟨p, hpq, _, hwp⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported hq₃)
  rcases hcov hpq with hq | ⟨_, hwp1⟩
  · exact hqC hq
  · omega

/-- If `MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C` on finite `V` and
`C.ncard` is minimum among all such vertex subsets, then `C` is a maximal strong vertex cover. -/
theorem isMaximalStrongVertexCover_of_min_ncard_weightPurePowerIdeal (R : Type*) [CommSemiring R]
    [Nontrivial R] [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {C : Set V} (hle : MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C)
    (hcard : ∀ C' : Set V, MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C' →
      C.ncard ≤ C'.ncard) : IsMaximalStrongVertexCover D w C := by
  refine isMaximalStrongVertexCover_of_minimal_weightPurePowerIdeal R hD
    ⟨hle, fun C' hle' hsub ↦ by_contra fun hnot ↦ ?_⟩
  have := Set.ncard_lt_ncard (ssubset_of_subset_not_subset hsub hnot) (Set.toFinite C)
  have := hcard C' hle'; omega

/-- Vertex weight profile `(1, 7, 1, 1)` on `Fin 4` refuting the unrestricted converse of
pure-weight containment on `Digraph.orientedPath 4`. -/
def purePowerCounterexampleWeights : Fin 4 → ℕ := ![1, 7, 1, 1]

lemma purePowerCounterexampleWeights_def :
    purePowerCounterexampleWeights = ![1, 7, 1, 1] := Eq.refl _

/-- Maximal strong vertex cover `{1, 3}` of `(Digraph.orientedPath 4, ![1, 7, 1, 1])`. -/
def purePowerCounterexampleCover : Set (Fin 4) := {(1 : Fin 4), (3 : Fin 4)}

lemma purePowerCounterexampleCover_def :
    purePowerCounterexampleCover = {(1 : Fin 4), (3 : Fin 4)} := Eq.refl _

/-- `(Digraph.orientedPath 4, purePowerCounterexampleWeights)` is a weighted oriented graph. -/
theorem isWeightedOrientedGraph_purePowerCounterexample :
    IsWeightedOrientedGraph (Digraph.orientedPath 4) purePowerCounterexampleWeights := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨Digraph.isOriented_orientedPath 4, fun v ↦ by fin_cases v <;> decide, fun v hv ↦ ?_⟩
  fin_cases v
  · rfl
  · exact (hv 0 rfl).elim
  · exact (hv 1 rfl).elim
  · exact (hv 2 rfl).elim

/-- `{1, 3}` is a maximal strong vertex cover of `(Digraph.orientedPath 4, ![1, 7, 1, 1])`. -/
theorem isMaximalStrongVertexCover_purePowerCounterexample :
    IsMaximalStrongVertexCover (Digraph.orientedPath 4) purePowerCounterexampleWeights
      purePowerCounterexampleCover := by
  have hvc : IsVertexCover (Digraph.orientedPath 4) purePowerCounterexampleCover := by
    rw [isVertexCover_iff]; intro u v huv; rw [Digraph.orientedPath_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all [purePowerCounterexampleCover]
  have hstrong : IsStrongVertexCover (Digraph.orientedPath 4) purePowerCounterexampleWeights
      purePowerCounterexampleCover := by
    rw [isStrongVertexCover_iff]; refine ⟨hvc, fun x hx₃ ↦ ?_⟩
    obtain ⟨hxC, _, hxin⟩ := mem_coverL3_iff.mp hx₃; rcases hxC with rfl | hx3
    · exact False.elim (by have := hxin 0 rfl; simp [purePowerCounterexampleCover] at this)
    · obtain rfl : x = 3 := hx3
      exact False.elim (by have := hxin 2 rfl; simp [purePowerCounterexampleCover] at this)
  rw [isMaximalStrongVertexCover_iff]; refine ⟨hstrong, fun C' hC' hsub x hxC' ↦ ?_⟩
  have h1C' : (1 : Fin 4) ∈ C' := hsub (.inl rfl)
  have h3C' : (3 : Fin 4) ∈ C' := hsub (.inr rfl)
  have h0not : (0 : Fin 4) ∉ C' := fun h0 ↦ by
    have h0_3 : (0 : Fin 4) ∈ coverL3 (Digraph.orientedPath 4) C' := by
      rw [mem_coverL3_iff]
      refine ⟨h0, fun y hy ↦ ?_, fun y hy ↦ by simp [Digraph.orientedPath_adj] at hy⟩
      rw [Digraph.orientedPath_adj] at hy; exact (Fin.ext (by omega) : y = 1) ▸ h1C'
    obtain ⟨y, hy0, _⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported h0_3)
    simp [Digraph.orientedPath_adj] at hy0
  have h2not : (2 : Fin 4) ∉ C' := fun h2 ↦ by
    have h3_3 : (3 : Fin 4) ∈ coverL3 (Digraph.orientedPath 4) C' := by
      rw [mem_coverL3_iff]; refine ⟨h3C', fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [Digraph.orientedPath_adj] at hy; have := y.isLt; omega
      · rw [Digraph.orientedPath_adj] at hy; exact (Fin.ext (by omega) : y = 2) ▸ h2
    obtain ⟨y, hy3, _, hwy⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported h3_3)
    rw [Digraph.orientedPath_adj] at hy3; have hy2 : y = 2 := Fin.ext (by omega)
    subst hy2; simp [purePowerCounterexampleWeights] at hwy
  fin_cases x
  · exact (h0not hxC').elim
  · exact .inl rfl
  · exact (h2not hxC').elim
  · exact .inr rfl

/-- On `(Digraph.orientedPath 4, ![1, 7, 1, 1])` over `ℚ`, `X 1 * X 2` belongs to the weighted edge
ideal yet not to `weightPurePowerIdeal ℚ ![1, 7, 1, 1] {1, 3}`, refuting the general converse. -/
theorem not_weightedEdgeIdeal_le_weightPurePowerIdeal_purePowerCounterexample :
    MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4) ∈
      MvPolynomial.weightedEdgeIdeal ℚ (Digraph.orientedPath 4) purePowerCounterexampleWeights ∧
    MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4) ∉
      weightPurePowerIdeal ℚ purePowerCounterexampleWeights purePowerCounterexampleCover ∧
    ¬ (MvPolynomial.weightedEdgeIdeal ℚ (Digraph.orientedPath 4) purePowerCounterexampleWeights ≤
      weightPurePowerIdeal ℚ purePowerCounterexampleWeights purePowerCounterexampleCover) := by
  have hmem : MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4) ∈
      MvPolynomial.weightedEdgeIdeal ℚ (Digraph.orientedPath 4) purePowerCounterexampleWeights := by
    have h := MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal ℚ
      purePowerCounterexampleWeights ((Digraph.orientedPath_adj 4 1 2).mpr rfl)
    rwa [MvPolynomial.weightedEdgeMonomial_def,
      show purePowerCounterexampleWeights 2 = 1 from rfl, pow_one] at h
  have hnot : MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4) ∉
      weightPurePowerIdeal ℚ purePowerCounterexampleWeights purePowerCounterexampleCover := by
    intro h_in
    have hexp : (MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4) :
        MvPolynomial (Fin 4) ℚ) =
        MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hexp, monomial_one_mem_weightPurePowerIdeal_iff] at h_in
    obtain ⟨x, hxC, hwx⟩ := h_in; rcases hxC with rfl | hx3
    · simp [purePowerCounterexampleWeights] at hwx
    · obtain rfl : x = 3 := hx3; simp [purePowerCounterexampleWeights] at hwx
  exact ⟨hmem, hnot, fun hle ↦ hnot (hle hmem)⟩

end PureWeightIdeals

/-! ### 2. Enlarging strong vertex covers and pure-weight equivalence -/

section EnlargementAndEquivalence
variable {V : Type*}

lemma two_le_ncard_of_pair [Finite V] {S : Set V} {u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) : 2 ≤ S.ncard := by
  have hsub : ({u₁, u₂} : Set V) ⊆ S := fun u hu ↦
    (Set.mem_insert_iff.mp hu).elim (fun h ↦ h ▸ hu₁) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hu₂)
  calc 2 = ({u₁, u₂} : Set V).ncard := (Set.ncard_pair hne).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)

private lemma exists_ssubset_isStrongVertexCover_aux {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hin : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    (hdeg : ∀ v : V, (∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
      u₁ ∈ undirectedNeighborSet D v ∧ u₂ ∈ undirectedNeighborSet D v) → 2 ≤ w v)
    {C : Set V} (hC : IsStrongVertexCover D w C) {x : V} (hx : x ∈ coverL1 D C) (hwx : 2 ≤ w x) :
    ∃ C' : Set V, C ⊂ C' ∧ IsStrongVertexCover D w C' := by
  classical
  let L : Set V := {y ∈ coverL1 D C | 2 ≤ w y}
  let J : Set V := {z : V | z ∉ C ∧ ∃ y ∈ L, D.Adj y z}
  let C' : Set V := C ∪ J
  obtain ⟨_, z₀, hxz₀, hz₀C⟩ := mem_coverL1_iff.mp hx
  have hz₀J : z₀ ∈ J := ⟨hz₀C, x, ⟨hx, hwx⟩, hxz₀⟩
  have hssub : C ⊂ C' := ⟨Set.subset_union_left, fun hsub ↦ hz₀C (hsub (.inr hz₀J))⟩
  have hvc' : IsVertexCover D C' := isVertexCover_iff.mpr fun u v huv ↦
    (hC.isVertexCover.mem_or_mem huv).imp Or.inl Or.inl
  have hL_not_L1 : ∀ y ∈ L, y ∉ coverL1 D C' := fun y hy hy1 ↦ by
    obtain ⟨_, z, hyz, hzC'⟩ := mem_coverL1_iff.mp hy1
    exact if hzC : z ∈ C then hzC' (.inl hzC) else hzC' (.inr ⟨hzC, y, hy, hyz⟩)
  have hJ_L3 : ∀ z ∈ J, z ∈ coverL3 D C' := fun z hz ↦ coverL3_eq D C' ▸
    ⟨.inr hz, ((isVertexCover_iff_undirectedNeighborSet_subset.mp hC.isVertexCover) z hz.1).trans
      Set.subset_union_left⟩
  refine ⟨C', hssub, isStrongVertexCover_iff.mpr ⟨hvc', fun k hk₃ ↦ ?_⟩⟩
  by_cases hkJ : k ∈ J
  · obtain ⟨_, y, hyL, hyk⟩ := hkJ; refine isSVCSupported_iff.mpr ⟨y, hyk, ?_, hyL.2⟩
    rw [coverL2_union_coverL3_eq]; exact ⟨.inl (coverL1_subset D C hyL.1), hL_not_L1 y hyL⟩
  · have hkC : k ∈ C := (coverL3_subset D C' hk₃).resolve_right hkJ
    by_cases hk₃C : k ∈ coverL3 D C
    · exact (IsSVCSupported.mono_cover Set.subset_union_left hk₃C (hC.isSVCSupported hk₃C)).2
    · obtain ⟨j, hjN, hjC⟩ := Set.not_subset.mp fun hsub ↦ hk₃C (coverL3_eq D C ▸ ⟨hkC, hsub⟩)
      have hjC' : j ∈ C' := by rw [coverL3_eq, Set.mem_sep_iff] at hk₃; exact hk₃.2 hjN
      have hjJ : j ∈ J := hjC'.resolve_left hjC
      obtain ⟨_, y, hyL, hyj⟩ := id hjJ
      rcases mem_undirectedNeighborSet_iff.mp hjN with hkj | hjk
      · have hky : k = y := hin j hkj hyj; subst hky
        have hnsrc : ¬ D.IsSource k := fun hs ↦ by
          have := hD.weight_eq_one_of_isSource hs; have : 2 ≤ w k := hyL.2; omega
        rw [Digraph.isSource_iff] at hnsrc; push Not at hnsrc; obtain ⟨p, hpk⟩ := hnsrc
        have hpC' : p ∈ C' := (mem_coverL3_iff.mp hk₃).2.2 p hpk
        have hpdeg : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
            u₁ ∈ undirectedNeighborSet D p ∧ u₂ ∈ undirectedNeighborSet D p := by
          by_contra h1; push Not at h1
          have hp_only : ∀ u ∈ undirectedNeighborSet D p, u = k := fun u hu ↦
            by_contra fun huk ↦ h1 u k huk hu (mem_undirectedNeighborSet_iff.mpr (.inl hpk))
          have hp_src : D.IsSource p := fun q hqp ↦
            hD.isOriented hpk (hp_only q (mem_undirectedNeighborSet_iff.mpr (.inr hqp)) ▸ hqp)
          have hpC : p ∈ C := hpC'.resolve_right fun ⟨_, y', _, hy'p⟩ ↦ hp_src y' hy'p
          have hp₃ : p ∈ coverL3 D C := coverL3_eq D C ▸ ⟨hpC, fun u hu ↦ hp_only u hu ▸ hkC⟩
          obtain ⟨q, hqp, _⟩ := isSVCSupported_iff.mp (hC.isSVCSupported hp₃); exact hp_src q hqp
        have hwp : 2 ≤ w p := hdeg p hpdeg; refine isSVCSupported_iff.mpr ⟨p, hpk, ?_, hwp⟩
        by_cases hpJ : p ∈ J
        · exact .inr (hJ_L3 p hpJ)
        · have hpC : p ∈ C := hpC'.resolve_right hpJ
          rw [coverL2_union_coverL3_eq]; refine ⟨hpC', fun hp1 ↦ ?_⟩
          obtain ⟨_, q, hpq, hqC'⟩ := mem_coverL1_iff.mp hp1
          exact hL_not_L1 p ⟨mem_coverL1_iff.mpr ⟨hpC, q, hpq, fun hqC ↦ hqC' (.inl hqC)⟩, hwp⟩ hp1
      · have hyk_ne : y ≠ k := fun heq ↦ hD.isOriented (heq ▸ hyj) hjk
        exact isSVCSupported_iff.mpr ⟨j, hjk, .inr (hJ_L3 j hjJ),
          hdeg j ⟨y, k, hyk_ne, mem_undirectedNeighborSet_iff.mpr (.inr hyj),
            mem_undirectedNeighborSet_iff.mpr (.inl hjk)⟩⟩

/-- On finite `V`, if `(D, w)` has subsingleton in-neighborhoods and weight at least `2` on
vertices of undirected degree at least `2`, then any strong vertex cover `C` containing a vertex
`x ∈ L₁^D(C)` with `2 ≤ w x` strictly enlarges to a larger strong vertex cover. -/
theorem IsStrongVertexCover.exists_ssubset_of_mem_coverL1_of_subsingleton [Finite V]
    {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hin : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    (hdeg : ∀ v : V, 2 ≤ (undirectedNeighborSet D v).ncard → 2 ≤ w v) {C : Set V}
    (hC : IsStrongVertexCover D w C) {x : V} (hx : x ∈ coverL1 D C) (hwx : 2 ≤ w x) :
    ∃ C' : Set V, C ⊂ C' ∧ IsStrongVertexCover D w C' :=
  exists_ssubset_isStrongVertexCover_aux hD hin
    (fun v ⟨_, _, hne, hu₁, hu₂⟩ ↦ hdeg v (two_le_ncard_of_pair hne hu₁ hu₂)) hC hx hwx

private lemma exists_minimal_subset_weightPurePowerIdeal [Finite V] (R : Type*) [CommSemiring R]
    {D : Digraph V} {w : V → ℕ} {C' : Set V}
    (hle' : MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C') :
    ∃ C'' : Set V, C'' ⊆ C' ∧ Minimal (fun D' : Set V ↦
      MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w D') C'' := by
  let S : Set (Set V) := {C'' : Set V | C'' ⊆ C' ∧
    MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C''}
  obtain ⟨C'', hC''S, hC''min⟩ := (Set.toFinite S).exists_minimal ⟨C', Set.Subset.rfl, hle'⟩
  exact ⟨C'', hC''S.1, hC''S.2, fun D' hD' hD'sub ↦ hC''min ⟨hD'sub.trans hC''S.1, hD'⟩ hD'sub⟩

section FintypeEquivalence
variable [Fintype V]

private lemma inNeighborSet_subsingleton_of_inDegree_le_one {D : Digraph V}
    (hin : ∀ v : V, D.inDegree v ≤ 1) (v : V) : (D.inNeighborSet v).Subsingleton := by
  intro y₁ hy₁ y₂ hy₂; by_contra hne
  have := Digraph.inDegree_eq_ncard D v ▸ two_le_ncard_of_pair hne hy₁ hy₂; have := hin v; omega

/-- If `(D, w)` on `[Fintype V]` satisfies `∀ v, D.inDegree v ≤ 1` and
`∀ v, 2 ≤ undirectedDegree D v → 2 ≤ w v`, then any strong vertex cover `C` containing a vertex
`x ∈ L₁^D(C)` with `2 ≤ w x` strictly enlarges to a larger strong vertex cover. -/
theorem IsStrongVertexCover.exists_ssubset_of_mem_coverL1 {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hin : ∀ v : V, D.inDegree v ≤ 1)
    (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v) {C : Set V}
    (hC : IsStrongVertexCover D w C) {x : V} (hx : x ∈ coverL1 D C) (hwx : 2 ≤ w x) :
    ∃ C' : Set V, C ⊂ C' ∧ IsStrongVertexCover D w C' :=
  hC.exists_ssubset_of_mem_coverL1_of_subsingleton hD
    (inNeighborSet_subsingleton_of_inDegree_le_one hin)
    (fun v hv ↦ hdeg v (by rwa [undirectedDegree_def])) hx hwx

lemma existsUnique_outNeighbor_of_deg_one_source {D : Digraph V} (hor : D.IsOriented)
    {u : V} (hu_src : D.IsSource u) (hu_deg : undirectedDegree D u = 1) : ∃! y : V, D.Adj u y := by
  have hncard : (D.outNeighborSet u).ncard = 1 := by
    rw [← (isSource_iff_undirectedNeighborSet_eq_outNeighborSet hor).mp hu_src,
      ← undirectedDegree_def, hu_deg]
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hncard
  exact ⟨y, show y ∈ D.outNeighborSet u from hy ▸ Set.mem_singleton y,
    fun z hz ↦ Set.mem_singleton_iff.mp (hy ▸ hz)⟩

/-- Under `∀ v, D.inDegree v ≤ 1` and `∀ v, 2 ≤ undirectedDegree D v → 2 ≤ w v`, all
inclusion-minimal vertex sets `C` satisfying
`MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C` have the same cardinality. -/
theorem ncard_eq_of_minimal_weightPurePowerIdeal (R : Type*) [CommSemiring R] [Nontrivial R]
    {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hin : ∀ v : V, D.inDegree v ≤ 1) (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v)
    {C₁ C₂ : Set V}
    (h₁ : Minimal (fun C' : Set V ↦
      MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C') C₁)
    (h₂ : Minimal (fun C' : Set V ↦
      MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C') C₂) :
    C₁.ncard = C₂.ncard := by
  classical
  let P : Set V → Prop := fun C' ↦
    MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C'
  let S₀ : Set V := {u : V | D.IsSource u ∧ undirectedDegree D u = 1}
  let A : Set V := {v : V | 1 ≤ undirectedDegree D v}
  have hex_f : ∀ u : V, ∃ y : V, u ∈ S₀ → D.Adj u y ∧ ∀ z : V, D.Adj u z → z = y := fun u ↦
    if hu : u ∈ S₀ then
      let ⟨y, hy, huniq⟩ := existsUnique_outNeighbor_of_deg_one_source hD.isOriented hu.1 hu.2
      ⟨y, fun _ ↦ ⟨hy, huniq⟩⟩
    else ⟨u, fun h ↦ (hu h).elim⟩
  choose f hf_spec using hex_f
  have hf_adj : ∀ {u : V}, u ∈ S₀ → D.Adj u (f u) := fun {u} hu ↦ (hf_spec u hu).1
  have hf_uniq : ∀ {u z : V}, u ∈ S₀ → D.Adj u z → z = f u := fun {u z} hu huz ↦
    (hf_spec u hu).2 z huz
  have hdisj_S₀ : Disjoint S₀ (f '' S₀) := Set.disjoint_left.mpr fun v hv ⟨u, hu, hfu⟩ ↦
    hv.1 u (hfu ▸ hf_adj hu)
  have hinj_f : Set.InjOn f S₀ := fun u₁ hu₁ u₂ hu₂ heq ↦
    inNeighborSet_subsingleton_of_inDegree_le_one hin (f u₁) (hf_adj hu₁) (heq ▸ hf_adj hu₂)
  have hcard_formula : ∀ {C : Set V}, Minimal P C →
      C.ncard = (A \ (S₀ ∪ f '' S₀)).ncard + S₀.ncard := by
    intro C hmin
    have hcov := (weightedEdgeIdeal_le_weightPurePowerIdeal_iff hD.isLoopless hD.one_le_weight).mp
      hmin.prop
    have hC_sub_A : C ⊆ A := fun v hvC ↦ by
      by_contra hvA
      have hdeg0 : undirectedDegree D v = 0 := by change ¬ 1 ≤ undirectedDegree D v at hvA; omega
      have hemp : undirectedNeighborSet D v = ∅ :=
        (Set.ncard_eq_zero (s := undirectedNeighborSet D v) (Set.toFinite _)).mp
          (undirectedDegree_def D v ▸ hdeg0)
      have hle_sdiff : P (C \ {v}) := by
        dsimp only [P]
        rw [weightedEdgeIdeal_le_weightPurePowerIdeal_iff hD.isLoopless hD.one_le_weight]
        intro x y hxy
        have hxv : x ≠ v := fun heq ↦
          Set.notMem_empty y (hemp ▸ mem_undirectedNeighborSet_iff.mpr (.inl (heq ▸ hxy)))
        have hyv : y ≠ v := fun heq ↦
          Set.notMem_empty x (hemp ▸ mem_undirectedNeighborSet_iff.mpr (.inr (heq ▸ hxy)))
        exact (hcov hxy).imp (fun hy ↦ ⟨hy, hyv⟩) (fun ⟨hx, hwx⟩ ↦ ⟨⟨hx, hxv⟩, hwx⟩)
      exact (hmin.le_of_le hle_sdiff Set.sdiff_subset hvC).2 rfl
    have hrest_sub_C : A \ (S₀ ∪ f '' S₀) ⊆ C := fun v ⟨hvA, hvnot⟩ ↦ by
      have hv_nsrc : ¬ D.IsSource v := fun hsrc ↦ by
        have := hD.weight_eq_one_of_isSource hsrc
        have : undirectedDegree D v ≤ 1 := by by_contra hlt; have := hdeg v (by omega); omega
        exact hvnot (.inl ⟨hsrc, by change 1 ≤ _ at hvA; omega⟩)
      rw [Digraph.isSource_iff] at hv_nsrc; push Not at hv_nsrc; obtain ⟨u, huv⟩ := hv_nsrc
      have hwu_ne1 : w u ≠ 1 := fun hwu1 ↦ by
        have hle1 : undirectedDegree D u ≤ 1 := by by_contra hlt; have := hdeg u (by omega); omega
        have hv_mem : v ∈ undirectedNeighborSet D u := mem_undirectedNeighborSet_iff.mpr (.inl huv)
        have hpos : 1 ≤ undirectedDegree D u := undirectedDegree_def D u ▸
          Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩)
        have hdeg1 : undirectedDegree D u = 1 := by omega
        obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (undirectedDegree_def D u ▸ hdeg1)
        have hvy : v = y := Set.mem_singleton_iff.mp (hy ▸ hv_mem)
        have hu_src : D.IsSource u := fun z hzu ↦ by
          have hzy : z = y :=
            Set.mem_singleton_iff.mp (hy ▸ mem_undirectedNeighborSet_iff.mpr (.inr hzu))
          exact hD.isOriented huv (hzy.trans hvy.symm ▸ hzu)
        exact hvnot (.inr ⟨u, ⟨hu_src, hdeg1⟩, (hf_uniq ⟨hu_src, hdeg1⟩ huv).symm⟩)
      exact (hcov huv).resolve_right fun h ↦ hwu_ne1 h.2
    have hpair : ∀ {u : V}, u ∈ S₀ → (u ∈ C ↔ f u ∉ C) := fun {u} huS₀ ↦ by
      refine ⟨fun huC hfuC ↦ ?_, fun hfu_not ↦ ((hcov (hf_adj huS₀)).resolve_left hfu_not).1⟩
      have hle_sdiff : P (C \ {u}) := by
        dsimp only [P]
        rw [weightedEdgeIdeal_le_weightPurePowerIdeal_iff hD.isLoopless hD.one_le_weight]
        intro x y hxy; have hyu : y ≠ u := fun heq ↦ huS₀.1 x (heq ▸ hxy)
        exact if hxu : x = u then .inl ⟨hf_uniq huS₀ (hxu ▸ hxy) ▸ hfuC, hyu⟩
        else (hcov hxy).imp (fun hy ↦ ⟨hy, hyu⟩) (fun ⟨hx, hwx⟩ ↦ ⟨⟨hx, hxu⟩, hwx⟩)
      exact (hmin.le_of_le hle_sdiff Set.sdiff_subset huC).2 rfl
    have hsdiff_eq : C \ (S₀ ∪ f '' S₀) = A \ (S₀ ∪ f '' S₀) :=
      Set.Subset.antisymm (fun x hx ↦ ⟨hC_sub_A hx.1, hx.2⟩) (fun x hx ↦ ⟨hrest_sub_C hx, hx.2⟩)
    let g : V → V := fun u ↦ if u ∈ C then u else f u
    have hg_img : g '' S₀ = C ∩ (S₀ ∪ f '' S₀) := by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_union]; constructor
      · rintro ⟨u, huS₀, rfl⟩
        by_cases huC : u ∈ C
        · simp [g, huC, huS₀]
        · have hfuC : f u ∈ C := by rwa [← (hpair huS₀).not_left]
          dsimp only [g]; rw [ite_eq_right huC]; exact ⟨hfuC, .inr ⟨u, huS₀, rfl⟩⟩
      · rintro ⟨hxC, hxS₀ | ⟨u, huS₀, rfl⟩⟩
        · exact ⟨x, hxS₀, by simp [g, hxC]⟩
        · have hu_notC : u ∉ C := fun huC ↦ (hpair huS₀).mp huC hxC
          exact ⟨u, huS₀, by simp [g, hu_notC]⟩
    have hg_inj : Set.InjOn g S₀ := by
      intro u₁ hu₁ u₂ hu₂ heq; dsimp [g] at heq; split_ifs at heq with h1 h2
      · exact heq
      · exact False.elim (Set.disjoint_left.mp hdisj_S₀ hu₁ (heq ▸ ⟨u₂, hu₂, rfl⟩))
      · exact False.elim (Set.disjoint_left.mp hdisj_S₀ hu₂ (heq.symm ▸ ⟨u₁, hu₁, rfl⟩))
      · exact hinj_f hu₁ hu₂ heq
    rw [← Set.sdiff_union_inter C (S₀ ∪ f '' S₀), Set.ncard_union_eq
      (Set.disjoint_of_subset_right Set.inter_subset_right disjoint_sdiff_self_left)
      (Set.toFinite _) (Set.toFinite _), hsdiff_eq, ← hg_img, hg_inj.ncard_image]
  rw [hcard_formula h₁, hcard_formula h₂]

/-- Under `∀ v, D.inDegree v ≤ 1` and `∀ v, 2 ≤ undirectedDegree D v → 2 ≤ w v`, `C` is a maximal
strong vertex cover of `(D, w)` if and only if `C` is inclusion-minimal among vertex subsets
satisfying `MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C`. -/
theorem isMaximalStrongVertexCover_iff_minimal_weightPurePowerIdeal (R : Type*) [CommSemiring R]
    [Nontrivial R] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hin : ∀ v : V, D.inDegree v ≤ 1) (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v)
    {C : Set V} : IsMaximalStrongVertexCover D w C ↔
      Minimal (fun C' : Set V ↦
        MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C') C := by
  refine ⟨fun hC ↦ ?_, isMaximalStrongVertexCover_of_minimal_weightPurePowerIdeal R hD⟩
  have hle : MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C := by
    rw [weightedEdgeIdeal_le_weightPurePowerIdeal_iff hD.isLoopless hD.one_le_weight]
    intro u v huv; by_cases hv : v ∈ C
    · exact .inl hv
    · have hu : u ∈ C := (hC.isVertexCover.mem_or_mem huv).resolve_right hv
      have hu₁ : u ∈ coverL1 D C := mem_coverL1_iff.mpr ⟨hu, v, huv, hv⟩
      have hwu1 : w u = 1 := by
        by_contra hne1; have hwu2 : 2 ≤ w u := by have := hD.one_le_weight u; omega
        obtain ⟨C', hssub, hC'⟩ :=
          hC.isStrongVertexCover.exists_ssubset_of_mem_coverL1 hD hin hdeg hu₁ hwu2
        exact hssub.ne (hC.eq_of_subset hC' hssub.subset).symm
      exact .inr ⟨hu, hwu1⟩
  refine ⟨hle, fun C' hle' hsub ↦ ?_⟩
  obtain ⟨C'', hC''sub, hmin''⟩ := exists_minimal_subset_weightPurePowerIdeal R hle'
  exact ((isMaximalStrongVertexCover_of_minimal_weightPurePowerIdeal R hD hmin'').subset_of_subset
    hC.isStrongVertexCover (hC''sub.trans hsub)).trans hC''sub

/-- Under `∀ v, D.inDegree v ≤ 1` and `∀ v, 2 ≤ undirectedDegree D v → 2 ≤ w v`, all maximal strong
vertex covers of `(D, w)` have the same cardinality. -/
theorem IsMaximalStrongVertexCover.ncard_eq_of_inDegree_le_one {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (hin : ∀ v : V, D.inDegree v ≤ 1)
    (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v) {C₁ C₂ : Set V}
    (h₁ : IsMaximalStrongVertexCover D w C₁) (h₂ : IsMaximalStrongVertexCover D w C₂) :
    C₁.ncard = C₂.ncard :=
  ncard_eq_of_minimal_weightPurePowerIdeal ℚ hD hin hdeg
    ((isMaximalStrongVertexCover_iff_minimal_weightPurePowerIdeal ℚ hD hin hdeg).mp h₁)
    ((isMaximalStrongVertexCover_iff_minimal_weightPurePowerIdeal ℚ hD hin hdeg).mp h₂)

/-- Under `∀ v, D.inDegree v ≤ 1` and `∀ v, 2 ≤ undirectedDegree D v → 2 ≤ w v`, `C` is a maximal
strong vertex cover of `(D, w)` if and only if
`MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C` and `C.ncard` attains the
global minimum cardinality among all such vertex subsets. -/
theorem isMaximalStrongVertexCover_iff_min_ncard_weightPurePowerIdeal (R : Type*) [CommSemiring R]
    [Nontrivial R] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hin : ∀ v : V, D.inDegree v ≤ 1) (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v)
    {C : Set V} : IsMaximalStrongVertexCover D w C ↔
      MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C ∧
        ∀ C' : Set V, MvPolynomial.weightedEdgeIdeal R D w ≤ weightPurePowerIdeal R w C' →
          C.ncard ≤ C'.ncard := by
  refine ⟨fun hC ↦ ?_, fun ⟨hle, hcard⟩ ↦
    isMaximalStrongVertexCover_of_min_ncard_weightPurePowerIdeal R hD hle hcard⟩
  have hmin := (isMaximalStrongVertexCover_iff_minimal_weightPurePowerIdeal R hD hin hdeg).mp hC
  refine ⟨hmin.prop, fun C' hle' ↦ ?_⟩
  obtain ⟨C'', hC''sub, hmin''⟩ := exists_minimal_subset_weightPurePowerIdeal R hle'
  rw [ncard_eq_of_minimal_weightPurePowerIdeal R hD hin hdeg hmin hmin'']
  exact Set.ncard_le_ncard hC''sub (Set.toFinite C')

end FintypeEquivalence
end EnlargementAndEquivalence

end Papers.arxiv_2205_03765
