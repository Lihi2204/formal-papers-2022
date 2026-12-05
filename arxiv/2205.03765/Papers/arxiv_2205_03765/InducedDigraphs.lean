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

/-!
# Symbolic Powers of Induced Weighted Oriented Graphs

Symbolic-ordinary power inequality transfer from induced weighted oriented subdigraphs `(D', w')`
to `(D, w)` under uniqueness of relative-maximal strong subcovers (`HasUniqueMaxStrongSubcover`).

## Main declarations

- `HasUniqueMaxStrongSubcover`, `hasUniqueMaxStrongSubcover_iff_subsingleton_maximal`,
  `exists_isMaximalStrongVertexCover_map_coverSubIdeal_le`,
  `map_rename_assocSymbolicPow_weightedEdgeIdeal_le`,
  `assocSymbolicPow_eq_pow_induce_of_eq_pow`, `assocSymbolicPow_ne_pow_of_induce`.

## Source correspondence

Formalizes Theorem 4.3 of Mousumi Mandal and Dipak Kumar Pradhan, *Properties
of symbolic powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

- Section 4 (`\label{induced}` in `arXiv:2205.03765v1`): the literal quantifier phrasing "every
  strong vertex cover of `D'` contained in `C` is subset of at most one maximal strong vertex cover
  of `D'` contained in `C`" holds vacuously whenever the strong vertex covers of `D'` form an
  antichain, and is refuted on `figTwoDigraph` by
  `literal_subcover_uniqueness_figTwo_and_counterexample`. The intended condition proved in the text
  is `HasUniqueMaxStrongSubcover D w T`, under which `assocSymbolicPow_ne_pow_of_induce` holds
  unconditionally.
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 1. Strong subcover uniqueness and symbolic power transfer -/

section InducedTransfer
variable {V : Type*}

/-- Every maximal strong vertex cover `C` of `(D, w)` admits a greatest strong vertex cover `C₀` of
`(D.induce T, inducedWeight D w T)` inside `Subtype.val ⁻¹' C`. -/
def HasUniqueMaxStrongSubcover (D : Digraph V) (w : V → ℕ) (T : Set V) : Prop :=
  ∀ ⦃C : Set V⦄, IsMaximalStrongVertexCover D w C →
    ∃ C₀ : Set T, C₀ ⊆ Subtype.val ⁻¹' C ∧
      IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₀ ∧
      ∀ ⦃C₁ : Set T⦄, IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₁ →
        C₁ ⊆ Subtype.val ⁻¹' C → C₁ ⊆ C₀

lemma hasUniqueMaxStrongSubcover_def (D : Digraph V) (w : V → ℕ) (T : Set V) :
    HasUniqueMaxStrongSubcover D w T =
      ∀ ⦃C : Set V⦄, IsMaximalStrongVertexCover D w C →
        ∃ C₀ : Set T, C₀ ⊆ Subtype.val ⁻¹' C ∧
          IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₀ ∧
          ∀ ⦃C₁ : Set T⦄, IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₁ →
            C₁ ⊆ Subtype.val ⁻¹' C → C₁ ⊆ C₀ := Eq.refl _

@[grind =] theorem hasUniqueMaxStrongSubcover_iff {D : Digraph V} {w : V → ℕ} {T : Set V} :
    HasUniqueMaxStrongSubcover D w T ↔
      ∀ ⦃C : Set V⦄, IsMaximalStrongVertexCover D w C →
        ∃ C₀ : Set T, C₀ ⊆ Subtype.val ⁻¹' C ∧
          IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₀ ∧
          ∀ ⦃C₁ : Set T⦄, IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₁ →
            C₁ ⊆ Subtype.val ⁻¹' C → C₁ ⊆ C₀ := .rfl

/-- On a finite loopless digraph, `HasUniqueMaxStrongSubcover D w T` holds iff for each maximal
strong vertex cover `C` of `(D, w)`, there is at most one inclusion-maximal strong vertex cover of
`(D.induce T, inducedWeight D w T)` contained in `Subtype.val ⁻¹' C`. -/
theorem hasUniqueMaxStrongSubcover_iff_subsingleton_maximal [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) {w : V → ℕ} {T : Set V} :
    HasUniqueMaxStrongSubcover D w T ↔
      ∀ ⦃C : Set V⦄, IsMaximalStrongVertexCover D w C →
        {C₀ : Set T | Maximal (fun C' : Set T ↦
          IsStrongVertexCover (D.induce T) (inducedWeight D w T) C' ∧
            C' ⊆ Subtype.val ⁻¹' C) C₀}.Subsingleton := by
  let P : Set V → Set T → Prop := fun C C' ↦
    IsStrongVertexCover (D.induce T) (inducedWeight D w T) C' ∧ C' ⊆ Subtype.val ⁻¹' C
  refine ⟨fun huniq C hC C₁ hC₁ C₂ hC₂ ↦ ?_, fun hsub C hC ↦ ?_⟩
  · obtain ⟨C₀, hC₀sub, hC₀str, hC₀max⟩ := huniq hC
    have h₁ := Set.Subset.antisymm (hC₀max hC₁.1.1 hC₁.1.2)
      (hC₁.2 ⟨hC₀str, hC₀sub⟩ (hC₀max hC₁.1.1 hC₁.1.2))
    have h₂ := Set.Subset.antisymm (hC₀max hC₂.1.1 hC₂.1.2)
      (hC₂.2 ⟨hC₀str, hC₀sub⟩ (hC₀max hC₂.1.1 hC₂.1.2))
    exact h₁.trans h₂.symm
  · obtain ⟨C₀, hC₀sub, hC₀str, hC₀rel⟩ :=
      (hC.isVertexCover.induce T).exists_maximal_isStrongVertexCover_subset (hloop.induce T)
        (w := inducedWeight D w T)
    have hC₀max : Maximal (P C) C₀ := ⟨⟨hC₀str, hC₀sub⟩, fun C'' hC'' hle ↦
      by_contra fun hnot ↦ hC₀rel C'' hC''.1 hC''.2 (lt_of_le_of_ne hle
        fun heq ↦ hnot (heq ▸ Set.Subset.rfl))⟩
    refine ⟨C₀, hC₀sub, hC₀str, fun C₁ hC₁str hC₁sub ↦ ?_⟩
    obtain ⟨C₂, hC₂S, hC₂maxS⟩ :=
      (Set.toFinite {C'' : Set T | C₁ ⊆ C'' ∧ P C C''}).exists_maximal
        ⟨C₁, Set.Subset.rfl, hC₁str, hC₁sub⟩
    have hC₂max : Maximal (P C) C₂ :=
      ⟨hC₂S.2, fun C'' hC'' hle ↦ hC₂maxS ⟨hC₂S.1.trans hle, hC''⟩ hle⟩
    exact (hsub hC hC₂max hC₀max) ▸ hC₂S.1

private lemma mem_subcover_of_mem_coverL1_union_coverL2 {D' : Digraph V} {C₀ Ct : Set V}
    (hC₀vc : IsVertexCover D' C₀) (hsub : C₀ ⊆ Ct) {x : V}
    (hx : x ∈ coverL1 D' Ct ∪ coverL2 D' Ct) : x ∈ C₀ := by
  by_contra hxC₀
  have hN := ((isVertexCover_iff_undirectedNeighborSet_subset.mp hC₀vc) x hxC₀).trans hsub
  have hxCt : x ∈ Ct := hx.elim (fun h ↦ coverL1_subset D' Ct h) (fun h ↦ coverL2_subset D' Ct h)
  have hx₃ : x ∈ coverL3 D' Ct := coverL3_eq D' Ct ▸ ⟨hxCt, hN⟩
  exact hx.elim (fun h₁ ↦ Set.disjoint_left.mp (disjoint_coverL1_coverL3 D' Ct) h₁ hx₃)
    (fun h₂ ↦ Set.disjoint_left.mp (disjoint_coverL2_coverL3 D' Ct) h₂ hx₃)

private lemma not_isVertexCover_notMem_coverL3_of_greatest [Finite V] {D : Digraph V}
    {w : V → ℕ} {T : Set V} (hloopT : (D.induce T).IsLoopless) {C : Set V} {C₀ : Set T}
    (hC₀max : ∀ ⦃C₁ : Set T⦄, IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₁ →
      C₁ ⊆ Subtype.val ⁻¹' C → C₁ ⊆ C₀)
    {C₂ : Set T} (hC₂vc : IsVertexCover (D.induce T) C₂) (hC₂sub : C₂ ⊆ Subtype.val ⁻¹' C)
    {j : T} (hjC₂ : j ∈ C₂) (hjL3 : j ∉ coverL3 (D.induce T) C₂) (hjC₀ : j ∉ C₀) : False := by
  obtain ⟨C'', hC''sub, hC''str, hjC''⟩ :=
    hC₂vc.exists_isStrongVertexCover_subset_mem hloopT (inducedWeight D w T) hjC₂ hjL3
  exact hjC₀ (hC₀max hC''str (hC''sub.trans hC₂sub) hjC'')

private lemma not_neighbor_sdiff_subset_ambient [Finite V] {D : Digraph V} {w : V → ℕ}
    {T : Set V} (hloopT : (D.induce T).IsLoopless) {C : Set V} {C₀ : Set T}
    (hC₀sub : C₀ ⊆ Subtype.val ⁻¹' C) (hC₀vc : IsVertexCover (D.induce T) C₀)
    (hC₀max : ∀ ⦃C₁ : Set T⦄, IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₁ →
      C₁ ⊆ Subtype.val ⁻¹' C → C₁ ⊆ C₀)
    {x j : T} (hjN : j ∈ undirectedNeighborSet (D.induce T) x) (hjC₀ : j ∉ C₀)
    (hNsub : undirectedNeighborSet (D.induce T) x \ C₀ ⊆ Subtype.val ⁻¹' C) : False := by
  classical
  let D' := D.induce T; let C₁ : Set T := C₀ ∪ (undirectedNeighborSet D' x \ C₀)
  have hC₁sub : C₁ ⊆ Subtype.val ⁻¹' C := Set.union_subset hC₀sub hNsub
  have hC₂vc : IsVertexCover D' (C₁ \ {x}) := isVertexCover_iff.mpr fun u v huv ↦ by
    have hne := hloopT.ne_of_adj huv
    by_cases hux : u = x
    · subst hux; exact .inr ⟨if hv : v ∈ C₀ then .inl hv
        else .inr ⟨mem_undirectedNeighborSet_iff.mpr (.inl huv), hv⟩, hne.symm⟩
    · by_cases hvx : v = x
      · subst hvx; exact .inl ⟨if hu : u ∈ C₀ then .inl hu
          else .inr ⟨mem_undirectedNeighborSet_iff.mpr (.inr huv), hu⟩, hne⟩
      · exact (hC₀vc.mem_or_mem huv).imp (fun hu ↦ ⟨.inl hu, hux⟩) (fun hv ↦ ⟨.inl hv, hvx⟩)
  have hj_ne : j ≠ x := (mem_undirectedNeighborSet_iff.mp hjN).elim
    (fun hxj ↦ (hloopT.ne_of_adj hxj).symm) hloopT.ne_of_adj
  have hj_not_L3 : j ∉ coverL3 D' (C₁ \ {x}) := fun hj₃ ↦
    ((coverL3_eq D' (C₁ \ {x}) ▸ hj₃).2 ((mem_undirectedNeighborSet_iff.mp hjN).elim
      (fun hxj ↦ mem_undirectedNeighborSet_iff.mpr (.inr hxj))
      (fun hjx ↦ mem_undirectedNeighborSet_iff.mpr (.inl hjx)))).2 rfl
  exact not_isVertexCover_notMem_coverL3_of_greatest hloopT hC₀max hC₂vc
    (Set.sdiff_subset.trans hC₁sub) ⟨.inr ⟨hjN, hjC₀⟩, hj_ne⟩ hj_not_L3 hjC₀

private lemma mem_coverL1_union_coverL2_ambient [Finite V] {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) {T : Set V} {C : Set V} {C₀ Ct : Set T}
    (hC₀sub : C₀ ⊆ Subtype.val ⁻¹' C)
    (hC₀ : IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₀)
    (hC₀max : ∀ ⦃C₁ : Set T⦄, IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₁ →
      C₁ ⊆ Subtype.val ⁻¹' C → C₁ ⊆ C₀)
    (hsub : C₀ ⊆ Ct) {x : T} (hx : x ∈ coverL1 (D.induce T) Ct ∪ coverL2 (D.induce T) Ct) :
    x.1 ∈ coverL1 D C ∪ coverL2 D C := by
  let D' := D.induce T
  have hxC₀ : x ∈ C₀ := mem_subcover_of_mem_coverL1_union_coverL2 hC₀.isVertexCover hsub hx
  refine (coverL1_union_coverL2_union_coverL3 D C ▸ hC₀sub hxC₀).resolve_right fun hx₃ ↦ ?_
  have hx_not_L3 : x ∉ coverL3 D' Ct := fun h₃ ↦ hx.elim
    (Set.disjoint_left.mp (disjoint_coverL1_coverL3 D' Ct) · h₃)
    (Set.disjoint_left.mp (disjoint_coverL2_coverL3 D' Ct) · h₃)
  obtain ⟨j, hjN, hjCt⟩ := Set.not_subset.mp fun hN ↦ hx_not_L3 (coverL3_eq D' Ct ▸ ⟨hsub hxC₀, hN⟩)
  refine not_neighbor_sdiff_subset_ambient (hD.induce T).isLoopless hC₀sub hC₀.isVertexCover
    hC₀max hjN (fun hj ↦ hjCt (hsub hj)) fun u ⟨huN, _⟩ ↦ ?_
  have hND : undirectedNeighborSet D x.1 ⊆ C := (coverL3_eq D C ▸ hx₃).2
  exact (mem_undirectedNeighborSet_iff.mp huN).elim
    (fun hxu ↦ hND (mem_undirectedNeighborSet_iff.mpr (.inl (Digraph.induce_adj.mp hxu))))
    (fun hux ↦ hND (mem_undirectedNeighborSet_iff.mpr (.inr (Digraph.induce_adj.mp hux))))

private lemma mem_coverL1_ambient_of_two_le_weight [Finite V] {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) {T : Set V} {C : Set V} {C₀ Ct : Set T}
    (hC₀sub : C₀ ⊆ Subtype.val ⁻¹' C)
    (hC₀ : IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₀)
    (hC₀max : ∀ ⦃C₁ : Set T⦄, IsStrongVertexCover (D.induce T) (inducedWeight D w T) C₁ →
      C₁ ⊆ Subtype.val ⁻¹' C → C₁ ⊆ C₀)
    (hsub : C₀ ⊆ Ct) {x : T} (hx : x ∈ coverL1 (D.induce T) Ct) (hwx : 2 ≤ w x.1) :
    x.1 ∈ coverL1 D C := by
  classical
  let D' := D.induce T; let w' := inducedWeight D w T
  have hloopT : D'.IsLoopless := (hD.induce T).isLoopless
  have hxC₀ : x ∈ C₀ := mem_subcover_of_mem_coverL1_union_coverL2 hC₀.isVertexCover hsub (.inl hx)
  by_contra hx_not_L1
  obtain ⟨_, j₁, hxj₁, hj₁Ct⟩ := mem_coverL1_iff.mp hx
  have hj₁C₀ : j₁ ∉ C₀ := fun hj ↦ hj₁Ct (hsub hj)
  have hout_sub : D'.outNeighborSet x \ C₀ ⊆ Subtype.val ⁻¹' C := fun u ⟨hu_out, _⟩ ↦
    by_contra fun huC ↦ hx_not_L1 (mem_coverL1_iff.mpr
      ⟨hC₀sub hxC₀, u.1, Digraph.induce_adj.mp (Digraph.mem_outNeighborSet_iff.mp hu_out), huC⟩)
  by_cases hx_src : D'.IsSource x
  · exact not_neighbor_sdiff_subset_ambient hloopT hC₀sub hC₀.isVertexCover hC₀max
      (mem_undirectedNeighborSet_iff.mpr (.inl hxj₁)) hj₁C₀
      ((isSource_iff_undirectedNeighborSet_eq_outNeighborSet (hD.induce T).isOriented).mp
        hx_src ▸ hout_sub)
  · have hw'x : 2 ≤ w' x := by
      rw [show w' x = w x.1 from inducedWeight_of_not_isSource hx_src]; omega
    let J : Set T := D'.outNeighborSet x \ C₀; let C₁ : Set T := C₀ ∪ J
    have hj₁J : j₁ ∈ J := ⟨Digraph.mem_outNeighborSet_iff.mpr hxj₁, hj₁C₀⟩
    have hC₁sub : C₁ ⊆ Subtype.val ⁻¹' C := Set.union_subset hC₀sub hout_sub
    have hC₁vc : IsVertexCover D' C₁ := isVertexCover_iff.mpr fun u v huv ↦
      (hC₀.isVertexCover.mem_or_mem huv).imp .inl .inl
    have hx_23_C₁ : x ∈ coverL2 D' C₁ ∪ coverL3 D' C₁ := by
      rw [coverL2_union_coverL3_eq]; refine ⟨.inl hxC₀, fun hxL₁ ↦ ?_⟩
      obtain ⟨_, z, hxz, hzC₁⟩ := mem_coverL1_iff.mp hxL₁
      exact hzC₁ (if hz0 : z ∈ C₀ then .inl hz0
        else .inr ⟨Digraph.mem_outNeighborSet_iff.mpr hxz, hz0⟩)
    by_cases hC₁str : IsStrongVertexCover D' w' C₁
    · exact hj₁C₀ (hC₀max hC₁str hC₁sub (.inr hj₁J))
    · rw [isStrongVertexCover_iff, not_and_or] at hC₁str
      rcases hC₁str with hnotvc | hnotall
      · exact hnotvc hC₁vc
      · push Not at hnotall; obtain ⟨k, hkL3, hk_nosvc⟩ := hnotall
        have hkC₀ : k ∈ C₀ := (coverL3_subset D' C₁ hkL3).resolve_right fun hkJ ↦
          hk_nosvc (isSVCSupported_iff.mpr
            ⟨x, Digraph.mem_outNeighborSet_iff.mp hkJ.1, hx_23_C₁, hw'x⟩)
        have hk_not_L3_C₀ : k ∉ coverL3 D' C₀ := fun hk₀ ↦
          hk_nosvc (IsSVCSupported.mono_cover Set.subset_union_left hk₀ (hC₀.isSVCSupported hk₀)).2
        obtain ⟨jt, hjtNk, hjtC₀⟩ := Set.not_subset.mp fun hNk ↦
          hk_not_L3_C₀ (coverL3_eq D' C₀ ▸ ⟨hkC₀, hNk⟩)
        have hjt_ne_k : jt ≠ k := (mem_undirectedNeighborSet_iff.mp hjtNk).elim
          (fun hkj ↦ (hloopT.ne_of_adj hkj).symm) hloopT.ne_of_adj
        have hjt_not_L3 : jt ∉ coverL3 D' (C₁ \ {k}) := fun hj₃ ↦
          ((coverL3_eq D' (C₁ \ {k}) ▸ hj₃).2 ((mem_undirectedNeighborSet_iff.mp hjtNk).elim
            (fun hkj ↦ mem_undirectedNeighborSet_iff.mpr (.inr hkj))
            (fun hjk ↦ mem_undirectedNeighborSet_iff.mpr (.inl hjk)))).2 rfl
        exact not_isVertexCover_notMem_coverL3_of_greatest hloopT hC₀max
          (hC₁vc.sdiff_singleton_of_mem_coverL3 hloopT hkL3) (Set.sdiff_subset.trans hC₁sub)
          ⟨(coverL3_eq D' C₁ ▸ hkL3).2 hjtNk, hjt_ne_k⟩ hjt_not_L3 hjtC₀

/-- Under `HasUniqueMaxStrongSubcover D w T`, for each maximal strong vertex cover `C` of `(D, w)`
there exists a maximal strong vertex cover `Ct` of `(D.induce T, inducedWeight D w T)` whose
sub-cover ideal maps into `coverSubIdeal R D w C` under `MvPolynomial.rename Subtype.val`. -/
theorem exists_isMaximalStrongVertexCover_map_coverSubIdeal_le (R : Type*) [CommSemiring R]
    [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {T : Set V} (huniq : HasUniqueMaxStrongSubcover D w T)
    {C : Set V} (hC : IsMaximalStrongVertexCover D w C) :
    ∃ Ct : Set T, IsMaximalStrongVertexCover (D.induce T) (inducedWeight D w T) Ct ∧
      (coverSubIdeal R (D.induce T) (inducedWeight D w T) Ct).map
          (MvPolynomial.rename (Subtype.val : T → V)).toRingHom ≤ coverSubIdeal R D w C := by
  let D' := D.induce T; let w' := inducedWeight D w T
  have hD' : IsWeightedOrientedGraph D' w' := hD.induce T
  obtain ⟨C₀, hC₀sub, hC₀, hC₀max⟩ := huniq hC
  obtain ⟨Ct, hsub, hCt⟩ := hC₀.exists_subset_isMaximalStrongVertexCover
  refine ⟨Ct, hCt, ?_⟩
  rw [coverSubIdeal_eq_of_isVertexCover R hD'.isLoopless hD'.one_le_weight hCt.isVertexCover,
    Ideal.map_sup, Ideal.map_sup]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨x, hxL1, rfl⟩, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, SetLike.mem_coe]
    rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover]
    by_cases hwx : 2 ≤ w x.1
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span
        ⟨x.1, mem_coverL1_ambient_of_two_le_weight hD hC₀sub hC₀ hC₀max hsub hxL1 hwx, rfl⟩))
    · have hwx1 : w x.1 = 1 := by have := hD.one_le_weight x.1; omega
      rcases mem_coverL1_union_coverL2_ambient hD hC₀sub hC₀ hC₀max hsub (.inl hxL1) with hx1 | hx2
      · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨x.1, hx1, rfl⟩))
      · exact Ideal.mem_sup_left (Ideal.mem_sup_right
          (Ideal.subset_span ⟨x.1, hx2, by rw [hwx1, pow_one]⟩))
  · rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨x, hxL2, rfl⟩, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, MvPolynomial.rename_X,
      SetLike.mem_coe]
    obtain ⟨_, _, y, hyx, _⟩ := mem_coverL2_iff.mp hxL2
    have hw'x : w' x = w x.1 := inducedWeight_of_not_isSource fun hs ↦ hs.not_adj y hyx
    rcases mem_coverL1_union_coverL2_ambient hD hC₀sub hC₀ hC₀max hsub (.inr hxL2) with hx1 | hx2
    · have hX : (MvPolynomial.X x.1 : MvPolynomial V R) ∈ coverSubIdeal R D w C := by
        rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover]
        exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨x.1, hx1, rfl⟩))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hD'.one_le_weight x))
      rw [hk, pow_succ]; exact Ideal.mul_mem_left _ _ hX
    · rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨x.1, hx2, by rw [hw'x]⟩))
  · rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨x, y, hxy, _, _, rfl⟩, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, MvPolynomial.rename_X,
      SetLike.mem_coe]
    rw [show w' y = w y.1 from inducedWeight_of_not_isSource fun hs ↦ hs.not_adj x hxy]
    exact weightedEdgeIdeal_le_coverSubIdeal R hD.one_le_weight C
      (MvPolynomial.weightedEdgeMonomial_def R w x.1 y.1 ▸
        MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w (Digraph.induce_adj.mp hxy))

/-- Under `HasUniqueMaxStrongSubcover D w T`, mapping the `s`-th symbolic power of the induced
weighted edge ideal along `MvPolynomial.rename Subtype.val` lands inside the `s`-th symbolic power
of `MvPolynomial.weightedEdgeIdeal R D w`. -/
theorem map_rename_assocSymbolicPow_weightedEdgeIdeal_le (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {T : Set V} (huniq : HasUniqueMaxStrongSubcover D w T) (s : ℕ) :
    (assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) s).map
        (MvPolynomial.rename (Subtype.val : T → V)).toRingHom ≤
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s := by
  rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD s]
  refine le_iInf₂ fun C hC ↦ ?_
  obtain ⟨Ct, hCt, hmap_le⟩ := exists_isMaximalStrongVertexCover_map_coverSubIdeal_le R hD huniq hC
  have hle_Ct : assocSymbolicPow
      (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) s ≤
      coverSubIdeal R (D.induce T) (inducedWeight D w T) Ct ^ s := by
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R (hD.induce T) s]
    exact iInf₂_le Ct hCt
  exact (Ideal.map_mono hle_Ct).trans
    ((Ideal.map_pow _ _ s).trans_le (Ideal.pow_right_mono hmap_le s))

/-- Under `HasUniqueMaxStrongSubcover D w T`, symbolic-ordinary power equality at `s` passes from
`(D, w)` to `(D.induce T, inducedWeight D w T)`. -/
theorem assocSymbolicPow_eq_pow_induce_of_eq_pow (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {T : Set V} (huniq : HasUniqueMaxStrongSubcover D w T) {s : ℕ}
    (heq : assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s =
      MvPolynomial.weightedEdgeIdeal R D w ^ s) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) s =
      MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T) ^ s := by
  refine le_antisymm ?_ (pow_le_assocSymbolicPow _ s)
  have hle := Ideal.map_le_iff_le_comap.mp
    (map_rename_assocSymbolicPow_weightedEdgeIdeal_le R hD huniq s)
  rwa [heq, comap_rename_weightedEdgeIdeal_pow_eq R hD.isLoopless hD.one_le_weight T s] at hle

/-- Under `HasUniqueMaxStrongSubcover D w T`, symbolic-ordinary power inequality at `s` lifts from
the induced weighted oriented graph `(D.induce T, inducedWeight D w T)` to `(D, w)`. -/
theorem assocSymbolicPow_ne_pow_of_induce (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {T : Set V} (huniq : HasUniqueMaxStrongSubcover D w T) {s : ℕ}
    (hne : assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) s ≠
      MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T) ^ s) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s ≠
      MvPolynomial.weightedEdgeIdeal R D w ^ s :=
  fun heq ↦ hne (assocSymbolicPow_eq_pow_induce_of_eq_pow R hD huniq heq)

end InducedTransfer

end Papers.arxiv_2205_03765
