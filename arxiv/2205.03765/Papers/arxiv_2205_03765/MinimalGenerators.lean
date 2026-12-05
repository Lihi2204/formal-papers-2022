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

public import Papers.arxiv_2205_03765.CoverIdeals

/-!
# Minimal Generators of Sub-Cover Ideals, Sink Trivialization, and Induced Subdigraph Restriction

Explicit generating sets and minimal monomial bases of `coverSubIdeal R D w C`, polynomial
restriction along induced subdigraphs `D.induce T`, invariance of symbolic-ordinary power equality
under sink-weight trivialization, and the induced length-3 path symbolic-ordinary inequality.

## Main declarations

- **Minimal generators of `coverSubIdeal`**: `coverSubIdealGenExponents`,
  `coverSubIdeal_eq_of_isVertexCover`, `IsMaximalStrongVertexCover.coverSubIdeal_eq`,
  `minimalMonomialExponents_coverSubIdeal`.
- **Induced subdigraph polynomial restriction**:
  `map_rename_weightedEdgeIdeal_induce_eq_deleteVertices`,
  `map_rename_weightedEdgeIdeal_induce_le`,
  `comap_rename_weightedEdgeIdeal_pow_eq`.
- **Sink-weight trivialization**: `sinkTrivialWeight`,
  `IsWeightedOrientedGraph.sinkTrivialWeight`,
  `assocSymbolicPow_eq_pow_sinkTrivialWeight_iff`.
- **Length-3 induced path obstruction**: `assocSymbolicPow_three_ne_pow_of_induced_path_three`,
  `assocSymbolicPow_three_ne_pow_of_inDegree_le_one`.

## Source correspondence

Formalizes Section 3 minimal generator formula and Section 2 preliminary comparison lemmas of
Mousumi Mandal and Dipak Kumar Pradhan, *Properties of symbolic powers of edge ideals of weighted
oriented graphs*, `arXiv:2205.03765v1`: `\label{minimalgenerator}`, and
`\label{atmost}`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_03765

/-! ### 1. Explicit generators and minimal monomial basis of `coverSubIdeal` -/

section MinimalGenerators
variable {V : Type*}

/-- Exponent set of minimal monomial generators of `coverSubIdeal R D w C`:
`single x 1` for `x ∈ L₁^D(C)`, `single x (w x)` for `x ∈ L₂^D(C)`, and
`weightedEdgeExponent w x y` for arcs `(x, y)` with `y ∈ L₃^D(C)` and either
`x ∈ L₂^D(C)` with `2 ≤ w x` or `x ∈ L₃^D(C)`. -/
noncomputable def coverSubIdealGenExponents (D : Digraph V) (w : V → ℕ) (C : Set V) :
    Set (V →₀ ℕ) :=
  ((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
  ((fun x : V ↦ Finsupp.single x (w x)) '' coverL2 D C) ∪
  {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
    ((x ∈ coverL2 D C ∧ 2 ≤ w x) ∨ x ∈ coverL3 D C) ∧
    y ∈ coverL3 D C ∧ α = MvPolynomial.weightedEdgeExponent w x y}

lemma coverSubIdealGenExponents_def (D : Digraph V) (w : V → ℕ) (C : Set V) :
    coverSubIdealGenExponents D w C =
      ((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
      ((fun x : V ↦ Finsupp.single x (w x)) '' coverL2 D C) ∪
      {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
        ((x ∈ coverL2 D C ∧ 2 ≤ w x) ∨ x ∈ coverL3 D C) ∧
        y ∈ coverL3 D C ∧ α = MvPolynomial.weightedEdgeExponent w x y} := Eq.refl _

/-- Explicit ideal presentation of `coverSubIdeal R D w C` for any vertex cover `C` of a finite
loopless digraph with positive vertex weights. -/
theorem coverSubIdeal_eq_of_isVertexCover (R : Type*) [CommSemiring R] [Finite V]
    {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    {C : Set V} (hC : IsVertexCover D C) :
    coverSubIdeal R D w C =
      Ideal.span (MvPolynomial.X '' coverL1 D C) ⊔
      Ideal.span {m : MvPolynomial V R | ∃ x ∈ coverL2 D C, m = MvPolynomial.X x ^ w x} ⊔
      Ideal.span {m : MvPolynomial V R | ∃ x y : V, D.Adj x y ∧
        x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
        m = MvPolynomial.X x * MvPolynomial.X y ^ w y} := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  set J₁ : Ideal (MvPolynomial V R) := Ideal.span (MvPolynomial.X '' coverL1 D C)
  set J₂ : Ideal (MvPolynomial V R) :=
    Ideal.span {m : MvPolynomial V R | ∃ x ∈ coverL2 D C, m = MvPolynomial.X x ^ w x}
  set J₃ : Ideal (MvPolynomial V R) :=
    Ideal.span {m : MvPolynomial V R | ∃ x y : V, D.Adj x y ∧
      x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
      m = MvPolynomial.X x * MvPolynomial.X y ^ w y}
  have hJ_span : J₁ ⊔ J₂ ⊔ J₃ =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        (((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
          ((fun x : V ↦ Finsupp.single x (w x)) '' coverL2 D C) ∪
          {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
            x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
            α = MvPolynomial.weightedEdgeExponent w x y})) := by
    rw [← Ideal.span_union, ← Ideal.span_union]; congr 1; ext m
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩)
      · exact ⟨Finsupp.single x 1, .inl (.inl ⟨x, hx, rfl⟩), rfl⟩
      · exact ⟨Finsupp.single x (w x), .inl (.inr ⟨x, hx, rfl⟩),
          MvPolynomial.X_pow_eq_monomial.symm⟩
      · exact ⟨MvPolynomial.weightedEdgeExponent w x y, .inr ⟨x, y, hxy, hx, hy, rfl⟩,
          (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
            (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩
    · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩, rfl⟩
      · exact .inl (.inl ⟨x, hx, rfl⟩)
      · exact .inl (.inr ⟨x, hx, MvPolynomial.X_pow_eq_monomial.symm⟩)
      · exact .inr ⟨x, y, hxy, hx, hy,
          (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
            (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩
  have hJ_mon : MvPolynomial.IsMonomialIdeal (J₁ ⊔ J₂ ⊔ J₃) :=
    hJ_span ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  refine le_antisymm ?_ ?_
  · rw [(isMonomialIdeal_coverSubIdeal R D w C).monomialUpperSet_subset_iff.symm]
    intro β hβ
    rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff] at hβ ⊢
    by_contra hnotJ
    have hnot_mem : ∀ α ∈ (((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
        ((fun x : V ↦ Finsupp.single x (w x)) '' coverL2 D C) ∪
        {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
          x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
          α = MvPolynomial.weightedEdgeExponent w x y}), ¬ α ≤ β := fun α hα hle ↦
      hnotJ (MvPolynomial.monomial_one_mem_of_le hle
        (hJ_span ▸ Ideal.subset_span ⟨α, hα, rfl⟩))
    have hL1 : ∀ x ∈ coverL1 D C, β x = 0 := fun x hx ↦ by
      have h := hnot_mem (Finsupp.single x 1) (.inl (.inl ⟨x, hx, rfl⟩))
      rw [Finsupp.single_le_iff] at h; omega
    have hL2 : ∀ x ∈ coverL2 D C, β x < w x := fun x hx ↦ by
      have h := hnot_mem (Finsupp.single x (w x)) (.inl (.inr ⟨x, hx, rfl⟩))
      rw [Finsupp.single_le_iff] at h; omega
    have hEdge : ∀ x y : V, D.Adj x y → x ∈ coverL2 D C ∪ coverL3 D C → y ∈ coverL3 D C →
        β x = 0 ∨ β y < w y := fun x y hxy hx hy ↦ by
      have h := hnot_mem (MvPolynomial.weightedEdgeExponent w x y)
        (.inr ⟨x, y, hxy, hx, hy, rfl⟩)
      by_contra hboth; push Not at hboth
      refine h fun z ↦ ?_
      by_cases hzx : z = x
      · subst hzx; rw [MvPolynomial.weightedEdgeExponent_apply_left (hloop.ne_of_adj hxy)]; omega
      · by_cases hzy : z = y
        · subst hzy; exact (MvPolynomial.weightedEdgeExponent_apply_right
            (hloop.ne_of_adj hxy)).trans_le hboth.2
        · rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w hzx hzy]; exact Nat.zero_le _
    let Z : Set V := {z ∈ coverL3 D C | w z ≤ β z}
    have hZind : ∀ ⦃u v : V⦄, u ∈ Z → v ∈ Z → ¬ D.Adj u v := fun u v hu hv huv ↦ by
      rcases hEdge u v huv (.inr hu.1) hv.1 with hu0 | hvlt
      · have := hw u; have := hu.2; omega
      · exact Nat.lt_irrefl _ (lt_of_le_of_lt hv.2 hvlt)
    let C₁ : Set V := C \ Z
    have hC₁vc : IsVertexCover D C₁ := hC.sdiff_of_subset_coverL3_of_indep (fun _ hz ↦ hz.1) hZind
    have hβ_C₁ : ∀ u ∈ C₁, 1 ≤ β u →
        u ∈ coverL2 D C ∪ coverL3 D C ∧ β u < w u ∧ u ∉ coverL1 D C₁ := by
      intro u huC₁ hβu
      have huC : u ∈ C := huC₁.1
      have hu23 : u ∈ coverL2 D C ∪ coverL3 D C := by
        rcases (coverL1_union_coverL2_union_coverL3 D C ▸ huC) with (h₁ | h₂) | h₃
        · have := hL1 u h₁; omega
        · exact .inl h₂
        · exact .inr h₃
      have hult : β u < w u := by
        rcases hu23 with h₂ | h₃
        · exact hL2 u h₂
        · exact not_le.mp fun hle ↦ huC₁.2 ⟨h₃, hle⟩
      refine ⟨hu23, hult, fun huL₁ ↦ ?_⟩
      obtain ⟨_, z, huz, hzC₁⟩ := mem_coverL1_iff.mp huL₁
      have hzC : z ∈ C := hu23.elim (fun h₂ ↦ (mem_coverL2_iff.mp h₂).2.1 z huz)
        (fun h₃ ↦ (mem_coverL3_iff.mp h₃).2.1 z huz)
      have hzZ : z ∈ Z := by_contra fun hznot ↦ hzC₁ ⟨hzC, hznot⟩
      rcases hEdge u z huz hu23 hzZ.1 with hu0 | hzlt
      · omega
      · exact Nat.lt_irrefl _ (lt_of_le_of_lt hzZ.2 hzlt)
    obtain ⟨C', hC'sub₁, hC'strong, hnotL1⟩ :=
      hC₁vc.exists_isStrongVertexCover_subset_notMem_coverL1 hloop (w := w)
    have hC'sub : C' ⊆ C := hC'sub₁.trans Set.sdiff_subset
    have hmemC' := mem_coverSubIdeal_iff.mp hβ C' hC'strong hC'sub
    rw [monomial_one_mem_coverIrreducibleIdeal_iff] at hmemC'
    rcases hmemC' with ⟨u, huL1', hβu⟩ | ⟨u, hu23', hβu⟩
    · obtain ⟨_, hult, hunotL1⟩ := hβ_C₁ u (hC'sub₁ (coverL1_subset D C' huL1')) hβu
      exact hunotL1 (by_contra fun h ↦ hnotL1 u hunotL1 (by omega) huL1')
    · have huC₁ : u ∈ C₁ := hC'sub₁ (hu23'.elim (fun h₂ ↦ coverL2_subset D C' h₂)
        (fun h₃ ↦ coverL3_subset D C' h₃))
      obtain ⟨_, hult, _⟩ := hβ_C₁ u huC₁ ((hw u).trans hβu)
      exact Nat.lt_irrefl _ (lt_of_le_of_lt hβu hult)
  · refine sup_le (sup_le ?_ ?_) ?_
    · rw [Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, mem_coverSubIdeal_iff]; intro C' hC' hsub
      obtain ⟨_, y, hxy, hyC⟩ := mem_coverL1_iff.mp hx
      have hyC' : y ∉ C' := fun hy ↦ hyC (hsub hy)
      have hxC' : x ∈ C' := (hC'.isVertexCover.mem_or_mem hxy).resolve_right hyC'
      rw [coverIrreducibleIdeal_def]
      exact Ideal.subset_span (.inl ⟨x, mem_coverL1_iff.mpr ⟨hxC', y, hxy, hyC'⟩, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, mem_coverSubIdeal_iff]; intro C' hC' hsub
      obtain ⟨_, _, y, hyx, hyC⟩ := mem_coverL2_iff.mp hx
      have hyC' : y ∉ C' := fun hy ↦ hyC (hsub hy)
      have hxC' : x ∈ C' := (hC'.isVertexCover.mem_or_mem hyx).resolve_left hyC'
      rcases (coverL1_union_coverL2_union_coverL3 D C' ▸ hxC') with (h₁ | h₂) | h₃
      · have hX : MvPolynomial.X x ∈ coverIrreducibleIdeal R D w C' := by
          rw [coverIrreducibleIdeal_def]; exact Ideal.subset_span (.inl ⟨x, h₁, rfl⟩)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hw x))
        rw [hk, pow_succ]; exact Ideal.mul_mem_left _ _ hX
      · rw [coverIrreducibleIdeal_def]; exact Ideal.subset_span (.inr ⟨x, .inl h₂, rfl⟩)
      · rw [coverIrreducibleIdeal_def]; exact Ideal.subset_span (.inr ⟨x, .inr h₃, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨x, y, hxy, _, _, rfl⟩
      exact weightedEdgeIdeal_le_coverSubIdeal R hw C
        (MvPolynomial.weightedEdgeMonomial_def R w x y ▸
          MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w hxy)

/-- Generating set formula for `coverSubIdeal R D w C` when `C` is a maximal strong vertex cover of
a weighted oriented graph `(D, w)` on finite `V`. -/
theorem IsMaximalStrongVertexCover.coverSubIdeal_eq (R : Type*) [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {C : Set V} (hC : IsMaximalStrongVertexCover D w C) :
    coverSubIdeal R D w C =
      Ideal.span (MvPolynomial.X '' coverL1 D C) ⊔
      Ideal.span {m : MvPolynomial V R | ∃ x ∈ coverL2 D C, m = MvPolynomial.X x ^ w x} ⊔
      Ideal.span {m : MvPolynomial V R | ∃ x y : V, D.Adj x y ∧
        x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
        m = MvPolynomial.X x * MvPolynomial.X y ^ w y} :=
  coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover

/-- Exact minimal monomial exponent set `minimalMonomialExponents (coverSubIdeal R D w C)` over any
nontrivial commutative semiring `R` and finite vertex type `V`. -/
theorem minimalMonomialExponents_coverSubIdeal (R : Type*) [CommSemiring R] [Nontrivial R]
    [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {C : Set V} (hC : IsVertexCover D C) :
    MvPolynomial.minimalMonomialExponents (coverSubIdeal R D w C) =
      coverSubIdealGenExponents D w C := by
  classical
  symm
  rw [(isMonomialIdeal_coverSubIdeal R D w C).eq_minimalMonomialExponents_iff]
  refine ⟨?_, ?_⟩
  · intro α hα β hβ hne hle
    have hsingle_le : ∀ {z : V} {c : ℕ}, 1 ≤ c → Finsupp.single z c ≤ β → 1 ≤ β z :=
      fun hc h ↦ hc.trans (Finsupp.single_le_iff.mp h)
    rcases hα with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩
    · rcases hβ with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, u, hzu, hz, hu, rfl⟩
      · have hxz : x = z := by_contra fun h ↦ by
          have := hsingle_le le_rfl hle; simp [h] at this
        exact hne (hxz ▸ rfl)
      · have hxz : x = z := by_contra fun h ↦ by
          have := hsingle_le le_rfl hle; simp [h] at this
        exact Set.disjoint_left.mp (disjoint_coverL1_coverL2 D C) hx (hxz ▸ hz)
      · have hmem : x = z ∨ x = u := by
          by_contra h; rw [not_or] at h
          have := hsingle_le le_rfl hle
          rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w h.1 h.2] at this; omega
        rcases hmem with rfl | rfl
        · exact hz.elim (fun h ↦ Set.disjoint_left.mp (disjoint_coverL1_coverL2 D C) hx h.1)
            (Set.disjoint_left.mp (disjoint_coverL1_coverL3 D C) hx)
        · exact Set.disjoint_left.mp (disjoint_coverL1_coverL3 D C) hx hu
    · rcases hβ with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, u, hzu, hz, hu, rfl⟩
      · have hxz : x = z := by_contra fun h ↦ by
          have := hsingle_le (hD.one_le_weight x) hle
          simp [h] at this
        exact Set.disjoint_left.mp (disjoint_coverL1_coverL2 D C) (hxz ▸ hz) hx
      · have hxz : x = z := by_contra fun h ↦ by
          have := hsingle_le (hD.one_le_weight x) hle
          simp [h] at this
        exact hne (hxz ▸ rfl)
      · have hmem : x = z ∨ x = u := by
          by_contra h; rw [not_or] at h
          have := hsingle_le (hD.one_le_weight x) hle
          rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w h.1 h.2] at this; omega
        rcases hmem with rfl | rfl
        · rcases hz with ⟨_, hwz⟩ | hz3
          · have h1 := Finsupp.single_le_iff.mp hle
            rw [MvPolynomial.weightedEdgeExponent_apply_left (hD.isLoopless.ne_of_adj hzu)] at h1
            omega
          · exact Set.disjoint_left.mp (disjoint_coverL2_coverL3 D C) hx hz3
        · exact Set.disjoint_left.mp (disjoint_coverL2_coverL3 D C) hx hu
    · have hne_xy := hD.isLoopless.ne_of_adj hxy
      have h1x : 1 ≤ β x := by
        have := hle x; rwa [MvPolynomial.weightedEdgeExponent_apply_left hne_xy] at this
      have h1y : 1 ≤ β y := by
        have := hle y
        exact (hD.one_le_weight y).trans
          ((MvPolynomial.weightedEdgeExponent_apply_right hne_xy).symm.trans_le this)
      rcases hβ with (⟨z, _, rfl⟩ | ⟨z, _, rfl⟩) | ⟨z, u, hzu, _, _, rfl⟩
      · have hxz : x = z := by_contra fun h ↦ by simp [Ne.symm h] at h1x
        have hyz : y = z := by_contra fun h ↦ by simp [Ne.symm h] at h1y
        exact hne_xy (hxz.trans hyz.symm)
      · have hxz : x = z := by_contra fun h ↦ by simp [Ne.symm h] at h1x
        have hyz : y = z := by_contra fun h ↦ by simp [Ne.symm h] at h1y
        exact hne_xy (hxz.trans hyz.symm)
      · have hxmem : x = z ∨ x = u := by
          by_contra h; rw [not_or] at h
          rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w h.1 h.2] at h1x; omega
        have hymem : y = z ∨ y = u := by
          by_contra h; rw [not_or] at h
          rw [MvPolynomial.weightedEdgeExponent_apply_of_ne w h.1 h.2] at h1y; omega
        rcases hxmem with rfl | rfl <;> rcases hymem with rfl | rfl
        · exact hne_xy rfl
        · exact hne rfl
        · exact hD.isOriented hxy hzu
        · exact hne_xy rfl
  · rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC]
    refine le_antisymm ?_ ?_
    · refine sup_le (sup_le ?_ ?_) ?_
      · rw [Ideal.span_le]; rintro _ ⟨x, hx, rfl⟩
        exact Ideal.subset_span ⟨Finsupp.single x 1, .inl (.inl ⟨x, hx, rfl⟩), rfl⟩
      · rw [Ideal.span_le]; rintro _ ⟨x, hx, rfl⟩
        exact Ideal.subset_span
          ⟨Finsupp.single x (w x), .inl (.inr ⟨x, hx, rfl⟩), MvPolynomial.X_pow_eq_monomial.symm⟩
      · rw [Ideal.span_le]; rintro _ ⟨x, y, hxy, hx, hy, rfl⟩
        rcases hx with hx₂ | hx₃
        · by_cases hwx : 2 ≤ w x
          · exact Ideal.subset_span ⟨MvPolynomial.weightedEdgeExponent w x y,
              .inr ⟨x, y, hxy, .inl ⟨hx₂, hwx⟩, hy, rfl⟩,
              (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
                (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩
          · have hwx1 : w x = 1 := by have := hD.one_le_weight x; omega
            have hX : MvPolynomial.X x ∈ Ideal.span
                ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
                  coverSubIdealGenExponents D w C) :=
              Ideal.subset_span ⟨Finsupp.single x (w x), .inl (.inr ⟨x, hx₂, rfl⟩),
                by rw [hwx1]; rfl⟩
            exact Ideal.mul_mem_right _ _ hX
        · exact Ideal.subset_span ⟨MvPolynomial.weightedEdgeExponent w x y,
            .inr ⟨x, y, hxy, .inr hx₃, hy, rfl⟩,
            (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
              (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩, rfl⟩
      · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨x, hx, rfl⟩))
      · exact Ideal.mem_sup_left (Ideal.mem_sup_right
          (Ideal.subset_span ⟨x, hx, MvPolynomial.X_pow_eq_monomial.symm⟩))
      · refine Ideal.mem_sup_right (Ideal.subset_span ⟨x, y, hxy, ?_, hy,
          (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
            (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩)
        exact hx.elim (fun h ↦ .inl h.1) .inr

end MinimalGenerators

/-! ### 2. Induced subdigraph polynomial restriction -/

section InducedRestriction
variable {V : Type*}

/-- Mapping the induced weighted edge ideal on `T : Set V` along `MvPolynomial.rename Subtype.val`
equals the ambient weighted edge ideal of `D.deleteVertices Tᶜ`. -/
theorem map_rename_weightedEdgeIdeal_induce_eq_deleteVertices (R : Type*) [CommSemiring R]
    (D : Digraph V) (w : V → ℕ) (T : Set V) :
    (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)).map
        (MvPolynomial.rename (Subtype.val : T → V)).toRingHom =
      MvPolynomial.weightedEdgeIdeal R (D.deleteVertices Tᶜ) w := by
  rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.map_span, MvPolynomial.weightedEdgeIdeal_def]
  congr 1; ext m; simp only [Set.mem_image, Set.mem_ofPred_eq, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    have hv_not_src : ¬ (D.induce T).IsSource v := fun hsrc ↦ hsrc u huv
    refine ⟨u.1, v.1, ⟨Digraph.induce_adj.mp huv, not_not.mpr u.2, not_not.mpr v.2⟩, ?_⟩
    simp [MvPolynomial.weightedEdgeMonomial_def, inducedWeight_of_not_isSource hv_not_src]
  · rintro ⟨u, v, ⟨huv, huT, hvT⟩, rfl⟩
    let u' : T := ⟨u, not_not.mp huT⟩
    let v' : T := ⟨v, not_not.mp hvT⟩
    have huv' : (D.induce T).Adj u' v' := Digraph.induce_adj.mpr huv
    have hv_not_src : ¬ (D.induce T).IsSource v' := fun hsrc ↦ hsrc u' huv'
    refine ⟨MvPolynomial.weightedEdgeMonomial R (inducedWeight D w T) u' v',
      ⟨u', v', huv', rfl⟩, ?_⟩
    simp [MvPolynomial.weightedEdgeMonomial_def, inducedWeight_of_not_isSource hv_not_src, u', v']

/-- Mapping the induced weighted edge ideal on `T : Set V` along `MvPolynomial.rename Subtype.val`
lands inside `MvPolynomial.weightedEdgeIdeal R D w`. -/
theorem map_rename_weightedEdgeIdeal_induce_le (R : Type*) [CommSemiring R]
    (D : Digraph V) (w : V → ℕ) (T : Set V) :
    (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)).map
        (MvPolynomial.rename (Subtype.val : T → V)).toRingHom ≤
      MvPolynomial.weightedEdgeIdeal R D w := by
  rw [map_rename_weightedEdgeIdeal_induce_eq_deleteVertices]
  exact MvPolynomial.weightedEdgeIdeal_mono R (Digraph.deleteVertices_le D Tᶜ) w

private lemma rename_monomial_subtype (R : Type*) [CommSemiring R] {T : Set V} (α : T →₀ ℕ)
    (c : R) :
    MvPolynomial.rename (Subtype.val : T → V) (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (α.mapDomain Subtype.val) c :=
  MvPolynomial.rename_monomial Subtype.val α c

private lemma comap_rename_monomialIdeal_isMonomialIdeal {R : Type*} [CommSemiring R]
    {T : Set V} {M : Ideal (MvPolynomial V R)} (hM : MvPolynomial.IsMonomialIdeal M) :
    MvPolynomial.IsMonomialIdeal
      (M.comap (MvPolynomial.rename (Subtype.val : T → V)).toRingHom) := by
  classical
  rw [MvPolynomial.isMonomialIdeal_iff]
  intro f hf α hα
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf ⊢
  rw [rename_monomial_subtype]
  have hcoeff : (MvPolynomial.rename (Subtype.val : T → V) f).coeff
      (α.mapDomain Subtype.val) = f.coeff α :=
    MvPolynomial.coeff_rename_mapDomain Subtype.val Subtype.val_injective f α
  have hmem_supp : α.mapDomain Subtype.val ∈
      (MvPolynomial.rename (Subtype.val : T → V) f).support :=
    MvPolynomial.mem_support_iff.mpr (hcoeff ▸ MvPolynomial.mem_support_iff.mp hα)
  exact hM.mem_iff.mp hf _ hmem_supp

/-- Restricting `(MvPolynomial.weightedEdgeIdeal R D w) ^ s` along `MvPolynomial.rename Subtype.val`
for any `T : Set V` equals
`(MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) ^ s`. -/
theorem comap_rename_weightedEdgeIdeal_pow_eq (R : Type*) [CommSemiring R]
    {D : Digraph V} (hloop : D.IsLoopless) {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    (T : Set V) (s : ℕ) :
    ((MvPolynomial.weightedEdgeIdeal R D w) ^ s).comap
        (MvPolynomial.rename (Subtype.val : T → V)).toRingHom =
      (MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)) ^ s := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  set I := MvPolynomial.weightedEdgeIdeal R D w
  set I' := MvPolynomial.weightedEdgeIdeal R (D.induce T) (inducedWeight D w T)
  refine le_antisymm ?_ ?_
  · have hmonL : MvPolynomial.IsMonomialIdeal
        ((I ^ s).comap (MvPolynomial.rename (Subtype.val : T → V)).toRingHom) :=
      comap_rename_monomialIdeal_isMonomialIdeal
        ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R D w).pow s)
    rw [hmonL.monomialUpperSet_subset_iff.symm]
    suffices hstep : ∀ k : ℕ, ∀ α : T →₀ ℕ,
        MvPolynomial.monomial (α.mapDomain Subtype.val) (1 : R) ∈ I ^ k →
        MvPolynomial.monomial α (1 : R) ∈ I' ^ k by
      intro α hα
      rw [SetLike.mem_coe, MvPolynomial.mem_monomialUpperSet_iff, Ideal.mem_comap,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial_subtype] at hα
      exact SetLike.mem_coe.mpr (MvPolynomial.mem_monomialUpperSet_iff.mpr (hstep s α hα))
    intro k; induction k with
    | zero => intro α _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      intro α hα
      rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
        ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R D w).pow k).mem_monomialUpperSet_mul_iff
          (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R D w)] at hα
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hα
      let α₁ : T →₀ ℕ := γ₁.comapDomain Subtype.val Subtype.val_injective.injOn
      let α₂ : T →₀ ℕ := γ₂.comapDomain Subtype.val Subtype.val_injective.injOn
      have hsupp_T : ∀ {γ : V →₀ ℕ}, γ ≤ α.mapDomain Subtype.val → (γ.support : Set V) ⊆ T := by
        intro γ hγ v hv
        have hpos : 0 < (α.mapDomain Subtype.val) v :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)) (hγ v)
        by_contra hvT
        have hz : (α.mapDomain Subtype.val) v = 0 :=
          Finsupp.mapDomain_of_notMem_range α v (fun ⟨u, hu⟩ ↦ hvT (hu ▸ u.2))
        omega
      have hmap₁ : α₁.mapDomain Subtype.val = γ₁ :=
        Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective γ₁
          (by rw [Subtype.range_coe]; exact hsupp_T (le_trans le_self_add hle))
      have hα₁_mem : MvPolynomial.monomial α₁ (1 : R) ∈ I' ^ k :=
        ih α₁ (hmap₁ ▸ MvPolynomial.mem_monomialUpperSet_iff.mp hγ₁)
      have hγ₂_mem := MvPolynomial.mem_monomialUpperSet_iff.mp hγ₂
      rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
        MvPolynomial.mem_ideal_span_monomial_image] at hγ₂_mem
      obtain ⟨_, ⟨u, v, huv, rfl⟩, he_le⟩ := hγ₂_mem γ₂
        (by classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
            exact Finset.mem_singleton_self _)
      have hne_uv := hloop.ne_of_adj huv
      have he_le_α : MvPolynomial.weightedEdgeExponent w u v ≤ α.mapDomain Subtype.val :=
        he_le.trans ((le_add_left le_rfl).trans hle)
      have huT : u ∈ T := hsupp_T he_le_α (Finsupp.mem_support_iff.mpr
        (by rw [MvPolynomial.weightedEdgeExponent_apply_left hne_uv]; exact one_ne_zero))
      have hvT : v ∈ T := hsupp_T he_le_α (Finsupp.mem_support_iff.mpr
        (by rw [MvPolynomial.weightedEdgeExponent_apply_right hne_uv]
            exact Nat.ne_of_gt (hw v)))
      let u' : T := ⟨u, huT⟩
      let v' : T := ⟨v, hvT⟩
      have huv' : (D.induce T).Adj u' v' := Digraph.induce_adj.mpr huv
      have hv'_src : ¬ (D.induce T).IsSource v' := fun hsrc ↦ hsrc u' huv'
      have hne_u'v' : u' ≠ v' := fun heq ↦ hne_uv (congrArg Subtype.val heq)
      have he'_le : MvPolynomial.weightedEdgeExponent (inducedWeight D w T) u' v' ≤ α₂ := by
        intro z
        change _ ≤ γ₂ z.1
        by_cases hzu : z = u'
        · subst hzu
          rw [MvPolynomial.weightedEdgeExponent_apply_left hne_u'v']
          exact (MvPolynomial.weightedEdgeExponent_apply_left hne_uv).symm.trans_le (he_le u)
        · by_cases hzv : z = v'
          · subst hzv
            rw [MvPolynomial.weightedEdgeExponent_apply_right hne_u'v',
              inducedWeight_of_not_isSource hv'_src]
            exact (MvPolynomial.weightedEdgeExponent_apply_right hne_uv).symm.trans_le (he_le v)
          · rw [MvPolynomial.weightedEdgeExponent_apply_of_ne _ hzu hzv]; exact Nat.zero_le _
      have hα₂_mem : MvPolynomial.monomial α₂ (1 : R) ∈ I' :=
        MvPolynomial.monomial_one_mem_of_le he'_le
          (MvPolynomial.weightedEdgeMonomial_eq_monomial R (inducedWeight D w T) u' v' ▸
            MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R (inducedWeight D w T) huv')
      have hsum_le : α₁ + α₂ ≤ α := fun z ↦ by
        have hz := hle z.1
        rw [Finsupp.add_apply] at hz ⊢
        have hmap_z : (α.mapDomain Subtype.val) z.1 = α z :=
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective α z
        rw [hmap_z] at hz; exact hz
      rw [pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
        ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R (D.induce T)
          (inducedWeight D w T)).pow k).mem_monomialUpperSet_mul_iff
          (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R (D.induce T) (inducedWeight D w T))]
      exact ⟨α₁, MvPolynomial.mem_monomialUpperSet_iff.mpr hα₁_mem,
        α₂, MvPolynomial.mem_monomialUpperSet_iff.mpr hα₂_mem, hsum_le⟩
  · rw [← Ideal.map_le_iff_le_comap]
    calc
      (I' ^ s).map (MvPolynomial.rename (Subtype.val : T → V)).toRingHom
        = (I'.map (MvPolynomial.rename (Subtype.val : T → V)).toRingHom) ^ s :=
          Ideal.map_pow _ _ s
      _ ≤ I ^ s := Ideal.pow_right_mono (map_rename_weightedEdgeIdeal_induce_le R D w T) s

end InducedRestriction

/-! ### 3. Sink-weight trivialization -/

section SinkTrivialization
variable {V : Type*}

/-- Vertex weight function obtained from `(D, w)` by replacing weights at sink vertices with `1`. -/
noncomputable def sinkTrivialWeight (D : Digraph V) (w : V → ℕ) (v : V) : ℕ :=
  @ite ℕ (D.IsSink v) (Classical.dec _) 1 (w v)

lemma sinkTrivialWeight_def (D : Digraph V) (w : V → ℕ) (v : V) :
    sinkTrivialWeight D w v = @ite ℕ (D.IsSink v) (Classical.dec _) 1 (w v) := Eq.refl _

@[simp] theorem sinkTrivialWeight_of_isSink {D : Digraph V} {w : V → ℕ} {v : V}
    (hv : D.IsSink v) : sinkTrivialWeight D w v = 1 :=
  ite_eq_left hv

@[simp] theorem sinkTrivialWeight_of_not_isSink {D : Digraph V} {w : V → ℕ} {v : V}
    (hv : ¬ D.IsSink v) : sinkTrivialWeight D w v = w v :=
  ite_eq_right hv

/-- Replacing sink weights with `1` preserves `IsWeightedOrientedGraph`. -/
theorem IsWeightedOrientedGraph.sinkTrivialWeight {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) :
    IsWeightedOrientedGraph D (Papers.arxiv_2205_03765.sinkTrivialWeight D w) := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨hD.isOriented, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hv : D.IsSink v <;> simp [hv, hD.one_le_weight v]
  · by_cases hs : D.IsSink v <;> simp [hs, hD.weight_eq_one_of_isSource hv]

theorem isSVCSupported_sinkTrivialWeight_iff {D : Digraph V} {w : V → ℕ}
    {C : Set V} {x : V} :
    IsSVCSupported D (sinkTrivialWeight D w) C x ↔ IsSVCSupported D w C x := by
  simp only [isSVCSupported_iff]
  refine exists_congr fun y ↦ and_congr_right fun hyx ↦ and_congr_right fun _ ↦ ?_
  have hnot : ¬ D.IsSink y := fun hs ↦ hs x hyx
  rw [sinkTrivialWeight_of_not_isSink hnot]

theorem isStrongVertexCover_sinkTrivialWeight_iff {D : Digraph V} {w : V → ℕ}
    {C : Set V} :
    IsStrongVertexCover D (sinkTrivialWeight D w) C ↔ IsStrongVertexCover D w C := by
  simp only [isStrongVertexCover_iff, isSVCSupported_sinkTrivialWeight_iff]

theorem isMaximalStrongVertexCover_sinkTrivialWeight_iff {D : Digraph V} {w : V → ℕ}
    {C : Set V} :
    IsMaximalStrongVertexCover D (sinkTrivialWeight D w) C ↔
      IsMaximalStrongVertexCover D w C := by
  simp only [isMaximalStrongVertexCover_iff, isStrongVertexCover_sinkTrivialWeight_iff]

private noncomputable def sinkFactor (D : Digraph V) (w : V → ℕ) (v : V) : ℕ :=
  @ite ℕ (D.IsSink v) (Classical.dec _) (w v) 1

private lemma sinkFactor_pos {D : Digraph V} {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v) (v : V) :
    0 < sinkFactor D w v := by
  dsimp [sinkFactor]; split_ifs <;> [exact hw v; exact Nat.one_pos]

private lemma sinkFactor_of_not_isSink {D : Digraph V} {w : V → ℕ} {v : V} (hv : ¬ D.IsSink v) :
    sinkFactor D w v = 1 :=
  ite_eq_right hv

private lemma sinkFactor_mul_sinkTrivialWeight (D : Digraph V) (w : V → ℕ) (v : V) :
    sinkFactor D w v * sinkTrivialWeight D w v = w v := by
  by_cases hv : D.IsSink v
  · dsimp [sinkFactor]; rw [ite_eq_left hv, sinkTrivialWeight_of_isSink hv, mul_one]
  · rw [sinkFactor_of_not_isSink hv, sinkTrivialWeight_of_not_isSink hv, one_mul]

section FiniteSinkGalois
variable [Finite V]

private noncomputable def scaleSinkExp (D : Digraph V) (w : V → ℕ) (α : V →₀ ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v ↦ sinkFactor D w v * α v

private noncomputable def quotSinkExp (D : Digraph V) (w : V → ℕ) (β : V →₀ ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v ↦ β v / sinkFactor D w v

private lemma scaleSinkExp_apply (D : Digraph V) (w : V → ℕ) (α : V →₀ ℕ) (v : V) :
    scaleSinkExp D w α v = sinkFactor D w v * α v := Eq.refl _

private lemma quotSinkExp_apply (D : Digraph V) (w : V → ℕ) (β : V →₀ ℕ) (v : V) :
    quotSinkExp D w β v = β v / sinkFactor D w v := Eq.refl _

private lemma scaleSinkExp_le_iff {D : Digraph V} {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    {α β : V →₀ ℕ} :
    scaleSinkExp D w α ≤ β ↔ α ≤ quotSinkExp D w β := by
  refine forall_congr' fun v ↦ ?_
  rw [scaleSinkExp_apply, quotSinkExp_apply, mul_comm, Nat.le_div_iff_mul_le (sinkFactor_pos hw v)]

private lemma quotSinkExp_scaleSinkExp {D : Digraph V} {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v)
    (α : V →₀ ℕ) :
    quotSinkExp D w (scaleSinkExp D w α) = α := by
  ext v; rw [quotSinkExp_apply, scaleSinkExp_apply, mul_comm,
    Nat.mul_div_cancel _ (sinkFactor_pos hw v)]

private lemma scaleSinkExp_add (D : Digraph V) (w : V → ℕ) (α₁ α₂ : V →₀ ℕ) :
    scaleSinkExp D w (α₁ + α₂) = scaleSinkExp D w α₁ + scaleSinkExp D w α₂ := by
  ext v; simp [scaleSinkExp_apply, Nat.mul_add]

private lemma scaleSinkExp_zero (D : Digraph V) (w : V → ℕ) :
    scaleSinkExp D w 0 = 0 := by
  ext v; simp [scaleSinkExp_apply]

private lemma scaleSinkExp_weightedEdgeExponent {D : Digraph V} (hloop : D.IsLoopless)
    (w : V → ℕ) {u v : V} (huv : D.Adj u v) :
    scaleSinkExp D w (MvPolynomial.weightedEdgeExponent (sinkTrivialWeight D w) u v) =
      MvPolynomial.weightedEdgeExponent w u v := by
  have hne := hloop.ne_of_adj huv
  have hu_sink : ¬ D.IsSink u := fun hs ↦ hs v huv
  ext z
  by_cases hzu : z = u
  · subst hzu
    rw [scaleSinkExp_apply, MvPolynomial.weightedEdgeExponent_apply_left hne,
      MvPolynomial.weightedEdgeExponent_apply_left hne, sinkFactor_of_not_isSink hu_sink, mul_one]
  · by_cases hzv : z = v
    · subst hzv
      rw [scaleSinkExp_apply, MvPolynomial.weightedEdgeExponent_apply_right hne,
        MvPolynomial.weightedEdgeExponent_apply_right hne, sinkFactor_mul_sinkTrivialWeight]
    · rw [scaleSinkExp_apply, MvPolynomial.weightedEdgeExponent_apply_of_ne _ hzu hzv,
        MvPolynomial.weightedEdgeExponent_apply_of_ne _ hzu hzv, mul_zero]

private lemma span_scaleSinkExp_pow_mem_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    {D : Digraph V} {w : V → ℕ} (hw : ∀ v : V, 1 ≤ w v) (G' : Set (V →₀ ℕ)) (s : ℕ)
    (β : V →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) ∈
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
          (scaleSinkExp D w '' G')) ^ s ↔
      MvPolynomial.monomial (quotSinkExp D w β) (1 : R) ∈
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G') ^ s := by
  let S' : ℕ → Set (V →₀ ℕ) := fun k ↦ Nat.rec ({0} : Set (V →₀ ℕ))
    (fun _ A ↦ Set.image2 (· + ·) A G') k
  have hpow_eq : ∀ (H : Set (V →₀ ℕ)) (k : ℕ),
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' H) ^ k =
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
          Nat.rec ({0} : Set (V →₀ ℕ)) (fun _ A ↦ Set.image2 (· + ·) A H) k) := by
    intro H k; induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]; symm; rw [Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0, Set.mem_singleton 0, rfl⟩
    | succ k ih =>
      rw [pow_succ, ih, MvPolynomial.span_monomial_image_mul_span_monomial_image]
  have himg_S : ∀ k : ℕ,
      Nat.rec ({0} : Set (V →₀ ℕ)) (fun _ A ↦ Set.image2 (· + ·) A (scaleSinkExp D w '' G')) k =
        scaleSinkExp D w '' S' k := by
    intro k; induction k with
    | zero =>
      change ({0} : Set (V →₀ ℕ)) = scaleSinkExp D w '' {0}
      rw [Set.image_singleton, scaleSinkExp_zero]
    | succ k ih =>
      change Set.image2 (· + ·) _ (scaleSinkExp D w '' G') =
        scaleSinkExp D w '' Set.image2 (· + ·) (S' k) G'
      rw [ih]; ext γ; simp only [Set.mem_image2, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, scaleSinkExp_add D w a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨scaleSinkExp D w a, ⟨a, ha, rfl⟩, scaleSinkExp D w b, ⟨b, hb, rfl⟩,
          (scaleSinkExp_add D w a b).symm⟩
  classical
  rw [hpow_eq, hpow_eq, himg_S, MvPolynomial.mem_ideal_span_monomial_image,
    MvPolynomial.mem_ideal_span_monomial_image]
  simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton,
    forall_eq, Set.mem_image, exists_exists_and_eq_and, scaleSinkExp_le_iff hw]
  exact Iff.rfl

/-- Replacing nontrivial weights of sink vertices by `1` preserves the equality of `s`-th symbolic
and ordinary powers of `MvPolynomial.weightedEdgeIdeal R D w` for every `s : ℕ`. -/
theorem assocSymbolicPow_eq_pow_sinkTrivialWeight_iff (R : Type*) [CommRing R] [IsDomain R]
    {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s =
        MvPolynomial.weightedEdgeIdeal R D w ^ s ↔
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D (sinkTrivialWeight D w)) s =
        MvPolynomial.weightedEdgeIdeal R D (sinkTrivialWeight D w) ^ s := by
  classical
  let w' := sinkTrivialWeight D w
  have hD' : IsWeightedOrientedGraph D w' := hD.sinkTrivialWeight
  let G' : Set (V →₀ ℕ) :=
    {α : V →₀ ℕ | ∃ u v : V, D.Adj u v ∧ α = MvPolynomial.weightedEdgeExponent w' u v}
  have hI'_eq : MvPolynomial.weightedEdgeIdeal R D w' =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' G') :=
    MvPolynomial.weightedEdgeIdeal_eq_span_monomial R D w'
  have hI_eq : MvPolynomial.weightedEdgeIdeal R D w =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        (scaleSinkExp D w '' G')) := by
    rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial]; congr 2; ext α
    simp only [Set.mem_ofPred_eq, Set.mem_image, G']
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨MvPolynomial.weightedEdgeExponent w' u v, ⟨u, v, huv, rfl⟩,
        scaleSinkExp_weightedEdgeExponent hD.isLoopless w huv⟩
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      exact ⟨u, v, huv, scaleSinkExp_weightedEdgeExponent hD.isLoopless w huv⟩
  let GC' : Set V → Set (V →₀ ℕ) := fun C ↦
    ((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
    ((fun x : V ↦ Finsupp.single x (w' x)) '' coverL2 D C) ∪
    {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
      x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
      α = MvPolynomial.weightedEdgeExponent w' x y}
  have hsub_span : ∀ (w₀ : V → ℕ), (∀ v : V, 1 ≤ w₀ v) → ∀ {C : Set V}, IsVertexCover D C →
      coverSubIdeal R D w₀ C =
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
          (((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
            ((fun x : V ↦ Finsupp.single x (w₀ x)) '' coverL2 D C) ∪
            {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
              x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
              α = MvPolynomial.weightedEdgeExponent w₀ x y})) := by
    intro w₀ hw₀ C hC
    rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hw₀ hC, ← Ideal.span_union,
      ← Ideal.span_union]; congr 1; ext m
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩)
      · exact ⟨Finsupp.single x 1, .inl (.inl ⟨x, hx, rfl⟩), rfl⟩
      · exact ⟨Finsupp.single x (w₀ x), .inl (.inr ⟨x, hx, rfl⟩),
          MvPolynomial.X_pow_eq_monomial.symm⟩
      · exact ⟨MvPolynomial.weightedEdgeExponent w₀ x y, .inr ⟨x, y, hxy, hx, hy, rfl⟩,
          (MvPolynomial.weightedEdgeMonomial_eq_monomial R w₀ x y).symm.trans
            (MvPolynomial.weightedEdgeMonomial_def R w₀ x y)⟩
    · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩, rfl⟩
      · exact .inl (.inl ⟨x, hx, rfl⟩)
      · exact .inl (.inr ⟨x, hx, MvPolynomial.X_pow_eq_monomial.symm⟩)
      · exact .inr ⟨x, y, hxy, hx, hy,
          (MvPolynomial.weightedEdgeMonomial_eq_monomial R w₀ x y).symm.trans
            (MvPolynomial.weightedEdgeMonomial_def R w₀ x y)⟩
  have hGC_img : ∀ C : Set V,
      (((fun x : V ↦ Finsupp.single x 1) '' coverL1 D C) ∪
        ((fun x : V ↦ Finsupp.single x (w x)) '' coverL2 D C) ∪
        {α : V →₀ ℕ | ∃ x y : V, D.Adj x y ∧
          x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
          α = MvPolynomial.weightedEdgeExponent w x y}) =
        scaleSinkExp D w '' GC' C := by
    intro C; ext α
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, GC']
    have hL1_eq : ∀ x ∈ coverL1 D C,
        scaleSinkExp D w (Finsupp.single x 1) = Finsupp.single x 1 := by
      intro x hx; obtain ⟨_, y, hxy, _⟩ := mem_coverL1_iff.mp hx
      have hnot : ¬ D.IsSink x := fun hs ↦ hs y hxy
      ext z; by_cases hzx : z = x
      · subst hzx; simp [scaleSinkExp_apply, sinkFactor_of_not_isSink hnot]
      · simp [scaleSinkExp_apply, Ne.symm hzx]
    have hL2_eq : ∀ x : V,
        scaleSinkExp D w (Finsupp.single x (w' x)) = Finsupp.single x (w x) := by
      intro x; ext z; by_cases hzx : z = x
      · subst hzx; simp [scaleSinkExp_apply, w', sinkFactor_mul_sinkTrivialWeight]
      · simp [scaleSinkExp_apply, Ne.symm hzx]
    constructor
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩)
      · exact ⟨Finsupp.single x 1, .inl (.inl ⟨x, hx, rfl⟩), hL1_eq x hx⟩
      · exact ⟨Finsupp.single x (w' x), .inl (.inr ⟨x, hx, rfl⟩), hL2_eq x⟩
      · exact ⟨MvPolynomial.weightedEdgeExponent w' x y, .inr ⟨x, y, hxy, hx, hy, rfl⟩,
          scaleSinkExp_weightedEdgeExponent hD.isLoopless w hxy⟩
    · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, hx, hy, rfl⟩, rfl⟩
      · exact .inl (.inl ⟨x, hx, (hL1_eq x hx).symm⟩)
      · exact .inl (.inr ⟨x, hx, (hL2_eq x).symm⟩)
      · exact .inr ⟨x, y, hxy, hx, hy,
          scaleSinkExp_weightedEdgeExponent hD.isLoopless w hxy⟩
  have hsym_mem : ∀ β : V →₀ ℕ,
      MvPolynomial.monomial β (1 : R) ∈
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s ↔
        MvPolynomial.monomial (quotSinkExp D w β) (1 : R) ∈
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w') s := by
    intro β
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD s,
      assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD' s]
    simp only [Ideal.mem_iInf]
    refine ⟨fun h C hC' ↦ ?_, fun h C hC ↦ ?_⟩
    · have hC : IsMaximalStrongVertexCover D w C :=
        isMaximalStrongVertexCover_sinkTrivialWeight_iff.mp hC'
      have hmem := h C hC
      rwa [hsub_span w hD.one_le_weight hC.isVertexCover, hGC_img C,
        span_scaleSinkExp_pow_mem_iff R hD.one_le_weight (GC' C) s β,
        ← hsub_span w' hD'.one_le_weight hC'.isVertexCover] at hmem
    · have hC' : IsMaximalStrongVertexCover D w' C :=
        isMaximalStrongVertexCover_sinkTrivialWeight_iff.mpr hC
      have hmem := h C hC'
      rwa [hsub_span w hD.one_le_weight hC.isVertexCover, hGC_img C,
        span_scaleSinkExp_pow_mem_iff R hD.one_le_weight (GC' C) s β,
        ← hsub_span w' hD'.one_le_weight hC'.isVertexCover]
  have hpow_mem : ∀ β : V →₀ ℕ,
      MvPolynomial.monomial β (1 : R) ∈ MvPolynomial.weightedEdgeIdeal R D w ^ s ↔
        MvPolynomial.monomial (quotSinkExp D w β) (1 : R) ∈
          MvPolynomial.weightedEdgeIdeal R D w' ^ s := by
    intro β; rw [hI_eq, hI'_eq]
    exact span_scaleSinkExp_pow_mem_iff R hD.one_le_weight G' s β
  rw [(isMonomialIdeal_assocSymbolicPow_weightedEdgeIdeal R hD s).ext_iff
      ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R D w).pow s),
    (isMonomialIdeal_assocSymbolicPow_weightedEdgeIdeal R hD' s).ext_iff
      ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R D w').pow s)]
  constructor
  · intro h α
    have hβ := h (scaleSinkExp D w α)
    rwa [hsym_mem, hpow_mem, quotSinkExp_scaleSinkExp hD.one_le_weight] at hβ
  · intro h' β
    rw [hsym_mem, hpow_mem]; exact h' (quotSinkExp D w β)

end FiniteSinkGalois
end SinkTrivialization

/-! ### 4. Induced length-3 naturally oriented path obstruction -/

section LengthThreeObstruction

/-- If a weighted oriented graph `(D, w)` on finite `V` over an integral domain `R` has at most one
incoming arc per vertex and contains an induced naturally oriented path `v₀ → v₁ → v₂ → v₃` of
length `3` with `2 ≤ w v₁` and `w v₂ = 1`, then
`assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 3 ≠
MvPolynomial.weightedEdgeIdeal R D w ^ 3`. -/
theorem assocSymbolicPow_three_ne_pow_of_induced_path_three (R : Type*) [CommRing R] [IsDomain R]
    {V : Type*} [Finite V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hin : ∀ v : V, (D.inNeighborSet v).Subsingleton)
    {v₀ v₁ v₂ v₃ : V}
    (hne₀₂ : v₀ ≠ v₂) (hne₀₃ : v₀ ≠ v₃) (hne₁₃ : v₁ ≠ v₃)
    (h₀₁ : D.Adj v₀ v₁) (h₁₂ : D.Adj v₁ v₂) (h₂₃ : D.Adj v₂ v₃)
    (hind : ∀ ⦃u v : V⦄, u ∈ ({v₀, v₁, v₂, v₃} : Set V) → v ∈ ({v₀, v₁, v₂, v₃} : Set V) →
      D.Adj u v → (u = v₀ ∧ v = v₁) ∨ (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₃))
    (hw₁ : 2 ≤ w v₁) (hw₂ : w v₂ = 1) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 3 ≠
      MvPolynomial.weightedEdgeIdeal R D w ^ 3 := by
  classical
  have hne₀₁ : v₀ ≠ v₁ := hD.isLoopless.ne_of_adj h₀₁
  have hne₁₂ : v₁ ≠ v₂ := hD.isLoopless.ne_of_adj h₁₂
  have hne₂₃ : v₂ ≠ v₃ := hD.isLoopless.ne_of_adj h₂₃
  let β : V →₀ ℕ :=
    Finsupp.single v₀ 1 + Finsupp.single v₁ (w v₁) + Finsupp.single v₂ 2 + Finsupp.single v₃ (w v₃)
  have hβ₀ : β v₀ = 1 := by simp [β, hne₀₁.symm, hne₀₂.symm, hne₀₃.symm]
  have hβ₁ : β v₁ = w v₁ := by simp [β, hne₀₁, hne₁₂.symm, hne₁₃.symm]
  have hβ₂ : β v₂ = 2 := by simp [β, hne₀₂, hne₁₂, hne₂₃.symm]
  have hβ₃ : β v₃ = w v₃ := by simp [β, hne₀₃, hne₁₃, hne₂₃]
  have hβ_out : ∀ z : V, z ∉ ({v₀, v₁, v₂, v₃} : Set V) → β z = 0 := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    simp [β, Ne.symm hz.1, Ne.symm hz.2.1, Ne.symm hz.2.2.1, Ne.symm hz.2.2.2]
  have hm_sym : MvPolynomial.monomial β (1 : R) ∈
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 3 := by
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD 3,
      Ideal.mem_iInf]; intro C; rw [Ideal.mem_iInf]; intro hCmax
    have hC := hCmax.isStrongVertexCover
    have he_mem : ∀ {u v : V}, D.Adj u v →
        MvPolynomial.monomial (MvPolynomial.weightedEdgeExponent w u v) (1 : R) ∈
          coverSubIdeal R D w C := fun {u v} huv ↦
      weightedEdgeIdeal_le_coverSubIdeal R hD.one_le_weight C
        (MvPolynomial.weightedEdgeMonomial_eq_monomial R w u v ▸
          MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w huv)
    have hmul3 : ∀ {α₁ α₂ α₃ : V →₀ ℕ},
        MvPolynomial.monomial α₁ (1 : R) ∈ coverSubIdeal R D w C →
        MvPolynomial.monomial α₂ (1 : R) ∈ coverSubIdeal R D w C →
        MvPolynomial.monomial α₃ (1 : R) ∈ coverSubIdeal R D w C →
        α₁ + α₂ + α₃ ≤ β →
        MvPolynomial.monomial β (1 : R) ∈ coverSubIdeal R D w C ^ 3 := by
      intro α₁ α₂ α₃ h₁ h₂ h₃ hle
      have h12 : MvPolynomial.monomial (α₁ + α₂) (1 : R) ∈ coverSubIdeal R D w C ^ 2 := by
        have hm := Ideal.mul_mem_mul h₁ h₂
        rwa [← sq, MvPolynomial.monomial_mul_monomial, one_mul] at hm
      have hprod : MvPolynomial.monomial (α₁ + α₂ + α₃) (1 : R) ∈ coverSubIdeal R D w C ^ 3 := by
        have hm := Ideal.mul_mem_mul h12 h₃
        rwa [← pow_succ, MvPolynomial.monomial_mul_monomial, one_mul] at hm
      exact MvPolynomial.monomial_one_mem_of_le hle hprod
    have hL1_mem : ∀ {x : V}, x ∈ coverL1 D C →
        MvPolynomial.monomial (Finsupp.single x 1) (1 : R) ∈ coverSubIdeal R D w C := by
      intro x hx
      rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨x, hx, rfl⟩))
    have hcase_01_2_23 :
        MvPolynomial.weightedEdgeExponent w v₀ v₁ + Finsupp.single v₂ 1 +
          MvPolynomial.weightedEdgeExponent w v₂ v₃ ≤ β := fun z ↦ by
      by_cases hz : z ∈ ({v₀, v₁, v₂, v₃} : Set V)
      · rcases hz with rfl | rfl | rfl | rfl <;>
          simp [hβ₀, hβ₁, hβ₂, hβ₃, MvPolynomial.weightedEdgeExponent_def,
            hne₀₁, hne₀₁.symm, hne₀₂, hne₀₂.symm, hne₀₃, hne₀₃.symm, hne₁₂, hne₁₂.symm,
            hne₁₃, hne₁₃.symm, hne₂₃, hne₂₃.symm]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        simp [MvPolynomial.weightedEdgeExponent_def,
          Ne.symm hz.1, Ne.symm hz.2.1, Ne.symm hz.2.2.1, Ne.symm hz.2.2.2]
    by_cases hv₂C : v₂ ∈ C
    · rcases (coverL1_union_coverL2_union_coverL3 D C ▸ hv₂C) with (hv₂₁ | hv₂₂) | hv₂₃
      · exact hmul3 (he_mem h₀₁) (hL1_mem hv₂₁) (he_mem h₂₃) hcase_01_2_23
      · have hv₂_mem : MvPolynomial.monomial (Finsupp.single v₂ 1) (1 : R) ∈
            coverSubIdeal R D w C := by
          rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover]
          exact Ideal.mem_sup_left (Ideal.mem_sup_right
            (Ideal.subset_span ⟨v₂, hv₂₂, by rw [hw₂, pow_one]; rfl⟩))
        exact hmul3 (he_mem h₀₁) hv₂_mem (he_mem h₂₃) hcase_01_2_23
      · have hv₃C : v₃ ∈ C := (mem_coverL3_iff.mp hv₂₃).2.1 v₃ h₂₃
        have hv₃₁ : v₃ ∈ coverL1 D C := by
          rcases (coverL1_union_coverL2_union_coverL3 D C ▸ hv₃C) with (h₁ | h₂) | h₃
          · exact h₁
          · obtain ⟨_, _, y, hy₃, hyC⟩ := mem_coverL2_iff.mp h₂
            have hy₂ : y = v₂ := hin v₃ hy₃ h₂₃
            exact (hyC (hy₂ ▸ hv₂C)).elim
          · obtain ⟨y, hy₃, _, hwy⟩ := isSVCSupported_iff.mp (hC.isSVCSupported h₃)
            have hy₂ : y = v₂ := hin v₃ hy₃ h₂₃
            rw [hy₂, hw₂] at hwy; omega
        refine hmul3 (he_mem h₁₂) (he_mem h₁₂) (hL1_mem hv₃₁) fun z ↦ ?_
        by_cases hz : z ∈ ({v₀, v₁, v₂, v₃} : Set V)
        · have hw₃_pos := hD.one_le_weight v₃
          rcases hz with rfl | rfl | rfl | rfl <;>
            simp [hβ₀, hβ₁, hβ₂, hβ₃, hw₂, MvPolynomial.weightedEdgeExponent_def,
              hne₀₁, hne₀₂, hne₀₃, hne₁₂, hne₁₂.symm, hne₁₃, hne₁₃.symm, hne₂₃, hne₂₃.symm] <;>
            omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
          simp [MvPolynomial.weightedEdgeExponent_def,
            Ne.symm hz.2.1, Ne.symm hz.2.2.1, Ne.symm hz.2.2.2]
    · have hv₁C : v₁ ∈ C := (hC.isVertexCover.mem_or_mem h₁₂).resolve_right hv₂C
      have hv₁₁ : v₁ ∈ coverL1 D C := mem_coverL1_iff.mpr ⟨hv₁C, v₂, h₁₂, hv₂C⟩
      refine hmul3 (hL1_mem hv₁₁) (he_mem h₁₂) (he_mem h₂₃) fun z ↦ ?_
      by_cases hz : z ∈ ({v₀, v₁, v₂, v₃} : Set V)
      · rcases hz with rfl | rfl | rfl | rfl <;>
          simp [hβ₀, hβ₁, hβ₂, hβ₃, hw₂, MvPolynomial.weightedEdgeExponent_def,
            hne₀₁, hne₀₂, hne₀₃, hne₁₂, hne₁₂.symm, hne₁₃, hne₁₃.symm, hne₂₃, hne₂₃.symm]
        omega
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        simp [MvPolynomial.weightedEdgeExponent_def,
          Ne.symm hz.2.1, Ne.symm hz.2.2.1, Ne.symm hz.2.2.2]
  have hm_not_pow : MvPolynomial.monomial β (1 : R) ∉
      MvPolynomial.weightedEdgeIdeal R D w ^ 3 := by
    intro hpow
    have hI := MvPolynomial.isMonomialIdeal_weightedEdgeIdeal R D w
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, ← MvPolynomial.mem_monomialUpperSet_iff,
      (hI.pow 2).mem_monomialUpperSet_mul_iff hI] at hpow
    obtain ⟨γ₁₂, hγ₁₂, γ₃, hγ₃, hle123⟩ := hpow
    rw [sq, hI.mem_monomialUpperSet_mul_iff hI] at hγ₁₂
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle12⟩ := hγ₁₂
    have hex_arc : ∀ {γ : V →₀ ℕ}, γ ∈ MvPolynomial.monomialUpperSet
        (MvPolynomial.weightedEdgeIdeal R D w) → γ ≤ β →
        MvPolynomial.weightedEdgeExponent w v₀ v₁ ≤ γ ∨
        MvPolynomial.weightedEdgeExponent w v₁ v₂ ≤ γ ∨
        MvPolynomial.weightedEdgeExponent w v₂ v₃ ≤ γ := by
      intro γ hγ hγβ
      rw [MvPolynomial.mem_monomialUpperSet_iff, MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
        MvPolynomial.mem_ideal_span_monomial_image] at hγ
      obtain ⟨_, ⟨u, v, huv, rfl⟩, heγ⟩ := hγ γ
        (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
            exact Finset.mem_singleton_self _)
      have hne_uv := hD.isLoopless.ne_of_adj huv
      have hu_in : u ∈ ({v₀, v₁, v₂, v₃} : Set V) := by_contra fun hu ↦ by
        have := (heγ u).trans (hγβ u)
        rw [MvPolynomial.weightedEdgeExponent_apply_left hne_uv, hβ_out u hu] at this; omega
      have hv_in : v ∈ ({v₀, v₁, v₂, v₃} : Set V) := by_contra fun hv ↦ by
        have := (heγ v).trans (hγβ v)
        rw [MvPolynomial.weightedEdgeExponent_apply_right hne_uv, hβ_out v hv] at this
        have := hD.one_le_weight v; omega
      rcases hind hu_in hv_in huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl heγ, .inr (.inl heγ), .inr (.inr heγ)]
    have hsum_le : γ₁ + γ₂ + γ₃ ≤ β := (add_le_add hle12 le_rfl).trans hle123
    obtain ⟨δ₁, hδ₁, hδ₁_le⟩ : ∃ δ₁, (δ₁ = MvPolynomial.weightedEdgeExponent w v₀ v₁ ∨
        δ₁ = MvPolynomial.weightedEdgeExponent w v₁ v₂ ∨
        δ₁ = MvPolynomial.weightedEdgeExponent w v₂ v₃) ∧ δ₁ ≤ γ₁ := by
      rcases hex_arc hγ₁ ((le_add_right le_rfl).trans ((le_add_right le_rfl).trans hsum_le)) with
        h | h | h
      exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr rfl), h⟩]
    obtain ⟨δ₂, hδ₂, hδ₂_le⟩ : ∃ δ₂, (δ₂ = MvPolynomial.weightedEdgeExponent w v₀ v₁ ∨
        δ₂ = MvPolynomial.weightedEdgeExponent w v₁ v₂ ∨
        δ₂ = MvPolynomial.weightedEdgeExponent w v₂ v₃) ∧ δ₂ ≤ γ₂ := by
      rcases hex_arc hγ₂ ((le_add_left le_rfl).trans ((le_add_right le_rfl).trans hsum_le)) with
        h | h | h
      exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr rfl), h⟩]
    obtain ⟨δ₃, hδ₃, hδ₃_le⟩ : ∃ δ₃, (δ₃ = MvPolynomial.weightedEdgeExponent w v₀ v₁ ∨
        δ₃ = MvPolynomial.weightedEdgeExponent w v₁ v₂ ∨
        δ₃ = MvPolynomial.weightedEdgeExponent w v₂ v₃) ∧ δ₃ ≤ γ₃ := by
      rcases hex_arc hγ₃ ((le_add_left le_rfl).trans hsum_le) with h | h | h
      exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr rfl), h⟩]
    have hδ_le : δ₁ + δ₂ + δ₃ ≤ β :=
      (add_le_add (add_le_add hδ₁_le hδ₂_le) hδ₃_le).trans hsum_le
    have hv₀_le := hδ_le v₀; have hv₁_le := hδ_le v₁
    have hv₂_le := hδ_le v₂; have hv₃_le := hδ_le v₃
    rw [hβ₀] at hv₀_le; rw [hβ₁] at hv₁_le; rw [hβ₂] at hv₂_le; rw [hβ₃] at hv₃_le
    have hw₃_pos := hD.one_le_weight v₃
    rcases hδ₁ with rfl | rfl | rfl <;> rcases hδ₂ with rfl | rfl | rfl <;>
      rcases hδ₃ with rfl | rfl | rfl <;>
      simp only [Finsupp.add_apply, MvPolynomial.weightedEdgeExponent_apply_left hne₀₁,
        MvPolynomial.weightedEdgeExponent_apply_right hne₀₁,
        MvPolynomial.weightedEdgeExponent_apply_left hne₁₂,
        MvPolynomial.weightedEdgeExponent_apply_right hne₁₂,
        MvPolynomial.weightedEdgeExponent_apply_left hne₂₃,
        MvPolynomial.weightedEdgeExponent_apply_right hne₂₃,
        MvPolynomial.weightedEdgeExponent_apply_of_ne w hne₀₁ hne₀₂,
        MvPolynomial.weightedEdgeExponent_apply_of_ne w hne₀₂ hne₀₃,
        MvPolynomial.weightedEdgeExponent_apply_of_ne w hne₁₂ hne₁₃,
        MvPolynomial.weightedEdgeExponent_apply_of_ne w hne₀₂.symm hne₁₂.symm,
        MvPolynomial.weightedEdgeExponent_apply_of_ne w hne₀₃.symm hne₁₃.symm,
        MvPolynomial.weightedEdgeExponent_apply_of_ne w hne₁₃.symm hne₂₃.symm,
        hw₂] at hv₀_le hv₁_le hv₂_le hv₃_le <;>
      omega
  intro heq; rw [heq] at hm_sym; exact hm_not_pow hm_sym

/-- Finite-indegree (`∀ v, D.inDegree v ≤ 1`) form of the length-3 induced path symbolic-ordinary
inequality. -/
theorem assocSymbolicPow_three_ne_pow_of_inDegree_le_one (R : Type*) [CommRing R] [IsDomain R]
    {V : Type*} [Fintype V] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    (hin : ∀ v : V, D.inDegree v ≤ 1)
    {v₀ v₁ v₂ v₃ : V}
    (hne₀₂ : v₀ ≠ v₂) (hne₀₃ : v₀ ≠ v₃) (hne₁₃ : v₁ ≠ v₃)
    (h₀₁ : D.Adj v₀ v₁) (h₁₂ : D.Adj v₁ v₂) (h₂₃ : D.Adj v₂ v₃)
    (hind : ∀ ⦃u v : V⦄, u ∈ ({v₀, v₁, v₂, v₃} : Set V) → v ∈ ({v₀, v₁, v₂, v₃} : Set V) →
      D.Adj u v → (u = v₀ ∧ v = v₁) ∨ (u = v₁ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₃))
    (hw₁ : 2 ≤ w v₁) (hw₂ : w v₂ = 1) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 3 ≠
      MvPolynomial.weightedEdgeIdeal R D w ^ 3 := by
  refine assocSymbolicPow_three_ne_pow_of_induced_path_three R hD (fun v x hx y hy ↦ ?_)
    hne₀₂ hne₀₃ hne₁₃ h₀₁ h₁₂ h₂₃ hind hw₁ hw₂
  have hcard := hin v; rw [Digraph.inDegree_eq_ncard] at hcard
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hcard hx hy

end LengthThreeObstruction

end Papers.arxiv_2205_03765
