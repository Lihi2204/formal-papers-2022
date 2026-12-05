module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Daga, "Edge-Cuts and Rooted Spanning
   Trees", arXiv:2210.13320v1, https://arxiv.org/abs/2210.13320. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13320.Defs

/-!
# Pairwise Reduction of Tree Cut Intersections (`arXiv:2210.13320`)

This module formalizes Section 3 (`Proposition \ref{prop-simple}`,
`Proposition \ref{obs:gamma_1}`–`Proposition \ref{obs:gamma_4}`, and
`Lemma \ref{lemma:pair_wise_info_is_enough}`) of Mohit Daga's *"Edge-Cuts and Rooted Spanning
Trees"* (`arXiv:2210.13320v1`), showing that every $k$-wise subtree cut intersection
$\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T})$ ($k \ge 2$) reduces to $0$ or to a
pairwise value $\gamma(x_i^{\downarrow T}, x_j^{\downarrow T})$ via an exhaustive four-case
ancestor–descendant analysis, together with the pairwise symmetric-difference identity relating
$2\gamma(x^{\downarrow T}, y^{\downarrow T}) + |\delta(x^{\downarrow T} \triangle y^{\downarrow
T})|$
to $|\delta(x^{\downarrow T})| + |\delta(y^{\downarrow T})|$.

## Formalization notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_13320

section PairwiseReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma isAncestor_or_isAncestor_of_isAncestor_of_isAncestor
    {T : SimpleGraph V} (hT : T.IsTree) {r x y z : V}
    (hxz : hT.IsAncestor r x z) (hyz : hT.IsAncestor r y z) :
    hT.IsAncestor r x y ∨ hT.IsAncestor r y x := by
  have happ : (hT.uniquePath r x).append (hT.uniquePath x z) = hT.uniquePath r z :=
    hT.uniquePath_append_of_mem_support hxz
  have hy_mem : y ∈ ((hT.uniquePath r x).append (hT.uniquePath x z)).support := by
    rw [happ]
    exact hyz
  rcases (Walk.mem_support_append_iff _ _).mp hy_mem with hyx | hyxz
  · exact Or.inr hyx
  · refine Or.inl (hT.isAncestor_iff_dist_add_dist_eq.mpr ?_)
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hxz
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hyz
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hyxz
    omega

omit [DecidableEq V] in
/-- If `x` and `y` are not independent in `(T, r)`, then one's descendant set is a subset of
the other's: `x^{\downarrow T} ⊆ y^{\downarrow T}` or `y^{\downarrow T} ⊆ x^{\downarrow T}`. -/
theorem descFinset_subset_or_subset_of_not_treeIndep
    {T : SimpleGraph V} (hT : T.IsTree) {r x y : V}
    (h : ¬TreeIndep hT r x y) :
    descFinset hT r x ⊆ descFinset hT r y ∨ descFinset hT r y ⊆ descFinset hT r x := by
  rw [treeIndep_iff, Finset.not_disjoint_iff] at h
  obtain ⟨z, hzx, hzy⟩ := h
  rcases isAncestor_or_isAncestor_of_isAncestor_of_isAncestor hT
      ((mem_descFinset_iff hT).mp hzx) ((mem_descFinset_iff hT).mp hzy) with hxy | hyx
  · exact Or.inr (descFinset_subset_of_isAncestor hT hxy)
  · exact Or.inl (descFinset_subset_of_isAncestor hT hyx)

omit [DecidableEq V] in
/-- If `x ≠ y` are not independent in `(T, r)`, then one's descendant set is a strict subset
of the other's. -/
theorem descFinset_ssubset_or_ssubset_of_not_treeIndep
    {T : SimpleGraph V} (hT : T.IsTree) {r x y : V} (hne : x ≠ y)
    (h : ¬TreeIndep hT r x y) :
    descFinset hT r x ⊂ descFinset hT r y ∨ descFinset hT r y ⊂ descFinset hT r x := by
  rw [treeIndep_iff, Finset.not_disjoint_iff] at h
  obtain ⟨z, hzx, hzy⟩ := h
  rcases isAncestor_or_isAncestor_of_isAncestor_of_isAncestor hT
      ((mem_descFinset_iff hT).mp hzx) ((mem_descFinset_iff hT).mp hzy) with hxy | hyx
  · exact Or.inr (descFinset_ssubset_of_isAncestor_ne hT hxy hne)
  · exact Or.inl (descFinset_ssubset_of_isAncestor_ne hT hyx hne.symm)

omit [DecidableEq V] in
/-- If `x` and `y` are not independent in `(T, r)` and `\ell_T(x) < \ell_T(y)`, then
`y^{\downarrow T} ⊂ x^{\downarrow T}`. -/
theorem descFinset_ssubset_of_not_treeIndep_of_vertexLength_lt
    {T : SimpleGraph V} (hT : T.IsTree) {r x y : V}
    (h : ¬TreeIndep hT r x y) (hlen : T.vertexLength r x < T.vertexLength r y) :
    descFinset hT r y ⊂ descFinset hT r x := by
  rw [treeIndep_iff, Finset.not_disjoint_iff] at h
  obtain ⟨z, hzx, hzy⟩ := h
  have hne : x ≠ y := by
    rintro rfl
    omega
  rcases isAncestor_or_isAncestor_of_isAncestor_of_isAncestor hT
      ((mem_descFinset_iff hT).mp hzx) ((mem_descFinset_iff hT).mp hzy) with hxy | hyx
  · exact descFinset_ssubset_of_isAncestor_ne hT hxy hne
  · have hle := hT.vertexLength_le_of_isAncestor hyx
    omega

omit [DecidableEq V] in
/-- Pairwise tree independence on `S` is equivalent to the absence of ancestor–descendant pairs
among distinct vertices of `S`. -/
theorem pairwise_treeIndep_iff_no_ancestor
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (S : Finset V) :
    (S : Set V).Pairwise (TreeIndep hT r) ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬hT.IsAncestor r x y := by
  constructor
  · intro hp x hx y hy hne hanc
    have hdisj := (treeIndep_iff hT).mp (hp hx hy hne)
    exact Finset.disjoint_left.mp hdisj
      ((mem_descFinset_iff hT).mpr hanc) (self_mem_descFinset hT r y)
  · intro hno x hx y hy hne
    by_contra hnot
    rcases descFinset_subset_or_subset_of_not_treeIndep hT hnot with hxy | hyx
    · exact hno y hy x hx hne.symm
        ((mem_descFinset_iff hT).mp (hxy (self_mem_descFinset hT r x)))
    · exact hno x hx y hy hne
        ((mem_descFinset_iff hT).mp (hyx (self_mem_descFinset hT r y)))

/-- **CASE-1**: If `|S| ≥ 3` and all distinct pairs in `S` are tree-independent, then
`\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T}) = 0`. -/
theorem treeGamma_eq_zero_of_pairwise_treeIndep
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S : Finset V} (hcard : 3 ≤ S.card)
    (hindep : (S : Set V).Pairwise (TreeIndep hT r)) :
    treeGamma G hT r S = 0 := by
  by_contra hne
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < S.card)
  have hSne : S.Nonempty := ⟨x₁, hx₁⟩
  rw [treeGamma_of_nonempty G hT r hSne] at hne
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h1 := (sym2_mem_edgeBoundaryFinset_iff.mp
      ((Finset.mem_inf' hSne).mp he x₁ hx₁)).2
    have h2 := (sym2_mem_edgeBoundaryFinset_iff.mp
      ((Finset.mem_inf' hSne).mp he x₂ hx₂)).2
    have h3 := (sym2_mem_edgeBoundaryFinset_iff.mp
      ((Finset.mem_inf' hSne).mp he x₃ hx₃)).2
    have d12 := Finset.disjoint_left.mp ((treeIndep_iff hT).mp (hindep hx₁ hx₂ h12))
    have d13 := Finset.disjoint_left.mp ((treeIndep_iff hT).mp (hindep hx₁ hx₃ h13))
    have d23 := Finset.disjoint_left.mp ((treeIndep_iff hT).mp (hindep hx₂ hx₃ h23))
    tauto

/-- In **CASE-2**, existence of `x'' ∈ S` having all elements of `S` in `x''^{\uparrow T}`
subsumes non-independence of `S` when `|S| ≥ 2`. -/
theorem case2_subsumes_not_pairwise_indep {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {S : Finset V} (hcard : 2 ≤ S.card)
    (hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, y'' ∈ hT.ancestorFinset r x'') :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬TreeIndep hT r x y := by
  obtain ⟨x'', hx'', hanc⟩ := hchain
  have herase : (S.erase x'').Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx'']; omega)
  obtain ⟨y, hy⟩ := herase
  rw [Finset.mem_erase] at hy
  refine ⟨y, hy.2, x'', hx'', hy.1, ?_⟩
  rw [treeIndep_iff, Finset.not_disjoint_iff]
  exact ⟨x'', (mem_descFinset_iff hT).mpr ((hT.mem_ancestorFinset_iff).mp (hanc y hy.2)),
    self_mem_descFinset hT r x''⟩

/-- In **CASE-2**, existence of `x'' ∈ S` having all elements of `S` in `x''^{\uparrow T}`
subsumes existence of a common ancestor `x' ∈ S` whose descendant set contains all of `S`. -/
theorem case2_subsumes_exists_common_ancestor {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {S : Finset V} (hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, y'' ∈ hT.ancestorFinset r x'') :
    ∃ x' ∈ S, ∀ y' ∈ S, y' ∈ descFinset hT r x' := by
  obtain ⟨x'', hx'', hanc⟩ := hchain
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image S (T.vertexLength r) ⟨x'', hx''⟩
  refine ⟨q, hq, fun y hy ↦ (mem_descFinset_iff hT).mpr ?_⟩
  rcases isAncestor_or_isAncestor_of_isAncestor_of_isAncestor hT
      ((hT.mem_ancestorFinset_iff).mp (hanc q hq))
      ((hT.mem_ancestorFinset_iff).mp (hanc y hy)) with hqy | hyq
  · exact hqy
  · by_cases hyq_eq : y = q
    · rw [hyq_eq]
      exact hT.isAncestor_refl r q
    · have hlt := hT.vertexLength_lt_of_isAncestor_ne hyq hyq_eq
      have hle := hqmin y hy
      omega

/-- **CASE-2**: If there exists `x'' ∈ S` such that every `y'' ∈ S` lies in `x''^{\uparrow T}`,
then `\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T}) =`
`\gamma(p^{\downarrow T}, q^{\downarrow T})`, where `p` maximizes and `q` minimizes depth
`\ell_T` on `S`. -/
theorem treeGamma_eq_pairGamma_of_exists_common_descendant
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S : Finset V} {p q : V}
    (hp : p ∈ S) (hpmax : ∀ y ∈ S, T.vertexLength r y ≤ T.vertexLength r p)
    (hq : q ∈ S) (hqmin : ∀ y ∈ S, T.vertexLength r q ≤ T.vertexLength r y)
    (hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, y'' ∈ hT.ancestorFinset r x'') :
    treeGamma G hT r S = pairGamma G hT r p q := by
  obtain ⟨x'', hx'', hanc⟩ := hchain
  have hp_sub : ∀ y ∈ S, descFinset hT r p ⊆ descFinset hT r y := by
    intro y hy
    refine descFinset_subset_of_isAncestor hT ?_
    rcases isAncestor_or_isAncestor_of_isAncestor_of_isAncestor hT
        ((hT.mem_ancestorFinset_iff).mp (hanc y hy))
        ((hT.mem_ancestorFinset_iff).mp (hanc p hp)) with hyp | hpy
    · exact hyp
    · by_cases hpy_eq : p = y
      · rw [hpy_eq]
        exact hT.isAncestor_refl r y
      · have hlt := hT.vertexLength_lt_of_isAncestor_ne hpy hpy_eq
        have hle := hpmax y hy
        omega
  have hq_sup : ∀ y ∈ S, descFinset hT r y ⊆ descFinset hT r q := by
    intro y hy
    refine descFinset_subset_of_isAncestor hT ?_
    rcases isAncestor_or_isAncestor_of_isAncestor_of_isAncestor hT
        ((hT.mem_ancestorFinset_iff).mp (hanc q hq))
        ((hT.mem_ancestorFinset_iff).mp (hanc y hy)) with hqy | hyq
    · exact hqy
    · by_cases hyq_eq : y = q
      · rw [hyq_eq]
        exact hT.isAncestor_refl r q
      · have hlt := hT.vertexLength_lt_of_isAncestor_ne hyq hyq_eq
        have hle := hqmin y hy
        omega
  have hSne : S.Nonempty := ⟨p, hp⟩
  have hinter : (S.inf' hSne fun y ↦ G.edgeBoundaryFinset (descFinset hT r y)) =
      G.edgeBoundaryFinset (descFinset hT r p) ∩ G.edgeBoundaryFinset (descFinset hT r q) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [Finset.mem_inf' hSne, Finset.mem_inter,
        sym2_mem_edgeBoundaryFinset_iff, sym2_mem_edgeBoundaryFinset_iff]
      constructor
      · intro h
        exact ⟨sym2_mem_edgeBoundaryFinset_iff.mp (h p hp),
          sym2_mem_edgeBoundaryFinset_iff.mp (h q hq)⟩
      · rintro ⟨⟨huv, hp_side⟩, ⟨_, hq_side⟩⟩ y hy
        rw [sym2_mem_edgeBoundaryFinset_iff]
        refine ⟨huv, ?_⟩
        have hpy := hp_sub y hy
        have hyq := hq_sup y hy
        rcases hp_side with ⟨hup, hvp⟩ | ⟨hvp, hup⟩
        · have huq : u ∈ descFinset hT r q := hq_sup p hp hup
          have hvq : v ∉ descFinset hT r q := by
            rcases hq_side with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd huq h
          exact Or.inl ⟨hpy hup, fun hvy ↦ hvq (hyq hvy)⟩
        · have hvq : v ∈ descFinset hT r q := hq_sup p hp hvp
          have huq : u ∉ descFinset hT r q := by
            rcases hq_side with ⟨_, h⟩ | ⟨_, h⟩
            · exact absurd hvq h
            · exact h
          exact Or.inr ⟨hpy hvp, fun huy ↦ huq (hyq huy)⟩
  rw [treeGamma_of_nonempty G hT r hSne, pairGamma_def, hinter]

omit [Fintype V] [DecidableEq V] in
/-- Canonical maximum-depth vertex in a nonempty finite subset `S`. -/
@[expose] noncomputable def argmaxVertexLength {T : SimpleGraph V} (r : V) (S : Finset V)
    (hS : S.Nonempty) : V :=
  Classical.choose (Finset.exists_max_image S (T.vertexLength r) hS)

omit [Fintype V] [DecidableEq V] in
/-- Definitional expansion of `argmaxVertexLength`. -/
theorem argmaxVertexLength_def {T : SimpleGraph V} (r : V) (S : Finset V)
    (hS : S.Nonempty) :
    argmaxVertexLength (T := T) r S hS =
      Classical.choose (Finset.exists_max_image S (T.vertexLength r) hS) := rfl

omit [Fintype V] [DecidableEq V] in
/-- Canonical minimum-depth vertex in a nonempty finite subset `S`. -/
@[expose] noncomputable def argminVertexLength {T : SimpleGraph V} (r : V) (S : Finset V)
    (hS : S.Nonempty) : V :=
  Classical.choose (Finset.exists_min_image S (T.vertexLength r) hS)

omit [Fintype V] [DecidableEq V] in
/-- Definitional expansion of `argminVertexLength`. -/
theorem argminVertexLength_def {T : SimpleGraph V} (r : V) (S : Finset V)
    (hS : S.Nonempty) :
    argminVertexLength (T := T) r S hS =
      Classical.choose (Finset.exists_min_image S (T.vertexLength r) hS) := rfl

omit [Fintype V] in
/-- In **CASE-2**, when `|S| ≥ 2`, the depth-maximizing and depth-minimizing vertices of `S` are
distinct. -/
theorem argmaxVertexLength_ne_argminVertexLength
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {S : Finset V} (hcard : 2 ≤ S.card)
    (hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, y'' ∈ hT.ancestorFinset r x'') :
    let hS : S.Nonempty := Finset.card_pos.mp (by omega)
    argmaxVertexLength (T := T) r S hS ≠ argminVertexLength (T := T) r S hS := by
  intro hS heq
  obtain ⟨x'', hx'', hanc⟩ := hchain
  rw [argmaxVertexLength_def, argminVertexLength_def] at heq
  have hp_spec := Classical.choose_spec (Finset.exists_max_image S (T.vertexLength r) hS)
  have hq_spec := Classical.choose_spec (Finset.exists_min_image S (T.vertexLength r) hS)
  set p := Classical.choose (Finset.exists_max_image S (T.vertexLength r) hS)
  have herase : (S.erase p).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp_spec.1]; omega)
  obtain ⟨y, hy⟩ := herase
  rw [Finset.mem_erase] at hy
  have hlen_eq : T.vertexLength r y = T.vertexLength r p := by
    have hle1 := hp_spec.2 y hy.2
    have hle2 := hq_spec.2 y hy.2
    rw [← heq] at hle2
    omega
  rcases isAncestor_or_isAncestor_of_isAncestor_of_isAncestor hT
      ((hT.mem_ancestorFinset_iff).mp (hanc y hy.2))
      ((hT.mem_ancestorFinset_iff).mp (hanc _ hp_spec.1)) with hyp | hpy
  · have hlt := hT.vertexLength_lt_of_isAncestor_ne hyp hy.1
    omega
  · have hlt := hT.vertexLength_lt_of_isAncestor_ne hpy hy.1.symm
    omega

/-- **CASE-2** stated directly with canonical depth-extremal vertices `argmaxVertexLength` and
`argminVertexLength`. -/
theorem treeGamma_eq_pairGamma_argmax_argmin
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S : Finset V} (hS : S.Nonempty)
    (hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, y'' ∈ hT.ancestorFinset r x'') :
    treeGamma G hT r S =
      pairGamma G hT r (argmaxVertexLength (T := T) r S hS)
        (argminVertexLength (T := T) r S hS) := by
  have hp_spec := Classical.choose_spec (Finset.exists_max_image S (T.vertexLength r) hS)
  have hq_spec := Classical.choose_spec (Finset.exists_min_image S (T.vertexLength r) hS)
  exact treeGamma_eq_pairGamma_of_exists_common_descendant G hT r
    hp_spec.1 hp_spec.2 hq_spec.1 hq_spec.2 hchain

/-- In **CASE-3**, having a common ancestor `x' ∈ S` while no element of `S` has all of `S` in
`x''^{\uparrow T}` implies `S` contains a non-independent pair. -/
theorem case3_subsumes_not_pairwise_indep {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {S : Finset V} (htop : ∃ x' ∈ S, ∀ y' ∈ S, y' ∈ descFinset hT r x')
    (hnotchain : ∀ x'' ∈ S, ∃ y'' ∈ S, y'' ∉ hT.ancestorFinset r x'') :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬TreeIndep hT r x y := by
  obtain ⟨x', hx', hdesc⟩ := htop
  obtain ⟨y'', hy'', hny⟩ := hnotchain x' hx'
  have hne : x' ≠ y'' := by
    rintro rfl
    exact hny ((hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_refl r x'))
  refine ⟨x', hx', y'', hy'', hne, ?_⟩
  rw [treeIndep_iff, Finset.not_disjoint_iff]
  exact ⟨y'', hdesc y'' hy'', self_mem_descFinset hT r y''⟩

/-- **CASE-3**: If there exists `x' ∈ S` whose descendant set contains all of `S`, yet no
`x'' ∈ S` has all of `S` in `x''^{\uparrow T}`, then
`\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T}) = 0`. -/
theorem treeGamma_eq_zero_of_exists_top_not_chain
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S : Finset V}
    (htop : ∃ x' ∈ S, ∀ y' ∈ S, y' ∈ descFinset hT r x')
    (hnotchain : ∀ x'' ∈ S, ∃ y'' ∈ S, y'' ∉ hT.ancestorFinset r x'') :
    treeGamma G hT r S = 0 := by
  obtain ⟨xk, hxk, hxk_top⟩ := htop
  obtain ⟨x₁, hx₁, hx₁_max⟩ := Finset.exists_max_image S (T.vertexLength r) ⟨xk, hxk⟩
  obtain ⟨x₂, hx₂, hx₂_not_anc⟩ := hnotchain x₁ hx₁
  have hdisj12 : Disjoint (descFinset hT r x₁) (descFinset hT r x₂) := by
    by_contra hnot
    rcases descFinset_subset_or_subset_of_not_treeIndep hT
        (fun hti ↦ hnot ((treeIndep_iff hT).mp hti)) with h12 | h21
    · exact hx₂_not_anc ((hT.mem_ancestorFinset_iff).mpr
        ((mem_descFinset_iff hT).mp (h12 (self_mem_descFinset hT r x₁))))
    · have hanc12 : hT.IsAncestor r x₁ x₂ :=
        (mem_descFinset_iff hT).mp (h21 (self_mem_descFinset hT r x₂))
      by_cases heq : x₁ = x₂
      · rw [heq] at hx₂_not_anc
        exact hx₂_not_anc ((hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_refl r x₂))
      · have hlt := hT.vertexLength_lt_of_isAncestor_ne hanc12 heq
        have hle := hx₁_max x₂ hx₂
        omega
  have hsub1k : descFinset hT r x₁ ⊆ descFinset hT r xk :=
    descFinset_subset_of_isAncestor hT ((mem_descFinset_iff hT).mp (hxk_top x₁ hx₁))
  have hsub2k : descFinset hT r x₂ ⊆ descFinset hT r xk :=
    descFinset_subset_of_isAncestor hT ((mem_descFinset_iff hT).mp (hxk_top x₂ hx₂))
  by_contra hne
  have hSne : S.Nonempty := ⟨xk, hxk⟩
  rw [treeGamma_of_nonempty G hT r hSne] at hne
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  induction e using Sym2.inductionOn with
  | _ u v =>
    have he1 := (sym2_mem_edgeBoundaryFinset_iff.mp
      ((Finset.mem_inf' hSne).mp he x₁ hx₁)).2
    have he2 := (sym2_mem_edgeBoundaryFinset_iff.mp
      ((Finset.mem_inf' hSne).mp he x₂ hx₂)).2
    have hek := (sym2_mem_edgeBoundaryFinset_iff.mp
      ((Finset.mem_inf' hSne).mp he xk hxk)).2
    have d12 := Finset.disjoint_left.mp hdisj12
    rcases hek with ⟨_, hvk⟩ | ⟨_, huk⟩
    · have hv1 : v ∉ descFinset hT r x₁ := fun h ↦ hvk (hsub1k h)
      have hv2 : v ∉ descFinset hT r x₂ := fun h ↦ hvk (hsub2k h)
      have hu1 : u ∈ descFinset hT r x₁ := by tauto
      have hu2 : u ∈ descFinset hT r x₂ := by tauto
      exact d12 hu1 hu2
    · have hu1 : u ∉ descFinset hT r x₁ := fun h ↦ huk (hsub1k h)
      have hu2 : u ∉ descFinset hT r x₂ := fun h ↦ huk (hsub2k h)
      have hv1 : v ∈ descFinset hT r x₁ := by tauto
      have hv2 : v ∈ descFinset hT r x₂ := by tauto
      exact d12 hv1 hv2

/-- Elimination lemma for **CASE-4**: any minimal ancestor `a ∈ S` having a strict descendant in
`S` can be removed from `S` without changing `treeGamma` whenever `S ⊈ a^{\downarrow T}`. -/
theorem treeGamma_eq_erase_of_minimal_ancestor
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S : Finset V} {a : V} (ha : a ∈ S)
    (hmin : ∀ a' ∈ S, hT.IsAncestor r a' a → a' = a)
    (hdesc : ∃ v ∈ S, hT.IsAncestor r a v ∧ v ≠ a)
    (hnotall : ∃ u ∈ S, u ∉ descFinset hT r a) :
    treeGamma G hT r S = treeGamma G hT r (S.erase a) := by
  obtain ⟨v, hv, hav, hva⟩ := hdesc
  obtain ⟨u, hu, hua⟩ := hnotall
  have hva_erase : v ∈ S.erase a := Finset.mem_erase.mpr ⟨hva, hv⟩
  have hua_ne : u ≠ a := fun h ↦ hua (h ▸ self_mem_descFinset hT r a)
  have hua_erase : u ∈ S.erase a := Finset.mem_erase.mpr ⟨hua_ne, hu⟩
  have hsub_va : descFinset hT r v ⊆ descFinset hT r a :=
    descFinset_subset_of_isAncestor hT hav
  have hdisj_au : Disjoint (descFinset hT r a) (descFinset hT r u) := by
    by_contra hnot
    rcases descFinset_subset_or_subset_of_not_treeIndep hT
        (fun hti ↦ hnot ((treeIndep_iff hT).mp hti)) with hau | hua_sub
    · exact hua_ne (hmin u hu ((mem_descFinset_iff hT).mp (hau (self_mem_descFinset hT r a))))
    · exact hua (hua_sub (self_mem_descFinset hT r u))
  have hdisj_vu : Disjoint (descFinset hT r v) (descFinset hT r u) :=
    hdisj_au.mono_left hsub_va
  have hinter : (S.inf' ⟨a, ha⟩ fun z ↦ G.edgeBoundaryFinset (descFinset hT r z)) =
      ((S.erase a).inf' ⟨v, hva_erase⟩ fun z ↦ G.edgeBoundaryFinset (descFinset hT r z)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Finset.mem_inf' ⟨a, ha⟩, Finset.mem_inf' ⟨v, hva_erase⟩]
      constructor
      · intro h z hz
        exact h z (Finset.erase_subset a S hz)
      · intro h z hz
        by_cases hza : z = a
        · subst hza
          have hev := sym2_mem_edgeBoundaryFinset_iff.mp (h v hva_erase)
          have heu := sym2_mem_edgeBoundaryFinset_iff.mp (h u hua_erase)
          rw [sym2_mem_edgeBoundaryFinset_iff]
          refine ⟨hev.1, ?_⟩
          have dvu := Finset.disjoint_left.mp hdisj_vu
          have dau := Finset.disjoint_right.mp hdisj_au
          rcases hev.2 with ⟨hxv, hyv⟩ | ⟨hyv, hxv⟩
          · have hyu : y ∈ descFinset hT r u := by
              rcases heu.2 with ⟨hxu, _⟩ | ⟨hyu, _⟩
              · exact absurd hxu (dvu hxv)
              · exact hyu
            exact Or.inl ⟨hsub_va hxv, dau hyu⟩
          · have hxu : x ∈ descFinset hT r u := by
              rcases heu.2 with ⟨hxu, _⟩ | ⟨hyu, _⟩
              · exact hxu
              · exact absurd hyu (dvu hyv)
            exact Or.inr ⟨hsub_va hyv, dau hxu⟩
        · exact h z (Finset.mem_erase.mpr ⟨hza, hz⟩)
  rw [treeGamma_of_nonempty G hT r ⟨a, ha⟩,
    treeGamma_of_nonempty G hT r ⟨v, hva_erase⟩, hinter]

omit [DecidableEq V] in
/-- Existence of a minimal ancestor in `S` with a strict descendant in `S` whenever `S` has a
non-independent pair. -/
theorem exists_minimal_ancestor_of_not_pairwise_indep
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {S : Finset V}
    (hnotindep : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬TreeIndep hT r x y) :
    ∃ a ∈ S, (∀ a' ∈ S, hT.IsAncestor r a' a → a' = a) ∧
      (∃ v ∈ S, hT.IsAncestor r a v ∧ v ≠ a) := by
  classical
  obtain ⟨x, hx, y, hy, hxy, hnot⟩ := hnotindep
  have hex_pair : ∃ a₀ ∈ S, ∃ v ∈ S, hT.IsAncestor r a₀ v ∧ v ≠ a₀ := by
    rcases descFinset_subset_or_subset_of_not_treeIndep hT hnot with hsub | hsub
    · exact ⟨y, hy, x, hx, (mem_descFinset_iff hT).mp (hsub (self_mem_descFinset hT r x)), hxy⟩
    · exact ⟨x, hx, y, hy, (mem_descFinset_iff hT).mp (hsub (self_mem_descFinset hT r y)),
        hxy.symm⟩
  obtain ⟨a₀, ha₀, v, hv, ha₀v, hva₀⟩ := hex_pair
  let ancs : Finset V := S.filter fun z ↦ hT.IsAncestor r z v ∧ z ≠ v
  have hancs_ne : ancs.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ha₀v, hva₀.symm⟩⟩
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image ancs (T.vertexLength r) hancs_ne
  rw [Finset.mem_filter] at ha_mem
  refine ⟨a, ha_mem.1, ?_, ⟨v, hv, ha_mem.2.1, ha_mem.2.2.symm⟩⟩
  intro a' ha' ha'a
  by_contra hne
  have ha'v : hT.IsAncestor r a' v := hT.isAncestor_trans ha'a ha_mem.2.1
  have hlt1 : T.vertexLength r a' < T.vertexLength r a :=
    hT.vertexLength_lt_of_isAncestor_ne ha'a hne
  have hlt2 : T.vertexLength r a < T.vertexLength r v :=
    hT.vertexLength_lt_of_isAncestor_ne ha_mem.2.1 ha_mem.2.2
  have ha'_ancs : a' ∈ ancs := Finset.mem_filter.mpr ⟨ha', ha'v, fun h ↦ by subst h; omega⟩
  have hle := ha_min a' ha'_ancs
  omega

/-- **CASE-4**: If `S` contains two non-independent nodes and no node in `S` has all of `S` as
descendants, then `\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T})` equals the
`(k-1)`-wise `\gamma`-value obtained by removing some `a ∈ S`. -/
theorem treeGamma_eq_exists_erase
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S : Finset V}
    (hnotindep : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬TreeIndep hT r x y)
    (hnottop : ∀ x' ∈ S, ∃ y' ∈ S, y' ∉ descFinset hT r x') :
    ∃ a ∈ S, treeGamma G hT r S = treeGamma G hT r (S.erase a) := by
  obtain ⟨a, ha, hmin, hdesc⟩ := exists_minimal_ancestor_of_not_pairwise_indep hT r hnotindep
  exact ⟨a, ha, treeGamma_eq_erase_of_minimal_ancestor G hT r ha hmin hdesc (hnottop a ha)⟩

/-- **Pairwise Reduction Lemma** (`Lemma \ref{lemma:pair_wise_info_is_enough}`): for any rooted
spanning tree `(T, r)` and subset `S ⊆ V` with `|S| ≥ 2`,
`\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T})` equals either `0` or
`\gamma(x_i^{\downarrow T}, x_j^{\downarrow T})` for some distinct `x_i, x_j ∈ S`. -/
theorem treeGamma_eq_zero_or_exists_pairGamma
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S : Finset V} (hcard : 2 ≤ S.card) :
    treeGamma G hT r S = 0 ∨
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ treeGamma G hT r S = pairGamma G hT r x y := by
  suffices h : ∀ n : ℕ, 2 ≤ n → ∀ S : Finset V, S.card = n →
      treeGamma G hT r S = 0 ∨
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ treeGamma G hT r S = pairGamma G hT r x y from
    h S.card hcard S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn S hScard
    rcases eq_or_lt_of_le hn with rfl | hgt
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hScard
      exact Or.inr ⟨x, Finset.mem_insert_self x {y},
        y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y), hxy,
        treeGamma_pair G hT r x y⟩
    · have h3 : 3 ≤ S.card := by omega
      by_cases hcase1 : (S : Set V).Pairwise (TreeIndep hT r)
      · exact Or.inl (treeGamma_eq_zero_of_pairwise_treeIndep G hT r h3 hcase1)
      · have hnotindep : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬TreeIndep hT r x y := by
          simp only [Set.Pairwise, Finset.mem_coe] at hcase1
          push Not at hcase1
          exact hcase1
        by_cases htop : ∃ x' ∈ S, ∀ y' ∈ S, y' ∈ descFinset hT r x'
        · by_cases hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, y'' ∈ hT.ancestorFinset r x''
          · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            have hp : argmaxVertexLength (T := T) r S hSne ∈ S :=
              (Classical.choose_spec (Finset.exists_max_image S (T.vertexLength r) hSne)).1
            have hq : argminVertexLength (T := T) r S hSne ∈ S :=
              (Classical.choose_spec (Finset.exists_min_image S (T.vertexLength r) hSne)).1
            exact Or.inr ⟨_, hp, _, hq,
              argmaxVertexLength_ne_argminVertexLength hT r (by omega) hchain,
              treeGamma_eq_pairGamma_argmax_argmin G hT r hSne hchain⟩
          · push Not at hchain
            exact Or.inl (treeGamma_eq_zero_of_exists_top_not_chain G hT r htop hchain)
        · push Not at htop
          obtain ⟨a, ha, herase⟩ := treeGamma_eq_exists_erase G hT r hnotindep htop
          have hcard_erase : (S.erase a).card = n - 1 := by
            rw [Finset.card_erase_of_mem ha, hScard]
          rcases ih (n - 1) (by omega) (by omega) (S.erase a) hcard_erase with
            hzero | ⟨x, hx, y, hy, hxy, hpair⟩
          · exact Or.inl (herase.trans hzero)
          · exact Or.inr ⟨x, Finset.erase_subset a S hx, y, Finset.erase_subset a S hy,
              hxy, herase.trans hpair⟩

/-- Pairwise cut-intersection identity:
`2 \gamma(x^{\downarrow T}, y^{\downarrow T}) +`
`|\delta(x^{\downarrow T} \triangle y^{\downarrow T})| =`
`|\delta(x^{\downarrow T})| + |\delta(y^{\downarrow T})|`. -/
theorem two_mul_pairGamma_add_card_edgeBoundaryFinset_symmDiff
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r x y : V) :
    2 * pairGamma G hT r x y +
      (G.edgeBoundaryFinset (symmDiff (descFinset hT r x) (descFinset hT r y))).card =
      singleGamma G hT r x + singleGamma G hT r y := by
  have hbdry :
      G.edgeBoundaryFinset (symmDiff (descFinset hT r x) (descFinset hT r y)) =
        symmDiff (G.edgeBoundaryFinset (descFinset hT r x))
          (G.edgeBoundaryFinset (descFinset hT r y)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_symmDiff, sym2_mem_edgeBoundaryFinset_iff]
      tauto
  rw [pairGamma_def, singleGamma_def, singleGamma_def, hbdry]
  set E₁ := G.edgeBoundaryFinset (descFinset hT r x)
  set E₂ := G.edgeBoundaryFinset (descFinset hT r y)
  have hsd : (symmDiff E₁ E₂).card = (E₁ \ E₂).card + (E₂ \ E₁).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter E₁ E₂
  have h2 := Finset.card_sdiff_add_card_inter E₂ E₁
  have hcomm : (E₂ ∩ E₁).card = (E₁ ∩ E₂).card := by rw [Finset.inter_comm]
  omega

end PairwiseReduction

end Papers.arxiv_2210_13320

end
