module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.MultidimensionalRank
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Union Independence, Implication I.1, and Minimally Rigid Subgraph Extraction

Formalizes Lemma 4.10 (conic independence of the union of an independent Euclidean graph and a
spanning forest), Implication I.1 (the sufficient direction of Theorem 4.2: if $G$ is rigid in
$\mathbb{R}^d$ and $H$ is connected, then $G \cup H$ is rigid in $\mathbb{R}^d$), and Lemma 4.11
(existence of a decomposition $(G, H)$ with $G$ minimally rigid in $\mathbb{R}^d$ for any
minimally rigid conic graph) of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks
Infinitesimal Rigidity* (`arXiv:2207.03310v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».isIndependentIn_ofUnion_of_isRigidityIndep_of_isAcyclic`: Lemma 4.10.
* `Papers.«arxiv-2207.03310».isMinimallyRigidIn_ofUnion_of_isMinimallyRigidGraph_of_isTree`:
  minimal conic rigidity of $G \cup H$ when $G$ is minimally rigid and $H$ is a spanning tree.
* `Papers.«arxiv-2207.03310».isRigidIn_ofUnion_of_isRigidGraph_of_connected`: Implication I.1.
* `Papers.«arxiv-2207.03310».exists_isConicDecomposition_isMinimallyRigidGraph`: Lemma 4.11.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - Lemma 4.10 (`\label{lem: Independence union minimally rigid with forest}`, L554–654):
    `isIndependentIn_ofUnion_of_isRigidityIndep_of_isAcyclic`,
    `isMinimallyRigidIn_ofUnion_of_isMinimallyRigidGraph_of_isTree`.
  - Implication I.1 (`\label{it: Converse sense}`, L523 & L657–661):
    `isRigidIn_ofUnion_of_isRigidGraph_of_connected`.
  - Lemma 4.11 (`\label{lem: Existence of minimially rigid Euclidean sub-graph}`, L667–688):
    `exists_isConicDecomposition_isMinimallyRigidGraph`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310

section ForestAndGramHelpers

private lemma linearIndependent_digraphIncidenceTranspose_of_isAcyclic {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) (horient : ∀ u w : V, ¬ (D.Adj u w ∧ D.Adj w u))
    (hacyc : D.toSimpleGraphInclusive.IsAcyclic) :
    LinearIndependent ℝ (digraphIncidenceTranspose D).row := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype {e : V × V // D.Adj e.1 e.2} := Subtype.fintype _
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne_all
  simp only [not_forall] at hne_all
  obtain ⟨e₀, he₀⟩ := hne_all
  let H' : SimpleGraph V :=
    { Adj := fun u w ↦ (∃ h : D.Adj u w, c ⟨(u, w), h⟩ ≠ 0) ∨ (∃ h : D.Adj w u, c ⟨(w, u), h⟩ ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, _⟩ ↦ hD _ h1) (fun ⟨h1, _⟩ ↦ hD _ h1)⟩ }
  have hle : H' ≤ D.toSimpleGraphInclusive := fun u w h ↦
    ⟨H'.ne_of_adj h, h.elim (fun ⟨h1, _⟩ ↦ .inl h1) (fun ⟨h1, _⟩ ↦ .inr h1)⟩
  have hacyc' : H'.IsAcyclic := hacyc.anti hle
  let u₀ := e₀.1.1
  let w₀ := e₀.1.2
  have huw₀ : H'.Adj u₀ w₀ := .inl ⟨e₀.2, he₀⟩
  let K : H'.ConnectedComponent := H'.connectedComponentMk u₀
  have htree : K.toSimpleGraph.IsTree := hacyc'.isTree_connectedComponent K
  have hnt : Nontrivial K.supp :=
    ⟨⟨⟨u₀, rfl⟩, ⟨w₀, (SimpleGraph.ConnectedComponent.sound huw₀.reachable).symm⟩,
      fun h ↦ huw₀.ne (congrArg Subtype.val h)⟩⟩
  let _ : DecidableRel K.toSimpleGraph.Adj := Classical.decRel _
  let _ : DecidableRel H'.Adj := Classical.decRel _
  obtain ⟨v, hv_deg⟩ := htree.exists_vert_degree_one_of_nontrivial
  let v₀ : V := v.1
  have hdeg_eq : H'.degree v₀ = K.toSimpleGraph.degree v := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨w, hwK⟩ hw ↦ ?_)
    · exact (SimpleGraph.ConnectedComponent.sound
        ((H'.mem_neighborFinset v₀ w).mp hw).reachable).symm.trans v.2
    · exact (K.toSimpleGraph.mem_neighborFinset v _).mpr ((H'.mem_neighborFinset v₀ w).mp hw)
    · exact ⟨w, (H'.mem_neighborFinset v₀ w).mpr ((K.toSimpleGraph.mem_neighborFinset v _).mp hw),
        rfl⟩
  rw [← hdeg_eq] at hv_deg
  rw [SimpleGraph.degree, Finset.card_eq_one] at hv_deg
  obtain ⟨w₁, hw₁⟩ := hv_deg
  have hadj_iff : ∀ w : V, H'.Adj v₀ w ↔ w = w₁ := fun w ↦ by
    rw [← H'.mem_neighborFinset, hw₁, Finset.mem_singleton]
  have hv₀_sum := congrFun hc v₀
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply]
    at hv₀_sum
  have hzero_other : ∀ e : {e : V × V // D.Adj e.1 e.2},
      ¬ ((e.1.1 = v₀ ∧ e.1.2 = w₁) ∨ (e.1.1 = w₁ ∧ e.1.2 = v₀)) →
        c e * digraphIncidenceTranspose D e v₀ = 0 := by
    intro ⟨⟨a, b⟩, hab⟩ hnot
    by_cases hca : c ⟨(a, b), hab⟩ = 0
    · simp [hca]
    · rw [mul_eq_zero]
      right
      rw [digraphIncidenceTranspose_apply]
      have hav : a ≠ v₀ := fun h ↦ by
        subst h
        have hbw : b = w₁ := (hadj_iff b).mp (.inl ⟨hab, hca⟩)
        exact hnot (.inl ⟨rfl, hbw⟩)
      have hbv : b ≠ v₀ := fun h ↦ by
        subst h
        have haw : a = w₁ := (hadj_iff a).mp (.inr ⟨hab, hca⟩)
        exact hnot (.inr ⟨haw, rfl⟩)
      simp only [hbv.symm, hav.symm, ↓reduceIte, sub_self]
  have hw₁_adj : H'.Adj v₀ w₁ := (hadj_iff w₁).mpr rfl
  have hv₀_ne_w₁ : v₀ ≠ w₁ := H'.ne_of_adj hw₁_adj
  rcases hw₁_adj with ⟨hvw, hcvw⟩ | ⟨hwv, hcwv⟩
  · let e₁ : {e : V × V // D.Adj e.1 e.2} := ⟨(v₀, w₁), hvw⟩
    rw [Finset.sum_eq_single e₁] at hv₀_sum
    · simp only [e₁, digraphIncidenceTranspose_apply, hv₀_ne_w₁, ↓reduceIte, zero_sub, mul_neg,
        mul_one, neg_eq_zero] at hv₀_sum
      exact hcvw hv₀_sum
    · intro ⟨⟨a, b⟩, hab⟩ _ hne
      refine hzero_other ⟨(a, b), hab⟩ fun hor ↦ ?_
      rcases hor with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
      · exact hne rfl
      · rw [ha, hb] at hab
        exact horient v₀ w₁ ⟨hvw, hab⟩
    · intro hm; exact (hm (Finset.mem_univ e₁)).elim
  · let e₁ : {e : V × V // D.Adj e.1 e.2} := ⟨(w₁, v₀), hwv⟩
    rw [Finset.sum_eq_single e₁] at hv₀_sum
    · simp only [e₁, digraphIncidenceTranspose_apply, hv₀_ne_w₁, ↓reduceIte, sub_zero,
        mul_one] at hv₀_sum
      exact hcwv hv₀_sum
    · intro ⟨⟨a, b⟩, hab⟩ _ hne
      refine hzero_other ⟨(a, b), hab⟩ fun hor ↦ ?_
      rcases hor with ⟨ha, hb⟩ | ⟨rfl, rfl⟩
      · rw [ha, hb] at hab
        exact horient v₀ w₁ ⟨hab, hwv⟩
      · exact hne rfl
    · intro hm; exact (hm (Finset.mem_univ e₁)).elim

private lemma isUnit_mul_transpose_of_linearIndependent_row {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (M : Matrix m n ℝ) (hli : LinearIndependent ℝ M.row) :
    IsUnit (M * Mᵀ) := by
  rw [← Matrix.linearIndependent_row_iff_isUnit, Fintype.linearIndependent_iff]
  intro v hv i
  have hv0 : v ᵥ* (M * Mᵀ) = 0 := by
    rw [← hv]; ext j; simp [Matrix.vecMul, dotProduct]
  have hdot : dotProduct (v ᵥ* M) (v ᵥ* M) = 0 := by
    conv_lhs => arg 2; rw [← Matrix.mulVec_transpose M v]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hv0, zero_dotProduct]
  have hvm : v ᵥ* M = 0 := dotProduct_self_eq_zero.mp hdot
  rw [Matrix.vecMul_eq_sum] at hvm
  exact Fintype.linearIndependent_iff.mp hli v hvm i

end ForestAndGramHelpers

section Lemma410AndImplicationI1

/-- Lemma 4.10 (`\label{lem: Independence union minimally rigid with forest}`, L554–654): for
$d \ge 2$, if $G$ is rigid-independent in $\mathbb{R}^d$ and $H$ is a spanning forest (`IsAcyclic`),
then their conic union $G \cup H$ is independent in $\mathbb{R}^d$. -/
theorem isIndependentIn_ofUnion_of_isRigidityIndep_of_isAcyclic {V : Type*} [Fintype V]
    {d : ℕ} (hd : 2 ≤ d) {G H : SimpleGraph V}
    (hG : G.IsRigidityIndep d) (hH : H.IsAcyclic) :
    (ConicGraph.ofUnion G H).IsIndependentIn d := by
  classical
  rw [ConicGraph.isIndependentIn_iff_exists hd]
  let DG : Digraph V := ⟨fun u w ↦ G.Adj u w ∧ WellOrderingRel u w⟩
  let DH : Digraph V := ⟨fun u w ↦ H.Adj u w ∧ WellOrderingRel w u⟩
  let Γ : Digraph V := DG ⊔ DH
  have hDG_loop : DG.IsLoopless := fun u h ↦ irrefl_of WellOrderingRel u h.2
  have hDH_loop : DH.IsLoopless := fun u h ↦ irrefl_of WellOrderingRel u h.2
  have hΓ_loop : Γ.IsLoopless := fun u h ↦ h.elim (hDG_loop u) (hDH_loop u)
  have hdisj_arcs : ∀ u w : V, ¬ (DG.Adj u w ∧ DH.Adj u w) :=
    fun u w ⟨h1, h2⟩ ↦ asymm h1.2 h2.2
  have hDH_orient : ∀ u w : V, ¬ (DH.Adj u w ∧ DH.Adj w u) :=
    fun u w ⟨h1, h2⟩ ↦ asymm h1.2 h2.2
  have hDG_orient : ∀ u w : V, ¬ (DG.Adj u w ∧ DG.Adj w u) :=
    fun u w ⟨h1, h2⟩ ↦ asymm h1.2 h2.2
  have hconic : toConicGraph Γ = ConicGraph.ofUnion G H := by
    have hstrict : Γ.toSimpleGraphStrict = G ⊓ H := by
      ext u w
      simp only [Digraph.toSimpleGraphStrict, Γ, DG, DH, Digraph.sup_adj, SimpleGraph.inf_adj]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun ⟨hg, hh⟩ ↦ ?_⟩
      · rcases h1 with ⟨hg1, hw1⟩ | ⟨hh1, hw1⟩
        · rcases h2 with ⟨_, hw2⟩ | ⟨hh2, _⟩
          · exact (asymm hw1 hw2).elim
          · exact ⟨hg1, hh2.symm⟩
        · rcases h2 with ⟨hg2, _⟩ | ⟨_, hw2⟩
          · exact ⟨hg2.symm, hh1⟩
          · exact (asymm hw1 hw2).elim
      · rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
        · exact ⟨hg.ne, .inl ⟨hg, hlt⟩, .inr ⟨hh.symm, hlt⟩⟩
        · exact (hg.ne rfl).elim
        · exact ⟨hg.ne, .inr ⟨hh, hgt⟩, .inl ⟨hg.symm, hgt⟩⟩
    have hincl : Γ.toSimpleGraphInclusive = G ⊔ H := by
      ext u w
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Γ, DG, DH,
        Digraph.sup_adj, SimpleGraph.sup_adj]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
      · rcases hor with (⟨hg, _⟩ | ⟨hh, _⟩) | (⟨hg, _⟩ | ⟨hh, _⟩)
        · exact .inl hg
        · exact .inr hh
        · exact .inl hg.symm
        · exact .inr hh.symm
      · rcases hor with hg | hh
        · refine ⟨hg.ne, ?_⟩
          rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
          · exact .inl (.inl ⟨hg, hlt⟩)
          · exact (hg.ne rfl).elim
          · exact .inr (.inl ⟨hg.symm, hgt⟩)
        · refine ⟨hh.ne, ?_⟩
          rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
          · exact .inr (.inr ⟨hh.symm, hlt⟩)
          · exact (hh.ne rfl).elim
          · exact .inl (.inr ⟨hh, hgt⟩)
    ext u w
    · simp only [toConicGraph_simpleGraph, ConicGraph.ofUnion_simpleGraph, hstrict, hincl,
        SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, SimpleGraph.inf_adj]
      tauto
    · simp [hstrict]
  have hDH_acyc : DH.toSimpleGraphInclusive.IsAcyclic := by
    refine hH.anti fun u w huw ↦ ?_
    rcases huw.2 with ⟨hh, _⟩ | ⟨hh, _⟩
    · exact hh
    · exact hh.symm
  obtain ⟨p, hp⟩ := exists_isGenericConicConfig V d
  let x : V → EuclideanSpace ℝ (Fin d) := spatialPos p
  have hx : EuclideanGeometry.IsGenericConfig x := isGenericConicConfig_iff.mp hp
  let xp : GenSpatialConfig V d := ⟨x, hx⟩
  refine ⟨Γ, p, hΓ_loop, hconic, hp, ?_⟩
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : DecidableRel DG.Adj := Classical.decRel _
  let _ : DecidableRel DH.Adj := Classical.decRel _
  let _ : DecidableRel Γ.Adj := Classical.decRel _
  let _ : Fintype {e : V × V // DG.Adj e.1 e.2} := Subtype.fintype _
  let _ : Fintype {e : V × V // DH.Adj e.1 e.2} := Subtype.fintype _
  let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
  have hexG : ∀ e : G.edgeSet, ∃ u w : V, DG.Adj u w ∧ s(u, w) = e.1 := by
    rintro ⟨e₀, he₀⟩
    induction e₀ using Sym2.inductionOn with | _ u w =>
    have hg : G.Adj u w := G.mem_edgeSet.mp he₀
    rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
    · exact ⟨u, w, ⟨hg, hlt⟩, rfl⟩
    · exact (hg.ne rfl).elim
    · exact ⟨w, u, ⟨hg.symm, hgt⟩, Sym2.eq_swap⟩
  have hexH : ∀ e : H.edgeSet, ∃ u w : V, DH.Adj u w ∧ s(u, w) = e.1 := by
    rintro ⟨e₀, he₀⟩
    induction e₀ using Sym2.inductionOn with | _ u w =>
    have hh : H.Adj u w := H.mem_edgeSet.mp he₀
    rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
    · exact ⟨w, u, ⟨hh.symm, hlt⟩, Sym2.eq_swap⟩
    · exact (hh.ne rfl).elim
    · exact ⟨u, w, ⟨hh, hgt⟩, rfl⟩
  let eG : {e : V × V // DG.Adj e.1 e.2} ≃ G.edgeSet :=
    { toFun := fun a ↦ ⟨s(a.1.1, a.1.2), G.mem_edgeSet.mpr a.2.1⟩
      invFun := fun e ↦ ⟨((hexG e).choose, (hexG e).choose_spec.choose),
        (hexG e).choose_spec.choose_spec.1⟩
      left_inv := fun ⟨⟨u, w⟩, h⟩ ↦ by
        let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr h.1⟩
        have hspec := (hexG e).choose_spec.choose_spec
        rcases Sym2.eq_iff.mp hspec.2 with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · ext <;> dsimp <;> assumption
        · exact (hDG_orient u w ⟨h, hu ▸ hw ▸ hspec.1⟩).elim
      right_inv := fun e ↦ Subtype.ext (hexG e).choose_spec.choose_spec.2 }
  let eH : {e : V × V // DH.Adj e.1 e.2} ≃ H.edgeSet :=
    { toFun := fun a ↦ ⟨s(a.1.1, a.1.2), H.mem_edgeSet.mpr a.2.1⟩
      invFun := fun e ↦ ⟨((hexH e).choose, (hexH e).choose_spec.choose),
        (hexH e).choose_spec.choose_spec.1⟩
      left_inv := fun ⟨⟨u, w⟩, h⟩ ↦ by
        let e : H.edgeSet := ⟨s(u, w), H.mem_edgeSet.mpr h.1⟩
        have hspec := (hexH e).choose_spec.choose_spec
        rcases Sym2.eq_iff.mp hspec.2 with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · ext <;> dsimp <;> assumption
        · exact (hDH_orient u w ⟨h, hu ▸ hw ▸ hspec.1⟩).elim
      right_inv := fun e ↦ Subtype.ext (hexH e).choose_spec.choose_spec.2 }
  let eSum : G.edgeSet ⊕ H.edgeSet ≃ {e : V × V // Γ.Adj e.1 e.2} :=
    { toFun := Sum.elim (fun e ↦ ⟨(eG.symm e).1, .inl (eG.symm e).2⟩)
        (fun e ↦ ⟨(eH.symm e).1, .inr (eH.symm e).2⟩)
      invFun := fun a ↦
        if hg : DG.Adj a.1.1 a.1.2 then .inl (eG ⟨a.1, hg⟩)
        else .inr (eH ⟨a.1, a.2.resolve_left hg⟩)
      left_inv := fun s ↦ by
        rcases s with e | e
        · have hg : DG.Adj (eG.symm e).1.1 (eG.symm e).1.2 := (eG.symm e).2
          simp [hg]
        · have hh : DH.Adj (eH.symm e).1.1 (eH.symm e).1.2 := (eH.symm e).2
          have hng : ¬ DG.Adj (eH.symm e).1.1 (eH.symm e).1.2 := fun hg ↦ hdisj_arcs _ _ ⟨hg, hh⟩
          simp [hng]
      right_inv := fun ⟨⟨u, w⟩, h⟩ ↦ by
        by_cases hg : DG.Adj u w <;> simp [hg] }
  rw [← linearIndependent_equiv eSum, Fintype.linearIndependent_iff]
  intro ω hω
  let ωG : G.edgeSet → ℝ := fun e ↦ ω (.inl e)
  let ωH : H.edgeSet → ℝ := fun e ↦ ω (.inr e)
  let MG : Matrix G.edgeSet (V × Fin d) ℝ := euclideanRigidityMatrix G x
  let MH : Matrix H.edgeSet (V × Fin d) ℝ := euclideanRigidityMatrix H x
  let BG : Matrix G.edgeSet V ℝ := Matrix.of fun e z ↦ digraphIncidenceTranspose DG (eG.symm e) z
  let BH : Matrix H.edgeSet V ℝ := Matrix.of fun e z ↦ digraphIncidenceTranspose DH (eH.symm e) z
  let distG : G.edgeSet → ℝ := fun e ↦ ‖x (eG.symm e).1.1 - x (eG.symm e).1.2‖
  let distH : H.edgeSet → ℝ := fun e ↦ ‖x (eH.symm e).1.1 - x (eH.symm e).1.2‖
  have heG_s : ∀ e : G.edgeSet, s((eG.symm e).1.1, (eG.symm e).1.2) = e.1 := fun e ↦
    congrArg Subtype.val (eG.apply_symm_apply e)
  have heH_s : ∀ e : H.edgeSet, s((eH.symm e).1.1, (eH.symm e).1.2) = e.1 := fun e ↦
    congrArg Subtype.val (eH.apply_symm_apply e)
  have hMG_row : ∀ (e : G.edgeSet) (zi : V × Fin d),
      conicEuclideanBlock Γ p (eSum (.inl e)) zi = MG e zi := by
    intro e zi
    have he_eq : e = ⟨s((eG.symm e).1.1, (eG.symm e).1.2), G.mem_edgeSet.mpr (eG.symm e).2.1⟩ :=
      Subtype.ext (heG_s e).symm
    rw [conicEuclideanBlock_apply]
    conv_rhs => rw [he_eq]
    dsimp [MG]
    rw [euclideanRigidityMatrix_apply_mk G x (eG.symm e).2.1 zi]
    simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl, x, spatialPos_apply]
    rfl
  have hMH_row : ∀ (e : H.edgeSet) (zi : V × Fin d),
      conicEuclideanBlock Γ p (eSum (.inr e)) zi = MH e zi := by
    intro e zi
    have he_eq : e = ⟨s((eH.symm e).1.1, (eH.symm e).1.2), H.mem_edgeSet.mpr (eH.symm e).2.1⟩ :=
      Subtype.ext (heH_s e).symm
    rw [conicEuclideanBlock_apply]
    conv_rhs => rw [he_eq]
    dsimp [MH]
    rw [euclideanRigidityMatrix_apply_mk H x (eH.symm e).2.1 zi]
    simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr, x, spatialPos_apply]
    rfl
  have hsp_eq : ωG ᵥ* MG + ωH ᵥ* MH = 0 := by
    refine funext fun zi ↦ ?_
    have hzi := congrFun hω (.inl zi)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Function.comp_apply,
      Fintype.sum_sum_type, conicRigidityMatrix_apply_inl, hMG_row, hMH_row, smul_eq_mul,
      Pi.zero_apply] at hzi
    simpa [Matrix.vecMul, dotProduct, ωG, ωH] using hzi
  let ωG' : G.edgeSet → ℝ := fun e ↦ distG e * ωG e
  let ωH' : H.edgeSet → ℝ := fun e ↦ distH e * ωH e
  have hbi_eq : ωG' ᵥ* BG + ωH' ᵥ* BH = 0 := by
    refine funext fun z ↦ ?_
    have hz := congrFun hω (.inr z)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Function.comp_apply,
      Fintype.sum_sum_type, conicRigidityMatrix_apply_inr, smul_eq_mul, Pi.zero_apply] at hz
    refine Eq.trans ?_ hz
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
    have htermG : ∀ e : G.edgeSet, ωG' e * BG e z =
        ω (Sum.inl e) * conicBiasBlock Γ p (eSum (Sum.inl e)) z := fun e ↦ by
      rw [conicBiasBlock_apply]
      dsimp only [ωG', ωG, distG, BG, Matrix.of_apply, x]
      rw [digraphIncidenceTranspose_apply]
      have hi2 : (if z = (eG.symm e).1.2 then (1 : ℝ) else 0) =
          if z = (eSum (Sum.inl e)).1.2 then 1 else 0 := ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hi1 : (if z = (eG.symm e).1.1 then (1 : ℝ) else 0) =
          if z = (eSum (Sum.inl e)).1.1 then 1 else 0 := ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [hi2, hi1]
      have hd1 : (eG.symm e).1.1 = (eSum (Sum.inl e)).1.1 := rfl
      have hd2 : (eG.symm e).1.2 = (eSum (Sum.inl e)).1.2 := rfl
      rw [hd1, hd2, spatialPos_apply, spatialPos_apply]
      ring
    have htermH : ∀ e : H.edgeSet, ωH' e * BH e z =
        ω (Sum.inr e) * conicBiasBlock Γ p (eSum (Sum.inr e)) z := fun e ↦ by
      rw [conicBiasBlock_apply]
      dsimp only [ωH', ωH, distH, BH, Matrix.of_apply, x]
      rw [digraphIncidenceTranspose_apply]
      have hi2 : (if z = (eH.symm e).1.2 then (1 : ℝ) else 0) =
          if z = (eSum (Sum.inr e)).1.2 then 1 else 0 := ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hi1 : (if z = (eH.symm e).1.1 then (1 : ℝ) else 0) =
          if z = (eSum (Sum.inr e)).1.1 then 1 else 0 := ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [hi2, hi1]
      have hd1 : (eH.symm e).1.1 = (eSum (Sum.inr e)).1.1 := rfl
      have hd2 : (eH.symm e).1.2 = (eSum (Sum.inr e)).1.2 := rfl
      rw [hd1, hd2, spatialPos_apply, spatialPos_apply]
      ring
    simp_rw [htermG, htermH]
  have hli_MG : LinearIndependent ℝ MG.row :=
    (isRigidityIndep_iff_forall_isGenericConfig_row G d).mp hG x hx
  have hunit_GM : IsUnit (MG * MGᵀ) := isUnit_mul_transpose_of_linearIndependent_row MG hli_MG
  have hli_BH : LinearIndependent ℝ BH.row := by
    have hli0 :=
      linearIndependent_digraphIncidenceTranspose_of_isAcyclic hDH_loop hDH_orient hDH_acyc
    exact (linearIndependent_equiv eH).mp (by convert hli0; ext a z; simp [BH])
  have hunit_GB : IsUnit (BH * BHᵀ) := isUnit_mul_transpose_of_linearIndependent_row BH hli_BH
  let A : Matrix G.edgeSet H.edgeSet ℝ := (MG * MGᵀ)⁻¹ * (MG * MHᵀ)
  let Ctilde : Matrix H.edgeSet G.edgeSet ℝ := (BH * BHᵀ)⁻¹ * (BH * BGᵀ)
  have hωG_rel : ωG = -(ωH ᵥ* Aᵀ) := by
    have hmul : (ωG ᵥ* MG + ωH ᵥ* MH) ᵥ* MGᵀ = 0 := by rw [hsp_eq, Matrix.zero_vecMul]
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at hmul
    have h2 : ωG ᵥ* (MG * MGᵀ) = -(ωH ᵥ* (MH * MGᵀ)) := eq_neg_of_add_eq_zero_left hmul
    have h3 : (ωG ᵥ* (MG * MGᵀ)) ᵥ* (MG * MGᵀ)⁻¹ = (-(ωH ᵥ* (MH * MGᵀ))) ᵥ* (MG * MGᵀ)⁻¹ :=
      congrArg (fun v ↦ v ᵥ* (MG * MGᵀ)⁻¹) h2
    rw [Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_GM), Matrix.vecMul_one,
      Matrix.neg_vecMul, Matrix.vecMul_vecMul] at h3
    have htr : (MH * MGᵀ) * (MG * MGᵀ)⁻¹ = Aᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rwa [htr] at h3
  have hωH'_rel : ωH' = -(ωG' ᵥ* Ctildeᵀ) := by
    have hmul : (ωG' ᵥ* BG + ωH' ᵥ* BH) ᵥ* BHᵀ = 0 := by rw [hbi_eq, Matrix.zero_vecMul]
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at hmul
    have h2 : ωH' ᵥ* (BH * BHᵀ) = -(ωG' ᵥ* (BG * BHᵀ)) := eq_neg_of_add_eq_zero_right hmul
    have h3 : (ωH' ᵥ* (BH * BHᵀ)) ᵥ* (BH * BHᵀ)⁻¹ = (-(ωG' ᵥ* (BG * BHᵀ))) ᵥ* (BH * BHᵀ)⁻¹ :=
      congrArg (fun v ↦ v ᵥ* (BH * BHᵀ)⁻¹) h2
    rw [Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_GB), Matrix.vecMul_one,
      Matrix.neg_vecMul, Matrix.vecMul_vecMul] at h3
    have htr : (BG * BHᵀ) * (BH * BHᵀ)⁻¹ = Ctildeᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rwa [htr] at h3
  have hdouble_orient : ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet), e₁.1 = e₂.1 →
      (eG.symm e₁).1 = (eH.symm e₂).1.swap := by
    intro e₁ e₂ heq
    have hs1 := heG_s e₁
    have hs2 := heH_s e₂
    rw [← hs1, ← hs2] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have hg : DG.Adj (eG.symm e₁).1.1 (eG.symm e₁).1.2 := (eG.symm e₁).2
      have hh : DH.Adj (eH.symm e₂).1.1 (eH.symm e₂).1.2 := (eH.symm e₂).2
      rw [← h1, ← h2] at hh
      exact hdisj_arcs _ _ ⟨hg, hh⟩
    · ext <;> simp [h1, h2]
  have hA_double : ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet), e₂.1 ∈ G.edgeSet →
      A e₁ e₂ = if e₁.1 = e₂.1 then 1 else 0 := by
    intro e₁ e₂ he₂G
    let e₂' : G.edgeSet := ⟨e₂.1, he₂G⟩
    have hadj_G : G.Adj (eH.symm e₂).1.1 (eH.symm e₂).1.2 :=
      G.mem_edgeSet.mp (heH_s e₂ ▸ he₂G)
    have hrow_eq : MH.row e₂ = MG.row e₂' := by
      refine funext fun zi ↦ ?_
      have he_eq : e₂ =
          ⟨s((eH.symm e₂).1.1, (eH.symm e₂).1.2), H.mem_edgeSet.mpr (eH.symm e₂).2.1⟩ :=
        Subtype.ext (heH_s e₂).symm
      have he'_eq : e₂' = ⟨s((eH.symm e₂).1.1, (eH.symm e₂).1.2), G.mem_edgeSet.mpr hadj_G⟩ :=
        Subtype.ext (heH_s e₂).symm
      simp only [Matrix.row_apply]
      conv_lhs => rw [he_eq]
      conv_rhs => rw [he'_eq]
      dsimp [MH, MG]
      rw [euclideanRigidityMatrix_apply_mk H x (eH.symm e₂).2.1 zi,
        euclideanRigidityMatrix_apply_mk G x hadj_G zi]
    have hcol_eq : (MG * MHᵀ) *ᵥ Pi.single e₂ 1 = (MG * MGᵀ) *ᵥ Pi.single e₂' 1 := by
      refine funext fun e ↦ ?_
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      change (MG * MHᵀ) e e₂ = (MG * MGᵀ) e e₂'
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun zi _ ↦ ?_
      have hz := congrFun hrow_eq zi
      simp only [Matrix.row_apply] at hz
      rw [hz]
    have hA_col : A *ᵥ Pi.single e₂ 1 = Pi.single e₂' 1 := by
      dsimp [A]
      rw [← Matrix.mulVec_mulVec, hcol_eq, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_GM), Matrix.one_mulVec]
    have hval := congrFun hA_col e₁
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.single_apply,
      Subtype.ext_iff, e₂'] at hval
    exact hval
  have hC_double : ∀ (e₂ : H.edgeSet) (e₁ : G.edgeSet), e₁.1 ∈ H.edgeSet →
      Ctilde e₂ e₁ = if e₂.1 = e₁.1 then -1 else 0 := by
    intro e₂ e₁ he₁H
    let e₁' : H.edgeSet := ⟨e₁.1, he₁H⟩
    have hrow_neg : BG.row e₁ = -BH.row e₁' := by
      ext z
      have hswap := hdouble_orient e₁ e₁' rfl
      simp only [Matrix.row_apply, Pi.neg_apply, BG, BH, Matrix.of_apply,
        digraphIncidenceTranspose_apply, hswap, Prod.fst_swap, Prod.snd_swap]
      ring
    have hcol_eq : (BH * BGᵀ) *ᵥ Pi.single e₁ 1 = -((BH * BHᵀ) *ᵥ Pi.single e₁' 1) := by
      refine funext fun e ↦ ?_
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.neg_apply]
      change (BH * BGᵀ) e e₁ = -((BH * BHᵀ) e e₁')
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz := congrFun hrow_neg z
      simp only [Matrix.row_apply, Pi.neg_apply] at hz
      rw [hz]; ring
    have hC_col : Ctilde *ᵥ Pi.single e₁ 1 = -Pi.single e₁' 1 := by
      dsimp [Ctilde]
      rw [← Matrix.mulVec_mulVec, hcol_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_GB), Matrix.one_mulVec]
    have hval := congrFun hC_col e₂
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.neg_apply, Pi.single_apply,
      Subtype.ext_iff, e₁'] at hval
    by_cases heq : e₂.1 = e₁.1 <;> simp [heq] at hval ⊢ <;> linarith
  let EG' : Finset (Sym2 V) := G.edgeFinset \ H.edgeFinset
  have hEG' : ∀ e ∈ EG', ¬ e.IsDiag := fun e he ↦
    G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
  let SG' := conicEvalSubfield hd hEG' xp
  have hcoord_SG' : ∀ u i, x u i ∈ SG' := fun u i ↦ coord_mem_conicEvalSubfield hd hEG' xp u i
  have hMG_SG' : ∀ e zi, MG e zi ∈ SG' := by
    intro ⟨e₀, he₀⟩ zi
    induction e₀ using Sym2.inductionOn with | _ u w =>
    have huw : G.Adj u w := G.mem_edgeSet.mp he₀
    dsimp [MG]
    rw [euclideanRigidityMatrix_apply_mk G x huw zi]
    refine SG'.add_mem ?_ ?_ <;> split_ifs
    · exact SG'.sub_mem (hcoord_SG' u zi.2) (hcoord_SG' w zi.2)
    · exact SG'.zero_mem
    · exact SG'.sub_mem (hcoord_SG' w zi.2) (hcoord_SG' u zi.2)
    · exact SG'.zero_mem
  have hMH_SG' : ∀ e zi, MH e zi ∈ SG' := by
    intro ⟨e₀, he₀⟩ zi
    induction e₀ using Sym2.inductionOn with | _ u w =>
    have huw : H.Adj u w := H.mem_edgeSet.mp he₀
    dsimp [MH]
    rw [euclideanRigidityMatrix_apply_mk H x huw zi]
    refine SG'.add_mem ?_ ?_ <;> split_ifs
    · exact SG'.sub_mem (hcoord_SG' u zi.2) (hcoord_SG' w zi.2)
    · exact SG'.zero_mem
    · exact SG'.sub_mem (hcoord_SG' w zi.2) (hcoord_SG' u zi.2)
    · exact SG'.zero_mem
  have hBG_SG' : ∀ e z, BG e z ∈ SG' := by
    intro e z
    simp only [BG, Matrix.of_apply, digraphIncidenceTranspose_apply]
    refine SG'.sub_mem ?_ ?_ <;> split_ifs <;> [exact SG'.one_mem; exact SG'.zero_mem;
      exact SG'.one_mem; exact SG'.zero_mem]
  have hBH_SG' : ∀ e z, BH e z ∈ SG' := by
    intro e z
    simp only [BH, Matrix.of_apply, digraphIncidenceTranspose_apply]
    refine SG'.sub_mem ?_ ?_ <;> split_ifs <;> [exact SG'.one_mem; exact SG'.zero_mem;
      exact SG'.one_mem; exact SG'.zero_mem]
  have hA_SG' : ∀ e₁ e₂, A e₁ e₂ ∈ SG' := by
    intro e₁ e₂
    dsimp [A]; rw [Matrix.mul_apply]
    refine SG'.sum_mem fun k _ ↦ SG'.mul_mem ?_ ?_
    · refine inv_matrix_apply_mem_conicEvalSubfield hd hEG' xp (fun a b ↦ ?_) e₁ k
      rw [Matrix.mul_apply]
      exact SG'.sum_mem fun zi _ ↦ SG'.mul_mem (hMG_SG' a zi) (hMG_SG' b zi)
    · rw [Matrix.mul_apply]
      exact SG'.sum_mem fun zi _ ↦ SG'.mul_mem (hMG_SG' k zi) (hMH_SG' e₂ zi)
  have hC_SG' : ∀ e₂ e₁, Ctilde e₂ e₁ ∈ SG' := by
    intro e₂ e₁
    dsimp [Ctilde]; rw [Matrix.mul_apply]
    refine SG'.sum_mem fun k _ ↦ SG'.mul_mem ?_ ?_
    · refine inv_matrix_apply_mem_conicEvalSubfield hd hEG' xp (fun a b ↦ ?_) e₂ k
      rw [Matrix.mul_apply]
      exact SG'.sum_mem fun z _ ↦ SG'.mul_mem (hBH_SG' a z) (hBH_SG' b z)
    · rw [Matrix.mul_apply]
      exact SG'.sum_mem fun z _ ↦ SG'.mul_mem (hBH_SG' k z) (hBG_SG' e₁ z)
  let EH' : Finset (Sym2 V) := H.edgeFinset \ G.edgeFinset
  have hEH' : ∀ e ∈ EH', ¬ e.IsDiag := fun e he ↦
    H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
  have hdisj_GH : Disjoint EH' EG' := by
    rw [Finset.disjoint_left]
    intro e heH heG
    exact (Finset.mem_sdiff.mp heG).2 (Finset.mem_sdiff.mp heH).1
  let toH : EH' → H.edgeSet := fun e ↦
    ⟨e.1, SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp e.2).1⟩
  let toG : EG' → G.edgeSet := fun e ↦
    ⟨e.1, SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp e.2).1⟩
  have hdist_SG' : ∀ e₁ : EG', distG (toG e₁) ∈ SG' := by
    intro e₁
    have hnorm : distG (toG e₁) = ‖xp.1 (eG.symm (toG e₁)).1.1 - xp.1 (eG.symm (toG e₁)).1.2‖ := rfl
    rw [hnorm]
    have hs : s((eG.symm (toG e₁)).1.1, (eG.symm (toG e₁)).1.2) ∈ EG' := by
      rw [heG_s (toG e₁)]; exact e₁.2
    exact norm_sub_mem_conicEvalSubfield hd hEG' xp hs
  let eqv := conicFuncSpaceEquivEvalSubfield hd hEG' xp
  let Asym : Matrix EH' EH' (conicFuncSpace d EG') :=
    Matrix.of fun a b ↦ eqv.symm
      ⟨-∑ e₁ : EG', Ctilde (toH a) (toG e₁) * distG (toG e₁) * A (toG e₁) (toH b),
        SG'.neg_mem (SG'.sum_mem fun e₁ _ ↦
          SG'.mul_mem (SG'.mul_mem (hC_SG' _ _) (hdist_SG' e₁)) (hA_SG' _ _))⟩
  let Bmat : Matrix EH' EH' ℝ :=
    Matrix.diagonal (fun e : EH' ↦
      distFunc d e.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩) +
    Asym.map (fun f ↦ f.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩)
  have hunit_B : IsUnit Bmat := isUnit_diag_dist_add_of_disjoint hd hEH' hEG' hdisj_GH Asym hp
  have hB_ker : Bmat *ᵥ (fun b : EH' ↦ ωH (toH b)) = 0 := by
    refine funext fun a ↦ ?_
    have ha_notG : (toH a).1 ∉ G.edgeSet := by
      rw [← SimpleGraph.mem_edgeFinset]; exact (Finset.mem_sdiff.mp a.2).2
    have hωH_a := congrFun hωH'_rel (toH a)
    simp only [ωH', Pi.neg_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply] at hωH_a
    have hωG_exp : ∀ e₁ : G.edgeSet, ωG e₁ = -∑ e₂ : H.edgeSet, A e₁ e₂ * ωH e₂ := fun e₁ ↦ by
      have h1 := congrFun hωG_rel e₁
      simp only [Pi.neg_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply] at h1
      rw [h1]
      dsimp only [ωH]
      congr 1
      exact Finset.sum_congr rfl fun e₂ _ ↦ mul_comm _ _
    have hsum1 : ∑ e₁ : G.edgeSet, ωG' e₁ * Ctilde (toH a) e₁ =
        ∑ e₁ : EG', ωG' (toG e₁) * Ctilde (toH a) (toG e₁) := by
      let sG : Finset G.edgeSet := Finset.univ.filter fun e ↦ e.1 ∈ EG'
      have hbij : ∑ e₁ : EG', ωG' (toG e₁) * Ctilde (toH a) (toG e₁) =
          ∑ e₁ ∈ sG, ωG' e₁ * Ctilde (toH a) e₁ :=
        Finset.sum_bij (fun e _ ↦ toG e)
          (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : G.edgeSet ↦ x.1) h))
          (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun e₁ _ hnot ↦ ?_).symm
      have he₁H : e₁.1 ∈ H.edgeSet := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, EG', Finset.mem_sdiff,
          SimpleGraph.mem_edgeFinset] at hnot
        by_contra hnotH
        exact hnot ⟨e₁.2, hnotH⟩
      have hne : (toH a).1 ≠ e₁.1 := fun h ↦ ha_notG (h ▸ e₁.2)
      rw [hC_double (toH a) e₁ he₁H, ite_eq_right hne, mul_zero]
    have hsum2 : ∀ e₁ : EG', ωG (toG e₁) = -∑ b : EH', A (toG e₁) (toH b) * ωH (toH b) := by
      intro e₁
      rw [hωG_exp (toG e₁)]
      congr 1
      let sH : Finset H.edgeSet := Finset.univ.filter fun e ↦ e.1 ∈ EH'
      have hbij : ∑ b : EH', A (toG e₁) (toH b) * ωH (toH b) =
          ∑ e₂ ∈ sH, A (toG e₁) e₂ * ωH e₂ :=
        Finset.sum_bij (fun b _ ↦ toH b)
          (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : H.edgeSet ↦ x.1) h))
          (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun e₂ _ hnot ↦ ?_).symm
      have he₂G : e₂.1 ∈ G.edgeSet := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, EH', Finset.mem_sdiff,
          SimpleGraph.mem_edgeFinset] at hnot
        by_contra hnotG
        exact hnot ⟨e₂.2, hnotG⟩
      have he₁_notH : (toG e₁).1 ∉ H.edgeSet := by
        rw [← SimpleGraph.mem_edgeFinset]; exact (Finset.mem_sdiff.mp e₁.2).2
      have hne : (toG e₁).1 ≠ e₂.1 := fun h ↦ he₁_notH (h ▸ e₂.2)
      rw [hA_double (toG e₁) e₂ he₂G, ite_eq_right hne, zero_mul]
    have hdist_a :
        distFunc d a.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩ = distH (toH a) := by
      have hs := heH_s (toH a)
      change distFunc d a.1 xp = ‖x (eH.symm (toH a)).1.1 - x (eH.symm (toH a)).1.2‖
      have ha_eq : a.1 = s((eH.symm (toH a)).1.1, (eH.symm (toH a)).1.2) := hs.symm
      rw [ha_eq, distFunc_mk]
    have heqv_val : ∀ b : EH',
        (Asym.map (fun f ↦ f.1 ⟨spatialPos p, isGenericConicConfig_iff.mp hp⟩)) a b =
          -∑ e₁ : EG', Ctilde (toH a) (toG e₁) * distG (toG e₁) * A (toG e₁) (toH b) := by
      intro b
      change (eqv.symm _).1 xp = _
      exact coe_conicFuncSpaceEquivEvalSubfield_symm hd hEG' xp _
    simp only [Bmat, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply,
      Pi.zero_apply, add_mul, Finset.sum_add_distrib]
    simp_rw [heqv_val]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdist_a, hωH_a, hsum1]
    simp only [ωG', hsum2, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul,
      Finset.mul_sum]
    rw [add_comm]
    refine add_eq_zero_iff_eq_neg.mpr ?_
    rw [← Finset.sum_neg_distrib]
    calc
      ∑ b : EH', -∑ e₁ : EG', Ctilde (toH a) (toG e₁) * distG (toG e₁) * A (toG e₁) (toH b) *
          ωH (toH b)
        = -∑ b : EH', ∑ e₁ : EG',
            Ctilde (toH a) (toG e₁) * distG (toG e₁) * A (toG e₁) (toH b) * ωH (toH b) := by
            rw [Finset.sum_neg_distrib]
      _ = -∑ e₁ : EG', ∑ b : EH',
            distG (toG e₁) * (A (toG e₁) (toH b) * ωH (toH b)) * Ctilde (toH a) (toG e₁) := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            ring
  have hωH_out : ∀ e : H.edgeSet, e.1 ∉ G.edgeSet → ωH e = 0 := by
    intro e he_notG
    have heEH' : e.1 ∈ EH' := Finset.mem_sdiff.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr e.2, by rwa [SimpleGraph.mem_edgeFinset]⟩
    have hvec0 : (fun b : EH' ↦ ωH (toH b)) = 0 := by
      have h := congrArg (fun v ↦ Bmat⁻¹ *ᵥ v) hB_ker
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_B),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact congrFun hvec0 ⟨e.1, heEH'⟩
  have hωG_out : ∀ e : G.edgeSet, e.1 ∉ H.edgeSet → ωG e = 0 := by
    intro e he_notH
    have h1 := congrFun hωG_rel e
    simp only [Pi.neg_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply] at h1
    change ωG e = -∑ x_1, ωH x_1 * A e x_1 at h1
    rw [h1, neg_eq_zero]
    refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
    by_cases he₂G : e₂.1 ∈ G.edgeSet
    · have hne : e.1 ≠ e₂.1 := fun h ↦ he_notH (h ▸ e₂.2)
      rw [hA_double e e₂ he₂G, ite_eq_right hne, mul_zero]
    · rw [hωH_out e₂ he₂G, zero_mul]
  have hωH_in : ∀ e : H.edgeSet, e.1 ∈ G.edgeSet → ωH e = 0 := by
    intro e heG
    let eG_e : G.edgeSet := ⟨e.1, heG⟩
    have h1 := congrFun hωH'_rel e
    simp only [ωH', Pi.neg_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply] at h1
    rw [Finset.sum_eq_single eG_e] at h1
    · rw [hC_double e eG_e e.2, ite_eq_left rfl] at h1
      have hωG_e : ωG eG_e = -ωH e := by
        have hg := congrFun hωG_rel eG_e
        simp only [ωG, Pi.neg_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply] at hg
        rw [Finset.sum_eq_single e] at hg
        · rw [hA_double eG_e e heG, ite_eq_left rfl] at hg
          linarith
        · intro e₂ _ hne
          by_cases he₂G : e₂.1 ∈ G.edgeSet
          · rw [hA_double eG_e e₂ he₂G,
              ite_eq_right (fun h ↦ hne (Subtype.ext h.symm)), mul_zero]
          · rw [hωH_out e₂ he₂G, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ e)).elim
      have hdist_eq : distG eG_e = distH e := by
        have hswap := hdouble_orient eG_e e rfl
        dsimp [distG, distH]
        rw [hswap, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
      have hdist_pos : 0 < distH e := by
        dsimp [distH]
        rw [norm_pos_iff, sub_ne_zero]
        exact fun hxeq ↦ (hDH_loop (eH.symm e).1.1
          (hx.injective (by omega) hxeq ▸ (eH.symm e).2)).elim
      have hzero : 2 * (distH e * ωH e) = 0 := by
        dsimp [ωG'] at h1
        rw [hdist_eq, hωG_e] at h1
        linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)).resolve_left
        hdist_pos.ne'
    · intro e₁ _ hne
      by_cases he₁H : e₁.1 ∈ H.edgeSet
      · rw [hC_double e e₁ he₁H,
          ite_eq_right (fun h ↦ hne (Subtype.ext h.symm)), mul_zero]
      · dsimp [ωG']; rw [hωG_out e₁ he₁H, mul_zero, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ eG_e)).elim
  have hωH_all : ∀ e : H.edgeSet, ωH e = 0 := fun e ↦
    if heG : e.1 ∈ G.edgeSet then hωH_in e heG else hωH_out e heG
  have hωG_all : ∀ e : G.edgeSet, ωG e = 0 := fun e ↦
    if heH : e.1 ∈ H.edgeSet then by
      have h1 := congrFun hωG_rel e
      simp only [Pi.neg_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply] at h1
      change ωG e = -∑ x_1, ωH x_1 * A e x_1 at h1
      rw [h1, Finset.sum_eq_zero (fun e₂ _ ↦ by rw [hωH_all e₂, zero_mul]), neg_zero]
    else hωG_out e heH
  rintro (e | e)
  · exact hωG_all e
  · exact hωH_all e

/-- Corollary of Lemma 4.10 (`article.tex` L660–661): for $d \ge 2$, if $G$ is minimally rigid in
$\mathbb{R}^d$ and $H$ is a spanning tree, then $G \cup H$ is minimally rigid in $\mathbb{R}^d$. -/
theorem isMinimallyRigidIn_ofUnion_of_isMinimallyRigidGraph_of_isTree {V : Type*} [Fintype V]
    {d : ℕ} (hd : 2 ≤ d) {G H : SimpleGraph V}
    (hG : G.IsMinimallyRigidGraph d) (hH : H.IsTree) :
    (ConicGraph.ofUnion G H).IsMinimallyRigidIn d := by
  classical
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : Fintype H.edgeSet := Subtype.fintype _
  rw [ConicGraph.isMinimallyRigidIn_iff]
  obtain ⟨hG_ind, hG_card⟩ := (isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet G d).mp hG
  obtain ⟨hH_conn, hH_card⟩ := SimpleGraph.isTree_iff_connected_and_card.mp hH
  have _ : Nonempty V := hH_conn.nonempty
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨isIndependentIn_ofUnion_of_isRigidityIndep_of_isAcyclic hd hG_ind hH.isAcyclic, ?_⟩
  have hdec : IsConicDecomposition (ConicGraph.ofUnion G H) G H := isConicDecomposition_iff.mpr rfl
  rw [hdec.edgeCount_eq, hG_card, conicMaxRank_def]
  have hcard_H : Nat.card H.edgeSet = Fintype.card V - 1 := by
    simp only [Nat.card_eq_fintype_card] at hH_card ⊢
    omega
  rw [hcard_H]

private lemma isMinimallyRigidGraph_of_isRigidGraph_of_isRigidityIndep {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hrig : G.IsRigidGraph d) (hind : G.IsRigidityIndep d) :
    G.IsMinimallyRigidGraph d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hV : d ≤ Fintype.card V
  · exact (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV).mpr
      ⟨hrig, hind⟩
  · have htop : G = ⊤ := (SimpleGraph.isRigidGraph_iff_eq_top_of_card_le (by omega)).mp hrig
    subst htop
    let _ : Fintype (⊤ : SimpleGraph V).edgeSet := Subtype.fintype _
    rw [isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet,
      euclideanMaxRank_of_le (by omega), Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    exact ⟨hind, rfl⟩

private lemma exists_isMinimallyRigidGraph_le_of_isRigidGraph {V : Type*} [Finite V]
    {d : ℕ} {G : SimpleGraph V} (hrig : G.IsRigidGraph d) :
    ∃ G' ≤ G, G'.IsMinimallyRigidGraph d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel _
  suffices ∀ (k : ℕ) (G' : SimpleGraph V), G' ≤ G → G'.IsRigidGraph d →
      Nat.card G'.edgeSet ≤ k → ∃ G'' ≤ G', G''.IsMinimallyRigidGraph d by
    obtain ⟨G', hle', hmin⟩ := this (Nat.card G.edgeSet) G le_rfl hrig le_rfl
    exact ⟨G', hle', hmin⟩
  intro k
  induction k with
  | zero =>
    intro G' _ hrig' hcard
    refine ⟨G', le_rfl, ?_⟩
    rw [SimpleGraph.isMinimallyRigidGraph_iff]
    refine ⟨hrig', fun e he _ ↦ ?_⟩
    have hpos : 0 < Nat.card G'.edgeSet := by
      rw [Nat.card_eq_fintype_card]
      exact @Fintype.card_pos _ _ ⟨⟨e, he⟩⟩
    omega
  | succ k ih =>
    intro G' _ hrig' hcard
    by_cases hmin : G'.IsMinimallyRigidGraph d
    · exact ⟨G', le_rfl, hmin⟩
    · rw [SimpleGraph.isMinimallyRigidGraph_iff] at hmin
      push Not at hmin
      obtain ⟨e, he, hdel_rig⟩ := hmin hrig'
      let _ : DecidableRel G'.Adj := Classical.decRel _
      let _ : DecidableRel (G'.deleteEdges {e}).Adj := Classical.decRel _
      have hdel_le : G'.deleteEdges {e} ≤ G' := SimpleGraph.deleteEdges_le {e}
      have hcard_del : Nat.card (G'.deleteEdges {e}).edgeSet < Nat.card G'.edgeSet := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
          SimpleGraph.card_edgeSet]
        have hsub : (G'.deleteEdges {e}).edgeFinset ⊂ G'.edgeFinset := by
          refine ⟨SimpleGraph.edgeFinset_mono hdel_le, fun hle_rev ↦ ?_⟩
          have he_del : e ∈ (G'.deleteEdges {e}).edgeSet :=
            SimpleGraph.mem_edgeFinset.mp (hle_rev (SimpleGraph.mem_edgeFinset.mpr he))
          rw [SimpleGraph.edgeSet_deleteEdges] at he_del
          exact he_del.2 rfl
        exact Finset.card_lt_card hsub
      obtain ⟨G'', hle'', hmin''⟩ := ih (G'.deleteEdges {e}) (hdel_le.trans ‹G' ≤ G›)
        hdel_rig (by omega)
      exact ⟨G'', hle''.trans hdel_le, hmin''⟩

/-- Implication I.1 (`\label{it: Converse sense}`, L523 & L657–661): for $d \ge 2$, if $G$ is a
rigid Euclidean graph in $\mathbb{R}^d$ and $H$ is a connected Euclidean graph, then their union
$G \cup H$ is rigid in $\mathbb{R}^d$. -/
theorem isRigidIn_ofUnion_of_isRigidGraph_of_connected {V : Type*} [Fintype V] {d : ℕ}
    (hd : 2 ≤ d) {G H : SimpleGraph V} (hG : G.IsRigidGraph d) (hH : H.Connected) :
    (ConicGraph.ofUnion G H).IsRigidIn d := by
  classical
  obtain ⟨G', hG'_le, hG'_min⟩ := exists_isMinimallyRigidGraph_le_of_isRigidGraph hG
  obtain ⟨H', hH'_le, hH'_tree⟩ := hH.exists_isTree_le
  exact (isMinimallyRigidIn_ofUnion_of_isMinimallyRigidGraph_of_isTree hd hG'_min
    hH'_tree).isRigidIn.mono (ConicGraph.isSubconicOf_ofUnion hG'_le hH'_le)

end Lemma410AndImplicationI1

section Lemma411

private lemma exists_isMinimallyRigidGraph_between {V : Type*} [Finite V]
    {d : ℕ} {G₀ G₁ : SimpleGraph V} (hle : G₀ ≤ G₁) (hind₀ : G₀.IsRigidityIndep d)
    (hrig₁ : G₁.IsRigidGraph d) :
    ∃ G : SimpleGraph V, G₀ ≤ G ∧ G ≤ G₁ ∧ G.IsMinimallyRigidGraph d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G₁.Adj := Classical.decRel _
  suffices ∀ (k : ℕ) (G : SimpleGraph V), G₀ ≤ G → G ≤ G₁ → G.IsRigidityIndep d →
      Nat.card G₁.edgeSet - Nat.card G.edgeSet ≤ k →
      ∃ G' : SimpleGraph V, G₀ ≤ G' ∧ G' ≤ G₁ ∧ G'.IsMinimallyRigidGraph d by
    exact this (Nat.card G₁.edgeSet - Nat.card G₀.edgeSet) G₀ le_rfl hle hind₀ le_rfl
  intro k
  induction k with
  | zero =>
    intro G h0G hGG₁ hind hdiff
    have hcard_le : Nat.card G.edgeSet ≤ Nat.card G₁.edgeSet := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        SimpleGraph.card_edgeSet]
      exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hGG₁)
    have hG_eq : G = G₁ := by
      let _ : DecidableRel G.Adj := Classical.decRel _
      have heq_f : G.edgeFinset = G₁.edgeFinset :=
        Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hGG₁) (by
          rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card,
            ← Nat.card_eq_fintype_card]
          omega)
      ext u w
      have := Finset.ext_iff.mp heq_f s(u, w)
      simpa using this
    exact ⟨G, h0G, hGG₁, isMinimallyRigidGraph_of_isRigidGraph_of_isRigidityIndep
      (hG_eq ▸ hrig₁) hind⟩
  | succ k ih =>
    intro G h0G hGG₁ hind hdiff
    by_cases hrig : G.IsRigidGraph d
    · exact ⟨G, h0G, hGG₁, isMinimallyRigidGraph_of_isRigidGraph_of_isRigidityIndep hrig hind⟩
    · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
      have hex_edge : ∃ e ∈ G₁.edgeSet, e ∉ G.edgeSet ∧
          EuclideanGeometry.undirectedRigidityRow p e ∉
            Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow p '' G.edgeSet) := by
        by_contra hall
        push Not at hall
        have hspan_le :
            Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow p '' G₁.edgeSet) ≤
              Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow p '' G.edgeSet) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨e, he, rfl⟩
          by_cases heG : e ∈ G.edgeSet
          · exact Submodule.subset_span ⟨e, heG, rfl⟩
          · exact hall e he heG
        have _ : Module.Finite ℝ ↥(Submodule.span ℝ
            (EuclideanGeometry.undirectedRigidityRow p '' G₁.edgeSet)) :=
          FiniteDimensional.span_of_finite ℝ ((Set.toFinite G₁.edgeSet).image _)
        have _ : Module.Finite ℝ ↥(Submodule.span ℝ
            (EuclideanGeometry.undirectedRigidityRow p '' G.edgeSet)) :=
          FiniteDimensional.span_of_finite ℝ ((Set.toFinite G.edgeSet).image _)
        have hrk_le : G₁.rigidityRank d ≤ G.rigidityRank d := by
          rw [SimpleGraph.rigidityRank_def, SimpleGraph.rigidityRank_def,
            G₁.rigidityMatroid_eq_vectorMatroid hp, G.rigidityMatroid_eq_vectorMatroid hp,
            Matroid.vectorMatroid_rank_eq_finrank, Matroid.vectorMatroid_rank_eq_finrank]
          exact Submodule.finrank_mono hspan_le
        by_cases hV : d ≤ Fintype.card V
        · have hrk₁ := (SimpleGraph.isRigidGraph_iff_rigidityRank hV).mp hrig₁
          have hrkG := G.rigidityRank_add_choose_le_of_le hV
          exact hrig ((SimpleGraph.isRigidGraph_iff_rigidityRank hV).mpr (by omega))
        · have htop₁ : G₁ = ⊤ :=
            (SimpleGraph.isRigidGraph_iff_eq_top_of_card_le (by omega)).mp hrig₁
          have htop_ind : (⊤ : SimpleGraph V).IsRigidityIndep d :=
            (⊤ : SimpleGraph V).isRigidityIndep_of_card_le (by omega)
          have htop_li : LinearIndepOn ℝ (EuclideanGeometry.undirectedRigidityRow p)
              (⊤ : SimpleGraph V).edgeSet :=
            ((⊤ : SimpleGraph V).rigidityMatroid_indep_iff_of_isGenericConfig hp).mp htop_ind |>.2
          have hnot_top : G ≠ ⊤ := fun h ↦ hrig (h ▸ htop₁ ▸ hrig₁)
          have hex : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w := by
            by_contra hno; push Not at hno
            apply hnot_top; ext u w
            exact ⟨fun h ↦ G.ne_of_adj h, fun h ↦ hno u w h⟩
          obtain ⟨u, w, hne, hnG⟩ := hex
          have he_top : s(u, w) ∈ (⊤ : SimpleGraph V).edgeSet :=
            (⊤ : SimpleGraph V).mem_edgeSet.mpr hne
          have he_notG : s(u, w) ∉ G.edgeSet := by simpa using hnG
          have hmem_span := hall s(u, w) (htop₁ ▸ he_top) he_notG
          have hsub_top : G.edgeSet ⊆ (⊤ : SimpleGraph V).edgeSet :=
            SimpleGraph.edgeSet_mono le_top
          have hli_sub :=
            (linearIndepOn_insert he_notG).mp (htop_li.mono (Set.insert_subset he_top hsub_top))
          exact hli_sub.2 hmem_span
      obtain ⟨e, heG₁, he_notG, hrow_not⟩ := hex_edge
      have hdiag : ¬ e.IsDiag := G₁.not_isDiag_of_mem_edgeSet heG₁
      let G_next : SimpleGraph V :=
        { Adj := fun u w ↦ G.Adj u w ∨ s(u, w) = e
          symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ .inl h1.symm)
            (fun h1 ↦ .inr (Sym2.eq_swap.trans h1))⟩
          loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x)
            (fun h1 ↦ hdiag (h1 ▸ Sym2.diag_isDiag x))⟩ }
      have hG_next_edgeSet : G_next.edgeSet = insert e G.edgeSet := by
        ext e'
        induction e' using Sym2.inductionOn with | _ u w =>
        simp [G_next, or_comm]
      have hG_le_next : G ≤ G_next := fun _ _ h ↦ .inl h
      have hnext_le_G₁ : G_next ≤ G₁ := fun u w h ↦
        h.elim (@hGG₁ u w) (fun h1 ↦ G₁.mem_edgeSet.mp (h1 ▸ heG₁))
      have hind_next : G_next.IsRigidityIndep d := by
        rw [SimpleGraph.isRigidityIndep_def, G_next.rigidityMatroid_indep_iff_of_isGenericConfig hp,
          hG_next_edgeSet]
        refine ⟨Set.Subset.rfl, (linearIndepOn_insert he_notG).mpr ⟨?_, hrow_not⟩⟩
        exact (G.rigidityMatroid_indep_iff_of_isGenericConfig hp).mp hind |>.2
      let _ : DecidableRel G.Adj := Classical.decRel _
      let _ : DecidableRel G_next.Adj := Classical.decRel _
      have hcard_next : Nat.card G_next.edgeSet = Nat.card G.edgeSet + 1 := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
          SimpleGraph.card_edgeSet]
        have hins : G_next.edgeFinset = insert e G.edgeFinset := by
          ext e'; simp [hG_next_edgeSet]
        rw [hins, Finset.card_insert_of_notMem (by rwa [SimpleGraph.mem_edgeFinset])]
      have hcard_le₁ : Nat.card G_next.edgeSet ≤ Nat.card G₁.edgeSet := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
          SimpleGraph.card_edgeSet]
        exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hnext_le_G₁)
      exact ih G_next (h0G.trans hG_le_next) hnext_le_G₁ hind_next (by omega)

/-- Lemma 4.11 (`\label{lem: Existence of minimially rigid Euclidean sub-graph}`, L667–688):
for $d \ge 2$, if a conic graph $C = (V, E_S, E_D)$ is minimally rigid in $\mathbb{R}^d$, then there
exists a decomposition $(G, H)$ of $C$ such that $G$ is minimally rigid in $\mathbb{R}^d$. -/
theorem exists_isConicDecomposition_isMinimallyRigidGraph {V : Type*} [Fintype V]
    {d : ℕ} (C : ConicGraph V) (hmin : C.IsMinimallyRigidIn d) :
    ∃ G H : SimpleGraph V, IsConicDecomposition C G H ∧ G.IsMinimallyRigidGraph d := by
  classical
  let GD := C.doubleGraph
  let GS := C.simpleGraph
  let G₁ := GS ⊔ GD
  obtain ⟨DS, hDS⟩ := GS.exists_isOrientationOf
  let Γ : Digraph V := DS ⊔ GD.toDigraph
  have hdisj : ∀ u w : V, ¬ (GS.Adj u w ∧ GD.Adj u w) :=
    fun u w ⟨h1, h2⟩ ↦ SimpleGraph.disjoint_left.mp C.disjoint u w h1 h2
  have hΓ_loop : Γ.IsLoopless := fun u h ↦ h.elim (hDS.isLoopless u) (GD.isLoopless_toDigraph u)
  have hconic : toConicGraph Γ = C := by
    have hstrict : Γ.toSimpleGraphStrict = GD := by
      ext u w
      simp only [Digraph.toSimpleGraphStrict, Γ, Digraph.sup_adj, SimpleGraph.toDigraph_adj]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun hd ↦ ⟨hd.ne, .inr hd, .inr hd.symm⟩⟩
      rcases h1 with hs1 | hd1
      · rcases h2 with hs2 | hd2
        · exact (hDS.isOriented.not_adj_symm hs1 hs2).elim
        · exact hd2.symm
      · exact hd1
    have hincl : Γ.toSimpleGraphInclusive = GS ⊔ GD := by
      ext u w
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Γ, Digraph.sup_adj,
        SimpleGraph.toDigraph_adj, SimpleGraph.sup_adj]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
      · rcases hor with (hs | hd) | (hs | hd)
        · exact .inl (hDS.adj_of_adj hs)
        · exact .inr hd
        · exact .inl (hDS.adj_of_adj hs).symm
        · exact .inr hd.symm
      · rcases hor with hs | hd
        · exact ⟨hs.ne, (hDS.adj_or_adj_of_adj hs).imp Or.inl Or.inl⟩
        · exact ⟨hd.ne, .inl (.inr hd)⟩
    ext u w
    · simp only [toConicGraph_simpleGraph, hstrict, hincl, SimpleGraph.sdiff_adj,
        SimpleGraph.sup_adj]
      exact ⟨fun ⟨hor, hnd⟩ ↦ hor.resolve_right hnd,
        fun hs ↦ ⟨.inl hs, fun hd ↦ hdisj u w ⟨hs, hd⟩⟩⟩
    · simp only [toConicGraph_doubleGraph, hstrict, GD]
  obtain ⟨p, hp⟩ := exists_isGenericConicConfig V d
  let x := spatialPos p
  have hx : EuclideanGeometry.IsGenericConfig x := isGenericConicConfig_iff.mp hp
  obtain ⟨hmin_ind, _⟩ := ConicGraph.isMinimallyRigidIn_iff.mp hmin
  have hli_Γ : LinearIndependent ℝ (conicRigidityMatrix Γ p).row :=
    (ConicGraph.isIndependentIn_def C d).mp hmin_ind Γ p hΓ_loop hconic hp
  have hrig_Γ : IsConicInfinitesimallyRigid Γ p :=
    (ConicGraph.isRigidIn_def C d).mp hmin.isRigidIn Γ p hΓ_loop hconic hp
  let _ : DecidableRel GD.Adj := Classical.decRel _
  let _ : DecidableRel Γ.Adj := Classical.decRel _
  let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
  have hGD_ind : GD.IsRigidityIndep d := by
    rw [SimpleGraph.isRigidityIndep_def, GD.rigidityMatroid_indep_iff_of_isGenericConfig hx]
    refine ⟨Set.Subset.rfl, ?_⟩
    change LinearIndependent ℝ fun e : GD.edgeSet ↦ EuclideanGeometry.undirectedRigidityRow x e.1
    rw [Fintype.linearIndependent_iff]
    intro c hc_sum e
    let ω : {a : V × V // Γ.Adj a.1 a.2} → ℝ := fun a ↦
      if hd : GD.Adj a.1.1 a.1.2 then c ⟨s(a.1.1, a.1.2), GD.mem_edgeSet.mpr hd⟩ else 0
    have hω_sum :
        ∑ a : {a : V × V // Γ.Adj a.1 a.2}, ω a • (conicRigidityMatrix Γ p).row a = 0 := by
      ext (zi | z)
      · simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, conicRigidityMatrix_apply_inl,
          conicEuclideanBlock_apply, smul_eq_mul, Pi.zero_apply]
        have hpair : ∀ e' : GD.edgeSet,
            ∑ a : {a : V × V // Γ.Adj a.1 a.2},
              (if s(a.1.1, a.1.2) = e'.1 then
                ω a * ((if zi.1 = a.1.1 then (p a.1.1).1 zi.2 - (p a.1.2).1 zi.2 else 0) +
                  (if zi.1 = a.1.2 then (p a.1.2).1 zi.2 - (p a.1.1).1 zi.2 else 0)) else 0) =
            2 * (c e' * EuclideanGeometry.undirectedRigidityRow x e'.1
              (Pi.single zi.1 (EuclideanSpace.single zi.2 (1 : ℝ)))) := by
          intro ⟨e₀, he₀⟩
          induction e₀ using Sym2.inductionOn with | _ u w =>
          have huw : GD.Adj u w := GD.mem_edgeSet.mp he₀
          have hne : u ≠ w := huw.ne
          have hfilt : (Finset.univ.filter fun a : {a : V × V // Γ.Adj a.1 a.2} ↦
              s(a.1.1, a.1.2) = s(u, w)) =
              {⟨(u, w), .inr huw⟩, ⟨(w, u), .inr huw.symm⟩} := by
            ext ⟨⟨a, b⟩, hab⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, Sym2.eq_iff]
          rw [← Finset.sum_filter, hfilt,
            Finset.sum_pair (fun h ↦ hne (Prod.mk.inj (Subtype.mk.inj h)).1)]
          have hω1 : ω ⟨(u, w), .inr huw⟩ = c ⟨s(u, w), he₀⟩ := by
            dsimp only [ω]; exact dite_eq_left huw
          have hω2 : ω ⟨(w, u), .inr huw.symm⟩ = c ⟨s(u, w), he₀⟩ := by
            dsimp only [ω]; rw [dite_eq_left huw.symm]
            congr 1; exact Subtype.ext Sym2.eq_swap
          have hsingle : ∀ k : Fin d, (EuclideanSpace.single zi.2 (1 : ℝ)).ofLp k =
              if k = zi.2 then 1 else 0 :=
            fun k ↦ PiLp.single_apply 2 ℝ zi.2 (1 : ℝ) k
          have hvec_at : ∀ (y : V) (k : Fin d),
              ((Pi.single zi.1 (EuclideanSpace.single zi.2 (1 : ℝ)) :
                  V → EuclideanSpace ℝ (Fin d)) y).ofLp k =
                if y = zi.1 then if k = zi.2 then 1 else 0 else 0 := by
            intro y k
            by_cases hy : y = zi.1
            · subst hy; rw [Pi.single_eq_same, ite_eq_left rfl, hsingle]
            · rw [Pi.single_eq_of_ne hy, ite_eq_right hy]; rfl
          rw [hω1, hω2, EuclideanGeometry.undirectedRigidityRow_mk, PiLp.inner_apply,
            Finset.sum_eq_single zi.2]
          · simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hvec_at,
              ↓reduceIte, x, spatialPos_apply]
            by_cases hzu : zi.1 = u <;> by_cases hzw : zi.1 = w
            · exact (hne (hzu.symm.trans hzw)).elim
            · subst hzu
              simp only [↓reduceIte, hne, hne.symm, add_zero]
              ring
            · subst hzw
              simp only [↓reduceIte, hne, hne.symm, zero_add]
              ring
            · have huz : u ≠ zi.1 := Ne.symm hzu
              have hwz : w ≠ zi.1 := Ne.symm hzw
              simp only [ite_eq_right hzu, ite_eq_right hzw, ite_eq_right huz,
                ite_eq_right hwz]
              ring
          · intro k _ hkz
            simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hvec_at]
            simp [ite_eq_right hkz]
          · intro hm; exact (hm (Finset.mem_univ zi.2)).elim
        have htot : ∑ a : {a : V × V // Γ.Adj a.1 a.2},
              ω a * ((if zi.1 = a.1.1 then (p a.1.1).1 zi.2 - (p a.1.2).1 zi.2 else 0) +
                (if zi.1 = a.1.2 then (p a.1.2).1 zi.2 - (p a.1.1).1 zi.2 else 0)) =
            ∑ e' : GD.edgeSet, ∑ a : {a : V × V // Γ.Adj a.1 a.2},
              if s(a.1.1, a.1.2) = e'.1 then
                ω a * ((if zi.1 = a.1.1 then (p a.1.1).1 zi.2 - (p a.1.2).1 zi.2 else 0) +
                  (if zi.1 = a.1.2 then (p a.1.2).1 zi.2 - (p a.1.1).1 zi.2 else 0)) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hd : GD.Adj a.1.1 a.1.2
          · rw [Finset.sum_eq_single ⟨s(a.1.1, a.1.2), GD.mem_edgeSet.mpr hd⟩]
            · simp
            · exact fun _ _ hne ↦ ite_eq_right fun h ↦ (hne (Subtype.ext h.symm)).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · have hω0 : ω a = 0 := by dsimp only [ω]; exact dite_eq_right hd
            simp only [hω0, zero_mul, ite_self, Finset.sum_const_zero]
        rw [htot]
        simp_rw [hpair]
        rw [← Finset.mul_sum]
        have hlin := congrArg (fun f : (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ ↦
          f (Pi.single zi.1 (EuclideanSpace.single zi.2 (1 : ℝ)))) hc_sum
        simpa [LinearMap.sum_apply, smul_eq_mul] using hlin
      · simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, conicRigidityMatrix_apply_inr,
          conicBiasBlock_apply, smul_eq_mul, Pi.zero_apply]
        have hpair : ∀ e' : GD.edgeSet,
            ∑ a : {a : V × V // Γ.Adj a.1 a.2},
              (if s(a.1.1, a.1.2) = e'.1 then
                ω a * (‖(p a.1.1).1 - (p a.1.2).1‖ *
                  ((if z = a.1.2 then (1 : ℝ) else 0) -
                    (if z = a.1.1 then 1 else 0))) else 0) = 0 := by
          intro ⟨e₀, he₀⟩
          induction e₀ using Sym2.inductionOn with | _ u w =>
          have huw : GD.Adj u w := GD.mem_edgeSet.mp he₀
          have hne : u ≠ w := huw.ne
          have hfilt : (Finset.univ.filter fun a : {a : V × V // Γ.Adj a.1 a.2} ↦
              s(a.1.1, a.1.2) = s(u, w)) =
              {⟨(u, w), .inr huw⟩, ⟨(w, u), .inr huw.symm⟩} := by
            ext ⟨⟨a, b⟩, hab⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, Sym2.eq_iff]
          rw [← Finset.sum_filter, hfilt,
            Finset.sum_pair (fun h ↦ hne (Prod.mk.inj (Subtype.mk.inj h)).1)]
          have hω1 : ω ⟨(u, w), .inr huw⟩ = c ⟨s(u, w), he₀⟩ := by
            dsimp only [ω]; exact dite_eq_left huw
          have hω2 : ω ⟨(w, u), .inr huw.symm⟩ = c ⟨s(u, w), he₀⟩ := by
            dsimp only [ω]; rw [dite_eq_left huw.symm]
            congr 1; exact Subtype.ext Sym2.eq_swap
          rw [hω1, hω2, norm_sub_rev (p w).1 (p u).1]
          ring
        have htot : ∑ a : {a : V × V // Γ.Adj a.1 a.2},
              ω a * (‖(p a.1.1).1 - (p a.1.2).1‖ *
                ((if z = a.1.2 then (1 : ℝ) else 0) - (if z = a.1.1 then 1 else 0))) =
            ∑ e' : GD.edgeSet, ∑ a : {a : V × V // Γ.Adj a.1 a.2},
              if s(a.1.1, a.1.2) = e'.1 then
                ω a * (‖(p a.1.1).1 - (p a.1.2).1‖ *
                  ((if z = a.1.2 then (1 : ℝ) else 0) - (if z = a.1.1 then 1 else 0))) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hd : GD.Adj a.1.1 a.1.2
          · rw [Finset.sum_eq_single ⟨s(a.1.1, a.1.2), GD.mem_edgeSet.mpr hd⟩]
            · simp
            · exact fun _ _ hne ↦ ite_eq_right fun h ↦ (hne (Subtype.ext h.symm)).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · have hω0 : ω a = 0 := by dsimp only [ω]; exact dite_eq_right hd
            simp only [hω0, zero_mul, ite_self, Finset.sum_const_zero]
        rw [htot]
        simp_rw [hpair]
        simp
    have hω0 := Fintype.linearIndependent_iff.mp hli_Γ ω hω_sum
    obtain ⟨e₀, he₀⟩ := e
    induction e₀ using Sym2.inductionOn with | _ u w =>
    have huw : GD.Adj u w := GD.mem_edgeSet.mp he₀
    have h := hω0 ⟨(u, w), .inr huw⟩
    simpa [ω, huw] using h
  have hG₁_rig : G₁.IsRigidGraph d := by
    rw [SimpleGraph.isRigidGraph_iff]
    refine ⟨x, ?_⟩
    rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
    refine le_antisymm ?_ (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G₁ x)
    intro v hv
    have hadm : IsAdmissibleConicVelocity Γ p (v, (0 : V → ℝ)) := by
      rw [isAdmissibleConicVelocity_iff]
      intro u w huw
      have hadj₁ : G₁.Adj u w := by
        rcases huw with hs | hd
        · exact .inl (hDS.adj_of_adj hs)
        · exact .inr hd
      have h0 := congrFun hv ⟨(u, w), hadj₁⟩
      simp only [EuclideanGeometry.asimowRothRigidityMap_apply, Pi.zero_apply] at h0
      simp only [Pi.zero_apply, sub_self, mul_zero, add_zero]
      simpa [x, spatialPos_apply] using h0
    exact ((isTrivialConicVelocity_def p (v, 0)).mp
      ((isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial.mp hrig_Γ) (v, 0) hadm)).1
  obtain ⟨G, hGD_le_G, hG_le_G₁, hG_min⟩ :=
    exists_isMinimallyRigidGraph_between (le_sup_right : GD ≤ G₁) hGD_ind hG₁_rig
  let H : SimpleGraph V := (GS \ G) ⊔ GD
  refine ⟨G, H, ?_, hG_min⟩
  rw [isConicDecomposition_iff]
  ext u w
  · simp only [ConicGraph.ofUnion_simpleGraph, H, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
    refine ⟨fun hor ↦ ?_, fun hgs ↦ ?_⟩
    · rcases hor with ⟨hg, hnh⟩ | ⟨hh, hng⟩
      · rcases @hG_le_G₁ u w hg with hgs | hgd
        · exact hgs
        · exact (hnh (.inr hgd)).elim
      · rcases hh with ⟨hgs, _⟩ | hgd
        · exact hgs
        · exact (hng (@hGD_le_G u w hgd)).elim
    · have hngd : ¬ GD.Adj u w := fun hgd ↦ hdisj u w ⟨hgs, hgd⟩
      by_cases hg : G.Adj u w
      · exact .inl ⟨hg, fun hh ↦ hh.elim (fun h ↦ h.2 hg) hngd⟩
      · exact .inr ⟨.inl ⟨hgs, hg⟩, hg⟩
  · simp only [ConicGraph.ofUnion_doubleGraph, H, SimpleGraph.inf_adj, SimpleGraph.sup_adj,
      SimpleGraph.sdiff_adj]
    exact ⟨fun ⟨hg, hh⟩ ↦ hh.elim (fun h ↦ (h.2 hg).elim) id,
      fun hgd ↦ ⟨@hGD_le_G u w hgd, .inr hgd⟩⟩

end Lemma411

end Papers.arxiv_2207_03310
