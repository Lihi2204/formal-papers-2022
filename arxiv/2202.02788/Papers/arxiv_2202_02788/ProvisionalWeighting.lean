module

/- Source paper attribution (adapted work):
   Adapted from: Ralph Keusch, "Vertex-Coloring Graphs with 4-Edge-Weightings",
   arXiv:2202.02788, https://arxiv.org/abs/2202.02788 (Combinatorica, 2023,
   https://doi.org/10.1007/s00493-023-00027-6). Copyright (c) 2022-2023 Ralph Keusch,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Spanning-Tree Parity Adjustment and Provisional Weighting for 4-Edge-Weightings

This module formalizes the first phase of the proof of the main theorem in Ralph Keusch's
"Vertex-Coloring Graphs with 4-Edge-Weightings" (arXiv:2202.02788; *Combinatorica* 2023):
given a finite connected simple graph `G` on at least `3` vertices, a vertex `v₀` whose deletion
leaves `H = G[V \ {v₀}]` connected, and a maximum cut `(S, T)` of `H`, we construct a provisional
edge weighting `μ : G.EdgeLabeling ℕ` taking values in `{1, 2, 3}` (`{1, 2}` on edges incident to
`v₀`, `{2, 3}` on cut edges of `(S, T)`, and `2` on same-side edges of `(S, T)`) such that every
vertex in `S` has even `μ`-weighted degree and every vertex in `T` has odd `μ`-weighted degree.

## Main declarations

- `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_provisional_weighting`: existence of the
  provisional weighting `μ` achieving prescribed cut parities on `H = G[V \ {v₀}]`.

## Source correspondence

Corresponds to Keusch's paper (`arXiv:2202.02788v3`):
- Proof of Theorem 1 (Section 2): bottom-up parity adjustment along a rooted spanning tree of
  `G(S, T)` together with root edge `{v₀, r}`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2202_02788.FourEdgeWeighting

/-! ### 1. Spanning-Tree Parity Adjustment -/

section TreeParity

variable {W : Type*}

/-- Finite sector finset of a vertex `u` in a finite rooted tree `(T', r)`. -/
private noncomputable def sectorFinset [Fintype W] {T' : SimpleGraph W} (hT : T'.IsTree)
    (r u : W) : Finset W :=
  let _ : DecidablePred (fun w ↦ w ∈ hT.sector r u) := Classical.decPred _
  Finset.univ.filter (fun w ↦ w ∈ hT.sector r u)

private lemma mem_sectorFinset_iff [Fintype W] {T' : SimpleGraph W} (hT : T'.IsTree)
    {r u w : W} :
    w ∈ sectorFinset hT r u ↔ w ∈ hT.sector r u := by
  unfold sectorFinset
  simp

/-- Canonical bottom-up `{0, 1}`-valued tree-edge parity selector on a finite rooted tree `(T', r)`:
an edge `{u, v}` of `T'` where `v` is the child of `u` receives weight `1` iff the sum of target
parities `target w` over `w ∈ sectorFinset hT r v` is odd. -/
private noncomputable def treeParityMod [Fintype W] {T' : SimpleGraph W} (hT : T'.IsTree) (r : W)
    (target : W → ZMod 2) : T'.EdgeLabeling ℕ := by
  classical
  exact EdgeLabeling.mk
    (fun u v _hadj ↦
      let child : W := if hT.IsChild r u v then v else u
      (∑ w ∈ sectorFinset hT r child, target w).val)
    (fun u v hadj ↦ by
      have hchild_symm :
          (if hT.IsChild r v u then u else v) = (if hT.IsChild r u v then v else u) := by
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with huv | hvu
        · have hnvu : ¬ hT.IsChild r v u := fun h ↦
            hT.notMem_sector_of_isChild huv h.isAncestor
          simp [huv, hnvu]
        · have hnuv : ¬ hT.IsChild r u v := fun h ↦
            hT.notMem_sector_of_isChild hvu h.isAncestor
          simp [hvu, hnuv]
      dsimp only
      rw [hchild_symm])

private lemma treeParityMod_get_eq [Fintype W] {T' : SimpleGraph W} (hT : T'.IsTree) (r u v : W)
    (target : W → ZMod 2) (hadj : T'.Adj u v) :
    (treeParityMod hT r target).get u v hadj =
      (∑ w ∈ sectorFinset hT r
        (let _ : Decidable (hT.IsChild r u v) := Classical.propDecidable _;
          if hT.IsChild r u v then v else u),
        target w).val := by
  unfold treeParityMod
  rw [EdgeLabeling.get_mk]

private lemma treeParityMod_le_one [Fintype W] {T' : SimpleGraph W} (hT : T'.IsTree) (r : W)
    (target : W → ZMod 2) (e : T'.edgeSet) :
    treeParityMod hT r target e ≤ 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : T'.Adj u v := he
    change (treeParityMod hT r target).get u v hadj ≤ 1
    rw [treeParityMod_get_eq]
    exact Nat.lt_succ_iff.mp (ZMod.val_lt _)

private lemma treeParityMod_get_child [Fintype W] {T' : SimpleGraph W} (hT : T'.IsTree) {r u v : W}
    (target : W → ZMod 2) (hchild : hT.IsChild r u v) :
    ((treeParityMod hT r target).get u v hchild.adj : ZMod 2) =
      ∑ w ∈ sectorFinset hT r v, target w := by
  rw [treeParityMod_get_eq]
  have hite :
      (let _ : Decidable (hT.IsChild r u v) := Classical.propDecidable _;
        if hT.IsChild r u v then v else u) = v :=
    ite_eq_left hchild
  rw [hite, ZMod.natCast_zmod_val]

private lemma sector_partition_finset [Fintype W] {T' : SimpleGraph W}
    [DecidableRel T'.Adj] (hT : T'.IsTree) (r u : W) (target : W → ZMod 2) :
    (∑ w ∈ sectorFinset hT r u, target w) =
      target u +
        ∑ c ∈ hT.childrenFinset r u, ∑ w ∈ sectorFinset hT r c, target w := by
  classical
  have hu_mem : u ∈ sectorFinset hT r u :=
    (mem_sectorFinset_iff hT).mpr (hT.isAncestor_refl r u)
  rw [← Finset.add_sum_erase _ _ hu_mem]
  congr 1
  have hbiU : (sectorFinset hT r u).erase u =
      (hT.childrenFinset r u).biUnion (fun c ↦ sectorFinset hT r c) := by
    ext x
    simp only [Finset.mem_erase, mem_sectorFinset_iff, Finset.mem_biUnion,
      hT.mem_childrenFinset_iff]
    constructor
    · rintro ⟨hxu, hxsec⟩
      obtain ⟨c, ⟨hc, hxc⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := x)).mp ⟨hxsec, hxu⟩
      exact ⟨c, hc, hxc⟩
    · rintro ⟨c, hc, hxc⟩
      refine ⟨fun h ↦ hT.notMem_sector_of_isChild hc (h ▸ hxc),
        hT.isAncestor_trans hc.isAncestor hxc⟩
  rw [hbiU, Finset.sum_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  change Disjoint (sectorFinset hT r c₁) (sectorFinset hT r c₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp
    (hT.disjoint_sector_of_isChild_ne (hT.mem_childrenFinset_iff.mp hc₁)
      (hT.mem_childrenFinset_iff.mp hc₂) hne)
    ((mem_sectorFinset_iff hT).mp hx₁) ((mem_sectorFinset_iff hT).mp hx₂)

private lemma treeParityMod_weightedDegree_ne_root [Fintype W] {T' : SimpleGraph W}
    [DecidableRel T'.Adj] (hT : T'.IsTree) {r v : W} (target : W → ZMod 2) (hv : v ≠ r) :
    ((treeParityMod hT r target).weightedDegree v : ZMod 2) = target v := by
  classical
  let p := hT.treeParent r v
  have hp_child : hT.IsChild r p v := hT.isChild_treeParent hv
  have hp_mem : p ∈ T'.neighborFinset v := (T'.mem_neighborFinset v p).mpr hp_child.adj.symm
  rw [EdgeLabeling.weightedDegree_def, Nat.cast_sum]
  let termFn : W → ZMod 2 := fun w ↦
    if w = p then ∑ x ∈ sectorFinset hT r v, target x
    else ∑ x ∈ sectorFinset hT r w, target x
  have hattach :
      ∑ w ∈ (T'.neighborFinset v).attach,
        (((treeParityMod hT r target).get v w.1 ((T'.mem_neighborFinset v w.1).mp w.2) : ℕ) :
          ZMod 2) =
      ∑ w ∈ (T'.neighborFinset v).attach, termFn w.1 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hadj : T'.Adj v w.1 := (T'.mem_neighborFinset v w.1).mp w.2
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hvw | hwv
    · have hwp : w.1 ≠ p := fun heq ↦
        hT.notMem_sector_of_isChild hp_child (heq ▸ hvw.isAncestor)
      dsimp only [termFn]
      rw [ite_eq_right hwp]
      exact treeParityMod_get_child hT target hvw
    · have hwp : w.1 = p := hwv.unique_parent hp_child
      dsimp only [termFn]
      rw [ite_eq_left hwp, EdgeLabeling.get_comm]
      exact treeParityMod_get_child hT target hwv
  rw [hattach, Finset.sum_attach (T'.neighborFinset v) termFn,
    ← Finset.add_sum_erase _ _ hp_mem]
  have hterm_p : termFn p = ∑ x ∈ sectorFinset hT r v, target x := by simp [termFn]
  have herase : (T'.neighborFinset v).erase p = hT.childrenFinset r v := by
    ext w
    simp only [Finset.mem_erase, T'.mem_neighborFinset, hT.mem_childrenFinset_iff]
    constructor
    · rintro ⟨hwp, hadj⟩
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hvw | hwv
      · exact hvw
      · exact absurd (hwv.unique_parent hp_child) hwp
    · intro hvw
      refine ⟨fun heq ↦ hT.notMem_sector_of_isChild hp_child (heq ▸ hvw.isAncestor), hvw.adj⟩
  have hsum_erase :
      (∑ w ∈ (T'.neighborFinset v).erase p, termFn w) =
      ∑ c ∈ hT.childrenFinset r v, ∑ x ∈ sectorFinset hT r c, target x := by
    rw [← herase]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    dsimp only [termFn]
    exact ite_eq_right (Finset.ne_of_mem_erase hw)
  rw [hterm_p, hsum_erase, sector_partition_finset hT r v target]
  set S_children := ∑ c ∈ hT.childrenFinset r v, ∑ x ∈ sectorFinset hT r c, target x
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc
    target v + S_children + S_children
      = target v + (2 : ZMod 2) * S_children := by ring
    _ = target v := by rw [h2, zero_mul, add_zero]

end TreeParity

/-! ### 2. Provisional Weighting `μ` on Connected Graphs (`|V| ≥ 3`) -/

section ProvisionalWeighting

variable {V : Type*}

/-- Existence of the provisional `{1, 2, 3}`-edge-weighting `μ` from the first phase of Keusch's
proof: given a connected graph `G` on `|V| ≥ 3` vertices, a vertex `v₀` whose deletion leaves
`H = G[V \ {v₀}]` connected, and a maximum cut `(S, T)` of `H`, there exists a neighbor `r` of `v₀`
and `μ : G.EdgeLabeling ℕ` such that:
- edges incident to `v₀` other than `{v₀, r}` have weight `2`, and `{v₀, r}` has weight in
  `{1, 2}`;
- edges inside `H` have weight in `{2, 3}`, with weight `2` on all same-side edges of `(S, T)`;
- every vertex in `S` has even `μ`-weighted degree and every vertex in `T` has odd `μ`-weighted
  degree. -/
theorem exists_provisional_weighting [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (v₀ : V) (hH_conn : (G.induce ({v₀}ᶜ : Set V)).Connected)
    {S T : Finset (({v₀}ᶜ : Set V))}
    (hmax : (G.induce ({v₀}ᶜ : Set V)).IsMaxCut S T) :
    ∃ (r : ({v₀}ᶜ : Set V)) (hr_adj : G.Adj v₀ r.1) (μ : G.EdgeLabeling ℕ),
      (∀ w (hw : G.Adj v₀ w), w ≠ r.1 → μ.get v₀ w hw = 2) ∧
      (1 ≤ μ.get v₀ r.1 hr_adj ∧ μ.get v₀ r.1 hr_adj ≤ 2) ∧
      (∀ x y : ({v₀}ᶜ : Set V), ∀ hxy : G.Adj x.1 y.1,
        2 ≤ μ.get x.1 y.1 hxy ∧ μ.get x.1 y.1 hxy ≤ 3) ∧
      (∀ x y : ({v₀}ᶜ : Set V), ∀ hxy : G.Adj x.1 y.1,
        (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T) → μ.get x.1 y.1 hxy = 2) ∧
      (∀ x ∈ S, Even (μ.weightedDegree x.1)) ∧
      (∀ x ∈ T, Odd (μ.weightedDegree x.1)) := by
  classical
  let W := (({v₀}ᶜ : Set V))
  let H : SimpleGraph W := G.induce ({v₀}ᶜ : Set V)
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r_val, hr_adj⟩ := hconn.preconnected.exists_adj_of_nontrivial v₀
  let r : W := ⟨r_val, hr_adj.ne'⟩
  have hB_conn : (H.between (S : Set W) (T : Set W)).Connected :=
    hmax.connected_between hH_conn
  obtain ⟨T', hT'_le, hT'_tree⟩ := hB_conn.exists_isTree_le
  let target : W → ZMod 2 := fun x ↦ if x ∈ T then 1 else 0
  let τ : T'.EdgeLabeling ℕ := treeParityMod hT'_tree r target
  let rem : ZMod 2 := target r - (τ.weightedDegree r : ZMod 2)
  let w₀ : ℕ := if rem = 1 then 1 else 2
  have hw₀_bounds : 1 ≤ w₀ ∧ w₀ ≤ 2 := by
    dsimp only [w₀]; split_ifs <;> omega
  have hw₀_mod : (w₀ : ZMod 2) = rem := by
    dsimp only [w₀]
    by_cases hrem1 : rem = 1
    · rw [ite_eq_left hrem1, hrem1]; decide
    · rw [ite_eq_right hrem1]
      have hrem0 : rem = 0 := by
        have hlt : rem.val < 2 := rem.val_lt
        have hne1 : rem.val ≠ 1 := fun h ↦ hrem1 (by
          rw [← ZMod.natCast_zmod_val rem, h]; decide)
        have h0 : rem.val = 0 := by omega
        rw [← ZMod.natCast_zmod_val rem, h0]; decide
      rw [hrem0]; decide
  let raw (u v : V) (_hadj : G.Adj u v) : ℕ :=
    if hu : u = v₀ then
      if v = r.1 then w₀ else 2
    else if hv : v = v₀ then
      if u = r.1 then w₀ else 2
    else
      if hT' : T'.Adj ⟨u, hu⟩ ⟨v, hv⟩ then
        2 + τ.get ⟨u, hu⟩ ⟨v, hv⟩ hT'
      else 2
  have hraw_symm : ∀ u v (hadj : G.Adj u v), raw v u hadj.symm = raw u v hadj := by
    intro u v hadj
    by_cases hu : u = v₀
    · have hv : v ≠ v₀ := hu ▸ hadj.ne'
      simp [raw, hu, hv]
    · by_cases hv : v = v₀
      · simp [raw, hu, hv]
      · simp only [raw, hu, hv, ↓reduceDIte]
        by_cases hT' : T'.Adj ⟨u, hu⟩ ⟨v, hv⟩
        · have hT's : T'.Adj ⟨v, hv⟩ ⟨u, hu⟩ := hT'.symm
          simp only [hT', hT's, ↓reduceDIte]
          rw [τ.get_comm]
        · have hT's : ¬ T'.Adj ⟨v, hv⟩ ⟨u, hu⟩ := fun h ↦ hT' h.symm
          simp [hT', hT's]
  let μ : G.EdgeLabeling ℕ := EdgeLabeling.mk raw hraw_symm
  have hmod : ∀ x : W, (μ.weightedDegree x.1 : ZMod 2) = target x := by
    intro x
    have hx_ne : x.1 ≠ v₀ := x.2
    let equivV : Option W ≃ V :=
      { toFun := fun o ↦ match o with | none => v₀ | some y => y.1
        invFun := fun v ↦ if hv : v = v₀ then none else some ⟨v, hv⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some y =>
            have hy : y.1 ≠ v₀ := y.2
            simp [hy]
        right_inv := fun v ↦ by by_cases hv : v = v₀ <;> simp [hv] }
    have hsum_split :
        (μ.weightedDegree x.1 : ZMod 2) =
          ((if h : G.Adj x.1 v₀ then μ.get x.1 v₀ h else 0 : ℕ) : ZMod 2) +
            ∑ y : W, ((if h : G.Adj x.1 y.1 then μ.get x.1 y.1 h else 0 : ℕ) : ZMod 2) := by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, Nat.cast_sum, ← Equiv.sum_comp equivV,
        Fintype.sum_option]
      rfl
    have h2zero : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have hterm_v₀ :
        ((if h : G.Adj x.1 v₀ then μ.get x.1 v₀ h else 0 : ℕ) : ZMod 2) =
          if x = r then rem else 0 := by
      by_cases hxr : x = r
      · subst hxr
        have hr_ne : r.1 ≠ v₀ := r.2
        rw [dite_eq_left hr_adj.symm]
        simp [μ, raw, EdgeLabeling.get_mk, hr_ne, hw₀_mod]
      · have hxr_val : x.1 ≠ r.1 := fun h ↦ hxr (Subtype.ext h)
        by_cases hadj : G.Adj x.1 v₀
        · rw [dite_eq_left hadj, ite_eq_right hxr]
          have hget : μ.get x.1 v₀ hadj = 2 := by
            simp [μ, raw, EdgeLabeling.get_mk, hx_ne, hxr_val]
          rw [hget, h2zero]
        · rw [dite_eq_right hadj, ite_eq_right hxr, Nat.cast_zero]
    have hterm_W :
        (∑ y : W, ((if h : G.Adj x.1 y.1 then μ.get x.1 y.1 h else 0 : ℕ) : ZMod 2)) =
          (τ.weightedDegree x : ZMod 2) := by
      rw [EdgeLabeling.weightedDegree_eq_sum_univ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy_ne : y.1 ≠ v₀ := y.2
      by_cases hT' : T'.Adj x y
      · have hadj : G.Adj x.1 y.1 := (hT'_le hT').1
        rw [dite_eq_left hadj, dite_eq_left hT']
        have hget : μ.get x.1 y.1 hadj = 2 + τ.get x y hT' := by
          simp [μ, raw, EdgeLabeling.get_mk, hx_ne, hy_ne, hT']
        rw [hget, Nat.cast_add, h2zero, zero_add]
      · rw [dite_eq_right hT']
        by_cases hadj : G.Adj x.1 y.1
        · rw [dite_eq_left hadj]
          have hget : μ.get x.1 y.1 hadj = 2 := by
            simp [μ, raw, EdgeLabeling.get_mk, hx_ne, hy_ne, hT']
          rw [hget, h2zero, Nat.cast_zero]
        · rw [dite_eq_right hadj]
    rw [hsum_split, hterm_v₀, hterm_W]
    by_cases hxr : x = r
    · subst hxr
      simp only [↓reduceIte, rem]
      ring
    · rw [ite_eq_right hxr, zero_add]
      exact treeParityMod_weightedDegree_ne_root hT'_tree target hxr
  refine ⟨r, hr_adj, μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw hwr
    simp [μ, raw, EdgeLabeling.get_mk, hwr]
  · simp only [μ, raw, EdgeLabeling.get_mk, ↓reduceDIte, ↓reduceIte]
    exact hw₀_bounds
  · intro x y hxy
    have hx_ne : x.1 ≠ v₀ := x.2
    have hy_ne : y.1 ≠ v₀ := y.2
    change 2 ≤ raw x.1 y.1 hxy ∧ raw x.1 y.1 hxy ≤ 3
    simp only [raw, hx_ne, hy_ne, ↓reduceDIte]
    split_ifs with hT'
    · have hle := treeParityMod_le_one hT'_tree r target ⟨s(⟨x.1, hx_ne⟩, ⟨y.1, hy_ne⟩), hT'⟩
      change τ.get ⟨x.1, hx_ne⟩ ⟨y.1, hy_ne⟩ hT' ≤ 1 at hle
      omega
    · omega
  · intro x y hxy hsame
    have hx_ne : x.1 ≠ v₀ := x.2
    have hy_ne : y.1 ≠ v₀ := y.2
    change raw x.1 y.1 hxy = 2
    simp only [raw, hx_ne, hy_ne, ↓reduceDIte]
    have hnotT' : ¬ T'.Adj ⟨x.1, hx_ne⟩ ⟨y.1, hy_ne⟩ := by
      intro hT'
      have hB : (H.between (S : Set W) (T : Set W)).Adj x y := hT'_le hT'
      rcases hsame with ⟨hxS, hyS⟩ | ⟨hxT, hyT⟩
      · rcases hB.2 with ⟨_, hyT⟩ | ⟨hxT, _⟩
        · exact Finset.disjoint_left.mp hmax.1.1 hyS hyT
        · exact Finset.disjoint_left.mp hmax.1.1 hxS hxT
      · rcases hB.2 with ⟨hxS, _⟩ | ⟨_, hyS⟩
        · exact Finset.disjoint_left.mp hmax.1.1 hxS hxT
        · exact Finset.disjoint_left.mp hmax.1.1 hyS hyT
    exact dite_eq_right hnotT'
  · intro x hxS
    have hxT : x ∉ T := Finset.disjoint_left.mp hmax.1.1 hxS
    have h0 : (μ.weightedDegree x.1 : ZMod 2) = 0 := by
      rw [hmod x]
      simp [target, hxT]
    rwa [ZMod.natCast_eq_zero_iff_even] at h0
  · intro x hxT
    have h1 : (μ.weightedDegree x.1 : ZMod 2) = 1 := by
      rw [hmod x]
      simp [target, hxT]
    rw [Nat.odd_iff]
    have hval := congrArg ZMod.val h1
    have hval1 : (1 : ZMod 2).val = 1 := by decide
    rwa [ZMod.val_natCast, hval1] at hval

end ProvisionalWeighting

end Papers.arxiv_2202_02788.FourEdgeWeighting
