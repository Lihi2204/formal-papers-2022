module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.HomFormCore

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Execution Tree and Optimal Branch Tree for `P`-Linear Forms (§5.3)

This module proves the structural base-realization bounds underlying Lemma 5.6 of Per Austrin,
Petteri Kaski, and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of
Computing, 2022, doi:10.4086/toc.2022.v018a016):

* **Internal-node crossing partition & rank bound** (`treeCrossSet_internal_partition`,
  `nodeTotalRank_le_rpow`): at every internal node `p` of a branch decomposition tree `T₀` of width
  `w`, `nodeTotalRank P T₀ c d p ≤ c ^ (w * (ω + δ) / 2)`.
* **Base execution tree (`homCrossBase_execTree`)**: looplessness and amortized-cost-`≤ B` binary
  execution tree for `homCrossBaseRealization`.
* **Optimal branch tree (`exists_opt_branchTree`)**: extracts a binary tree `T₀` over the edges of
  `P` whose crossing sets all have cardinality at most `hypergraphBranchwidth P`.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Internal-node crossing partition and rank exponent bound -/

/-- Partition identities for the crossing sets `(C_x, C_y, C_z)` at an internal node `p`. -/
theorem treeCrossSet_internal_partition {k : ℕ} {V : Type} [Fintype V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    (hnd : (treeLeaves T₀).Nodup) (p : IntNode T₀) :
    let Cx := treeCrossSet P T₀ p.toTreeNode
    let Cy := treeCrossSet P T₀ p.leftChild
    let Cz := treeCrossSet P T₀ p.rightChild
    (∀ v ∈ Cx, v ∈ Cy ∨ v ∈ Cz) ∧
    (∀ v ∈ Cy, v ∈ Cx ∨ v ∈ Cz) ∧
    (∀ v ∈ Cz, v ∈ Cx ∨ v ∈ Cy) := by
  intro Cx Cy Cz
  have hsub_eq := p.subtree_toTreeNode
  have hnd_sub : (treeLeaves p.toTreeNode.subtree).Nodup := by
    have hgen : ∀ {t : BinTree (Fin P.edges.card)} (q : TreeNode t),
        (treeLeaves t).Nodup → (treeLeaves q.subtree).Nodup := by
      intro t q; induction q with
      | here => exact id
      | goLeft _ ih => intro h; rw [treeLeaves_node, List.nodup_append] at h; exact ih h.1
      | goRight _ ih => intro h; rw [treeLeaves_node, List.nodup_append] at h; exact ih h.2.1
    exact hgen p.toTreeNode hnd
  rw [hsub_eq, treeLeaves_node, List.nodup_append] at hnd_sub
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rcases (mem_treeCrossSet_iff _ v).mp hv with ⟨⟨idx, hidx, hv1⟩, ⟨idx', hidx', hv2⟩⟩
    rw [hsub_eq, treeLeaves_node, List.mem_append] at hidx hidx'
    push Not at hidx'
    rcases hidx with hL | hR
    · left; exact (mem_treeCrossSet_iff _ v).mpr ⟨⟨idx, hL, hv1⟩, ⟨idx', hidx'.1, hv2⟩⟩
    · right; exact (mem_treeCrossSet_iff _ v).mpr ⟨⟨idx, hR, hv1⟩, ⟨idx', hidx'.2, hv2⟩⟩
  · rcases (mem_treeCrossSet_iff _ v).mp hv with ⟨⟨idx, hidx, hv1⟩, ⟨idx', hidx', hv2⟩⟩
    by_cases hR : idx' ∈ treeLeaves p.rightChild.subtree
    · right
      refine (mem_treeCrossSet_iff _ v).mpr ⟨⟨idx', hR, hv2⟩, ⟨idx, ?_, hv1⟩⟩
      intro hidxR; exact hnd_sub.2.2 idx hidx idx hidxR rfl
    · left
      refine (mem_treeCrossSet_iff _ v).mpr ?_
      rw [hsub_eq, treeLeaves_node]
      exact ⟨⟨idx, List.mem_append_left _ hidx, hv1⟩,
        ⟨idx', fun hm => (List.mem_append.mp hm).elim hidx' hR, hv2⟩⟩
  · rcases (mem_treeCrossSet_iff _ v).mp hv with ⟨⟨idx, hidx, hv1⟩, ⟨idx', hidx', hv2⟩⟩
    by_cases hL : idx' ∈ treeLeaves p.leftChild.subtree
    · right
      refine (mem_treeCrossSet_iff _ v).mpr ⟨⟨idx', hL, hv2⟩, ⟨idx, ?_, hv1⟩⟩
      intro hidxL; exact hnd_sub.2.2 idx hidxL idx hidx rfl
    · left
      refine (mem_treeCrossSet_iff _ v).mpr ?_
      rw [hsub_eq, treeLeaves_node]
      exact ⟨⟨idx, List.mem_append_right _ hidx, hv1⟩,
        ⟨idx', fun hm => (List.mem_append.mp hm).elim hL hidx', hv2⟩⟩

/-- Cardinality sum identities for the 4-way partition `(Cxyz, Cxy, Cyz, Cxz)` at `p`. -/
private theorem card_nodeCross_sums {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    (hnd : (treeLeaves T₀).Nodup) (p : IntNode T₀) :
    (nodeCxyz P T₀ p).card + (nodeCxy P T₀ p).card + (nodeCxz P T₀ p).card =
      (treeCrossSet P T₀ p.toTreeNode).card ∧
    (nodeCxyz P T₀ p).card + (nodeCxy P T₀ p).card + (nodeCyz P T₀ p).card =
      (treeCrossSet P T₀ p.leftChild).card ∧
    (nodeCxyz P T₀ p).card + (nodeCyz P T₀ p).card + (nodeCxz P T₀ p).card =
      (treeCrossSet P T₀ p.rightChild).card := by
  obtain ⟨hCx, hCy, hCz⟩ := treeCrossSet_internal_partition hnd p
  have hdisj_xyz_xy : Disjoint (nodeCxyz P T₀ p) (nodeCxy P T₀ p) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj_xyz_xz : Disjoint (nodeCxyz P T₀ p) (nodeCxz P T₀ p) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
  have hdisj_xyz_yz : Disjoint (nodeCxyz P T₀ p) (nodeCyz P T₀ p) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1
  have hdisj_xy_xz : Disjoint (nodeCxy P T₀ p) (nodeCxz P T₀ p) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
  have hdisj_xy_yz : Disjoint (nodeCxy P T₀ p) (nodeCyz P T₀ p) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
  have hdisj_yz_xz : Disjoint (nodeCyz P T₀ p) (nodeCxz P T₀ p) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
  have hEqX : nodeCxyz P T₀ p ∪ nodeCxy P T₀ p ∪ nodeCxz P T₀ p =
      treeCrossSet P T₀ p.toTreeNode := by
    ext v
    simp only [Finset.mem_union, mem_nodeCxyz_iff, mem_nodeCxy_iff, mem_nodeCxz_iff]
    constructor
    · rintro ((⟨hx, _, _⟩ | ⟨⟨hx, _⟩, _⟩) | ⟨⟨hx, _⟩, _⟩) <;> exact hx
    · intro hx
      by_cases hy : v ∈ treeCrossSet P T₀ p.leftChild <;>
        by_cases hz : v ∈ treeCrossSet P T₀ p.rightChild
      · exact Or.inl (Or.inl ⟨hx, hy, hz⟩)
      · exact Or.inl (Or.inr ⟨⟨hx, hy⟩, hz⟩)
      · exact Or.inr ⟨⟨hx, hz⟩, hy⟩
      · exact (hCx v hx).elim (fun h => absurd h hy) (fun h => absurd h hz)
  have hEqY : nodeCxyz P T₀ p ∪ nodeCxy P T₀ p ∪ nodeCyz P T₀ p =
      treeCrossSet P T₀ p.leftChild := by
    ext v
    simp only [Finset.mem_union, mem_nodeCxyz_iff, mem_nodeCxy_iff, mem_nodeCyz_iff]
    constructor
    · rintro ((⟨_, hy, _⟩ | ⟨⟨_, hy⟩, _⟩) | ⟨⟨hy, _⟩, _⟩) <;> exact hy
    · intro hy
      by_cases hx : v ∈ treeCrossSet P T₀ p.toTreeNode <;>
        by_cases hz : v ∈ treeCrossSet P T₀ p.rightChild
      · exact Or.inl (Or.inl ⟨hx, hy, hz⟩)
      · exact Or.inl (Or.inr ⟨⟨hx, hy⟩, hz⟩)
      · exact Or.inr ⟨⟨hy, hz⟩, hx⟩
      · exact (hCy v hy).elim (fun h => absurd h hx) (fun h => absurd h hz)
  have hEqZ : nodeCxyz P T₀ p ∪ nodeCyz P T₀ p ∪ nodeCxz P T₀ p =
      treeCrossSet P T₀ p.rightChild := by
    ext v
    simp only [Finset.mem_union, mem_nodeCxyz_iff, mem_nodeCyz_iff, mem_nodeCxz_iff]
    constructor
    · rintro ((⟨_, _, hz⟩ | ⟨⟨_, hz⟩, _⟩) | ⟨⟨_, hz⟩, _⟩) <;> exact hz
    · intro hz
      by_cases hx : v ∈ treeCrossSet P T₀ p.toTreeNode <;>
        by_cases hy : v ∈ treeCrossSet P T₀ p.leftChild
      · exact Or.inl (Or.inl ⟨hx, hy, hz⟩)
      · exact Or.inr ⟨⟨hx, hz⟩, hy⟩
      · exact Or.inl (Or.inr ⟨⟨hy, hz⟩, hx⟩)
      · exact (hCz v hz).elim (fun h => absurd h hx) (fun h => absurd h hy)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hEqX, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdisj_xyz_xz, hdisj_xy_xz⟩), Finset.card_union_of_disjoint hdisj_xyz_xy]
  · rw [← hEqY, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdisj_xyz_yz, hdisj_xy_yz⟩), Finset.card_union_of_disjoint hdisj_xyz_xy]
  · rw [← hEqZ, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdisj_xyz_xz, hdisj_yz_xz⟩), Finset.card_union_of_disjoint hdisj_xyz_yz]

/-- Exponent bound on `nodeTotalRank`: if every crossing set has size `≤ w` and
`d ≤ c ^ (ω + δ)` (`2 ≤ ω`, `0 ≤ δ`), then `nodeTotalRank P T₀ c d p ≤ c ^ (w * (ω + δ) / 2)`. -/
theorem nodeTotalRank_le_rpow {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    (hnd : (treeLeaves T₀).Nodup) {w c d : ℕ} {ω δ : ℝ}
    (hw : ∀ q : TreeNode T₀, (treeCrossSet P T₀ q).card ≤ w)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hω2 : 2 ≤ ω) (hδ : 0 ≤ δ)
    (hd_hi : (d : ℝ) ≤ (c : ℝ) ^ (ω + δ)) (p : IntNode T₀) :
    ((nodeTotalRank P T₀ c d p : ℕ) : ℝ) ≤ (c : ℝ) ^ ((w : ℝ) * (ω + δ) / 2) := by
  obtain ⟨hX, hY, hZ⟩ := card_nodeCross_sums hnd p
  set m := (nodeCxyz P T₀ p).card
  set a := (nodeCxy P T₀ p).card
  set b := (nodeCyz P T₀ p).card
  set e := (nodeCxz P T₀ p).card
  set s := min b (max a e)
  set sa := a - s
  set sb := b - s
  set se := e - s
  set M := max (a + b) (max (b + e) (a + e))
  have hX_le : m + a + e ≤ w := hX.le.trans (hw p.toTreeNode)
  have hY_le : m + a + b ≤ w := hY.le.trans (hw p.leftChild)
  have hZ_le : m + b + e ≤ w := hZ.le.trans (hw p.rightChild)
  have hmM_le : m + M ≤ w := by
    have : M ≤ w - m := by dsimp only [M]; omega
    omega
  have hcore_exp : ((sa + sb + se : ℕ) : ℝ) + (s : ℝ) * (ω + δ) ≤ (M : ℝ) * (ω + δ) / 2 := by
    have hωd : 2 ≤ ω + δ := by linarith
    have h2s_le : 2 * s ≤ M := by dsimp only [s, M]; omega
    by_cases hba : b ≤ a ∧ b ≤ e
    · have hs : s = b := by dsimp only [s]; omega
      have h1 : (sa + sb + se : ℕ) + 2 * s = a + e := by dsimp only [sa, sb, se]; omega
      have h2 : a + e ≤ M := by dsimp only [M]; omega
      have h3 : 2 * s ≤ a + e := by omega
      have h1r : ((sa + sb + se : ℕ) : ℝ) + 2 * (s : ℝ) = (a + e : ℕ) := by exact_mod_cast h1
      have h2r : ((a + e : ℕ) : ℝ) ≤ M := by exact_mod_cast h2
      have h3r : 2 * (s : ℝ) ≤ (a + e : ℕ) := by exact_mod_cast h3
      nlinarith
    · have h1 : (sa + sb + se : ℕ) + 2 * s ≤ M := by dsimp only [s, sa, sb, se, M]; omega
      have h1r : ((sa + sb + se : ℕ) : ℝ) + 2 * (s : ℝ) ≤ M := by exact_mod_cast h1
      have h2sr : 2 * (s : ℝ) ≤ M := by exact_mod_cast h2s_le
      nlinarith
  have hexp_le : (m : ℝ) + ((sa + sb + se : ℕ) : ℝ) + (s : ℝ) * (ω + δ) ≤
      (w : ℝ) * (ω + δ) / 2 := by
    have hm_le : (m : ℝ) ≤ (m : ℝ) * (ω + δ) / 2 := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hmMr : (m : ℝ) + (M : ℝ) ≤ w := by exact_mod_cast hmM_le
    nlinarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcast : ((nodeTotalRank P T₀ c d p : ℕ) : ℝ) =
      (c : ℝ) ^ (m + (sa + sb + se)) * (d : ℝ) ^ s := by
    rw [nodeTotalRank_eq_pow_mul]; push_cast; rfl
  rw [hcast]
  calc (c : ℝ) ^ (m + (sa + sb + se)) * (d : ℝ) ^ s
      ≤ (c : ℝ) ^ (m + (sa + sb + se)) * ((c : ℝ) ^ (ω + δ)) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0.le hd_hi s) (by positivity)
    _ = (c : ℝ) ^ ((m : ℝ) + ((sa + sb + se : ℕ) : ℝ)) * (c : ℝ) ^ ((s : ℝ) * (ω + δ)) := by
        rw [← Real.rpow_natCast (c : ℝ), ← Real.rpow_natCast ((c : ℝ) ^ (ω + δ)) s,
          ← Real.rpow_mul hc0.le, Nat.cast_add, mul_comm (ω + δ) (s : ℝ)]
    _ = (c : ℝ) ^ ((m : ℝ) + ((sa + sb + se : ℕ) : ℝ) + (s : ℝ) * (ω + δ)) := by
        rw [← Real.rpow_add hc0]
    _ ≤ (c : ℝ) ^ ((w : ℝ) * (ω + δ) / 2) := Real.rpow_le_rpow_of_exponent_le hc1 hexp_le

/-! ### Base execution tree for `homCrossBaseRealization` -/

/-- Recursive execution tree builder over any subtree `t` embedded into `T₀` via `g`,
parameterized by explicit vertex constructors to preserve exact target vertex types. -/
private def homCrossSubTree {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : TauCeti.UniformHypergraph k V} {T₀ : BinTree (Fin P.edges.card)}
    {α : Type*} (sockV leafV : Fin P.edges.card → α) (intV : IntNode T₀ → Fin 3 → α) :
    (t : BinTree (Fin P.edges.card)) → (IntNode t → IntNode T₀) → BinTree α
  | .leaf idx, _ => .node (.leaf (sockV idx)) (.leaf (leafV idx))
  | .node l r, g =>
      let tL := homCrossSubTree sockV leafV intV l (fun p => g (.goLeft p))
      let tR := homCrossSubTree sockV leafV intV r (fun p => g (.goRight p))
      let p := g .here
      .node (.node (.node tL (.leaf (intV p 0)))
        (.node tR (.leaf (intV p 1)))) (.leaf (intV p 2))

/-- Looplessness and amortized-cost-`≤ B` execution tree for `homCrossBaseRealization`, where
`B = max (c ^ w) (Finset.univ.sup (nodeTotalRank P T₀ c d))`. -/
theorem homCrossBase_execTree {F : Type*} [CommSemiring F]
    {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : TauCeti.UniformHypergraph k V) (hP : P.edges.Nonempty)
    (T₀ : BinTree (Fin P.edges.card)) (hpart : IsTreePartition T₀ Set.univ)
    {w c d : ℕ} (hw : ∀ q : TreeNode T₀, (treeCrossSet P T₀ q).card ≤ w)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _)) :
    let R := homCrossBaseRealization P hP T₀ hpart hc hd hrank
    let D := R.attach 0
    let B := max (c ^ w) (Finset.univ.sup (nodeTotalRank P T₀ c d))
    D.IsLoopless ∧
    ∃ t : BinTree D.V, D.IsExecTree t ∧
      D.execTreeAmortizedCost (fun u => Sum.isRight u = true) t ≤ B := by
  classical
  intro R D B
  let _ := D.fintypeV; let _ := D.decEqV; let _ := D.fintypeE
  let _ := D.decEqE; let _ := D.decInc
  let isSock : D.V → Prop := fun u => Sum.isRight u = true
  let sockV (idx : Fin P.edges.card) : D.V := Sum.inr idx
  let leafV (idx : Fin P.edges.card) : D.V := Sum.inl (.inr idx)
  let intV (p : IntNode T₀) (j : Fin 3) : D.V := Sum.inl (.inl (p, j))
  let eRank (p : IntNode T₀) : D.E := Sum.inl p
  have hsb_union : ∀ S₁ S₂ : Finset D.V,
      D.subBoundary (S₁ ∪ S₂) ⊆ D.subBoundary S₁ ∪ D.subBoundary S₂ := by
    intro S₁ S₂ m hm
    rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hout⟩
    rcases Finset.mem_union.mp hu with h1 | h2
    · refine Finset.mem_union_left _ ((D.mem_subBoundary_iff _ m).mpr ⟨⟨u, h1, hinc⟩, ?_⟩)
      rcases hout with hbd | ⟨u', hu', hinc'⟩
      · exact Or.inl hbd
      · exact Or.inr ⟨u', fun h => hu' (Finset.mem_union_left _ h), hinc'⟩
    · refine Finset.mem_union_right _ ((D.mem_subBoundary_iff _ m).mpr ⟨⟨u, h2, hinc⟩, ?_⟩)
      rcases hout with hbd | ⟨u', hu', hinc'⟩
      · exact Or.inl hbd
      · exact Or.inr ⟨u', fun h => hu' (Finset.mem_union_right _ h), hinc'⟩
  have hbd_D : ∀ m : D.E, ¬ D.boundary m := fun m h => by
    rcases h with ⟨_, mo, _⟩
    exact mo.elim
  have hinc_sock : ∀ (idx : Fin P.edges.card) (m : D.E),
      D.inc (sockV idx) m ↔ ∃ o : Option {v : V // v ∈ leafCrossSet P idx},
        m = .inr (.inr ⟨idx, o⟩) := fun idx m => by
    let idx' : Fin (homCrossMap F P hP c hc).arity := idx
    refine (R.isInputMode_iff (k := idx') (e := (m : R.core.E))).trans ?_
    cases m with
    | inl _ =>
      constructor
      · rintro ⟨h, _, _⟩; exact False.elim h
      · rintro ⟨_, h⟩; cases h
    | inr m' =>
      cases m' with
      | inl _ =>
        constructor
        · rintro ⟨h, _, _⟩; exact False.elim h
        · rintro ⟨_, h⟩; cases h
      | inr q =>
        constructor
        · rintro ⟨_, o, hEq⟩
          have hsig : q = ⟨idx, o⟩ := Sum.inl.inj hEq
          subst hsig; exact ⟨o, rfl⟩
        · rintro ⟨o, hEq⟩
          rcases Sum.inr.inj (Sum.inr.inj hEq) with rfl
          exact ⟨True.intro, o, rfl⟩
  have hll : D.IsLoopless := by
    intro m ⟨_, hcard1⟩
    have hnot1 : ∀ u₁ u₂ : D.V, u₁ ≠ u₂ → D.inc u₁ m → D.inc u₂ m → False :=
        fun u₁ u₂ hne h1 h2 => by
      have hsub : ({u₁, u₂} : Finset D.V) ⊆ Finset.univ.filter fun u => D.inc u m :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      have hcard1' : (Finset.univ.filter fun u => D.inc u m).card = 1 := by convert hcard1
      have h2' := (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
      omega
    rcases m with p | (⟨q, v⟩ | ⟨idx, o⟩)
    · exact hnot1 (intV p 0) (intV p 1)
        (fun h => absurd (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2 (by decide)) rfl rfl
    · have hq_ne : q ≠ .here := by
        intro hEq; subst hEq
        have hv : v.1 ∈ (∅ : Finset V) := treeCrossSet_here hpart ▸ v.2
        exact Finset.notMem_empty v.1 hv
      have hpar_ne : q.parent ≠ none := fun h => hq_ne ((TreeNode.parent_eq_none_iff q).mp h)
      obtain ⟨⟨p', b⟩, hpar⟩ := Option.ne_none_iff_exists'.mp hpar_ne
      have hup : ∃ u₁ : D.V, (∃ p₀ : IntNode T₀, u₁ = intV p₀ 0 ∨ u₁ = intV p₀ 1) ∧
          D.inc u₁ (.inr (.inl ⟨q, v⟩)) := by
        rcases (TreeNode.parent_eq_some_iff q p' b).mp hpar with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨intV p' 0, ⟨p', Or.inl rfl⟩, rfl⟩
        · exact ⟨intV p' 1, ⟨p', Or.inr rfl⟩, rfl⟩
      rcases hup with ⟨u₁, ⟨p₀, rfl | rfl⟩, hinc1⟩
      · cases hcls : q.classify with
        | inl p =>
          exact hnot1 (intV p₀ 0) (intV p 2)
            (fun h => absurd (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2 (by decide))
            hinc1 (TreeNode.eq_toTreeNode_of_classify_inl hcls)
        | inr idx =>
          exact hnot1 (intV p₀ 0) (leafV idx)
            (fun h => by cases Sum.inl.inj h) hinc1 hcls
      · cases hcls : q.classify with
        | inl p =>
          exact hnot1 (intV p₀ 1) (intV p 2)
            (fun h => absurd (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2 (by decide))
            hinc1 (TreeNode.eq_toTreeNode_of_classify_inl hcls)
        | inr idx =>
          exact hnot1 (intV p₀ 1) (leafV idx)
            (fun h => by cases Sum.inl.inj h) hinc1 hcls
    · exact hnot1 (leafV idx) (sockV idx) (fun h => by cases h) rfl
        ((hinc_sock idx _).mpr ⟨o, rfl⟩)
  have hcw_le_B : c ^ w ≤ B := le_max_left _ _
  have hrank_le_B : ∀ p : IntNode T₀, nodeTotalRank P T₀ c d p ≤ B := fun p =>
    (Finset.le_sup (f := nodeTotalRank P T₀ c d) (Finset.mem_univ p)).trans (le_max_right _ _)
  have hcard_cross_edge : ∀ (q : TreeNode T₀) (v : {v : V // v ∈ treeCrossSet P T₀ q}),
      @Fintype.card _ (D.fintypeIdx (.inr (.inl ⟨q, v⟩))) = c :=
    fun _ _ => Fintype.card_fin c
  have hcard_rank_edge : ∀ p : IntNode T₀,
      @Fintype.card _ (D.fintypeIdx (eRank p)) = nodeTotalRank P T₀ c d p := fun p =>
    card_nodeRankProd P T₀ c d p
  have hvol_cross_le : ∀ (q : TreeNode T₀) (S : Finset D.V),
      D.subBoundary S ⊆ Finset.univ.image (fun v : {v : V // v ∈ treeCrossSet P T₀ q} =>
        (Sum.inr (.inl ⟨q, v⟩) : D.E)) →
      D.subVolume S ≤ B := fun q S hsub => by
    rw [D.subVolume_eq_prod]
    have h1 := Finset.prod_le_prod_of_subset_of_one_le hsub fun m _ _ =>
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
    have h2 : (∏ m ∈ Finset.univ.image (fun v : {v : V // v ∈ treeCrossSet P T₀ q} =>
        (Sum.inr (.inl ⟨q, v⟩) : D.E)), @Fintype.card _ (D.fintypeIdx m)) =
        c ^ (treeCrossSet P T₀ q).card := by
      rw [Finset.prod_image (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp
        (Sum.inl.inj (Sum.inr.inj h))).2)]
      rw [Finset.prod_congr rfl fun v _ => hcard_cross_edge q v, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe]
    exact (h1.trans_eq h2).trans ((Nat.pow_le_pow_right hc (hw q)).trans hcw_le_B)
  have hvol_rank_le : ∀ (p : IntNode T₀) (S : Finset D.V),
      D.subBoundary S ⊆ {eRank p} → D.subVolume S ≤ B := fun p S hsub => by
    rw [D.subVolume_eq_prod]
    have h1 := Finset.prod_le_prod_of_subset_of_one_le hsub fun m _ _ =>
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
    rw [Finset.prod_singleton, hcard_rank_edge p] at h1
    exact h1.trans (hrank_le_B p)
  have hmain : ∀ (t : BinTree (Fin P.edges.card)) (f : TreeNode t → TreeNode T₀)
      (g : IntNode t → IntNode T₀),
      (∀ (q : TreeNode t) (idx : Fin P.edges.card), q.classify = .inr idx →
        (f q).classify = .inr idx) →
      (∀ p : IntNode t, f p.toTreeNode = (g p).toTreeNode ∧
        f p.leftChild = (g p).leftChild ∧ f p.rightChild = (g p).rightChild) →
      let tr : BinTree D.V := homCrossSubTree sockV leafV intV t g
      (treeLeaves tr).Nodup ∧
      (∀ u : D.V, u ∈ treeLeaves tr ↔
        (∃ p : IntNode T₀, (f .here).IsDesc p.toTreeNode ∧ ∃ j : Fin 3, u = intV p j) ∨
        (∃ (idx : Fin P.edges.card) (q' : TreeNode T₀),
          (f .here).IsDesc q' ∧ q'.classify = .inr idx ∧ (u = sockV idx ∨ u = leafV idx))) ∧
      HyperTensorNetwork.subtreeHasSocket isSock tr ∧
      D.subBoundary (treeFinset tr) ⊆ Finset.univ.image
        (fun v : {v : V // v ∈ treeCrossSet P T₀ (f .here)} =>
          (Sum.inr (.inl ⟨f .here, v⟩) : D.E)) ∧
      D.execTreeAmortizedCost isSock tr ≤ B := by
    intro t
    induction t with
    | leaf idx =>
      intro f g hf_leaf _
      have hq_cls : (f .here).classify = .inr idx := hf_leaf .here idx rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [homCrossSubTree, treeLeaves_node, treeLeaves_leaf, treeLeaves_leaf,
          List.singleton_append, List.nodup_cons, List.mem_singleton]
        exact ⟨(fun h => by cases h), List.nodup_singleton _⟩
      · intro u
        simp only [homCrossSubTree, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          List.mem_singleton]
        constructor
        · intro hu; exact Or.inr ⟨idx, f .here, (f .here).isDesc_refl, hq_cls, hu⟩
        · rintro (⟨p, hd_p, j, rfl⟩ | ⟨idx', q', hd_q', hq'_cls, hu⟩)
          · have hEq := (TreeNode.isDesc_of_classify_inr hq_cls).mp hd_p
            have h1 := TreeNode.classify_toTreeNode p
            rw [hEq, hq_cls] at h1; cases h1
          · have hEq := (TreeNode.isDesc_of_classify_inr hq_cls).mp hd_q'
            subst hEq
            have hidx : idx' = idx := Sum.inr.inj (hq'_cls.symm.trans hq_cls)
            subst hidx; exact hu
      · exact ⟨sockV idx, by simp [homCrossSubTree], rfl⟩
      · intro m hm
        rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hbd | ⟨u', hu', hinc'⟩⟩
        · exact False.elim (hbd_D m hbd)
        · rw [homCrossSubTree, treeFinset_node, treeFinset_leaf, treeFinset_leaf,
            Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hu hu'
          push Not at hu'
          rcases m with p | (⟨q', v⟩ | ⟨idx', o⟩)
          · rcases hu with rfl | rfl
            · exact absurd ((hinc_sock idx _).mp hinc) (by rintro ⟨_, h⟩; cases h)
            · cases hinc
          · rcases hu with rfl | rfl
            · exact absurd ((hinc_sock idx _).mp hinc) (by rintro ⟨_, h⟩; cases h)
            · have hq'_eq : q' = f .here := TreeNode.classify_inr_unique hpart.1 hinc hq_cls
              subst hq'_eq
              exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
          · have hidx_eq : idx' = idx := by
              rcases hu with rfl | rfl
              · rcases (hinc_sock idx _).mp hinc with ⟨_, hEq⟩
                exact (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hEq))).1
              · exact hinc.symm
            subst hidx_eq
            cases u' with
            | inr idx'' =>
              rcases (hinc_sock idx'' _).mp hinc' with ⟨_, hEq⟩
              have hi := (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hEq))).1
              exact absurd (congrArg sockV hi).symm hu'.1
            | inl u₀ =>
              cases u₀ with
              | inl _ => cases hinc'
              | inr idx'' =>
                have hi : idx'' = idx' := hinc'
                exact absurd (congrArg leafV hi) hu'.2
      · change D.execTreeAmortizedCost isSock (.node (.leaf (sockV idx)) (.leaf (leafV idx))) ≤ B
        rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf,
          D.execTreeAmortizedCost_leaf]
        have hsl : HyperTensorNetwork.subtreeHasSocket isSock (.leaf (sockV idx)) :=
          ⟨sockV idx, List.mem_cons_self .., rfl⟩
        have hsr : ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf (leafV idx)) := by
          rintro ⟨u, hu, hru⟩; simp only [treeLeaves_leaf,
            List.mem_singleton] at hu; subst hu; cases hru
        rw [D.nodeAmortizedCost_left hsl hsr]
        have hvol_pair : D.subVolume (treeFinset (.node (.leaf (sockV idx))
            (.leaf (leafV idx)))) ≤ B := by
          refine hvol_cross_le (f .here) _ fun m hm => ?_
          rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hbd | ⟨u', hu', hinc'⟩⟩
          · exact False.elim (hbd_D m hbd)
          · rw [treeFinset_node, treeFinset_leaf, treeFinset_leaf, Finset.mem_union,
              Finset.mem_singleton, Finset.mem_singleton] at hu hu'
            push Not at hu'
            rcases m with p | (⟨q', v⟩ | ⟨idx', o⟩)
            · rcases hu with rfl | rfl
              · exact absurd ((hinc_sock idx _).mp hinc) (by rintro ⟨_, h⟩; cases h)
              · cases hinc
            · rcases hu with rfl | rfl
              · exact absurd ((hinc_sock idx _).mp hinc) (by rintro ⟨_, h⟩; cases h)
              · have hq'_eq : q' = f .here := TreeNode.classify_inr_unique hpart.1 hinc hq_cls
                subst hq'_eq; exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
            · have hidx_eq : idx' = idx := by
                rcases hu with rfl | rfl
                · rcases (hinc_sock idx _).mp hinc with ⟨_, hEq⟩
                  exact (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hEq))).1
                · exact hinc.symm
              subst hidx_eq
              cases u' with
              | inr idx'' =>
                rcases (hinc_sock idx'' _).mp hinc' with ⟨_, hEq⟩
                have hi := (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hEq))).1
                exact absurd (congrArg sockV hi).symm hu'.1
              | inl u₀ =>
                cases u₀ with
                | inl _ => cases hinc'
                | inr idx'' =>
                  have hi : idx'' = idx' := hinc'
                  exact absurd (congrArg leafV hi) hu'.2
        have hvol_sock : D.subVolume (treeFinset (.leaf (sockV idx))) ≤ B := by
          rw [D.subVolume_eq_prod]
          have hsub : D.subBoundary (treeFinset (.leaf (sockV idx))) ⊆
              Finset.univ.image fun o : Option {v : V // v ∈ leafCrossSet P idx} =>
                (Sum.inr (.inr ⟨idx, o⟩) : D.E) := by
            intro m hm
            rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, _⟩
            rw [treeFinset_leaf, Finset.mem_singleton] at hu; subst hu
            rcases (hinc_sock idx m).mp hinc with ⟨o, rfl⟩
            exact Finset.mem_image.mpr ⟨o, Finset.mem_univ o, rfl⟩
          have h1 := Finset.prod_le_prod_of_subset_of_one_le hsub fun m _ _ =>
            Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
          have h2 : (∏ m ∈ Finset.univ.image (fun o : Option {v : V // v ∈ leafCrossSet P idx} =>
              (Sum.inr (.inr ⟨idx, o⟩) : D.E)), @Fintype.card _ (D.fintypeIdx m)) =
              c ^ (leafCrossSet P idx).card := by
            rw [Finset.prod_image (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp
              (Sum.inr.inj (Sum.inr.inj h))).2)]
            have hcard_o : ∀ o : Option {v : V // v ∈ leafCrossSet P idx},
                @Fintype.card _ (D.fintypeIdx (.inr (.inr ⟨idx, o⟩))) =
                  match o with | none => 1 | some _ => c := fun o => by
              cases o with
              | none => exact Fintype.card_punit
              | some _ => exact Fintype.card_fin c
            rw [Finset.prod_congr rfl fun o _ => hcard_o o, Fintype.prod_option, one_mul,
              Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          have hcard_eq : (leafCrossSet P idx).card = (treeCrossSet P T₀ (f .here)).card := by
            rw [treeCrossSet_of_classify_inr hq_cls]
          exact (h1.trans_eq h2).trans (hcard_eq ▸ (Nat.pow_le_pow_right hc (hw _)).trans hcw_le_B)
        exact max_le (max_le hvol_pair hvol_sock) (max_le (Nat.zero_le _) (Nat.zero_le _))
    | node l r ihl ihr =>
      intro f g hf_leaf hf_int
      let p : IntNode T₀ := g .here
      have hroot : f .here = p.toTreeNode := (hf_int .here).1
      have hL_root : f (.goLeft .here) = p.leftChild := (hf_int .here).2.1
      have hR_root : f (.goRight .here) = p.rightChild := (hf_int .here).2.2
      obtain ⟨hndL, hmemL, hsockL, hsubL, hamortL⟩ := ihl (fun q => f (.goLeft q))
        (fun p' => g (.goLeft p'))
        (fun q idx hq => hf_leaf (.goLeft q) idx (by simp [hq]))
        (fun p' => hf_int (.goLeft p'))
      obtain ⟨hndR, hmemR, hsockR, hsubR, hamortR⟩ := ihr (fun q => f (.goRight q))
        (fun p' => g (.goRight p'))
        (fun q idx hq => hf_leaf (.goRight q) idx (by simp [hq]))
        (fun p' => hf_int (.goRight p'))
      rw [hL_root] at hmemL hsubL
      rw [hR_root] at hmemR hsubR
      let tL : BinTree D.V := homCrossSubTree sockV leafV intV l (fun p' => g (.goLeft p'))
      let tR : BinTree D.V := homCrossSubTree sockV leafV intV r (fun p' => g (.goRight p'))
      let tL0 : BinTree D.V := .node tL (.leaf (intV p 0))
      let tR1 : BinTree D.V := .node tR (.leaf (intV p 1))
      let tLR : BinTree D.V := .node tL0 tR1
      let tP : BinTree D.V := .node tLR (.leaf (intV p 2))
      have hint_not_L : ∀ j : Fin 3, intV p j ∉ treeLeaves tL := fun j hmem => by
        rcases (hmemL _).mp hmem with ⟨p', hd', _, hEq⟩ | ⟨_, _, _, _, hEq | hEq⟩
        · have hp' : p = p' := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj hEq))).1
          subst hp'; exact TreeNode.not_isDesc_left_self p hd'
        · cases hEq
        · cases Sum.inl.inj hEq
      have hint_not_R : ∀ j : Fin 3, intV p j ∉ treeLeaves tR := fun j hmem => by
        rcases (hmemR _).mp hmem with ⟨p', hd', _, hEq⟩ | ⟨_, _, _, _, hEq | hEq⟩
        · have hp' : p = p' := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj hEq))).1
          subst hp'; exact TreeNode.not_isDesc_right_self p hd'
        · cases hEq
        · cases Sum.inl.inj hEq
      have hdisj_LR : ∀ u, u ∈ treeLeaves tL → u ∈ treeLeaves tR → False := fun u huL huR => by
        rcases (hmemL u).mp huL with ⟨p₁, hd1, j₁, rfl⟩ | ⟨idx₁, q₁, hd1, hcls1, rfl | rfl⟩
        · rcases (hmemR _).mp huR with ⟨p₂, hd2, _, hEq⟩ | ⟨_, _, _, _, hEq | hEq⟩
          · have hp : p₁ = p₂ := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj hEq))).1
            subst hp; exact TreeNode.not_isDesc_left_right p hd1 hd2
          · cases hEq
          · cases Sum.inl.inj hEq
        · rcases (hmemR _).mp huR with ⟨_, _, _, hEq⟩ | ⟨idx₂, q₂, hd2, hcls2, hEq | hEq⟩
          · cases hEq
          · have hi : idx₁ = idx₂ := Sum.inr.inj hEq; subst hi
            have hq : q₁ = q₂ := TreeNode.classify_inr_unique hpart.1 hcls1 hcls2
            subst hq; exact TreeNode.not_isDesc_left_right p hd1 hd2
          · cases hEq
        · rcases (hmemR _).mp huR with ⟨_, _, _, hEq⟩ | ⟨idx₂, q₂, hd2, hcls2, hEq | hEq⟩
          · cases Sum.inl.inj hEq
          · cases hEq
          · have hi : idx₁ = idx₂ := Sum.inr.inj (Sum.inl.inj hEq); subst hi
            have hq : q₁ = q₂ := TreeNode.classify_inr_unique hpart.1 hcls1 hcls2
            subst hq; exact TreeNode.not_isDesc_left_right p hd1 hd2
      have hsubB_tL0 : D.subBoundary (treeFinset tL0) ⊆ {eRank p} := by
        intro m hm
        rw [Finset.mem_singleton]
        rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hbd | ⟨u', hu', hinc'⟩⟩
        · exact False.elim (hbd_D m hbd)
        · rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
            mem_treeFinset_iff_mem_treeLeaves] at hu hu'
          push Not at hu'
          rcases m with p' | (⟨q', v⟩ | ⟨idx', o⟩)
          · rcases hu with huL | rfl
            · rcases (hmemL u).mp huL with ⟨p₁, hd1, j₁, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩
              · have hp1 : p₁ = p' := hinc; subst hp1
                cases u' with
                | inr idx'' =>
                  exact absurd ((hinc_sock idx'' _).mp hinc') (by rintro ⟨_, h⟩; cases h)
                | inl u₀ =>
                  cases u₀ with
                  | inr _ => cases hinc'
                  | inl pj =>
                    have hpj : pj.1 = p₁ := hinc'; subst hpj
                    exact absurd ((hmemL _).mpr (Or.inl ⟨pj.1, hd1, pj.2, rfl⟩)) hu'.1
              · exact absurd ((hinc_sock _ _).mp hinc) (by rintro ⟨_, h⟩; cases h)
              · cases hinc
            · exact congrArg eRank hinc.symm
          · exfalso
            by_cases hqL : q' = p.leftChild
            · subst hqL
              cases u' with
              | inr idx'' => exact absurd ((hinc_sock idx'' _).mp hinc') (by rintro ⟨_, h⟩; cases h)
              | inl u₀ =>
                cases u₀ with
                | inr idx'' =>
                  exact hu'.1 ((hmemL _).mpr (Or.inr ⟨idx'', p.leftChild,
                    p.leftChild.isDesc_refl, hinc', Or.inr rfl⟩))
                | inl pj =>
                  rcases pj with ⟨p'', ⟨j'', hj''⟩⟩
                  interval_cases j''
                  · have hEq : p.leftChild = p''.leftChild := hinc'
                    have hpar1 := TreeNode.parent_leftChild p
                    have hpar2 := TreeNode.parent_leftChild p''
                    rw [hEq] at hpar1
                    have hpEq : p = p'' :=
                      (Prod.mk.inj (Option.some.inj (hpar1.symm.trans hpar2))).1
                    subst hpEq; exact hu'.2 rfl
                  · have hEq : p.leftChild = p''.rightChild := hinc'
                    have hpar1 := TreeNode.parent_leftChild p
                    have hpar2 := TreeNode.parent_rightChild p''
                    rw [hEq] at hpar1
                    have hb := (Prod.mk.inj (Option.some.inj (hpar1.symm.trans hpar2))).2
                    cases hb
                  · have hEq : p.leftChild = p''.toTreeNode := hinc'
                    exact hu'.1 ((hmemL _).mpr
                      (Or.inl ⟨p'', hEq ▸ p.leftChild.isDesc_refl, 2, rfl⟩))
            · rcases hu with huL | rfl
              · have hmL : (Sum.inr (.inl ⟨q', v⟩) : D.E) ∈ D.subBoundary (treeFinset tL) :=
                  (D.mem_subBoundary_iff _ _).mpr
                    ⟨⟨u, (mem_treeFinset_iff_mem_treeLeaves tL u).mpr huL, hinc⟩,
                     Or.inr ⟨u',
                       fun h => hu'.1 ((mem_treeFinset_iff_mem_treeLeaves tL u').mp h),
                       hinc'⟩⟩
                rcases Finset.mem_image.mp (hsubL hmL) with ⟨_, _, hEq⟩
                exact hqL (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hEq))).1.symm
              · exact hqL hinc
          · exfalso
            rcases hu with huL | rfl
            · have hmL : (Sum.inr (.inr ⟨idx', o⟩) : D.E) ∈ D.subBoundary (treeFinset tL) :=
                (D.mem_subBoundary_iff _ _).mpr
                  ⟨⟨u, (mem_treeFinset_iff_mem_treeLeaves tL u).mpr huL, hinc⟩,
                   Or.inr ⟨u',
                     fun h => hu'.1 ((mem_treeFinset_iff_mem_treeLeaves tL u').mp h),
                     hinc'⟩⟩
              rcases Finset.mem_image.mp (hsubL hmL) with ⟨_, _, hEq⟩
              cases Sum.inr.inj hEq
            · cases hinc
      have hsubB_tR1 : D.subBoundary (treeFinset tR1) ⊆ {eRank p} := by
        intro m hm
        rw [Finset.mem_singleton]
        rcases (D.mem_subBoundary_iff _ m).mp hm with ⟨⟨u, hu, hinc⟩, hbd | ⟨u', hu', hinc'⟩⟩
        · exact False.elim (hbd_D m hbd)
        · rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
            mem_treeFinset_iff_mem_treeLeaves] at hu hu'
          push Not at hu'
          rcases m with p' | (⟨q', v⟩ | ⟨idx', o⟩)
          · rcases hu with huR | rfl
            · rcases (hmemR u).mp huR with ⟨p₁, hd1, j₁, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩
              · have hp1 : p₁ = p' := hinc; subst hp1
                cases u' with
                | inr idx'' =>
                  exact absurd ((hinc_sock idx'' _).mp hinc') (by rintro ⟨_, h⟩; cases h)
                | inl u₀ =>
                  cases u₀ with
                  | inr _ => cases hinc'
                  | inl pj =>
                    have hpj : pj.1 = p₁ := hinc'; subst hpj
                    exact absurd ((hmemR _).mpr (Or.inl ⟨pj.1, hd1, pj.2, rfl⟩)) hu'.1
              · exact absurd ((hinc_sock _ _).mp hinc) (by rintro ⟨_, h⟩; cases h)
              · cases hinc
            · exact congrArg eRank hinc.symm
          · exfalso
            by_cases hqR : q' = p.rightChild
            · subst hqR
              cases u' with
              | inr idx'' => exact absurd ((hinc_sock idx'' _).mp hinc') (by rintro ⟨_, h⟩; cases h)
              | inl u₀ =>
                cases u₀ with
                | inr idx'' =>
                  exact hu'.1 ((hmemR _).mpr (Or.inr ⟨idx'', p.rightChild,
                    p.rightChild.isDesc_refl, hinc', Or.inr rfl⟩))
                | inl pj =>
                  rcases pj with ⟨p'', ⟨j'', hj''⟩⟩
                  interval_cases j''
                  · have hEq : p.rightChild = p''.leftChild := hinc'
                    have hpar1 := TreeNode.parent_rightChild p
                    have hpar2 := TreeNode.parent_leftChild p''
                    rw [hEq] at hpar1
                    have hb := (Prod.mk.inj (Option.some.inj (hpar1.symm.trans hpar2))).2
                    cases hb
                  · have hEq : p.rightChild = p''.rightChild := hinc'
                    have hpar1 := TreeNode.parent_rightChild p
                    have hpar2 := TreeNode.parent_rightChild p''
                    rw [hEq] at hpar1
                    have hpEq : p = p'' :=
                      (Prod.mk.inj (Option.some.inj (hpar1.symm.trans hpar2))).1
                    subst hpEq; exact hu'.2 rfl
                  · have hEq : p.rightChild = p''.toTreeNode := hinc'
                    exact hu'.1 ((hmemR _).mpr
                      (Or.inl ⟨p'', hEq ▸ p.rightChild.isDesc_refl, 2, rfl⟩))
            · rcases hu with huR | rfl
              · have hmR : (Sum.inr (.inl ⟨q', v⟩) : D.E) ∈ D.subBoundary (treeFinset tR) :=
                  (D.mem_subBoundary_iff _ _).mpr
                    ⟨⟨u, (mem_treeFinset_iff_mem_treeLeaves tR u).mpr huR, hinc⟩,
                     Or.inr ⟨u',
                       fun h => hu'.1 ((mem_treeFinset_iff_mem_treeLeaves tR u').mp h),
                       hinc'⟩⟩
                rcases Finset.mem_image.mp (hsubR hmR) with ⟨_, _, hEq⟩
                exact hqR (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hEq))).1.symm
              · exact hqR hinc
          · exfalso
            rcases hu with huR | rfl
            · have hmR : (Sum.inr (.inr ⟨idx', o⟩) : D.E) ∈ D.subBoundary (treeFinset tR) :=
                (D.mem_subBoundary_iff _ _).mpr
                  ⟨⟨u, (mem_treeFinset_iff_mem_treeLeaves tR u).mpr huR, hinc⟩,
                   Or.inr ⟨u',
                     fun h => hu'.1 ((mem_treeFinset_iff_mem_treeLeaves tR u').mp h),
                     hinc'⟩⟩
              rcases Finset.mem_image.mp (hsubR hmR) with ⟨_, _, hEq⟩
              cases Sum.inr.inj hEq
            · cases hinc
      have hsubB_tLR : D.subBoundary (treeFinset tLR) ⊆ {eRank p} := by
        rw [treeFinset_node]
        exact (hsb_union _ _).trans (Finset.union_subset hsubB_tL0 hsubB_tR1)
      have hsubB_tP : D.subBoundary (treeFinset tP) ⊆ Finset.univ.image
          (fun v : {v : V // v ∈ treeCrossSet P T₀ p.toTreeNode} =>
            (Sum.inr (.inl ⟨p.toTreeNode, v⟩) : D.E)) := by
        intro m hm
        have hmem_un := hsb_union (treeFinset tLR) {intV p 2}
          (by simpa [tP, treeFinset_node, treeFinset_leaf] using hm)
        rcases Finset.mem_union.mp hmem_un with h1 | h2
        · have hmEq : m = eRank p := Finset.mem_singleton.mp (hsubB_tLR h1)
          subst hmEq
          rcases (D.mem_subBoundary_iff _ _).mp hm with ⟨_, hbd | ⟨u', hu', hinc'⟩⟩
          · exact False.elim (hbd_D _ hbd)
          · exfalso; apply hu'
            cases u' with
            | inr idx'' => exact absurd ((hinc_sock idx'' _).mp hinc') (by rintro ⟨_, h⟩; cases h)
            | inl u₀ =>
              cases u₀ with
              | inr _ => cases hinc'
              | inl pj =>
                rcases pj with ⟨p'', ⟨j'', hj''⟩⟩
                have hpEq : p'' = p := hinc'; subst hpEq
                change intV p ⟨j'', hj''⟩ ∈ treeFinset tP
                rw [mem_treeFinset_iff_mem_treeLeaves]
                interval_cases j'' <;> simp [tP, tLR, tL0, tR1]
        · rcases (D.mem_subBoundary_iff _ m).mp h2 with ⟨⟨u, hu, hinc⟩, _⟩
          rw [Finset.mem_singleton] at hu; subst hu
          rcases m with p' | (⟨q', v⟩ | ⟨idx', o⟩)
          · have hpEq : p' = p := hinc.symm; subst hpEq
            rcases (D.mem_subBoundary_iff _ _).mp hm with ⟨_, hbd | ⟨u', hu', hinc'⟩⟩
            · exact False.elim (hbd_D _ hbd)
            · exfalso; apply hu'
              cases u' with
              | inr idx'' => exact absurd ((hinc_sock idx'' _).mp hinc') (by rintro ⟨_, h⟩; cases h)
              | inl u₀ =>
                cases u₀ with
                | inr _ => cases hinc'
                | inl pj =>
                  rcases pj with ⟨p'', ⟨j'', hj''⟩⟩
                  have hpEq : p'' = p := hinc'; subst hpEq
                  change intV p ⟨j'', hj''⟩ ∈ treeFinset tP
                  rw [mem_treeFinset_iff_mem_treeLeaves]
                  interval_cases j'' <;> simp [tP, tLR, tL0, tR1]
          · have hqEq : q' = p.toTreeNode := hinc; subst hqEq
            exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
          · cases hinc
      have hsockL0 : HyperTensorNetwork.subtreeHasSocket isSock tL0 := by
        obtain ⟨u, hu, hru⟩ := hsockL; exact ⟨u, List.mem_append_left _ hu, hru⟩
      have hsockR1 : HyperTensorNetwork.subtreeHasSocket isSock tR1 := by
        obtain ⟨u, hu, hru⟩ := hsockR; exact ⟨u, List.mem_append_left _ hu, hru⟩
      have hsockLR : HyperTensorNetwork.subtreeHasSocket isSock tLR := by
        obtain ⟨u, hu, hru⟩ := hsockL0; exact ⟨u, List.mem_append_left _ hu, hru⟩
      have hsockP : HyperTensorNetwork.subtreeHasSocket isSock tP := by
        obtain ⟨u, hu, hru⟩ := hsockLR; exact ⟨u, List.mem_append_left _ hu, hru⟩
      have hnosock : ∀ j : Fin 3, ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf (intV p j)) :=
        fun j ⟨u, hu, hru⟩ => by
          simp only [treeLeaves_leaf, List.mem_singleton] at hu; subst hu; cases hru
      have hamortL0 : D.execTreeAmortizedCost isSock tL0 ≤ B := by
        rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf,
          D.nodeAmortizedCost_left hsockL (hnosock 0)]
        exact max_le (max_le (hvol_rank_le p _ hsubB_tL0) (hvol_cross_le _ _ hsubL))
          (max_le hamortL (Nat.zero_le _))
      have hamortR1 : D.execTreeAmortizedCost isSock tR1 ≤ B := by
        rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf,
          D.nodeAmortizedCost_left hsockR (hnosock 1)]
        exact max_le (max_le (hvol_rank_le p _ hsubB_tR1) (hvol_cross_le _ _ hsubR))
          (max_le hamortR (Nat.zero_le _))
      have hamortLR : D.execTreeAmortizedCost isSock tLR ≤ B := by
        rw [D.execTreeAmortizedCost_node, D.nodeAmortizedCost_both hsockL0 hsockR1]
        have hnode : D.nodeCost tL0 tR1 ≤ B := by
          rw [D.nodeCost_eq_prod]
          have hunion := Finset.union_subset hsubB_tL0 hsubB_tR1
          have h1 := Finset.prod_le_prod_of_subset_of_one_le hunion fun m _ _ =>
            Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx m))
          rw [Finset.prod_singleton, hcard_rank_edge p] at h1
          exact h1.trans (hrank_le_B p)
        exact max_le hnode (max_le hamortL0 hamortR1)
      have hamortP : D.execTreeAmortizedCost isSock tP ≤ B := by
        rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf,
          D.nodeAmortizedCost_left hsockLR (hnosock 2)]
        exact max_le (max_le (hvol_cross_le _ _ hsubB_tP) (hvol_rank_le p _ hsubB_tLR))
          (max_le hamortLR (Nat.zero_le _))
      have hnd_tL0 : (treeLeaves tL0).Nodup := by
        rw [treeLeaves_node, List.nodup_append]
        refine ⟨hndL, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
        rw [treeLeaves_leaf, List.mem_singleton] at hb; subst hb; subst hEq; exact hint_not_L 0 ha
      have hnd_tR1 : (treeLeaves tR1).Nodup := by
        rw [treeLeaves_node, List.nodup_append]
        refine ⟨hndR, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
        rw [treeLeaves_leaf, List.mem_singleton] at hb; subst hb; subst hEq; exact hint_not_R 1 ha
      have hnd_tLR : (treeLeaves tLR).Nodup := by
        rw [treeLeaves_node, List.nodup_append]
        refine ⟨hnd_tL0, hnd_tR1, fun a ha b hb hEq => ?_⟩
        subst hEq
        simp only [tL0, tR1, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          List.mem_singleton] at ha hb
        rcases ha with haL | rfl
        · rcases hb with haR | rfl
          · exact hdisj_LR a haL haR
          · exact hint_not_L 1 haL
        · rcases hb with haR | h01
          · exact hint_not_R 0 haR
          · exact absurd (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h01))).2 (by decide)
      have hnd_tP : (treeLeaves tP).Nodup := by
        rw [treeLeaves_node, List.nodup_append]
        refine ⟨hnd_tLR, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
        rw [treeLeaves_leaf, List.mem_singleton] at hb; subst hb; subst hEq
        simp only [tLR, tL0, tR1, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          List.mem_singleton] at ha
        rcases ha with (haL | h20) | (haR | h21)
        · exact hint_not_L 2 haL
        · exact absurd (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h20))).2 (by decide)
        · exact hint_not_R 2 haR
        · exact absurd (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h21))).2 (by decide)
      refine ⟨hnd_tP, ?_, hsockP, hroot ▸ hsubB_tP, hamortP⟩
      intro u
      rw [hroot]
      change u ∈ treeLeaves tP ↔ _
      simp only [tP, tLR, tL0, tR1, tL, tR, treeLeaves_node, treeLeaves_leaf, List.mem_append,
        List.mem_singleton,
        hmemL, hmemR]
      constructor
      · rintro ((((⟨p', hd', j, rfl⟩ | ⟨idx, q', hd', hcls, hu⟩) | rfl) |
            ((⟨p', hd', j, rfl⟩ | ⟨idx, q', hd', hcls, hu⟩) | rfl)) | rfl)
        · exact Or.inl ⟨p', (TreeNode.isDesc_toTreeNode_iff p _).mpr (Or.inr (Or.inl hd')), j, rfl⟩
        · exact Or.inr ⟨idx, q', (TreeNode.isDesc_toTreeNode_iff p _).mpr (Or.inr (Or.inl hd')),
            hcls, hu⟩
        · exact Or.inl ⟨p, p.toTreeNode.isDesc_refl, 0, rfl⟩
        · exact Or.inl ⟨p', (TreeNode.isDesc_toTreeNode_iff p _).mpr (Or.inr (Or.inr hd')), j, rfl⟩
        · exact Or.inr ⟨idx, q', (TreeNode.isDesc_toTreeNode_iff p _).mpr (Or.inr (Or.inr hd')),
            hcls, hu⟩
        · exact Or.inl ⟨p, p.toTreeNode.isDesc_refl, 1, rfl⟩
        · exact Or.inl ⟨p, p.toTreeNode.isDesc_refl, 2, rfl⟩
      · rintro (⟨p', hd', j, rfl⟩ | ⟨idx, q', hd', hcls, hu⟩)
        · rcases (TreeNode.isDesc_toTreeNode_iff p _).mp hd' with hEq | hdL | hdR
          · have hpEq : p' = p :=
              Sum.inl.inj ((TreeNode.classify_toTreeNode p').symm.trans
                (hEq ▸ TreeNode.classify_toTreeNode p))
            subst hpEq
            fin_cases j
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p', hdL, j, rfl⟩)))
          · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨p', hdR, j, rfl⟩)))
        · rcases (TreeNode.isDesc_toTreeNode_iff p _).mp hd' with hEq | hdL | hdR
          · subst hEq
            have h1 := TreeNode.classify_toTreeNode p
            rw [hcls] at h1; cases h1
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨idx, q', hdL, hcls, hu⟩)))
          · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨idx, q', hdR, hcls, hu⟩)))
  obtain ⟨hnd, hmem, _, _, hamort⟩ := hmain T₀ id id (fun _ _ h => h) (fun _ => ⟨rfl, rfl, rfl⟩)
  refine ⟨hll, homCrossSubTree sockV leafV intV T₀ id, ⟨hnd, ?_⟩, hamort⟩
  ext u
  simp only [Set.mem_univ, iff_true, ← mem_treeLeaves_iff_mem_leafSet]
  rw [hmem]
  cases u with
  | inr idx =>
    obtain ⟨q, hq⟩ := TreeNode.exists_leaf_of_mem ((mem_treeLeaves_iff_mem_leafSet T₀ idx).mpr
      (by rw [hpart.2]; trivial))
    exact Or.inr ⟨idx, q, True.intro, hq, Or.inl rfl⟩
  | inl u₀ =>
    cases u₀ with
    | inl pj => exact Or.inl ⟨pj.1, True.intro, pj.2, rfl⟩
    | inr idx =>
      obtain ⟨q, hq⟩ := TreeNode.exists_leaf_of_mem ((mem_treeLeaves_iff_mem_leafSet T₀ idx).mpr
        (by rw [hpart.2]; trivial))
      exact Or.inr ⟨idx, q, True.intro, hq, Or.inr rfl⟩

/-! ### Optimal binary branch decomposition tree -/

/-- Map leaf labels of a `BinTree`. -/
private def binTreeMap {α β : Type*} (f : α → β) : BinTree α → BinTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (binTreeMap f l) (binTreeMap f r)

private theorem treeLeaves_binTreeMap {α β : Type*} (f : α → β) (t : BinTree α) :
    treeLeaves (binTreeMap f t) = (treeLeaves t).map f := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [binTreeMap, ihl, ihr]

private theorem leafSet_binTreeMap {α β : Type*} (f : α → β) (t : BinTree α) :
    (binTreeMap f t).leafSet = f '' t.leafSet := by
  induction t with
  | leaf a => simp [binTreeMap, BinTree.leafSet_leaf]
  | node l r ihl ihr => simp [binTreeMap, BinTree.leafSet_node, ihl, ihr, Set.image_union]

private theorem isSubtreeSet_binTreeMap {α β : Type*} (f : α → β) {t : BinTree α} {S : Set β}
    (hS : (binTreeMap f t).IsSubtreeSet S) :
    ∃ S₀ : Set α, t.IsSubtreeSet S₀ ∧ S = f '' S₀ := by
  induction t generalizing S with
  | leaf a =>
    cases hS with | here _ => exact ⟨_, .here _, leafSet_binTreeMap f (.leaf a)⟩
  | node l r ihl ihr =>
    cases hS with
    | here _ => exact ⟨_, .here _, leafSet_binTreeMap f (.node l r)⟩
    | left hL =>
      obtain ⟨S₀, hS₀, rfl⟩ := ihl hL; exact ⟨S₀, .left hS₀, rfl⟩
    | right hR =>
      obtain ⟨S₀, hS₀, rfl⟩ := ihr hR; exact ⟨S₀, .right hS₀, rfl⟩

/-- Extract an optimal binary tree `T₀ : BinTree (Fin P.edges.card)` with `IsTreePartition T₀ univ`
and every crossing set of cardinality at most `hypergraphBranchwidth P`. -/
theorem exists_opt_branchTree {k : ℕ} {V : Type} [Fintype V]
    (P : TauCeti.UniformHypergraph k V) (hP : P.edges.Nonempty) :
    ∃ T₀ : BinTree (Fin P.edges.card),
      IsTreePartition T₀ Set.univ ∧
      ∀ q : TreeNode T₀, (treeCrossSet P T₀ q).card ≤ hypergraphBranchwidth P := by
  classical
  have : Nonempty {e : Finset V // e ∈ P.edges} := let ⟨e, he⟩ := hP; ⟨⟨e, he⟩⟩
  obtain ⟨n₀, ⟨D₀⟩⟩ := exists_socketTree_of_finite_nonempty {e : Finset V // e ∈ P.edges}
  obtain ⟨n, D, hD⟩ :=
    Nat.sInf_mem (s := {w : ℕ | ∃ (n : ℕ) (D : HypergraphBranchDecomp P (Fin n)),
      hyperBranchDecompWidth P D = w}) ⟨hyperBranchDecompWidth P D₀, n₀, D₀, rfl⟩
  rw [← hypergraphBranchwidth_eq_sInf] at hD
  obtain ⟨t_e, hp_e, ht_e⟩ := exists_treePartition_of_socketTree D
  let eE := homFormEdgeEquiv P
  let T₀ : BinTree (Fin P.edges.card) := binTreeMap eE.symm t_e
  have hpart : IsTreePartition T₀ Set.univ := by
    refine ⟨?_, ?_⟩
    · rw [treeLeaves_binTreeMap]; exact hp_e.1.map eE.symm.injective
    · rw [leafSet_binTreeMap, hp_e.2]; exact Set.image_univ_of_surjective eE.symm.surjective
  refine ⟨T₀, hpart, fun q => ?_⟩
  obtain ⟨S₀, hS₀, hSq⟩ := isSubtreeSet_binTreeMap eE.symm q.subtree_isSubtreeSet
  have himg : (eE '' q.subtree.leafSet) = S₀ := by
    rw [hSq, Set.image_image]
    simp
  have hcard_eq : (treeCrossSet P T₀ q).card = (hyperMiddleSet P S₀).ncard := by
    have hcoe : ((treeCrossSet P T₀ q : Finset V) : Set V) = hyperMiddleSet P S₀ := by
      ext v
      rw [Finset.mem_coe, mem_treeCrossSet_iff, hyperMiddleSet_eq_inter, ← himg, Set.mem_inter_iff,
        mem_edgeSideVertices_iff, mem_edgeSideVertices_iff]
      constructor
      · rintro ⟨⟨idx, hidx, hv1⟩, ⟨idx', hidx', hv2⟩⟩
        refine ⟨⟨eE idx, ⟨idx, (mem_treeLeaves_iff_mem_leafSet _ _).mp hidx, rfl⟩, hv1⟩,
          ⟨eE idx', ?_, hv2⟩⟩
        rintro ⟨idx'', hidx'', hEq⟩
        exact hidx' ((mem_treeLeaves_iff_mem_leafSet _ _).mpr (eE.injective hEq ▸ hidx''))
      · rintro ⟨⟨e₁, ⟨idx, hidx, rfl⟩, hv1⟩, ⟨e₂, he2, hv2⟩⟩
        refine ⟨⟨idx, (mem_treeLeaves_iff_mem_leafSet _ _).mpr hidx, hv1⟩,
          ⟨eE.symm e₂, fun hm => he2 ⟨eE.symm e₂, (mem_treeLeaves_iff_mem_leafSet _ _).mp hm,
            eE.apply_symm_apply e₂⟩, by simpa [eE] using hv2⟩⟩
    rw [← Set.ncard_coe_finset, hcoe]
  rw [hcard_eq]
  rcases ht_e S₀ hS₀ with rfl | ⟨u, v, huv, rfl⟩
  · rw [hyperMiddleSet_univ, Set.ncard_empty]; exact Nat.zero_le _
  · rw [← hD]
    have hle : D.costWidth (fun S => (hyperMiddleSet P S).ncard) ≤ hyperBranchDecompWidth P D :=
      le_rfl
    exact (D.costWidth_le_iff).mp hle u v huv

end Papers.toc_v018a016
