module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Cooperative Colorings of
   Forests", arXiv:2204.10968, https://arxiv.org/abs/2204.10968, DOI:
   https://doi.org/10.37236/11461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2204_10968.PartitionLemma

/-!
# Forbidden $q$-ary Tree Subgraph Upper Bound and Star Forest Corollary

Formalization of $q$-ary trees of height $h$, iterated logarithms $\log^{(k)} d$, Theorem 3.3
(`\label{thm:forbidden}`), and its star forest corollary (`q = h = 2`) from Peter Bradshaw,
*Cooperative colorings of forests* (`arXiv:2204.10968`, *The Electronic Journal of Combinatorics*,
2023, `CC.tex`, Section 3).

## Main declarations

All declarations live in `Papers.«arxiv-2204.10968»`:

- **Complete $q$-ary trees of height $h$**: `QAryTreeVertex`, `qAryTreeRoot`, `qAryTree`,
  `isTree_qAryTree`, `qAryTree_dist_root`, `card_qAryTreeVertex`, `IsQAryTreeOfHeight`,
  `isQAryTreeOfHeight_qAryTree`, `iso_qAryTree_of_isQAryTreeOfHeight`, `free_qAryTree_iff`.
- **Forbidden subgraph classes & bipartitions**: `subgraphFreeClass`,
  `isGraphClass_subgraphFreeClass`, `isHereditaryGraphClass_subgraphFreeClass`,
  `subgraphFreeClass_qAryTree_one_subset_maxDegreeLeClass`,
  `hasBoundedBipartition_subgraphFreeClass_qAryTree`.
- **Iterated logarithm & Theorem 3.3 (`\label{thm:forbidden}`)**: `iterLog`,
  `tendsto_iterLog_atTop`, `coopListColoringNum_subgraphFreeClass_qAryTree_upper_bound_of_two_le`,
  `coopListColoringNum_forbidden_qAryTree_upper_bound`.
- **Star forest corollary via Theorem 3.3**: `card_qAryTreeVertex_two_two`,
  `ncard_leaves_qAryTree_two_two`, `starForestClass_subset_subgraphFreeClass_binaryTree_two`,
  `coopListColoringNum_starForestClass_upper_bound_via_forbidden`.

## Source correspondence

- `CC.tex` Section 3 (lines 252–277):
  - $q$-ary tree of height $h$ and $\log^{(k)} d$ (line 252): `IsQAryTreeOfHeight`, `qAryTree`,
    `iterLog`.
  - Theorem 3.3 (`\label{thm:forbidden}`, lines 253–276):
    `coopListColoringNum_forbidden_qAryTree_upper_bound`.
  - Star forest corollary with $q = h = 2$ (line 277):
    `coopListColoringNum_starForestClass_upper_bound_via_forbidden`.
-/

public section

open Filter SimpleGraph
open scoped Topology

namespace Papers.arxiv_2204_10968

/-! ### 1. Complete $q$-ary Trees of Height $h$ -/

section QAryTree

/-- Vertices of the canonical complete $q$-ary tree of height $h$: sequences in `Fin q` of length
at most `h` (read bottom-up so `a :: l` is a child of `l`). -/
abbrev QAryTreeVertex (q h : ℕ) : Type := { l : List (Fin q) // l.length ≤ h }

/-- The root vertex `[]` of `qAryTree q h`. -/
@[expose] def qAryTreeRoot (q h : ℕ) : QAryTreeVertex q h := ⟨[], Nat.zero_le h⟩

lemma qAryTreeRoot_def (q h : ℕ) : qAryTreeRoot q h = ⟨[], Nat.zero_le h⟩ := rfl

@[simp, grind =]
lemma qAryTreeRoot_val (q h : ℕ) : (qAryTreeRoot q h).1 = [] := rfl

/-- The canonical complete $q$-ary tree of height $h$ on `QAryTreeVertex q h`. -/
@[expose] def qAryTree (q h : ℕ) : SimpleGraph (QAryTreeVertex q h) where
  Adj u v := (∃ a : Fin q, u.1 = a :: v.1) ∨ (∃ a : Fin q, v.1 = a :: u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    · have := congrArg List.length ha; simp at this⟩

lemma qAryTree_def (q h : ℕ) :
    qAryTree q h =
      ⟨fun u v ↦ (∃ a : Fin q, u.1 = a :: v.1) ∨ (∃ a : Fin q, v.1 = a :: u.1),
        (qAryTree q h).symm, (qAryTree q h).loopless⟩ := rfl

@[simp, grind =]
lemma qAryTree_adj (q h : ℕ) (u v : QAryTreeVertex q h) :
    (qAryTree q h).Adj u v ↔
      (∃ a : Fin q, u.1 = a :: v.1) ∨ (∃ a : Fin q, v.1 = a :: u.1) := Iff.rfl

/-- Bijection between `QAryTreeVertex q h` and `Σ i : Fin (h + 1), Fin i.val → Fin q`. -/
def qAryTreeVertexEquiv (q h : ℕ) :
    QAryTreeVertex q h ≃ Σ i : Fin (h + 1), Fin i.val → Fin q where
  toFun u := ⟨⟨u.1.length, Nat.lt_succ_of_le u.2⟩, fun j ↦ u.1.get j⟩
  invFun p := ⟨List.ofFn p.2, by simpa using Nat.lt_succ_iff.mp p.1.isLt⟩
  left_inv u := by ext1; exact List.ofFn_get u.1
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, f⟩
    have hlen : (List.ofFn f).length = i := List.length_ofFn
    refine Sigma.ext (Fin.ext hlen) ?_
    refine Function.hfunext (congrArg Fin hlen) fun j₁ j₂ hj ↦ ?_
    have hval : j₁.val = j₂.val := (Fin.heq_ext_iff hlen).mp hj
    simp [hval]

/-- Scoped `Fintype` instance on vertices of the complete $q$-ary tree of height $h$. -/
scoped instance instFintypeQAryTreeVertex (q h : ℕ) : Fintype (QAryTreeVertex q h) :=
  Fintype.ofEquiv _ (qAryTreeVertexEquiv q h).symm

/-- The canonical complete $q$-ary tree of height $h$ has $\sum_{i=0}^{h} q^i$ vertices. -/
theorem card_qAryTreeVertex (q h : ℕ) :
    Fintype.card (QAryTreeVertex q h) = ∑ i ∈ Finset.range (h + 1), q ^ i := by
  rw [Fintype.card_congr (qAryTreeVertexEquiv q h), Fintype.card_sigma]
  simp [Fin.sum_univ_eq_sum_range]

/-- For `q ≥ 2`, `Fintype.card (QAryTreeVertex q h) < 2 * q ^ h`. -/
theorem card_qAryTreeVertex_lt {q : ℕ} (hq : 2 ≤ q) (h : ℕ) :
    Fintype.card (QAryTreeVertex q h) < 2 * q ^ h := by
  rw [card_qAryTreeVertex]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have hq_le : 2 * q ^ h ≤ q ^ (h + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (q ^ h) hq
    omega

/-- The binary tree of height `2` has `7` vertices (`CC.tex` line 277). -/
theorem card_qAryTreeVertex_two_two : Fintype.card (QAryTreeVertex 2 2) = 7 := by
  rw [card_qAryTreeVertex]
  decide

/-- The binary tree of height `2` has `4` leaves (`CC.tex` line 277). -/
theorem ncard_leaves_qAryTree_two_two :
    ({ u : QAryTreeVertex 2 2 | u.1.length = 2 } : Set (QAryTreeVertex 2 2)).ncard = 4 := by
  let e : (Fin 2 → Fin 2) ≃ { u : QAryTreeVertex 2 2 | u.1.length = 2 } :=
    { toFun := fun f ↦ ⟨⟨[f 0, f 1], by simp⟩, by simp⟩
      invFun := fun u j ↦ u.1.1.get ⟨j.val, by rw [u.2]; exact j.isLt⟩
      left_inv := fun f ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨⟨l, hl⟩, hlen⟩ ↦ by
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩ <;> simp at hlen
        rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  decide

private lemma qAryTree_adj_length_le_unique {q h : ℕ} {u v₁ v₂ : QAryTreeVertex q h}
    (h1 : (qAryTree q h).Adj u v₁) (h2 : (qAryTree q h).Adj u v₂)
    (hlen1 : v₁.1.length ≤ u.1.length) (hlen2 : v₂.1.length ≤ u.1.length) : v₁ = v₂ := by
  rw [qAryTree_adj] at h1 h2
  rcases h1 with ⟨a₁, ha₁⟩ | ⟨a₁, ha₁⟩
  · rcases h2 with ⟨a₂, ha₂⟩ | ⟨a₂, ha₂⟩
    · exact Subtype.ext (List.cons.inj (ha₁.symm.trans ha₂)).2
    · have := congrArg List.length ha₂; simp at this; omega
  · have := congrArg List.length ha₁; simp at this; omega

private lemma qAryTree_walk_length_ge_sub {q h : ℕ} {u v : QAryTreeVertex q h}
    (w : (qAryTree q h).Walk u v) : v.1.length ≤ u.1.length + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have hstep : b.1.length ≤ a.1.length + 1 := by
      rw [qAryTree_adj] at hab
      rcases hab with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
      · have := congrArg List.length hx; simp at this; omega
    simp only [Walk.length_cons]
    omega

private lemma qAryTree_exists_walk_from_root (q h : ℕ) (u : QAryTreeVertex q h) :
    ∃ w : (qAryTree q h).Walk (qAryTreeRoot q h) u, w.length = u.1.length := by
  rcases u with ⟨l, hl⟩
  induction l with
  | nil => exact ⟨Walk.nil, rfl⟩
  | cons a l ih =>
    have hl' : l.length ≤ h := Nat.le_of_succ_le hl
    obtain ⟨w, hw⟩ := ih hl'
    have hadj : (qAryTree q h).Adj ⟨l, hl'⟩ ⟨a :: l, hl⟩ := Or.inr ⟨a, rfl⟩
    refine ⟨w.concat hadj, ?_⟩
    simp [hw]

/-- `qAryTree q h` is a tree. -/
theorem isTree_qAryTree (q h : ℕ) : (qAryTree q h).IsTree := by
  have : Nonempty (QAryTreeVertex q h) := ⟨qAryTreeRoot q h⟩
  refine ⟨Connected.mk fun u v ↦ ?_, fun u p hp ↦ ?_⟩
  · obtain ⟨wu, _⟩ := qAryTree_exists_walk_from_root q h u
    obtain ⟨wv, _⟩ := qAryTree_exists_walk_from_root q h v
    exact ⟨wu.reverse.append wv⟩
  · -- Pick a vertex `v` in `p.support` of maximum list length and rotate the cycle to `v`.
    have hsupp_ne : p.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
    obtain ⟨v, hv_mem, hv_max⟩ :=
      Finset.exists_max_image p.support.toFinset (fun x ↦ x.1.length) hsupp_ne
    have hv : v ∈ p.support := List.mem_toFinset.mp hv_mem
    let q' := p.rotate v hv
    have hq'_cyc : q'.IsCycle := hp.rotate hv
    have hq'_len : 3 ≤ q'.length := hq'_cyc.three_le_length
    have hq'_max : ∀ x ∈ q'.support, x.1.length ≤ v.1.length := fun x hx ↦
      hv_max x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff p v hv).mp hx))
    let w₁ := q'.getVert 1
    let w₂ := q'.getVert (q'.length - 1)
    have hvw₁ : (qAryTree q h).Adj v w₁ := by
      simpa [w₁] using q'.adj_getVert_succ (show 0 < q'.length by omega)
    have hvw₂ : (qAryTree q h).Adj v w₂ := by
      have h1 := (q'.adj_getVert_succ (show q'.length - 1 < q'.length by omega)).symm
      rwa [Nat.sub_add_cancel (by omega), Walk.getVert_length] at h1
    have hw₁_eq_w₂ : w₁ = w₂ := qAryTree_adj_length_le_unique hvw₁ hvw₂
      (hq'_max w₁ (Walk.getVert_mem_support q' 1))
      (hq'_max w₂ (Walk.getVert_mem_support q' (q'.length - 1)))
    have hnd : q'.support.tail.Nodup := hq'_cyc.support_nodup
    have hsupp_len : q'.support.length = q'.length + 1 := Walk.length_support q'
    have htail_len : q'.support.tail.length = q'.length := by simp [hsupp_len]
    have h0_lt : 0 < q'.support.tail.length := by omega
    have hm_lt : q'.length - 2 < q'.support.tail.length := by omega
    have hget0 : q'.support.tail[0]'h0_lt = w₁ := by
      rw [List.getElem_tail]; exact (Walk.getVert_eq_support_getElem q' (by omega)).symm
    have hgetm : q'.support.tail[q'.length - 2]'hm_lt = w₂ := by
      rw [List.getElem_tail]
      have hle : q'.length - 2 + 1 ≤ q'.length := by omega
      exact (Walk.getVert_eq_support_getElem q' hle).symm.trans (congrArg q'.getVert (by omega))
    have hidx_eq : 0 = q'.length - 2 :=
      (List.Nodup.getElem_inj_iff hnd).mp (hget0.trans (hw₁_eq_w₂.trans hgetm.symm))
    omega

/-- Distance from the root in `qAryTree q h` equals list length. -/
theorem qAryTree_dist_root (q h : ℕ) (u : QAryTreeVertex q h) :
    (qAryTree q h).dist (qAryTreeRoot q h) u = u.1.length := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := qAryTree_exists_walk_from_root q h u
    exact hw ▸ (qAryTree q h).dist_le w
  · obtain ⟨w, hw⟩ := (isTree_qAryTree q h).connected.exists_walk_length_eq_dist
      (qAryTreeRoot q h) u
    have h1 := qAryTree_walk_length_ge_sub w
    rw [hw, qAryTreeRoot_val, List.length_nil, Nat.zero_add] at h1
    exact h1

/-- Child characterization in `qAryTree q h`. -/
theorem qAryTree_isChild_iff (q h : ℕ) (u v : QAryTreeVertex q h) :
    (isTree_qAryTree q h).IsChild (qAryTreeRoot q h) u v ↔ ∃ a : Fin q, v.1 = a :: u.1 := by
  rw [(isTree_qAryTree q h).isChild_iff_adj_and_dist_eq, qAryTree_dist_root, qAryTree_dist_root,
    qAryTree_adj]
  constructor
  · rintro ⟨⟨a, ha⟩ | ⟨a, ha⟩, hlen⟩
    · have := congrArg List.length ha; simp at this; omega
    · exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨Or.inr ⟨a, ha⟩, by simp [ha]⟩

/-- Every vertex of `qAryTree q h` at depth `< h` has exactly `q` children. -/
theorem qAryTree_ncard_children_of_lt (q h : ℕ) {u : QAryTreeVertex q h} (hu : u.1.length < h) :
    ((isTree_qAryTree q h).children (qAryTreeRoot q h) u).ncard = q := by
  let f : Fin q → QAryTreeVertex q h := fun a ↦ ⟨a :: u.1, by simp; omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    (List.cons.inj (congrArg Subtype.val hab)).1
  have hrange : Set.range f = (isTree_qAryTree q h).children (qAryTreeRoot q h) u := by
    ext v
    simp only [Set.mem_range, (isTree_qAryTree q h).mem_children_iff, qAryTree_isChild_iff, f]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha.symm⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha.symm⟩⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A rooted tree `(T, r)` is a *$q$-ary tree of height $h$* (`CC.tex` line 252) if `T` is a tree
of height `h` (every vertex has distance `≤ h` from `r`, achieved at some vertex) in which every
vertex of height `≤ h - 1` (i.e. `< h`) has finitely many, and exactly `q`, children. -/
@[expose] def IsQAryTreeOfHeight {V : Type*} (T : SimpleGraph V) (r : V) (q h : ℕ) : Prop :=
  ∃ hT : T.IsTree,
    (∀ v : V, T.dist r v ≤ h) ∧
    (∃ v : V, T.dist r v = h) ∧
    (∀ v : V, T.dist r v < h → (hT.children r v).Finite ∧ (hT.children r v).ncard = q)

lemma isQAryTreeOfHeight_def {V : Type*} (T : SimpleGraph V) (r : V) (q h : ℕ) :
    IsQAryTreeOfHeight T r q h =
      (∃ hT : T.IsTree,
        (∀ v : V, T.dist r v ≤ h) ∧
        (∃ v : V, T.dist r v = h) ∧
        (∀ v : V, T.dist r v < h → (hT.children r v).Finite ∧ (hT.children r v).ncard = q)) := rfl

@[simp, grind =]
lemma isQAryTreeOfHeight_iff {V : Type*} (T : SimpleGraph V) (r : V) (q h : ℕ) :
    IsQAryTreeOfHeight T r q h ↔
      ∃ hT : T.IsTree,
        (∀ v : V, T.dist r v ≤ h) ∧
        (∃ v : V, T.dist r v = h) ∧
        (∀ v : V, T.dist r v < h → (hT.children r v).Finite ∧ (hT.children r v).ncard = q) :=
  Iff.rfl

/-- For `1 ≤ q`, `qAryTree q h` rooted at `qAryTreeRoot q h` is a $q$-ary tree of height $h$. -/
theorem isQAryTreeOfHeight_qAryTree {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    IsQAryTreeOfHeight (qAryTree q h) (qAryTreeRoot q h) q h := by
  refine ⟨isTree_qAryTree q h, fun u ↦ ?_, ?_, fun u hu ↦ ?_⟩
  · rw [qAryTree_dist_root]; exact u.2
  · refine ⟨⟨List.replicate h ⟨0, hq⟩, by simp⟩, ?_⟩
    rw [qAryTree_dist_root]; simp
  · rw [qAryTree_dist_root] at hu
    exact ⟨Set.toFinite _, qAryTree_ncard_children_of_lt q h hu⟩

/-- Any $q$-ary tree of height $h$ is isomorphic to the canonical model `qAryTree q h`. -/
theorem iso_qAryTree_of_isQAryTreeOfHeight {V : Type*} {T : SimpleGraph V} {r : V} {q h : ℕ}
    (hQT : IsQAryTreeOfHeight T r q h) : Nonempty (T ≃g qAryTree q h) := by
  classical
  rcases hQT with ⟨hT, hle, _, hch⟩
  have hchild_eq : ∀ v : V, T.dist r v < h → Nonempty (Fin q ≃ hT.children r v) := fun v hv ↦ by
    obtain ⟨hfin, hnc⟩ := hch v hv
    have := hfin.fintype
    have hcard : Fintype.card (hT.children r v) = Fintype.card (Fin q) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hnc, Fintype.card_fin]
    exact ⟨(Fintype.equivOfCardEq hcard).symm⟩
  let chEquiv : ∀ (v : V), T.dist r v < h → Fin q ≃ hT.children r v :=
    fun v hv ↦ (hchild_eq v hv).some
  -- Recursively embed `List (Fin q)` of length `≤ h` into `V`, tracking distance = length.
  let embed : ∀ (l : List (Fin q)), l.length ≤ h → { v : V // T.dist r v = l.length } :=
    fun l ↦ List.recOn l (fun _ ↦ ⟨r, by simp⟩) fun a t ih hl ↦
      let prev := ih (Nat.le_of_succ_le hl)
      have hlt : T.dist r prev.1 < h := by
        rw [prev.2]; exact Nat.lt_of_succ_le hl
      let c := chEquiv prev.1 hlt a
      have hc : hT.IsChild r prev.1 c.1 := (hT.mem_children_iff).mp c.2
      ⟨c.1, by rw [(hT.isChild_iff_adj_and_dist_eq).mp hc |>.2, prev.2]; rfl⟩
  let f : QAryTreeVertex q h → V := fun u ↦ (embed u.1 u.2).1
  have hf_root : f (qAryTreeRoot q h) = r := rfl
  have hf_dist : ∀ u : QAryTreeVertex q h, T.dist r (f u) = u.1.length :=
    fun u ↦ (embed u.1 u.2).2
  have hf_cons_eq : ∀ (a : Fin q) (l : List (Fin q)) (hl : (a :: l).length ≤ h),
      f ⟨a :: l, hl⟩ = (chEquiv (f ⟨l, Nat.le_of_succ_le hl⟩)
        (by rw [hf_dist]; exact Nat.lt_of_succ_le hl) a).1 := fun _ _ _ ↦ rfl
  have hf_cons_child : ∀ (a : Fin q) (l : List (Fin q)) (hl : (a :: l).length ≤ h),
      hT.IsChild r (f ⟨l, Nat.le_of_succ_le hl⟩) (f ⟨a :: l, hl⟩) := fun a l hl ↦ by
    rw [hf_cons_eq]
    exact (hT.mem_children_iff).mp (chEquiv _ (by rw [hf_dist]; exact Nat.lt_of_succ_le hl) a).2
  -- Show `f` is injective by induction on `l₁.length` (equal `f` implies equal length).
  have hf_inj_aux : ∀ (n : ℕ) (u v : QAryTreeVertex q h), u.1.length = n → f u = f v → u = v := by
    intro n
    induction n with
    | zero =>
      intro u v hu hEq
      have hv : v.1.length = 0 := by
        rw [← hf_dist v, ← hEq, hf_dist u, hu]
      exact Subtype.ext ((List.length_eq_zero_iff.mp hu).trans (List.length_eq_zero_iff.mp hv).symm)
    | succ n ih =>
      intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hu hEq
      dsimp only at hu
      have hv : l₂.length = n + 1 := by
        have h1 : T.dist r (f ⟨l₁, hl₁⟩) = l₁.length := hf_dist ⟨l₁, hl₁⟩
        have h2 : T.dist r (f ⟨l₂, hl₂⟩) = l₂.length := hf_dist ⟨l₂, hl₂⟩
        rw [hEq] at h1
        omega
      cases l₁ with
      | nil => simp at hu
      | cons a₁ t₁ =>
        cases l₂ with
        | nil => simp at hv
        | cons a₂ t₂ =>
          have ht₁ : t₁.length ≤ h := Nat.le_of_succ_le hl₁
          have ht₂ : t₂.length ≤ h := Nat.le_of_succ_le hl₂
          have hc₁ := hf_cons_child a₁ t₁ hl₁
          have hc₂ := hf_cons_child a₂ t₂ hl₂
          rw [hEq] at hc₁
          have hp_eq : f ⟨t₁, ht₁⟩ = f ⟨t₂, ht₂⟩ := hc₁.unique_parent hc₂
          have ht_eq : (⟨t₁, ht₁⟩ : QAryTreeVertex q h) = ⟨t₂, ht₂⟩ :=
            ih ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ (by simpa using hu) hp_eq
          have htail : t₁ = t₂ := congrArg Subtype.val ht_eq
          subst htail
          have ha : a₁ = a₂ := by
            rw [hf_cons_eq, hf_cons_eq] at hEq
            exact (chEquiv (f ⟨t₁, ht₁⟩) (by rw [hf_dist]; exact Nat.lt_of_succ_le hl₁)).injective
              (Subtype.ext hEq)
          subst ha
          rfl
  have hf_inj : Function.Injective f := fun u v hEq ↦ hf_inj_aux u.1.length u v rfl hEq
  -- Show `f` is surjective by induction on `T.dist r v`.
  have hf_surj_aux : ∀ (n : ℕ) (v : V), T.dist r v = n → ∃ u : QAryTreeVertex q h, f u = v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hvr : v = r := (hT.connected.dist_eq_zero_iff.mp hv).symm
      exact ⟨qAryTreeRoot q h, hf_root.trans hvr.symm⟩
    | succ n ih =>
      intro v hv
      have hv_ne : v ≠ r := fun hvr ↦ by
        rw [hvr, SimpleGraph.dist_self] at hv; exact Nat.zero_ne_add_one n hv
      let p := hT.treeParent r v
      have hpc : hT.IsChild r p v := hT.isChild_treeParent hv_ne
      have hp_dist : T.dist r p = n := by
        have := (hT.isChild_iff_adj_and_dist_eq).mp hpc |>.2
        omega
      obtain ⟨⟨l, hl⟩, hfl⟩ := ih p hp_dist
      have hlen : l.length = n := by
        have := hf_dist ⟨l, hl⟩; dsimp only at this; rw [hfl, hp_dist] at this; exact this.symm
      have hsucc_le : (l.length + 1) ≤ h := by
        have := hle v; omega
      have hlt : T.dist r (f ⟨l, hl⟩) < h := by
        rw [hf_dist]; dsimp only; omega
      have hv_mem : v ∈ hT.children r (f ⟨l, hl⟩) := by
        rw [hT.mem_children_iff]; rwa [hfl]
      let a : Fin q := (chEquiv (f ⟨l, hl⟩) hlt).symm ⟨v, hv_mem⟩
      refine ⟨⟨a :: l, by simpa using hsucc_le⟩, ?_⟩
      rw [hf_cons_eq]
      simp [a]
  have hf_surj : Function.Surjective f := fun v ↦ hf_surj_aux (T.dist r v) v rfl
  have hf_child : ∀ u v : QAryTreeVertex q h,
      hT.IsChild r (f u) (f v) ↔ ∃ a : Fin q, v.1 = a :: u.1 := fun u v ↦ by
    constructor
    · intro hcv
      have hv_dist : T.dist r (f v) = u.1.length + 1 := by
        rw [(hT.isChild_iff_adj_and_dist_eq).mp hcv |>.2, hf_dist u]
      have hv_len : v.1.length = u.1.length + 1 := by rw [← hf_dist v, hv_dist]
      rcases v with ⟨vl, hvl⟩
      cases vl with
      | nil => simp at hv_len
      | cons a l =>
        have hl : l.length ≤ h := Nat.le_of_succ_le hvl
        have hcv' : hT.IsChild r (f ⟨l, hl⟩) (f ⟨a :: l, hvl⟩) := hf_cons_child a l hvl
        have hu_eq : u = ⟨l, hl⟩ := hf_inj (hcv.unique_parent hcv')
        exact ⟨a, by rw [hu_eq]⟩
    · rintro ⟨a, ha⟩
      rcases v with ⟨vl, hvl⟩
      dsimp only at ha
      subst ha
      exact hf_cons_child a u.1 hvl
  have e : qAryTree q h ≃g T :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := by
        intro u v
        change T.Adj (f u) (f v) ↔ (qAryTree q h).Adj u v
        rw [hT.adj_iff_isChild_or_isChild (o := r), qAryTree_adj, hf_child, hf_child]
        exact or_comm }
  exact ⟨e.symm⟩

/-- `G` is free of `qAryTree q h` iff `G` contains no $q$-ary tree of height $h$ as a subgraph. -/
theorem free_qAryTree_iff {V : Type*} {q : ℕ} (hq : 1 ≤ q) (h : ℕ) (G : SimpleGraph V) :
    (qAryTree q h).Free G ↔
      ∀ (W : Type) (T : SimpleGraph W) (r : W), IsQAryTreeOfHeight T r q h → T.Free G := by
  constructor
  · intro hfree W T r hQT
    obtain ⟨e⟩ := iso_qAryTree_of_isQAryTreeOfHeight hQT
    exact (free_congr_left e).mpr hfree
  · intro hall
    exact hall (QAryTreeVertex q h) (qAryTree q h) (qAryTreeRoot q h)
      (isQAryTreeOfHeight_qAryTree hq h)

end QAryTree

/-! ### 2. Forbidden-Subgraph Graph Classes and Greedy Bipartition -/

section ForbiddenClass

/-- The graph class of graphs containing no subgraph isomorphic to `H`. -/
@[expose] def subgraphFreeClass {W : Type*} (H : SimpleGraph W) : GraphClass :=
  fun ⦃_⦄ G ↦ H.Free G

lemma subgraphFreeClass_def {W : Type*} (H : SimpleGraph W) :
    subgraphFreeClass H = fun ⦃_⦄ G ↦ H.Free G := rfl

@[simp, grind =]
lemma subgraphFreeClass_apply {W : Type*} (H : SimpleGraph W) {V : Type} (G : SimpleGraph V) :
    subgraphFreeClass H G ↔ H.Free G := Iff.rfl

theorem isGraphClass_subgraphFreeClass {W : Type*} (H : SimpleGraph W) :
    IsGraphClass (subgraphFreeClass H) := fun _ _ _ _ e hG ↦ (free_congr_right e).mp hG

theorem isHereditaryGraphClass_subgraphFreeClass {W : Type*} (H : SimpleGraph W) :
    IsHereditaryGraphClass (subgraphFreeClass H) :=
  ⟨isGraphClass_subgraphFreeClass H, fun _ _ s hG ⟨f⟩ ↦ hG ⟨(Copy.induce _ s).comp f⟩⟩

/-- A graph with no `qAryTree q 1` subgraph (i.e. no $K_{1,q}$) has maximum degree at most `q - 1`
(`CC.tex` line 260). -/
theorem subgraphFreeClass_qAryTree_one_subset_maxDegreeLeClass {q : ℕ} (hq : 1 ≤ q) :
    (subgraphFreeClass (qAryTree q 1)).Subset (maxDegreeLeClass (q - 1)) := by
  intro V G hG v
  by_contra hgt
  push Not at hgt
  have hex : ∃ S : Set V, S ⊆ G.neighborSet v ∧ S.Finite ∧ S.ncard = q := by
    by_cases hfin : (G.neighborSet v).Finite
    · have hge : q ≤ (G.neighborSet v).ncard := by
        rw [← hfin.cast_ncard_eq, Nat.cast_lt] at hgt
        omega
      obtain ⟨S, hSsub, hScard⟩ := Set.exists_subset_card_eq (s := G.neighborSet v) hge
      exact ⟨S, hSsub, hfin.subset hSsub, hScard⟩
    · obtain ⟨S, hSsub, hScard⟩ := (Set.Infinite.exists_subset_card_eq hfin q)
      exact ⟨(S : Set V), hSsub, S.finite_toSet, by simpa using hScard⟩
  obtain ⟨S, hSsub, hSfin, hScard⟩ := hex
  have := hSfin.fintype
  have hcardS : Fintype.card S = Fintype.card (Fin q) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hScard, Fintype.card_fin]
  let eS : Fin q ≃ S := (Fintype.equivOfCardEq hcardS).symm
  let φ : QAryTreeVertex q 1 → V := fun u ↦
    match u.1 with
    | [] => v
    | a :: _ => (eS a).1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hEq
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons a₂ t₂ =>
        change v = (eS a₂).1 at hEq
        have hmem : v ∈ G.neighborSet v := hEq ▸ hSsub (eS a₂).2
        exact (G.loopless.irrefl v hmem).elim
    | cons a₁ t₁ =>
      have ht₁ : t₁ = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hl₁; omega)
      subst ht₁
      cases l₂ with
      | nil =>
        change (eS a₁).1 = v at hEq
        have hmem : v ∈ G.neighborSet v := hEq.symm ▸ hSsub (eS a₁).2
        exact (G.loopless.irrefl v hmem).elim
      | cons a₂ t₂ =>
        have ht₂ : t₂ = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hl₂; omega)
        subst ht₂
        change (eS a₁).1 = (eS a₂).1 at hEq
        have ha : a₁ = a₂ := eS.injective (Subtype.ext hEq)
        subst ha; rfl
  let hφ_hom : qAryTree q 1 →g G :=
    { toFun := φ
      map_rel' := by
        rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hadj
        rw [qAryTree_adj] at hadj
        rcases hadj with ⟨a, ha⟩ | ⟨a, ha⟩
        · have hl₂_nil : l₂ = [] := List.length_eq_zero_iff.mp (by
            have := congrArg List.length ha; simp at this; omega)
          subst hl₂_nil; dsimp only at ha; subst ha
          exact (hSsub (eS a).2).symm
        · have hl₁_nil : l₁ = [] := List.length_eq_zero_iff.mp (by
            have := congrArg List.length ha; simp at this; omega)
          subst hl₁_nil; dsimp only at ha; subst ha
          exact hSsub (eS a).2 }
  exact hG ⟨Copy.mk hφ_hom hφ_inj⟩

/-- Base case `h = 1` of Theorem 3.3: $\ell_{\mathcal H}(d) \le 2q - 2$ when `q ≥ 2`. -/
theorem coopListColoringNum_subgraphFreeClass_qAryTree_one_le {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    coopListColoringNum (subgraphFreeClass (qAryTree q 1)) d ≤ 2 * q - 2 := by
  have h1 := (coopListColoringNum_mono_class
    (subgraphFreeClass_qAryTree_one_subset_maxDegreeLeClass (by omega)) d).trans
    (coopListColoringNum_maxDegreeLeClass_le (q - 1) d)
  omega

/-- Greedy selection of pairwise disjoint `q`-element neighbor sets for a finite list of leaves. -/
private lemma exists_disjoint_neighbor_finsets {V L : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V]
    (q : ℕ) (S : Finset V) (leaves : List L) (hle : leaves.Nodup) (f : L → V)
    (hdeg : ∀ x ∈ leaves, S.card + leaves.length * q ≤ (G.neighborFinset (f x)).card) :
    ∃ N : L → Finset V,
      (∀ x ∈ leaves, N x ⊆ G.neighborFinset (f x)) ∧
      (∀ x ∈ leaves, (N x).card = q) ∧
      (∀ x ∈ leaves, Disjoint (N x) S) ∧
      (∀ x ∈ leaves, ∀ y ∈ leaves, x ≠ y → Disjoint (N x) (N y)) := by
  classical
  induction leaves generalizing S with
  | nil => exact ⟨fun _ ↦ ∅, by simp, by simp, by simp, by simp⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at hle
    have hdeg_x := hdeg x (by simp)
    have hdiff_le : q ≤ (G.neighborFinset (f x) \ S).card := by
      have hcard_sdiff := Finset.le_card_sdiff S (G.neighborFinset (f x))
      rw [List.length_cons, Nat.add_mul, one_mul] at hdeg_x
      omega
    obtain ⟨Nx, hNx_sub, hNx_card⟩ := Finset.exists_subset_card_eq hdiff_le
    have hNx_nb : Nx ⊆ G.neighborFinset (f x) := hNx_sub.trans Finset.sdiff_subset
    have hNx_disj : Disjoint Nx S := Finset.disjoint_of_subset_left hNx_sub Finset.sdiff_disjoint
    have hdeg_xs : ∀ y ∈ xs, (S ∪ Nx).card + xs.length * q ≤ (G.neighborFinset (f y)).card := by
      intro y hy
      have hy_deg := hdeg y (List.mem_cons_of_mem x hy)
      have hunion : (S ∪ Nx).card = S.card + q := by
        rw [Finset.card_union_of_disjoint hNx_disj.symm, hNx_card]
      rw [List.length_cons, Nat.add_mul, one_mul] at hy_deg
      rw [hunion]; omega
    obtain ⟨N', hN'_nb, hN'_card, hN'_disj, hN'_pair⟩ := ih (S ∪ Nx) hle.2 hdeg_xs
    refine ⟨fun y ↦ if y = x then Nx else N' y, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simpa using hNx_nb
      · have hne : y ≠ x := fun h ↦ hle.1 (h ▸ hy')
        simpa [hne] using hN'_nb y hy'
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simpa using hNx_card
      · have hne : y ≠ x := fun h ↦ hle.1 (h ▸ hy')
        simpa [hne] using hN'_card y hy'
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simpa using hNx_disj
      · have hne : y ≠ x := fun h ↦ hle.1 (h ▸ hy')
        simpa [hne] using Disjoint.mono_right Finset.subset_union_left (hN'_disj y hy')
    · intro y hy z hz hyz
      rcases List.mem_cons.mp hy with rfl | hy'
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact (hyz rfl).elim
        · have hne : z ≠ y := hyz.symm
          simpa [hne] using (Disjoint.mono_right Finset.subset_union_right (hN'_disj z hz')).symm
      · have hney : y ≠ x := fun h ↦ hle.1 (h ▸ hy')
        rcases List.mem_cons.mp hz with rfl | hz'
        · simpa [hney] using Disjoint.mono_right Finset.subset_union_right (hN'_disj y hy')
        · have hnez : z ≠ x := fun h ↦ hle.1 (h ▸ hz')
          simpa [hney, hnez] using hN'_pair y hy' z hz' hyz

/-- Inductive bipartition for Theorem 3.3 (`CC.tex` lines 262–269): if `q ≥ 2`, `h ≥ 2`, and
`k = 2 * q ^ h`, every `qAryTree q h`-free graph partitions into `A = {v | deg(v) < k}` and
`B = Aᶜ` such that `G[A]` has maximum degree `≤ k`, `G[B]` is `qAryTree q (h - 1)`-free, and every
vertex in `A` has at most `k` neighbors in `B`. -/
theorem hasBoundedBipartition_subgraphFreeClass_qAryTree {q h : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h)
    (d : ℕ) :
    HasBoundedBipartition (subgraphFreeClass (qAryTree q h)) (maxDegreeLeClass (2 * q ^ h))
      (subgraphFreeClass (qAryTree q (h - 1))) d (2 * q ^ h) := by
  classical
  intro V _ G hG _
  let k : ℕ := 2 * q ^ h
  let A : Set V := { v : V | (G.neighborSet v).ncard < k }
  refine ⟨A, ?_, ?_, ?_⟩
  · -- `G[A]` has max degree `≤ k`.
    rw [maxDegreeLeClass_apply]
    intro v
    have hcard : ((G.induce A).neighborSet v).encard ≤ (G.neighborSet v.1).encard := by
      rw [← Subtype.val_injective.encard_image]
      exact Set.encard_le_encard (by rintro _ ⟨w, hw, rfl⟩; exact hw)
    exact hcard.trans (by
      rw [← (Set.toFinite (G.neighborSet v.1)).cast_ncard_eq, Nat.cast_le]
      exact le_of_lt v.2)
  · -- `G[Aᶜ]` is `qAryTree q (h - 1)`-free by greedy extension of leaves.
    rw [subgraphFreeClass_apply]
    rintro ⟨fB⟩
    apply hG
    let fG : Copy (qAryTree q (h - 1)) G := (Copy.induce G Aᶜ).comp fB
    have hdegB : ∀ u : QAryTreeVertex q (h - 1), k ≤ (G.neighborFinset (fG u)).card := fun u ↦ by
      have hnotA : fG u ∉ A := (fB u).2
      simp only [A, Set.mem_ofPred_eq, not_lt] at hnotA
      rwa [← Set.ncard_coe_finset, coe_neighborFinset]
    let S : Finset V := Finset.univ.image fG
    let leavesFinset : Finset (QAryTreeVertex q (h - 1)) :=
      Finset.univ.filter fun u ↦ u.1.length = h - 1
    let leavesList : List (QAryTreeVertex q (h - 1)) := leavesFinset.toList
    have hleaves_card : leavesFinset.card = q ^ (h - 1) := by
      let eL : (Fin (h - 1) → Fin q) ≃ { u : QAryTreeVertex q (h - 1) // u ∈ leavesFinset } :=
        { toFun := fun g ↦ ⟨⟨List.ofFn g, by simp⟩, by simp [leavesFinset]⟩
          invFun := fun u i ↦ u.1.1.get ⟨i.val, by
            have := (Finset.mem_filter.mp u.2).2; omega⟩
          left_inv := fun g ↦ by ext i; simp
          right_inv := fun ⟨⟨l, hl⟩, hmem⟩ ↦ by
            have hlen : l.length = h - 1 := (Finset.mem_filter.mp hmem).2
            ext1; ext1
            refine List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
            simp }
      rw [← Fintype.card_coe, ← Fintype.card_congr eL, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    have hS_lt : S.card < 2 * q ^ (h - 1) := by
      calc S.card ≤ Fintype.card (QAryTreeVertex q (h - 1)) := by
            simpa using Finset.card_image_le (f := fG) (s := Finset.univ)
        _ < 2 * q ^ (h - 1) := card_qAryTreeVertex_lt hq (h - 1)
    have hdeg_leaves : ∀ x ∈ leavesList,
        S.card + leavesList.length * q ≤ (G.neighborFinset (fG x)).card := fun x _ ↦ by
      have hlen : leavesList.length = q ^ (h - 1) := by
        rw [Finset.length_toList, hleaves_card]
      have hpow : q ^ (h - 1) * q = q ^ h := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h2le : 2 * q ^ (h - 1) ≤ q ^ h := by
        rw [← hpow, mul_comm 2]
        exact Nat.mul_le_mul_left (q ^ (h - 1)) hq
      have h1 := hdegB x
      dsimp only [k] at h1
      rw [hlen, hpow]
      omega
    obtain ⟨N, hN_nb, hN_card, hN_disj, hN_pair⟩ :=
      exists_disjoint_neighbor_finsets G q S leavesList (Finset.nodup_toList _) fG hdeg_leaves
    have hN_equiv : ∀ x ∈ leavesList, Nonempty (Fin q ≃ N x) := fun x hx ↦ by
      have hcard : Fintype.card (N x) = Fintype.card (Fin q) := by
        rw [Fintype.card_coe, hN_card x hx, Fintype.card_fin]
      exact ⟨(Fintype.equivOfCardEq hcard).symm⟩
    let pick : ∀ (x : QAryTreeVertex q (h - 1)), x ∈ leavesList → Fin q → V :=
      fun x hx a ↦ ((hN_equiv x hx).some a).1
    have hpick_mem : ∀ x hx a, pick x hx a ∈ N x := fun x hx a ↦ ((hN_equiv x hx).some a).2
    have hpick_inj : ∀ x hx, Function.Injective (pick x hx) := fun x hx a b hab ↦
      (hN_equiv x hx).some.injective (Subtype.ext hab)
    let ψ : QAryTreeVertex q h → V := fun u ↦
      if hu : u.1.length ≤ h - 1 then
        fG ⟨u.1, hu⟩
      else
        match hEq : u.1 with
        | [] => fG (qAryTreeRoot q (h - 1))
        | a :: t =>
          have ht_len : t.length = h - 1 := by
            have h1 := u.2; rw [hEq, List.length_cons] at h1; rw [hEq, List.length_cons] at hu
            omega
          have hx_mem : (⟨t, le_of_eq ht_len⟩ : QAryTreeVertex q (h - 1)) ∈ leavesList := by
            rw [Finset.mem_toList]
            simp [leavesFinset, ht_len]
          pick ⟨t, le_of_eq ht_len⟩ hx_mem a
    have hψ_le : ∀ (u : QAryTreeVertex q h) (hu : u.1.length ≤ h - 1),
        ψ u = fG ⟨u.1, hu⟩ := fun u hu ↦ by simp [ψ, hu]
    have hψ_leaf : ∀ (a : Fin q) (t : List (Fin q)) (hl : (a :: t).length ≤ h)
        (ht : t.length = h - 1),
        ∃ hx : (⟨t, le_of_eq ht⟩ : QAryTreeVertex q (h - 1)) ∈ leavesList,
          ψ ⟨a :: t, hl⟩ = pick ⟨t, le_of_eq ht⟩ hx a := fun a t hl ht ↦ by
      have hx : (⟨t, le_of_eq ht⟩ : QAryTreeVertex q (h - 1)) ∈ leavesList := by
        rw [Finset.mem_toList]; simp [leavesFinset, ht]
      refine ⟨hx, ?_⟩
      simp [ψ, ht]
    have hψ_inj : Function.Injective ψ := by
      intro u v hEq
      by_cases hu : u.1.length ≤ h - 1 <;> by_cases hv : v.1.length ≤ h - 1
      · rw [hψ_le u hu, hψ_le v hv] at hEq
        have hsub_eq : (⟨u.1, hu⟩ : QAryTreeVertex q (h - 1)) = ⟨v.1, hv⟩ := fG.injective hEq
        exact Subtype.ext (congrArg (Subtype.val : QAryTreeVertex q (h - 1) → List (Fin q)) hsub_eq)
      · rw [hψ_le u hu] at hEq
        rcases hv_eq : v.1 with _ | ⟨a, t⟩
        · simp [hv_eq] at hv
        · have ht : t.length = h - 1 := by
            have h1 := v.2; rw [hv_eq, List.length_cons] at h1 hv; omega
          have hv_sub : v = ⟨a :: t, hv_eq ▸ v.2⟩ := Subtype.ext hv_eq
          obtain ⟨hx, hψv⟩ := hψ_leaf a t (hv_eq ▸ v.2) ht
          rw [hv_sub, hψv] at hEq
          have hmemS : fG ⟨u.1, hu⟩ ∈ S := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          have hmemN : pick ⟨t, le_of_eq ht⟩ hx a ∈ N ⟨t, le_of_eq ht⟩ := hpick_mem _ hx a
          exact (Finset.disjoint_left.mp (hN_disj _ hx) hmemN (hEq ▸ hmemS)).elim
      · rw [hψ_le v hv] at hEq
        rcases hu_eq : u.1 with _ | ⟨a, t⟩
        · simp [hu_eq] at hu
        · have ht : t.length = h - 1 := by
            have h1 := u.2; rw [hu_eq, List.length_cons] at h1 hu; omega
          have hu_sub : u = ⟨a :: t, hu_eq ▸ u.2⟩ := Subtype.ext hu_eq
          obtain ⟨hx, hψu⟩ := hψ_leaf a t (hu_eq ▸ u.2) ht
          rw [hu_sub, hψu] at hEq
          have hmemS : fG ⟨v.1, hv⟩ ∈ S := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          have hmemN : pick ⟨t, le_of_eq ht⟩ hx a ∈ N ⟨t, le_of_eq ht⟩ := hpick_mem _ hx a
          exact (Finset.disjoint_left.mp (hN_disj _ hx) hmemN (hEq.symm ▸ hmemS)).elim
      · rcases hu_eq : u.1 with _ | ⟨a₁, t₁⟩
        · simp [hu_eq] at hu
        · rcases hv_eq : v.1 with _ | ⟨a₂, t₂⟩
          · simp [hv_eq] at hv
          · have ht₁ : t₁.length = h - 1 := by
              have h1 := u.2; rw [hu_eq, List.length_cons] at h1 hu; omega
            have ht₂ : t₂.length = h - 1 := by
              have h1 := v.2; rw [hv_eq, List.length_cons] at h1 hv; omega
            have hu_sub : u = ⟨a₁ :: t₁, hu_eq ▸ u.2⟩ := Subtype.ext hu_eq
            have hv_sub : v = ⟨a₂ :: t₂, hv_eq ▸ v.2⟩ := Subtype.ext hv_eq
            obtain ⟨hx₁, hψu⟩ := hψ_leaf a₁ t₁ (hu_eq ▸ u.2) ht₁
            obtain ⟨hx₂, hψv⟩ := hψ_leaf a₂ t₂ (hv_eq ▸ v.2) ht₂
            rw [hu_sub, hv_sub, hψu, hψv] at hEq
            have ht_eq : (⟨t₁, le_of_eq ht₁⟩ : QAryTreeVertex q (h - 1)) = ⟨t₂, le_of_eq ht₂⟩ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hN_pair _ hx₁ _ hx₂ hne)
                (hpick_mem _ hx₁ a₁) (hEq ▸ hpick_mem _ hx₂ a₂)
            have ht_val : t₁ = t₂ := congrArg Subtype.val ht_eq
            subst ht_val
            have ha : a₁ = a₂ := hpick_inj ⟨t₁, le_of_eq ht₁⟩ hx₁ hEq
            subst ha
            exact hu_sub.trans hv_sub.symm
    let hψ_hom : qAryTree q h →g G :=
      { toFun := ψ
        map_rel' := by
          have hstep : ∀ (u v : QAryTreeVertex q h) (a : Fin q),
              v.1 = a :: u.1 → G.Adj (ψ u) (ψ v) := by
            intro u v a ha
            have hu_le : u.1.length ≤ h - 1 := by
              have h1 := v.2; rw [ha, List.length_cons] at h1; omega
            rw [hψ_le u hu_le]
            by_cases hv_le : v.1.length ≤ h - 1
            · rw [hψ_le v hv_le]
              exact fG.toHom.map_rel (Or.inr ⟨a, ha⟩)
            · have hu_eq : u.1.length = h - 1 := by
                have h1 := v.2; rw [ha, List.length_cons] at h1 hv_le; omega
              have hv_sub : v = ⟨a :: u.1, ha ▸ v.2⟩ := Subtype.ext ha
              obtain ⟨hx, hψv⟩ := hψ_leaf a u.1 (ha ▸ v.2) hu_eq
              rw [hv_sub, hψv]
              exact (mem_neighborFinset G _ _).mp (hN_nb _ hx (hpick_mem _ hx a))
          intro u v huv
          rw [qAryTree_adj] at huv
          rcases huv with ⟨a, ha⟩ | ⟨a, ha⟩
          · exact (hstep v u a ha).symm
          · exact hstep u v a ha }
    exact ⟨Copy.mk hψ_hom hψ_inj⟩
  · -- Every vertex in `A` has `< k` (hence `≤ k`) neighbors in `Aᶜ`.
    intro v hv
    exact (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (le_of_lt hv)

end ForbiddenClass

/-! ### 3. Iterated Logarithm and Theorem 3.3 (`\label{thm:forbidden}`) -/

section ForbiddenUpperBound

/-- The `k`-fold iterated natural logarithm $\log^{(k)} x$. -/
@[expose] noncomputable def iterLog (k : ℕ) (x : ℝ) : ℝ := Real.log^[k] x

lemma iterLog_def (k : ℕ) (x : ℝ) : iterLog k x = Real.log^[k] x := rfl

@[simp, grind =] lemma iterLog_zero (x : ℝ) : iterLog 0 x = x := rfl

@[simp, grind =] lemma iterLog_one (x : ℝ) : iterLog 1 x = Real.log x := rfl

@[simp, grind =] lemma iterLog_two (x : ℝ) : iterLog 2 x = Real.log (Real.log x) := rfl

@[simp, grind =]
lemma iterLog_succ (k : ℕ) (x : ℝ) : iterLog (k + 1) x = Real.log (iterLog k x) :=
  Function.iterate_succ_apply' Real.log k x

/-- For every `k : ℕ`, `iterLog k x → ∞` as `x → ∞`. -/
theorem tendsto_iterLog_atTop (k : ℕ) : Tendsto (iterLog k) atTop atTop := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih =>
    exact (Real.tendsto_log_atTop.comp ih).congr fun x ↦ (iterLog_succ k x).symm

private lemma tendsto_iterLog_div_log_zero {h : ℕ} (hh : 2 ≤ h) :
    Tendsto (fun d : ℕ ↦ iterLog h (d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
  have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ))
      atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp hlogd
  have hiter_le : ∀ k : ℕ, ∀ᶠ x : ℝ in atTop, iterLog (k + 2) x ≤ Real.log (Real.log x) := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun _ ↦ le_rfl
    | succ k ih =>
      filter_upwards [ih, (tendsto_iterLog_atTop (k + 2)).eventually (eventually_gt_atTop 0)]
        with x hx hpos
      have hlog_le : Real.log (iterLog (k + 2) x) ≤ iterLog (k + 2) x :=
        (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      rw [iterLog_succ]
      exact hlog_le.trans hx
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 2 := ⟨h - 2, by omega⟩
  refine squeeze_zero' ?_ ?_ hloglog
  · filter_upwards [(tendsto_iterLog_atTop (k + 2)).comp tendsto_natCast_atTop_atTop |>.eventually
      (eventually_ge_atTop 0), hlogd.eventually (eventually_gt_atTop 0)] with d h1 h2
    exact div_nonneg h1 h2.le
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (hiter_le k),
      hlogd.eventually (eventually_gt_atTop 0)] with d hle hpos
    exact div_le_div_of_nonneg_right hle hpos.le

/-- Strong form of Theorem 3.3 for `h ≥ 2`: without any additive constant,
$$\ell_{\mathcal H}(d) \le (1 + o_{q,h}(1)) \frac{\log d}{\log^{(h)} d}$$
for `ℋ = subgraphFreeClass (qAryTree q h)`. -/
theorem coopListColoringNum_subgraphFreeClass_qAryTree_upper_bound_of_two_le
    {q h : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h) :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum (subgraphFreeClass (qAryTree q h)) d : ℝ) ≤
        (1 + γ) * (Real.log (d : ℝ) / iterLog h (d : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, h = m + 2 := ⟨h - 2, by omega⟩
  induction m with
  | zero =>
    intro γ hγ
    let k : ℕ := 2 * q ^ 2
    have hk_pos : 1 ≤ k := by
      dsimp only [k]; have := Nat.pow_pos (show 0 < q by omega) (n := 2); omega
    let ℋ := subgraphFreeClass (qAryTree q 2)
    let 𝒜 := maxDegreeLeClass k
    let ℬ := subgraphFreeClass (qAryTree q 1)
    have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglogd : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlogd
    have hA_bound : ∀ d : ℕ, (coopListColoringNum 𝒜 d : ℝ) ≤ (2 * k : ℕ) := fun d ↦ by
      have h1 := coopListColoringNum_maxDegreeLeClass_le k d
      have h2 : max 1 (2 * k) = 2 * k := Nat.max_eq_right (by omega)
      exact_mod_cast h2 ▸ h1
    have hB_bound : ∀ d : ℕ, coopListColoringNum ℬ d ≤ 2 * q - 2 :=
      coopListColoringNum_subgraphFreeClass_qAryTree_one_le hq
    have hA_o : Tendsto (fun d : ℕ ↦ (coopListColoringNum 𝒜 d : ℝ) / Real.log (d : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := ((2 * k : ℕ) : ℝ)).div_atTop hlogd)
      · filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
        exact div_nonneg (Nat.cast_nonneg _) hd.le
      · filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
        exact div_le_div_of_nonneg_right (hA_bound d) hd.le
    have hBt_o : Tendsto (fun d : ℕ ↦ ((coopListColoringNum ℬ d * k : ℕ) : ℝ) / Real.log (d : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        (tendsto_const_nhds (x := (((2 * q - 2) * k : ℕ) : ℝ)).div_atTop hlogd)
      · filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
        exact div_nonneg (Nat.cast_nonneg _) hd.le
      · filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
        refine div_le_div_of_nonneg_right ?_ hd.le
        exact_mod_cast Nat.mul_le_mul_right k (hB_bound d)
    let γ₁ : ℝ := γ / 4
    have hγ₁ : 0 < γ₁ := by positivity
    have hpart := coopListColoringNum_partition_lemma (isGraphClass_maxDegreeLeClass k)
      (isGraphClass_subgraphFreeClass (qAryTree q 1)) (fun _ ↦ k)
      (Eventually.of_forall fun _ ↦ hk_pos)
      (Eventually.of_forall fun d ↦ hasBoundedBipartition_subgraphFreeClass_qAryTree hq le_rfl d)
      hA_o hBt_o γ₁ hγ₁
    let C : ℝ := Real.log (((2 * q - 2) * k : ℕ) : ℝ)
    let δ : ℝ := γ / (4 * (1 + γ))
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := by
      dsimp only [δ]; rw [div_lt_one (by linarith)]; linarith
    have hdiv_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
        atTop atTop := by
      have h0 := tendsto_iterLog_div_log_zero (h := 2) le_rfl
      have hpos : ∀ᶠ d : ℕ in atTop, 0 < Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := by
        filter_upwards [hlogd.eventually (eventually_gt_atTop 0),
          hloglogd.eventually (eventually_gt_atTop 0)] with d h1 h2
        exact div_pos h2 h1
      have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)
      exact hinv.congr fun d ↦ inv_div (Real.log (Real.log (d : ℝ))) (Real.log (d : ℝ))
    filter_upwards [hpart, hlogd.eventually (eventually_gt_atTop 1),
      hloglogd.eventually (eventually_gt_atTop (max 0 (C / δ))),
      hdiv_atTop.eventually (eventually_ge_atTop (((2 * k : ℕ) : ℝ) / (γ / 2)))]
      with d hd hlogd1 hloglogd hdiv
    have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlogd1
    have hloglogd_pos : 0 < Real.log (Real.log (d : ℝ)) := lt_of_le_of_lt (le_max_left _ _) hloglogd
    have hC_le : C ≤ δ * Real.log (Real.log (d : ℝ)) := by
      have h1 : C / δ < Real.log (Real.log (d : ℝ)) := lt_of_le_of_lt (le_max_right _ _) hloglogd
      linarith [(div_lt_iff₀ hδ0).mp h1]
    have hbt_pos : (0 : ℝ) < ((coopListColoringNum ℬ d * k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (one_le_coopListColoringNum ℬ d) hk_pos)
    have hlog_bt_le : Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ) ≤ C :=
      Real.log_le_log hbt_pos (by exact_mod_cast Nat.mul_le_mul_right k (hB_bound d))
    have hdenom_ge : (1 - δ) * Real.log (Real.log (d : ℝ)) ≤
        Real.log (Real.log (d : ℝ)) - Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ) := by
      linarith
    have hdenom_pos : 0 < (1 - δ) * Real.log (Real.log (d : ℝ)) :=
      mul_pos (sub_pos.mpr hδ1) hloglogd_pos
    have hfrac_le : Real.log (d : ℝ) /
        (Real.log (Real.log (d : ℝ)) - Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ)) ≤
        (1 / (1 - δ)) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
      have h1 := div_le_div_of_nonneg_left hlogd_pos.le hdenom_pos hdenom_ge
      rwa [show Real.log (d : ℝ) / ((1 - δ) * Real.log (Real.log (d : ℝ))) =
        (1 / (1 - δ)) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) by
        field_simp [(sub_pos.mpr hδ1).ne', hloglogd_pos.ne']] at h1
    have hcoeff : (1 + γ₁) * (1 / (1 - δ)) ≤ 1 + γ / 2 := by
      rw [mul_one_div, div_le_iff₀ (sub_pos.mpr hδ1)]
      have hδmul : δ * (1 + γ / 2) ≤ γ / 4 := by
        have h1 : δ * (1 + γ) = γ / 4 := by
          dsimp only [δ]; field_simp [(show (0 : ℝ) < 1 + γ by linarith).ne']
        nlinarith
      dsimp only [γ₁]; nlinarith
    have hA_le : (coopListColoringNum 𝒜 d : ℝ) ≤
        (γ / 2) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ γ / 2)
      rw [show γ / 2 * (((2 * k : ℕ) : ℝ) / (γ / 2)) = ((2 * k : ℕ) : ℝ) by
        field_simp [(half_pos hγ).ne']] at h1
      exact (hA_bound d).trans h1
    have hterm1 : (1 + γ₁) * (Real.log (d : ℝ) /
        (Real.log (Real.log (d : ℝ)) - Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ))) ≤
        (1 + γ / 2) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
      calc (1 + γ₁) * _ ≤ (1 + γ₁) * ((1 / (1 - δ)) *
            (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hfrac_le (by positivity)
        _ = ((1 + γ₁) * (1 / (1 - δ))) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
            ring
        _ ≤ (1 + γ / 2) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoeff (div_nonneg hlogd_pos.le hloglogd_pos.le)
    simp only [Nat.zero_add, iterLog_two]
    linarith
  | succ m ih =>
    intro γ hγ
    let h' : ℕ := m + 3
    let k : ℕ := 2 * q ^ h'
    have hk_pos : 1 ≤ k := by
      dsimp only [k]; have := Nat.pow_pos (show 0 < q by omega) (n := h'); omega
    let ℋ := subgraphFreeClass (qAryTree q h')
    let 𝒜 := maxDegreeLeClass k
    let ℬ := subgraphFreeClass (qAryTree q (m + 2))
    have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hiter_prev : Tendsto (fun d : ℕ ↦ iterLog (m + 2) (d : ℝ)) atTop atTop :=
      (tendsto_iterLog_atTop (m + 2)).comp tendsto_natCast_atTop_atTop
    have hiter_cur : Tendsto (fun d : ℕ ↦ iterLog h' (d : ℝ)) atTop atTop :=
      (tendsto_iterLog_atTop h').comp tendsto_natCast_atTop_atTop
    have hA_bound : ∀ d : ℕ, (coopListColoringNum 𝒜 d : ℝ) ≤ (2 * k : ℕ) := fun d ↦ by
      have h1 := coopListColoringNum_maxDegreeLeClass_le k d
      have h2 : max 1 (2 * k) = 2 * k := Nat.max_eq_right (by omega)
      exact_mod_cast h2 ▸ h1
    have hA_o : Tendsto (fun d : ℕ ↦ (coopListColoringNum 𝒜 d : ℝ) / Real.log (d : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := ((2 * k : ℕ) : ℝ)).div_atTop hlogd)
      · filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
        exact div_nonneg (Nat.cast_nonneg _) hd.le
      · filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
        exact div_le_div_of_nonneg_right (hA_bound d) hd.le
    have hB_ev : ∀ᶠ d : ℕ in atTop,
        (coopListColoringNum ℬ d : ℝ) ≤ 2 * (Real.log (d : ℝ) / iterLog (m + 2) (d : ℝ)) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using ih (by omega) 1 zero_lt_one
    have hBt_o : Tendsto (fun d : ℕ ↦ ((coopListColoringNum ℬ d * k : ℕ) : ℝ) / Real.log (d : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        (tendsto_const_nhds (x := (2 * (k : ℝ))).div_atTop hiter_prev)
      · filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
        exact div_nonneg (Nat.cast_nonneg _) hd.le
      · filter_upwards [hB_ev, hlogd.eventually (eventually_gt_atTop 0),
          hiter_prev.eventually (eventually_gt_atTop 0)] with d hBd hlogd_pos hprev_pos
        rw [Nat.cast_mul]
        calc (coopListColoringNum ℬ d : ℝ) * (k : ℝ) / Real.log (d : ℝ)
            ≤ 2 * (Real.log (d : ℝ) / iterLog (m + 2) (d : ℝ)) * (k : ℝ) / Real.log (d : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hlogd_pos.le
              exact mul_le_mul_of_nonneg_right hBd (Nat.cast_nonneg _)
          _ = 2 * (k : ℝ) / iterLog (m + 2) (d : ℝ) := by
              field_simp [hlogd_pos.ne', hprev_pos.ne']
    let γ₁ : ℝ := γ / 4
    have hγ₁ : 0 < γ₁ := by positivity
    have hpart := coopListColoringNum_partition_lemma (isGraphClass_maxDegreeLeClass k)
      (isGraphClass_subgraphFreeClass (qAryTree q (m + 2))) (fun _ ↦ k)
      (Eventually.of_forall fun _ ↦ hk_pos)
      (Eventually.of_forall fun d ↦
        hasBoundedBipartition_subgraphFreeClass_qAryTree hq (by omega : 2 ≤ h') d)
      hA_o hBt_o γ₁ hγ₁
    let C : ℝ := Real.log (2 * (k : ℝ))
    let δ : ℝ := γ / (4 * (1 + γ))
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := by
      dsimp only [δ]; rw [div_lt_one (by linarith)]; linarith
    have hdiv_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / iterLog h' (d : ℝ)) atTop atTop := by
      have h0 := tendsto_iterLog_div_log_zero (h := h') (by omega)
      have hpos : ∀ᶠ d : ℕ in atTop, 0 < iterLog h' (d : ℝ) / Real.log (d : ℝ) := by
        filter_upwards [hlogd.eventually (eventually_gt_atTop 0),
          hiter_cur.eventually (eventually_gt_atTop 0)] with d h1 h2
        exact div_pos h2 h1
      have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)
      exact hinv.congr fun d ↦ inv_div (iterLog h' (d : ℝ)) (Real.log (d : ℝ))
    filter_upwards [hpart, hB_ev, hlogd.eventually (eventually_gt_atTop 1),
      hiter_prev.eventually (eventually_gt_atTop 0),
      hiter_cur.eventually (eventually_gt_atTop (max 0 (C / δ))),
      hdiv_atTop.eventually (eventually_ge_atTop (((2 * k : ℕ) : ℝ) / (γ / 2)))]
      with d hd hBd hlogd1 hprev_pos hcur hdiv
    have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlogd1
    have hcur_pos : 0 < iterLog h' (d : ℝ) := lt_of_le_of_lt (le_max_left _ _) hcur
    have hC_le : C ≤ δ * iterLog h' (d : ℝ) := by
      have h1 : C / δ < iterLog h' (d : ℝ) := lt_of_le_of_lt (le_max_right _ _) hcur
      linarith [(div_lt_iff₀ hδ0).mp h1]
    have hbt_pos : (0 : ℝ) < ((coopListColoringNum ℬ d * k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (one_le_coopListColoringNum ℬ d) hk_pos)
    have hbt_le : ((coopListColoringNum ℬ d * k : ℕ) : ℝ) ≤
        (2 * (k : ℝ)) * (Real.log (d : ℝ) / iterLog (m + 2) (d : ℝ)) := by
      rw [Nat.cast_mul]
      calc (coopListColoringNum ℬ d : ℝ) * (k : ℝ)
          ≤ (2 * (Real.log (d : ℝ) / iterLog (m + 2) (d : ℝ))) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hBd (Nat.cast_nonneg _)
        _ = (2 * (k : ℝ)) * (Real.log (d : ℝ) / iterLog (m + 2) (d : ℝ)) := by ring
    have hlog_bt_le : Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ) ≤
        C + Real.log (Real.log (d : ℝ)) - iterLog h' (d : ℝ) := by
      have h1 := Real.log_le_log hbt_pos hbt_le
      rw [Real.log_mul (by positivity) (div_pos hlogd_pos hprev_pos).ne',
        Real.log_div hlogd_pos.ne' hprev_pos.ne'] at h1
      have hstep : Real.log (iterLog (m + 2) (d : ℝ)) = iterLog h' (d : ℝ) :=
        (iterLog_succ (m + 2) (d : ℝ)).symm
      rw [hstep] at h1
      dsimp only [C]; linarith
    have hdenom_ge : (1 - δ) * iterLog h' (d : ℝ) ≤
        Real.log (Real.log (d : ℝ)) - Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ) := by
      linarith
    have hdenom_pos : 0 < (1 - δ) * iterLog h' (d : ℝ) :=
      mul_pos (sub_pos.mpr hδ1) hcur_pos
    have hfrac_le : Real.log (d : ℝ) /
        (Real.log (Real.log (d : ℝ)) - Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ)) ≤
        (1 / (1 - δ)) * (Real.log (d : ℝ) / iterLog h' (d : ℝ)) := by
      have h1 := div_le_div_of_nonneg_left hlogd_pos.le hdenom_pos hdenom_ge
      rwa [show Real.log (d : ℝ) / ((1 - δ) * iterLog h' (d : ℝ)) =
        (1 / (1 - δ)) * (Real.log (d : ℝ) / iterLog h' (d : ℝ)) by
        field_simp [(sub_pos.mpr hδ1).ne', hcur_pos.ne']] at h1
    have hcoeff : (1 + γ₁) * (1 / (1 - δ)) ≤ 1 + γ / 2 := by
      rw [mul_one_div, div_le_iff₀ (sub_pos.mpr hδ1)]
      have hδmul : δ * (1 + γ / 2) ≤ γ / 4 := by
        have h1 : δ * (1 + γ) = γ / 4 := by
          dsimp only [δ]; field_simp [(show (0 : ℝ) < 1 + γ by linarith).ne']
        nlinarith
      dsimp only [γ₁]; nlinarith
    have hA_le : (coopListColoringNum 𝒜 d : ℝ) ≤
        (γ / 2) * (Real.log (d : ℝ) / iterLog h' (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ γ / 2)
      rw [show γ / 2 * (((2 * k : ℕ) : ℝ) / (γ / 2)) = ((2 * k : ℕ) : ℝ) by
        field_simp [(half_pos hγ).ne']] at h1
      exact (hA_bound d).trans h1
    have hterm1 : (1 + γ₁) * (Real.log (d : ℝ) /
        (Real.log (Real.log (d : ℝ)) - Real.log ((coopListColoringNum ℬ d * k : ℕ) : ℝ))) ≤
        (1 + γ / 2) * (Real.log (d : ℝ) / iterLog h' (d : ℝ)) := by
      calc (1 + γ₁) * _ ≤ (1 + γ₁) * ((1 / (1 - δ)) *
            (Real.log (d : ℝ) / iterLog h' (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac_le (by positivity)
        _ = ((1 + γ₁) * (1 / (1 - δ))) * (Real.log (d : ℝ) / iterLog h' (d : ℝ)) := by ring
        _ ≤ (1 + γ / 2) * (Real.log (d : ℝ) / iterLog h' (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff (div_nonneg hlogd_pos.le hcur_pos.le)
    exact hd.trans (by linarith)

/-- **Theorem 3.3 (`\label{thm:forbidden}`)**: let `q ≥ 2` and `h ≥ 1`. If `ℋ` is a family of
graphs with no $q$-ary tree of height $h$ as a subgraph, then
$$\ell_{\mathcal H}(d) \le (1 + o_{q,h}(1)) \frac{\log d}{\log^{(h)} d} + O_q(1)$$
(with explicit $O_q(1)$ constant `2 * q - 2`). -/
theorem coopListColoringNum_forbidden_qAryTree_upper_bound {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h)
    (ℋ : GraphClass) (hℋ : ℋ.Subset (subgraphFreeClass (qAryTree q h))) :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum ℋ d : ℝ) ≤
        (1 + γ) * (Real.log (d : ℝ) / iterLog h (d : ℝ)) + ((2 * q - 2 : ℕ) : ℝ) := by
  intro γ hγ
  by_cases hh1 : h = 1
  · subst hh1
    have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hd
    have hmono := coopListColoringNum_mono_class hℋ d
    have hle := hmono.trans (coopListColoringNum_subgraphFreeClass_qAryTree_one_le hq d)
    have hcast : (coopListColoringNum ℋ d : ℝ) ≤ ((2 * q - 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    rw [iterLog_one, div_self hd.ne']
    linarith
  · have hh2 : 2 ≤ h := by omega
    filter_upwards [coopListColoringNum_subgraphFreeClass_qAryTree_upper_bound_of_two_le hq hh2
      γ hγ] with d hd
    have hmono : (coopListColoringNum ℋ d : ℝ) ≤
        (coopListColoringNum (subgraphFreeClass (qAryTree q h)) d : ℝ) :=
      Nat.cast_le.mpr (coopListColoringNum_mono_class hℋ d)
    have hnonneg : (0 : ℝ) ≤ ((2 * q - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

end ForbiddenUpperBound

/-! ### 4. Star Forest Corollary via Theorem 3.3 (`q = h = 2`) -/

section StarForestCorollary

/-- No star forest contains the complete binary tree of height `2` (`qAryTree 2 2`) as a subgraph
(`CC.tex` line 277). -/
theorem starForestClass_subset_subgraphFreeClass_binaryTree_two :
    starForestClass.Subset (subgraphFreeClass (qAryTree 2 2)) := by
  intro V G hG
  rw [starForestClass_apply] at hG
  rw [subgraphFreeClass_apply]
  rintro ⟨f⟩
  let r : QAryTreeVertex 2 2 := qAryTreeRoot 2 2
  let c0 : QAryTreeVertex 2 2 := ⟨[0], by simp⟩
  let c1 : QAryTreeVertex 2 2 := ⟨[1], by simp⟩
  let g0 : QAryTreeVertex 2 2 := ⟨[0, 0], by simp⟩
  let g1 : QAryTreeVertex 2 2 := ⟨[1, 0], by simp⟩
  have hrc0 : G.Adj (f r) (f c0) := f.toHom.map_rel (Or.inr ⟨0, rfl⟩)
  have hrc1 : G.Adj (f r) (f c1) := f.toHom.map_rel (Or.inr ⟨1, rfl⟩)
  have hc0g0 : G.Adj (f c0) (f g0) := f.toHom.map_rel (Or.inr ⟨0, rfl⟩)
  have hc0g1 : G.Adj (f c0) (f g1) := f.toHom.map_rel (Or.inr ⟨1, rfl⟩)
  let comp := G.connectedComponentMk (f r)
  have hfr : f r ∈ comp.supp := rfl
  have hfc0 : f c0 ∈ comp.supp := ConnectedComponent.sound hrc0.symm.reachable
  have hfc1 : f c1 ∈ comp.supp := ConnectedComponent.sound hrc1.symm.reachable
  have hfg0 : f g0 ∈ comp.supp :=
    ConnectedComponent.sound (hrc0.reachable.trans hc0g0.reachable).symm
  have hfg1 : f g1 ∈ comp.supp :=
    ConnectedComponent.sound (hrc0.reachable.trans hc0g1.reachable).symm
  obtain ⟨ctr, hctr⟩ := (isStar_iff_exists_center_adj_iff).mp (hG comp)
  have h_adj_ctr : ∀ {u v : comp.supp}, (G.induce comp.supp).Adj u v → u = ctr ∨ v = ctr :=
    fun {u v} huv ↦ ((hctr u v).mp huv).2
  -- Either `f r` or `f c0` is the star center `ctr`.
  rcases h_adj_ctr (u := ⟨f r, hfr⟩) (v := ⟨f c0, hfc0⟩) hrc0 with hr_ctr | hc0_ctr
  · -- If `f r = ctr`, then `f c0 ≠ ctr`, so both `f g0` and `f g1` must equal `ctr`, contradiction.
    have hc0_ne : (⟨f c0, hfc0⟩ : comp.supp) ≠ ctr := by
      rw [← hr_ctr]; intro h; exact (by decide : c0 ≠ r) (f.injective (congrArg Subtype.val h))
    have hg0_ctr : (⟨f g0, hfg0⟩ : comp.supp) = ctr :=
      (h_adj_ctr (u := ⟨f c0, hfc0⟩) (v := ⟨f g0, hfg0⟩) hc0g0).resolve_left hc0_ne
    have hg1_ctr : (⟨f g1, hfg1⟩ : comp.supp) = ctr :=
      (h_adj_ctr (u := ⟨f c0, hfc0⟩) (v := ⟨f g1, hfg1⟩) hc0g1).resolve_left hc0_ne
    exact (by decide : g0 ≠ g1) (f.injective (congrArg Subtype.val (hg0_ctr.trans hg1_ctr.symm)))
  · -- If `f c0 = ctr`, then `f r ≠ ctr`, so `f c1 = ctr = f c0`, contradicting injectivity.
    have hr_ne : (⟨f r, hfr⟩ : comp.supp) ≠ ctr := by
      rw [← hc0_ctr]; intro h; exact (by decide : r ≠ c0) (f.injective (congrArg Subtype.val h))
    have hc1_ctr : (⟨f c1, hfc1⟩ : comp.supp) = ctr :=
      (h_adj_ctr (u := ⟨f r, hfr⟩) (v := ⟨f c1, hfc1⟩) hrc1).resolve_left hr_ne
    exact (by decide : c1 ≠ c0) (f.injective (congrArg Subtype.val (hc1_ctr.trans hc0_ctr.symm)))

/-- **Star forest cooperative list coloring upper bound via Theorem 3.3** (`CC.tex` line 277):
$$\ell_{\mathcal S}(d) \le (1 + o(1)) \frac{\log d}{\log \log d}.$$ -/
theorem coopListColoringNum_starForestClass_upper_bound_via_forbidden :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum starForestClass d : ℝ) ≤
        (1 + γ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  intro γ hγ
  filter_upwards [coopListColoringNum_subgraphFreeClass_qAryTree_upper_bound_of_two_le
    (q := 2) (h := 2) le_rfl le_rfl γ hγ] with d hd
  simp only [iterLog_two] at hd
  have hmono :=
    coopListColoringNum_mono_class starForestClass_subset_subgraphFreeClass_binaryTree_two d
  exact (Nat.cast_le.mpr hmono).trans hd

end StarForestCorollary

end Papers.arxiv_2204_10968
