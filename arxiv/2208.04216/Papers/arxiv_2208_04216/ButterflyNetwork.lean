module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04216.BasicGraph
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed Butterfly Network (`def:butterfly`)

This module formalizes **Definition `def:butterfly` (`main.tex:259-265`)** of Afshar and Goodrich
(`arXiv:2208.04216`) and establishes its structural properties: reachability, multitree property,
maximum degree `4`, exact height `h`, root/leaf ancestor-descendant counts, and recursive
decomposition.

## Main definitions

- `ButterflyVertex`: vertex type `Fin (h + 1) × (Fin h → Bool)`.
- `butterflyDigraph`: directed depth-`h` butterfly network `F^h`.
- `IsButterflyNetwork`: isomorphism predicate for a depth-`h` butterfly network on `V`.

## Main results

- `butterflyDigraph_reach_iff`: exact reachability characterization in `F^h`.
- `butterflyDigraph_isMultitree`, `butterflyDigraph_maxDegreeLe_four`, `butterflyDigraph_hasHeight`.
- `butterflyDigraph_card_ancestors_roots`, `butterflyDigraph_card_descendants_leaves`.
- `butterflyDigraph_recursive_decomp`: recursive decomposition of `F^{h+1}` (`main.tex:260-264`).
-/

public section

namespace Papers.arxiv_2208_04216

/-! ## Section 4.2: Directed Butterfly Network (`def:butterfly`) and Learning Theorem -/

section ButterflyNetwork

/-- Vertex type of the depth-`h` butterfly network `F^h`: pairs `(level, bit-string)` in
`Fin (h + 1) × (Fin h → Bool)`, matching `PaperLib.Combinatorics.SimpleGraph.ButterflyGraph`. -/
abbrev ButterflyVertex (h : ℕ) := Fin (h + 1) × (Fin h → Bool)

/-- Directed depth-`h` **butterfly network** `F^h` (**Definition `def:butterfly`,
`main.tex:259-265`**): edges go from level `j < h` to level `j + 1`, either preserving the bit
string or flipping bit `j`. -/
@[expose] def butterflyDigraph (h : ℕ) : Digraph (ButterflyVertex h) where
  Adj u v :=
    ∃ hj : u.1.1 < h, v.1.1 = u.1.1 + 1 ∧
      (v.2 = u.2 ∨ v.2 = Function.update u.2 ⟨u.1.1, hj⟩ (!u.2 ⟨u.1.1, hj⟩))

/-- Coordinate characterization of directed adjacency in `butterflyDigraph h`. -/
theorem butterflyDigraph_adj_iff {h : ℕ} {u v : ButterflyVertex h} :
    (butterflyDigraph h).Adj u v ↔
      v.1.1 = u.1.1 + 1 ∧ ∀ i : Fin h, i.1 ≠ u.1.1 → v.2 i = u.2 i := by
  constructor
  · rintro ⟨hj, hlev, h | h⟩
    · exact ⟨hlev, fun _ _ => congrFun h _⟩
    · refine ⟨hlev, fun i hi => ?_⟩
      rw [h]
      exact Function.update_of_ne (fun hEq => hi (congrArg Fin.val hEq)) _ _
  · rintro ⟨hlev, hbits⟩
    have hj : u.1.1 < h := by omega
    refine ⟨hj, hlev, ?_⟩
    by_cases hbit : v.2 ⟨u.1.1, hj⟩ = u.2 ⟨u.1.1, hj⟩
    · left
      funext i
      by_cases hi : i.1 = u.1.1
      · have hEq : i = ⟨u.1.1, hj⟩ := Fin.ext hi
        exact hEq ▸ hbit
      · exact hbits i hi
    · right
      funext i
      by_cases hi : i.1 = u.1.1
      · have hEq : i = ⟨u.1.1, hj⟩ := Fin.ext hi
        subst hEq
        rw [Function.update_self]
        cases hu : u.2 ⟨u.1.1, hj⟩ <;> cases hv : v.2 ⟨u.1.1, hj⟩ <;> simp_all
      · rw [Function.update_of_ne (fun hEq => hi (congrArg Fin.val hEq))]
        exact hbits i hi

/-- Cardinality of `ButterflyVertex h` is `(h + 1) * 2 ^ h` (`main.tex:611`). -/
theorem card_butterflyVertex (h : ℕ) :
    Fintype.card (ButterflyVertex h) = (h + 1) * 2 ^ h := by
  simp [ButterflyVertex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Exact reachability characterization in `butterflyDigraph h`: `u` reaches `v` iff `u.1 ≤ v.1`
and their bit strings agree outside `[u.1, v.1)`. -/
theorem butterflyDigraph_reach_iff {h : ℕ} {u v : ButterflyVertex h} :
    Relation.ReflTransGen (butterflyDigraph h).Adj u v ↔
      u.1.1 ≤ v.1.1 ∧ ∀ i : Fin h, (i.1 < u.1.1 ∨ v.1.1 ≤ i.1) → u.2 i = v.2 i := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨le_refl _, fun _ _ => rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hlev, hbits⟩ := butterflyDigraph_adj_iff.mp hbc
      refine ⟨by omega, fun i hi => ?_⟩
      have h1 : u.2 i = b.2 i := ih.2 i (by rcases hi with h1 | h2 <;> omega)
      have h2 : c.2 i = b.2 i := hbits i (by rcases hi with h1 | h2 <;> omega)
      exact h1.trans h2.symm
  · rintro ⟨hle, hbits⟩
    suffices ∀ (k : ℕ) (u v : ButterflyVertex h),
        v.1.1 = u.1.1 + k → (∀ i : Fin h, (i.1 < u.1.1 ∨ v.1.1 ≤ i.1) → u.2 i = v.2 i) →
        Relation.ReflTransGen (butterflyDigraph h).Adj u v by
      exact this (v.1.1 - u.1.1) u v (by omega) hbits
    intro k
    induction k with
    | zero =>
      intro a b hlev hb
      have hEq : a = b := by
        refine Prod.ext (Fin.ext (by omega)) (funext fun i => ?_)
        exact hb i (by omega)
      exact hEq ▸ .refl
    | succ k ih =>
      intro a b hlev hb
      have haj : a.1.1 < h := by omega
      let w : ButterflyVertex h :=
        (⟨a.1.1 + 1, by omega⟩, Function.update a.2 ⟨a.1.1, haj⟩ (b.2 ⟨a.1.1, haj⟩))
      have haw : (butterflyDigraph h).Adj a w := by
        rw [butterflyDigraph_adj_iff]
        refine ⟨rfl, fun i hi => Function.update_of_ne (fun hEq => hi (congrArg Fin.val hEq)) _ _⟩
      have hwb : Relation.ReflTransGen (butterflyDigraph h).Adj w b := by
        refine ih w b (by simp [w]; omega) fun i hi => ?_
        by_cases hia : i.1 = a.1.1
        · have hEq : i = ⟨a.1.1, haj⟩ := Fin.ext hia
          subst hEq
          simp [w]
        · have hne : i ≠ ⟨a.1.1, haj⟩ := fun hEq => hia (congrArg Fin.val hEq)
          simp only [w, Function.update_of_ne hne]
          exact hb i (by simp only [w] at hi; omega)
      exact .head haw hwb

/-- `butterflyDigraph h` is a DAG. -/
theorem butterflyDigraph_isDAG (h : ℕ) : IsDAG (butterflyDigraph h) := by
  have hlt : ∀ {u v : ButterflyVertex h}, Relation.TransGen (butterflyDigraph h).Adj u v →
      u.1.1 < v.1.1 := by
    intro u v huv
    induction huv with
    | single hab => have := (butterflyDigraph_adj_iff.mp hab).1; omega
    | tail _ hbc ih => have := (butterflyDigraph_adj_iff.mp hbc).1; omega
  exact ⟨fun v hv => lt_irrefl _ (hlt hv)⟩

/-- `butterflyDigraph h` is a multitree (at most one directed path between any two vertices). -/
theorem butterflyDigraph_isMultitree (h : ℕ) : IsMultitree (butterflyDigraph h) := by
  refine ⟨butterflyDigraph_isDAG h, ?_⟩
  have huniq : ∀ (p q : List (ButterflyVertex h)) (u v : ButterflyVertex h),
      (butterflyDigraph h).IsDipath u v p → (butterflyDigraph h).IsDipath u v q → p = q := by
    intro p
    induction p with
    | nil => intro _ _ _ hp _; simp [Digraph.IsDipath] at hp
    | cons a as ih =>
      intro q u v hp hq
      cases q with
      | nil => simp [Digraph.IsDipath] at hq
      | cons b bs =>
        rcases Option.some.inj hp.2.1 with rfl
        rcases Option.some.inj hq.2.1 with rfl
        cases as with
        | nil =>
          rcases Option.some.inj hp.2.2.1 with rfl
          cases bs with
          | nil => rfl
          | cons c cs =>
            exfalso
            have huc : (butterflyDigraph h).Adj b c := (List.isChain_cons_cons.mp hq.2.2.2).1
            have hcv : Relation.ReflTransGen (butterflyDigraph h).Adj c b :=
              reflTransGen_of_isDipath ⟨(List.nodup_cons.mp hq.1).2, rfl,
                by simpa using hq.2.2.1, (List.isChain_cons_cons.mp hq.2.2.2).2⟩
            exact (butterflyDigraph_isDAG h).irrefl b (.head' huc hcv)
        | cons x xs =>
          cases bs with
          | nil =>
            exfalso
            rcases Option.some.inj hq.2.2.1 with rfl
            have hux : (butterflyDigraph h).Adj b x := (List.isChain_cons_cons.mp hp.2.2.2).1
            have hxv : Relation.ReflTransGen (butterflyDigraph h).Adj x b :=
              reflTransGen_of_isDipath ⟨(List.nodup_cons.mp hp.1).2, rfl,
                by simpa using hp.2.2.1, (List.isChain_cons_cons.mp hp.2.2.2).2⟩
            exact (butterflyDigraph_isDAG h).irrefl b (.head' hux hxv)
          | cons y ys =>
            have hux := butterflyDigraph_adj_iff.mp (List.isChain_cons_cons.mp hp.2.2.2).1
            have huy := butterflyDigraph_adj_iff.mp (List.isChain_cons_cons.mp hq.2.2.2).1
            have hp_tail : (butterflyDigraph h).IsDipath x v (x :: xs) :=
              ⟨(List.nodup_cons.mp hp.1).2, rfl, by simpa using hp.2.2.1,
                (List.isChain_cons_cons.mp hp.2.2.2).2⟩
            have hq_tail : (butterflyDigraph h).IsDipath y v (y :: ys) :=
              ⟨(List.nodup_cons.mp hq.1).2, rfl, by simpa using hq.2.2.1,
                (List.isChain_cons_cons.mp hq.2.2.2).2⟩
            have hxv := butterflyDigraph_reach_iff.mp (reflTransGen_of_isDipath hp_tail)
            have hyv := butterflyDigraph_reach_iff.mp (reflTransGen_of_isDipath hq_tail)
            have hxy : x = y := by
              refine Prod.ext (Fin.ext (by omega)) (funext fun i => ?_)
              by_cases hi : i.1 = b.1.1
              · have h1 := hxv.2 i (Or.inl (by omega))
                have h2 := hyv.2 i (Or.inl (by omega))
                exact h1.trans h2.symm
              · exact (hux.2 i hi).trans (huy.2 i hi).symm
            subst hxy
            exact congrArg (b :: ·) (ih (x :: ys) x v hp_tail hq_tail)
  exact fun u v p q hp hq => huniq p q u v hp hq

/-- Every vertex in `butterflyDigraph h` has total degree at most `4` (`inDegree ≤ 2`,
`outDegree ≤ 2`). -/
theorem butterflyDigraph_maxDegreeLe_four (h : ℕ) :
    MaxDegreeLe (butterflyDigraph h) 4 := by
  intro v
  classical
  have hin : inDegree (butterflyDigraph h) v ≤ 2 := by
    by_cases hv0 : v.1.1 = 0
    · have : parents (butterflyDigraph h) v = ∅ := by
        ext u
        simp only [mem_parents, butterflyDigraph_adj_iff, Finset.notMem_empty, iff_false]
        omega
      rw [inDegree_eq_card_parents, this, Finset.card_empty]
      exact Nat.zero_le 2
    · have hlt : v.1.1 - 1 < h := by omega
      let f : parents (butterflyDigraph h) v → Bool := fun u => u.1.2 ⟨v.1.1 - 1, hlt⟩
      have hf : Function.Injective f := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
        obtain ⟨hla, hba⟩ := butterflyDigraph_adj_iff.mp (mem_parents.mp ha)
        obtain ⟨hlb, hbb⟩ := butterflyDigraph_adj_iff.mp (mem_parents.mp hb)
        refine Subtype.ext (Prod.ext (Fin.ext (by dsimp only at hla hlb ⊢; omega))
          (funext fun i => ?_))
        by_cases hi : i.1 = v.1.1 - 1
        · exact (show i = ⟨v.1.1 - 1, hlt⟩ from Fin.ext hi) ▸ hEq
        · exact (hba i (by omega)).symm.trans (hbb i (by omega))
      calc inDegree (butterflyDigraph h) v
          = Fintype.card (parents (butterflyDigraph h) v) := (Fintype.card_coe _).symm
        _ ≤ Fintype.card Bool := Fintype.card_le_of_injective f hf
        _ = 2 := by simp
  have hout : outDegree (butterflyDigraph h) v ≤ 2 := by
    by_cases hvh : v.1.1 < h
    · let f : children (butterflyDigraph h) v → Bool := fun w => w.1.2 ⟨v.1.1, hvh⟩
      have hf : Function.Injective f := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
        obtain ⟨hla, hba⟩ := butterflyDigraph_adj_iff.mp (mem_children.mp ha)
        obtain ⟨hlb, hbb⟩ := butterflyDigraph_adj_iff.mp (mem_children.mp hb)
        refine Subtype.ext (Prod.ext (Fin.ext (by dsimp only at hla hlb ⊢; omega))
          (funext fun i => ?_))
        by_cases hi : i.1 = v.1.1
        · exact (show i = ⟨v.1.1, hvh⟩ from Fin.ext hi) ▸ hEq
        · exact (hba i hi).trans (hbb i hi).symm
      calc outDegree (butterflyDigraph h) v
          = Fintype.card (children (butterflyDigraph h) v) := (Fintype.card_coe _).symm
        _ ≤ Fintype.card Bool := Fintype.card_le_of_injective f hf
        _ = 2 := by simp
    · have : children (butterflyDigraph h) v = ∅ := by
        ext w
        simp only [mem_children, butterflyDigraph_adj_iff, Finset.notMem_empty, iff_false]
        omega
      rw [outDegree_eq_card_children, this, Finset.card_empty]
      exact Nat.zero_le 2
  omega

/-- Every dipath in `butterflyDigraph h` has edge-length at most `h` (`HeightLe`). -/
theorem butterflyDigraph_heightLe (h : ℕ) : HeightLe (butterflyDigraph h) h := by
  have hlen : ∀ (p : List (ButterflyVertex h)) (u v : ButterflyVertex h),
      (butterflyDigraph h).IsDipath u v p → p.length = v.1.1 - u.1.1 + 1 := by
    intro p
    induction p with
    | nil => intro _ _ hp; simp [Digraph.IsDipath] at hp
    | cons a as ih =>
      intro u v hp
      rcases Option.some.inj hp.2.1 with rfl
      cases as with
      | nil =>
        rcases Option.some.inj hp.2.2.1 with rfl
        simp
      | cons b bs =>
        have hab := butterflyDigraph_adj_iff.mp (List.isChain_cons_cons.mp hp.2.2.2).1
        have hp' : (butterflyDigraph h).IsDipath b v (b :: bs) :=
          ⟨(List.nodup_cons.mp hp.1).2, rfl, by simpa using hp.2.2.1,
            (List.isChain_cons_cons.mp hp.2.2.2).2⟩
        have hrec := ih b v hp'
        have hbv := (butterflyDigraph_reach_iff.mp (reflTransGen_of_isDipath hp')).1
        simp only [List.length_cons] at hrec ⊢
        omega
  intro u v p hp
  have h1 := hlen p u v hp
  have hvu : v.1.1 ≤ h := Nat.lt_succ_iff.mp v.1.2
  omega

/-- `butterflyDigraph h` has exact height `h`. -/
theorem butterflyDigraph_hasHeight (h : ℕ) : HasHeight (butterflyDigraph h) h := by
  refine ⟨butterflyDigraph_heightLe h, (0, fun _ => false), (Fin.last h, fun _ => false), ?_⟩
  have hreach : Relation.ReflTransGen (butterflyDigraph h).Adj
      (0, fun _ => false) (Fin.last h, fun _ => false) :=
    butterflyDigraph_reach_iff.mpr ⟨by simp, fun _ _ => rfl⟩
  obtain ⟨p, hp⟩ := (butterflyDigraph_isDAG h).reflTransGen_iff_exists_dipath.mp hreach
  have hlen : ∀ (q : List (ButterflyVertex h)) (u v : ButterflyVertex h),
      (butterflyDigraph h).IsDipath u v q → q.length = v.1.1 - u.1.1 + 1 := by
    intro q
    induction q with
    | nil => intro _ _ hq; simp [Digraph.IsDipath] at hq
    | cons a as ih =>
      intro u v hq
      rcases Option.some.inj hq.2.1 with rfl
      cases as with
      | nil =>
        rcases Option.some.inj hq.2.2.1 with rfl
        simp
      | cons b bs =>
        have hab := butterflyDigraph_adj_iff.mp (List.isChain_cons_cons.mp hq.2.2.2).1
        have hq' : (butterflyDigraph h).IsDipath b v (b :: bs) :=
          ⟨(List.nodup_cons.mp hq.1).2, rfl, by simpa using hq.2.2.1,
            (List.isChain_cons_cons.mp hq.2.2.2).2⟩
        have hrec := ih b v hq'
        have hbv := (butterflyDigraph_reach_iff.mp (reflTransGen_of_isDipath hq')).1
        simp only [List.length_cons] at hrec ⊢; omega
  exact ⟨p, hp, by simpa using hlen p _ _ hp⟩

/-- Roots of `butterflyDigraph h` are exactly level-`0` vertices. -/
theorem butterflyDigraph_isRoot_iff {h : ℕ} (v : ButterflyVertex h) :
    IsRoot (butterflyDigraph h) v ↔ v.1.1 = 0 := by
  constructor
  · intro hv
    by_contra hne
    have hlt : v.1.1 - 1 < h := by omega
    have hadj : (butterflyDigraph h).Adj (⟨v.1.1 - 1, by omega⟩, v.2) v :=
      butterflyDigraph_adj_iff.mpr ⟨by dsimp only; omega, fun _ _ => rfl⟩
    exact hv _ hadj
  · intro hv0 u huv
    have := (butterflyDigraph_adj_iff.mp huv).1
    omega

/-- Sinks (leaves) of `butterflyDigraph h` are exactly level-`h` vertices. -/
theorem butterflyDigraph_isLeaf_iff {h : ℕ} (v : ButterflyVertex h) :
    (∀ w : ButterflyVertex h, ¬(butterflyDigraph h).Adj v w) ↔ v.1.1 = h := by
  constructor
  · intro hv
    by_contra hne
    have hlt : v.1.1 < h := by omega
    have hadj : (butterflyDigraph h).Adj v (⟨v.1.1 + 1, by omega⟩, v.2) :=
      butterflyDigraph_adj_iff.mpr ⟨rfl, fun _ _ => rfl⟩
    exact hv _ hadj
  · intro hvh w hvw
    have := (butterflyDigraph_adj_iff.mp hvw).1
    omega

/-- Number of roots of `butterflyDigraph h` is `2 ^ h`. -/
theorem butterflyDigraph_card_roots (h : ℕ) :
    (rootSet (butterflyDigraph h)).card = 2 ^ h := by
  classical
  have hbij : (rootSet (butterflyDigraph h)).card = Fintype.card (Fin h → Bool) := by
    refine Finset.card_bij (fun v _ => v.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hEq
      have ha0 := (butterflyDigraph_isRoot_iff a).mp (mem_rootSet.mp ha)
      have hb0 := (butterflyDigraph_isRoot_iff b).mp (mem_rootSet.mp hb)
      exact Prod.ext (Fin.ext (ha0.trans hb0.symm)) hEq
    · intro s _
      exact ⟨(0, s), mem_rootSet.mpr ((butterflyDigraph_isRoot_iff _).mpr rfl), rfl⟩
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Number of leaves (level-`h` vertices) of `butterflyDigraph h` is `2 ^ h`. -/
theorem butterflyDigraph_card_leaves (h : ℕ) :
    (Finset.univ.filter fun v : ButterflyVertex h => v.1.1 = h).card = 2 ^ h := by
  have hbij : (Finset.univ.filter fun v : ButterflyVertex h => v.1.1 = h).card =
      Fintype.card (Fin h → Bool) := by
    refine Finset.card_bij (fun v _ => v.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hEq
      have ha0 := (Finset.mem_filter.mp ha).2
      have hb0 := (Finset.mem_filter.mp hb).2
      exact Prod.ext (Fin.ext (ha0.trans hb0.symm)) hEq
    · intro s _
      exact ⟨(Fin.last h, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact root-ancestor count `|A(v) ∩ R| = 2 ^ v.1.1` for every vertex `v` of `butterflyDigraph h`
(`main.tex:641-642`). -/
theorem butterflyDigraph_card_ancestors_roots {h : ℕ} (v : ButterflyVertex h) :
    ((ancestors (butterflyDigraph h) v).filter fun u => u.1.1 = 0).card = 2 ^ v.1.1 := by
  classical
  have hbij : ((ancestors (butterflyDigraph h) v).filter fun u => u.1.1 = 0).card =
      Fintype.card (Fin v.1.1 → Bool) := by
    refine Finset.card_bij (fun u _ => fun i : Fin v.1.1 => u.2 ⟨i.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hEq
      obtain ⟨haA, ha0⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA, hb0⟩ := Finset.mem_filter.mp hb
      have hav := (butterflyDigraph_reach_iff.mp (mem_ancestors.mp haA)).2
      have hbv := (butterflyDigraph_reach_iff.mp (mem_ancestors.mp hbA)).2
      refine Prod.ext (Fin.ext (ha0.trans hb0.symm)) (funext fun i => ?_)
      by_cases hi : i.1 < v.1.1
      · exact congrFun hEq ⟨i.1, hi⟩
      · exact (hav i (Or.inr (by omega))).trans (hbv i (Or.inr (by omega))).symm
    · intro f _
      let s : Fin h → Bool := fun i => if hi : i.1 < v.1.1 then f ⟨i.1, hi⟩ else v.2 i
      refine ⟨(0, s), Finset.mem_filter.mpr ⟨mem_ancestors.mpr (butterflyDigraph_reach_iff.mpr
        ⟨Nat.zero_le _, fun i hi => ?_⟩), rfl⟩, ?_⟩
      · rcases hi with h1 | h2
        · simp at h1
        · simp [s, not_lt.mpr h2]
      · funext i
        simp [s, i.2]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact leaf-descendant count `|D(v) ∩ L| = 2 ^ (h - v.1.1)` for every vertex `v` of
`butterflyDigraph h` (`main.tex:649-650`). -/
theorem butterflyDigraph_card_descendants_leaves {h : ℕ} (v : ButterflyVertex h) :
    ((descendants (butterflyDigraph h) v).filter fun u => u.1.1 = h).card = 2 ^ (h - v.1.1) := by
  classical
  have hbij : ((descendants (butterflyDigraph h) v).filter fun u => u.1.1 = h).card =
      Fintype.card (Fin (h - v.1.1) → Bool) := by
    refine Finset.card_bij (fun u _ => fun i : Fin (h - v.1.1) => u.2 ⟨v.1.1 + i.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hEq
      obtain ⟨haD, hah⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbD, hbh⟩ := Finset.mem_filter.mp hb
      have hva := (butterflyDigraph_reach_iff.mp (mem_descendants.mp haD)).2
      have hvb := (butterflyDigraph_reach_iff.mp (mem_descendants.mp hbD)).2
      refine Prod.ext (Fin.ext (hah.trans hbh.symm)) (funext fun i => ?_)
      by_cases hi : i.1 < v.1.1
      · exact (hva i (Or.inl hi)).symm.trans (hvb i (Or.inl hi))
      · have hEq_i := congrFun hEq ⟨i.1 - v.1.1, by omega⟩
        have hidx : (⟨v.1.1 + (i.1 - v.1.1), by omega⟩ : Fin h) = i :=
          Fin.ext (by dsimp only; omega)
        simpa [hidx] using hEq_i
    · intro f _
      let s : Fin h → Bool := fun i =>
        if hi : i.1 < v.1.1 then v.2 i else f ⟨i.1 - v.1.1, by omega⟩
      refine ⟨(Fin.last h, s), Finset.mem_filter.mpr ⟨mem_descendants.mpr
        (butterflyDigraph_reach_iff.mpr ⟨by simp; omega, fun i hi => ?_⟩), rfl⟩, ?_⟩
      · rcases hi with h1 | h2
        · simp [s, h1]
        · simp at h2; omega
      · funext i
        have hnot : ¬v.1.1 + i.1 < v.1.1 := by omega
        simp [s, hnot]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Size bound on descendants of any root `r` in `butterflyDigraph h`: `|D(r)| ≤ 2 * 2 ^ h`. -/
theorem butterflyDigraph_card_descendants_root_le {h : ℕ} {r : ButterflyVertex h} (hr : r.1.1 = 0) :
    (descendants (butterflyDigraph h) r).card ≤ 2 * 2 ^ h := by
  classical
  have hpart : (descendants (butterflyDigraph h) r).card =
      ∑ j ∈ (Finset.univ : Finset (Fin (h + 1))),
        ((descendants (butterflyDigraph h) r).filter fun u => u.1 = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hlev : ∀ j : Fin (h + 1),
      ((descendants (butterflyDigraph h) r).filter fun u => u.1 = j).card = 2 ^ j.1 := by
    intro j
    have hbij : ((descendants (butterflyDigraph h) r).filter fun u => u.1 = j).card =
        Fintype.card (Fin j.1 → Bool) := by
      refine Finset.card_bij (fun u _ => fun i : Fin j.1 => u.2 ⟨i.1, by omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hEq
        obtain ⟨haD, haj⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbD, hbj⟩ := Finset.mem_filter.mp hb
        have hra := (butterflyDigraph_reach_iff.mp (mem_descendants.mp haD)).2
        have hrb := (butterflyDigraph_reach_iff.mp (mem_descendants.mp hbD)).2
        refine Prod.ext (haj.trans hbj.symm) (funext fun i => ?_)
        by_cases hi : i.1 < j.1
        · exact congrFun hEq ⟨i.1, hi⟩
        · exact (hra i (Or.inr (by rw [haj]; omega))).symm.trans
            (hrb i (Or.inr (by rw [hbj]; omega)))
      · intro f _
        let s : Fin h → Bool := fun i => if hi : i.1 < j.1 then f ⟨i.1, hi⟩ else r.2 i
        refine ⟨(j, s), Finset.mem_filter.mpr ⟨mem_descendants.mpr (butterflyDigraph_reach_iff.mpr
          ⟨by omega, fun i hi => ?_⟩), rfl⟩, ?_⟩
        · rcases hi with h1 | h2
          · omega
          · simp [s, not_lt.mpr h2]
        · funext i; simp [s, i.2]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hpart]
  simp_rw [hlev]
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin (h + 1))), 2 ^ j.1 =
      ∑ k ∈ Finset.range (h + 1), 2 ^ k := Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (h + 1)
  rw [hsum]
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), 2 ^ k < 2 * 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  exact (hgeom h).le

/-- Size bound on ancestors of any leaf `l` in `butterflyDigraph h`: `|A(l)| ≤ 2 * 2 ^ h`. -/
theorem butterflyDigraph_card_ancestors_leaf_le {h : ℕ} {l : ButterflyVertex h} (hl : l.1.1 = h) :
    (ancestors (butterflyDigraph h) l).card ≤ 2 * 2 ^ h := by
  classical
  let rev : ButterflyVertex h ≃ ButterflyVertex h :=
    { toFun := fun v => (Fin.rev v.1, fun i => v.2 (Fin.rev i))
      invFun := fun v => (Fin.rev v.1, fun i => v.2 (Fin.rev i))
      left_inv := fun v => Prod.ext (Fin.rev_rev v.1) (funext fun i => by simp)
      right_inv := fun v => Prod.ext (Fin.rev_rev v.1) (funext fun i => by simp) }
  have hrev_adj : ∀ u v : ButterflyVertex h,
      (butterflyDigraph h).Adj u v ↔ (butterflyDigraph h).Adj (rev v) (rev u) := by
    intro u v
    rw [butterflyDigraph_adj_iff, butterflyDigraph_adj_iff]
    have h1 : (rev u).1.1 = h - u.1.1 := by simp [rev, Fin.val_rev]
    have h2 : (rev v).1.1 = h - v.1.1 := by simp [rev, Fin.val_rev]
    constructor
    · rintro ⟨hlev, hbits⟩
      refine ⟨by omega, fun i hi => ?_⟩
      simp only [rev, Equiv.coe_fn_mk]
      exact (hbits (Fin.rev i) (by simp only [Fin.val_rev]; omega)).symm
    · rintro ⟨hlev, hbits⟩
      refine ⟨by omega, fun i hi => ?_⟩
      have h' := hbits (Fin.rev i) (by simp only [Fin.val_rev]; omega)
      simpa [rev] using h'.symm
  have hrev_reach : ∀ u v : ButterflyVertex h,
      Relation.ReflTransGen (butterflyDigraph h).Adj u v ↔
        Relation.ReflTransGen (butterflyDigraph h).Adj (rev v) (rev u) := by
    intro u v
    constructor
    · intro hr
      induction hr with
      | refl => exact .refl
      | tail _ hbc ih => exact .head ((hrev_adj _ _).mp hbc) ih
    · intro hr
      have haux : ∀ {a b : ButterflyVertex h},
          Relation.ReflTransGen (butterflyDigraph h).Adj a b →
          Relation.ReflTransGen (butterflyDigraph h).Adj (rev b) (rev a) := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | @tail b' c' _ hbc ih =>
          have h1 : (butterflyDigraph h).Adj (rev c') (rev b') := by
            rw [hrev_adj]
            simpa [rev] using hbc
          exact .head h1 ih
      simpa [rev] using haux hr
  have hcard_eq : (ancestors (butterflyDigraph h) l).card =
      (descendants (butterflyDigraph h) (rev l)).card := by
    refine Finset.card_bij (fun u _ => rev u)
      (fun u hu => mem_descendants.mpr ((hrev_reach u l).mp (mem_ancestors.mp hu)))
      (fun _ _ _ _ hEq => rev.injective hEq)
      (fun w hw => ⟨rev w, mem_ancestors.mpr ((hrev_reach (rev w) l).mpr
        (by simpa [rev] using mem_descendants.mp hw)),
        by simp [rev]⟩)
  rw [hcard_eq]
  exact butterflyDigraph_card_descendants_root_le (by simp [rev, Fin.val_rev, hl])

/-- **Recursive decomposition of `butterflyDigraph (h + 1)` (`def:butterfly`, `main.tex:260-264`)**:
for any `h`, `butterflyDigraph (h + 1)` decomposes into two disjoint induced copies `V_A, V_B` of
`butterflyDigraph h` (levels `0..h` with final bit `false` vs `true`) plus `2 ^ (h + 1)` level-
`(h + 1)` vertices `V_C`, with edges entering `V_C` connecting each pair of corresponding targets
`(t_i, t_{i+m})` to `(v_i, v_{i+m})`. -/
theorem butterflyDigraph_recursive_decomp (h : ℕ) :
    let V_A : Finset (ButterflyVertex (h + 1)) :=
      Finset.univ.filter fun u => u.1.1 ≤ h ∧ u.2 (Fin.last h) = false
    let V_B : Finset (ButterflyVertex (h + 1)) :=
      Finset.univ.filter fun u => u.1.1 ≤ h ∧ u.2 (Fin.last h) = true
    let V_C : Finset (ButterflyVertex (h + 1)) :=
      Finset.univ.filter fun u => u.1.1 = h + 1
    V_A ∪ V_B ∪ V_C = Finset.univ ∧
    Disjoint V_A V_B ∧ Disjoint (V_A ∪ V_B) V_C ∧
    V_C.card = 2 ^ (h + 1) ∧
    (∃ eA : ButterflyVertex h ≃ V_A, ∀ x y,
      (butterflyDigraph h).Adj x y ↔
        (inducedDigraph (butterflyDigraph (h + 1)) V_A).Adj (eA x) (eA y)) ∧
    (∃ eB : ButterflyVertex h ≃ V_B, ∀ x y,
      (butterflyDigraph h).Adj x y ↔
        (inducedDigraph (butterflyDigraph (h + 1)) V_B).Adj (eB x) (eB y)) ∧
    (∀ (s : Fin h → Bool) (b₁ b₂ : Bool),
      (butterflyDigraph (h + 1)).Adj
        (⟨h, by omega⟩, Fin.snoc s b₁) (Fin.last (h + 1), Fin.snoc s b₂)) := by
  classical
  intro V_A V_B V_C
  have hpart : V_A ∪ V_B ∪ V_C = Finset.univ := by
    ext u
    simp only [V_A, V_B, V_C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases hle : u.1.1 ≤ h
    · cases hb : u.2 (Fin.last h)
      · exact Or.inl (Or.inl ⟨hle, rfl⟩)
      · exact Or.inl (Or.inr ⟨hle, rfl⟩)
    · exact Or.inr (by omega)
  have hdisjAB : Disjoint V_A V_B := by
    rw [Finset.disjoint_left]
    intro u hA hB
    have h1 := (Finset.mem_filter.mp hA).2.2
    have h2 := (Finset.mem_filter.mp hB).2.2
    rw [h1] at h2; cases h2
  have hdisjC : Disjoint (V_A ∪ V_B) V_C := by
    rw [Finset.disjoint_left]
    intro u hAB hC
    have hc := (Finset.mem_filter.mp hC).2
    rcases Finset.mem_union.mp hAB with hA | hB
    · have := (Finset.mem_filter.mp hA).2.1; omega
    · have := (Finset.mem_filter.mp hB).2.1; omega
  have hcardC : V_C.card = 2 ^ (h + 1) := butterflyDigraph_card_leaves (h + 1)
  have hiso : ∀ b : Bool,
      ∃ e : ButterflyVertex h ≃ (Finset.univ.filter fun u : ButterflyVertex (h + 1) =>
          u.1.1 ≤ h ∧ u.2 (Fin.last h) = b),
        ∀ x y, (butterflyDigraph h).Adj x y ↔
          (inducedDigraph (butterflyDigraph (h + 1)) _).Adj (e x) (e y) := by
    intro b
    let S := Finset.univ.filter fun u : ButterflyVertex (h + 1) => u.1.1 ≤ h ∧ u.2 (Fin.last h) = b
    let e : ButterflyVertex h ≃ S :=
      { toFun := fun x => ⟨(x.1.castSucc, Fin.snoc x.2 b),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Nat.le_of_lt_succ x.1.2]⟩⟩
        invFun := fun u => (⟨u.1.1.1, Nat.lt_succ_of_le (Finset.mem_filter.mp u.2).2.1⟩,
          fun i => u.1.2 i.castSucc)
        left_inv := fun x => Prod.ext (Fin.ext rfl) (funext fun i => by simp)
        right_inv := fun u => by
          refine Subtype.ext (Prod.ext (Fin.ext rfl) (funext fun i => ?_))
          refine Fin.lastCases ?_ (fun j => by simp) i
          simp [(Finset.mem_filter.mp u.2).2.2] }
    refine ⟨e, fun x y => ?_⟩
    simp only [inducedDigraph_adj, butterflyDigraph_adj_iff, e, Equiv.coe_fn_mk, Fin.val_castSucc]
    constructor
    · rintro ⟨hlev, hbits⟩
      refine ⟨hlev, fun i hi => ?_⟩
      revert hi
      refine Fin.lastCases (fun _ => by simp) (fun j hj => ?_) i
      simp only [Fin.snoc_castSucc]
      exact hbits j (by simpa using hj)
    · rintro ⟨hlev, hbits⟩
      refine ⟨hlev, fun j hj => ?_⟩
      have h' := hbits j.castSucc (by simpa using hj)
      simpa using h'
  refine ⟨hpart, hdisjAB, hdisjC, hcardC, hiso false, hiso true, fun s b₁ b₂ => ?_⟩
  rw [butterflyDigraph_adj_iff]
  refine ⟨rfl, fun i hi => ?_⟩
  revert hi
  refine Fin.lastCases (fun hlast => by simp at hlast) (fun j _ => by simp) i

/-- A digraph `G` on `V` is a depth-`h` butterfly network if it is isomorphic to
`butterflyDigraph h`. -/
@[expose] def IsButterflyNetwork {V : Type} (h : ℕ) (G : Digraph V) : Prop :=
  ∃ e : V ≃ ButterflyVertex h, ∀ u v : V, G.Adj u v ↔ (butterflyDigraph h).Adj (e u) (e v)

end ButterflyNetwork

end Papers.arxiv_2208_04216
