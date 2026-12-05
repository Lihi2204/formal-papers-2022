module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Fang, "Bijective proof of a
   conjecture on unit interval posets", arXiv:2212.13040, https://arxiv.org/abs/2212.13040, DOI:
   https://doi.org/10.46298/dmtcs.10837. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Kupisch
public import Papers.arxiv_2212_13040.PlaneTree
public import Papers.arxiv_2212_13040.SteepBijection

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Bounce Bijection and the Zeta Map on Dyck Words

Formalizes the breadth-first degree bijection $\Xi_{\mathrm{bounce}}$ (`lactobounce`) and its
inverse $\Lambda_{\mathrm{bounce}}$ (`bouncetolac`) between plane trees `PlaneTree n` and Dyck
words of semilength `n`, together with the Haglund / AKOP zeta map `zetaMap` on Dyck words and its
factorization $\zeta = \Xi_{\mathrm{bounce}} \circ \Lambda_{\mathrm{steep}}$.

## Main declarations

- **Breadth-first child counts**: `bounceChildCounts`, `bounceChildCounts_def`,
  `bounceChildCounts_eq_arityAt_ltrDepthNodes`, `bounce_count_U_eq`,
  `bounce_count_U_eq_count_D`, `bounce_count_D_le_count_U`.
- **Bounce bijection**: `lactobounceFun`, `lactobounceFun_injective`, `lactobounce`,
  `bouncetolac`, `bouncetolac_def`, `lactobounce_symm`, `bouncetolac_symm`,
  `lactobounce_bouncetolac`, `bouncetolac_lactobounce`, `lactobounce_apply_toList`,
  `lactobounce_bouncetolac_toList`.
- **Zeta map and factorization**: `zetaStepList`, `zetaStepList_def`,
  `zetaStepList_eq_lactobounce`, `zetaMap`, `zetaMap_apply_toList`,
  `zetaMap_eq_lactobounce_comp_steeptolac`, `zetaMap_eq_comp_lactobounce_steeptolac`,
  `zetaMap_bijective`.

## Source correspondence

- `unit-interval-order.tex`:
  - Section 3: `bounceChildCounts`, `lactobounce`, `bouncetolac`.
  - Section 3: `zetaStepList`, `zetaMap`,
    `zetaMap_eq_lactobounce_comp_steeptolac`, `zetaMap_eq_comp_lactobounce_steeptolac`,
    `zetaMap_bijective`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

open PaperLib

/-! ### 1. Breadth-First Degree Sequence and Bounce Dyck Word Conditions -/

/-- Number of children of the `k`-th node in right-to-left BFS order (`k = 0` is the root, and
`1 ≤ k` is `bfsEquiv t ⟨k - 1, _⟩`). -/
def bounceChildCounts {n : ℕ} (t : PlaneTree n) (k : Fin n) : ℕ :=
  if k.1 = 0 then t.1.children.length
  else arityAt t.1 (bfsEquiv t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩).1

/-- Definitional expansion of `bounceChildCounts`. -/
theorem bounceChildCounts_def {n : ℕ} (t : PlaneTree n) (k : Fin n) :
    bounceChildCounts t k =
      if k.1 = 0 then t.1.children.length
      else arityAt t.1 (bfsEquiv t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩).1 := by
  rw [bounceChildCounts]

/-- At `k = 0`, `bounceChildCounts t 0` is the number of children of the root. -/
@[simp]
theorem bounceChildCounts_zero {n : ℕ} (t : PlaneTree (n + 1)) :
    bounceChildCounts t 0 = t.1.children.length := by
  rw [bounceChildCounts_def]
  simp

/-- At `1 ≤ k`, `bounceChildCounts t k` is the arity of the `(k - 1)`-st non-root BFS node. -/
theorem bounceChildCounts_of_pos {n : ℕ} (t : PlaneTree n) {k : Fin n} (hk : 0 < k.1) :
    bounceChildCounts t k = arityAt t.1 (bfsEquiv t ⟨k.1 - 1, by omega⟩).1 := by
  rw [bounceChildCounts_def, ite_eq_right_iff.mpr (by omega)]

/-- For `1 ≤ k`, `bounceChildCounts t k` equals the number of children of the `(r + 1)`-st node
of depth `ℓ` from left to right when `k = s_ℓ - r`. -/
theorem bounceChildCounts_eq_arityAt_ltrDepthNodes {n : ℕ} (t : PlaneTree n)
    {k : Fin n} (hk : 1 ≤ k.1) {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : r < depthCount t.val ℓ)
    (hkr : k.1 = cumDepthCount t.val ℓ - r) :
    bounceChildCounts t k =
      arityAt t.val
        ((ltrDepthNodes t.val ℓ)[r]'(by
          rw [ltrDepthNodes_def, List.length_reverse, ← depthCount_def]; exact hr)) := by
  rw [bounceChildCounts_of_pos t hk,
    bfsEquiv_eq_ltrDepthNodes t hk (Nat.le_of_lt k.2) hℓ hr hkr]

private lemma sum_flatMap_nat {β : Type*} (L : List β) (f : β → List ℕ) :
    (L.flatMap f).sum = (L.map fun x ↦ (f x).sum).sum := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_dfsList_arityAt (t : OrderedTree Unit) :
    t.children.length + ((dfsList t).map (arityAt t)).sum = t.nodeCount - 1 := by
  induction t with
  | node l cs ih =>
    rw [dfsList_node, OrderedTree.children_node, OrderedTree.nodeCount_node,
      Nat.add_sub_cancel_left, List.map_flatMap, sum_flatMap_nat]
    have hblock : ((List.finRange cs.length).reverse.map fun i : Fin cs.length ↦
        (([i.1] :: ((dfsList cs[i.1]).map (i.1 :: ·))).map
          (arityAt (OrderedTree.node l cs))).sum) =
        (List.finRange cs.length).reverse.map fun i : Fin cs.length ↦
          cs[i.1].children.length + ((dfsList cs[i.1]).map (arityAt cs[i.1])).sum := by
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        arityAt_node_cons i.2]
      rw [arityAt_nil cs[i.1]]
    change cs.length + ((List.finRange cs.length).reverse.map _).sum = _
    rw [hblock, ← List.sum_reverse, List.map_reverse, List.reverse_reverse,
      show ((List.finRange cs.length).map fun i : Fin cs.length ↦
          cs[i.1].children.length + ((dfsList cs[i.1]).map (arityAt cs[i.1])).sum) =
          (List.finRange cs.length).map fun i : Fin cs.length ↦ cs[i.1].nodeCount - 1 from
        List.map_congr_left fun i _ ↦ ih cs[i.1] (List.getElem_mem i.2)]
    have hsum_sub : ∀ rs : List (OrderedTree Unit),
        rs.length + (rs.map fun c ↦ c.nodeCount - 1).sum =
          (rs.map OrderedTree.nodeCount).sum := by
      intro rs
      induction rs with
      | nil => rfl
      | cons c rs ihrs =>
        have := OrderedTree.one_le_nodeCount c
        simp only [List.length_cons, List.map_cons, List.sum_cons] at ihrs ⊢
        omega
    conv_rhs =>
      rw [← hsum_sub cs, ← List.ofFn_getElem (xs := cs), List.ofFn_eq_map, List.map_map]
    simp only [List.length_map, List.length_finRange]
    rfl

private lemma arityAt_bfsList_getLast {t : OrderedTree Unit} (hne : bfsList t ≠ []) :
    arityAt t ((bfsList t).getLast hne) = 0 := by
  by_contra hnz
  have hpos : 0 < arityAt t ((bfsList t).getLast hne) := Nat.pos_of_ne_zero hnz
  rw [arityAt_def] at hpos
  have hlast_val := (mem_bfsList_iff.mp (List.getLast_mem hne)).2
  have hchild_mem : (bfsList t).getLast hne ++ [0] ∈ bfsList t :=
    mem_bfsList_iff.mpr
      ⟨by simp, (validPath_append_iff hlast_val).mpr
        (validPath_cons_iff.mpr ⟨hpos, validPath_nil _⟩)⟩
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hchild_mem
  rcases (by omega : k < (bfsList t).length - 1 ∨ k = (bfsList t).length - 1) with hlt | rfl
  · have hord := (List.pairwise_iff_getElem.mp (bfsList_pairwise_order t)) k
      ((bfsList t).length - 1) (by omega)
      (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) hlt
    rw [hkeq, ← List.getLast_eq_getElem hne] at hord
    rcases hord with h | ⟨h, _⟩ <;> simp at h
  · rw [← List.getLast_eq_getElem hne] at hkeq
    have := congrArg List.length hkeq
    simp at this

private lemma bounceChildCounts_list_eq {n : ℕ} (t : PlaneTree n) (hn : 1 ≤ n) :
    List.ofFn (bounceChildCounts t) ++ [0] =
      t.1.children.length :: (bfsList t.1).map (arityAt t.1) := by
  have hlen : (bfsList t.1).length = n := by
    rw [bfsList_length t.1, t.2, Nat.add_sub_cancel]
  have hne : bfsList t.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  apply List.ext_getElem
  · simp [hlen]
  intro idx h1 h2
  simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
  rcases idx with _ | idx
  · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hn),
      List.getElem_ofFn, List.getElem_cons_zero]
    simp [bounceChildCounts_def]
  · by_cases hlt : idx < n - 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn, List.getElem_cons_succ,
        List.getElem_map]
      simp [bounceChildCounts_def, bfsEquiv_apply_val]
    · have hidx : idx = n - 1 := by omega
      subst idx
      rw [List.getElem_append_right (by simp; omega)]
      have hlast_idx : (bfsList t.1)[n - 1]'(by omega) = (bfsList t.1).getLast hne := by
        rw [List.getLast_eq_getElem hne]
        congr 1
        omega
      simp only [List.length_ofFn, show n - 1 + 1 - n = 0 by omega, List.getElem_singleton,
        List.getElem_cons_succ, List.getElem_map, hlast_idx, arityAt_bfsList_getLast hne]

private lemma sum_bounceChildCounts {n : ℕ} (t : PlaneTree n) :
    (List.ofFn (bounceChildCounts t)).sum = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hperm : (bfsList t.1).Perm (dfsList t.1) :=
    (List.perm_ext_iff_of_nodup (bfsList_nodup t.1) (dfsList_nodup t.1)).mpr fun p ↦ by
      simp [mem_bfsList_iff, mem_dfsList_iff]
  have hsum := sum_dfsList_arityAt t.1
  rw [← (hperm.map (arityAt t.1)).sum_eq, t.2, Nat.add_sub_cancel] at hsum
  simpa [List.sum_append] using (congrArg List.sum (bounceChildCounts_list_eq t hn)).trans hsum

private lemma prefix_sum_bounceChildCounts {n : ℕ} (t : PlaneTree n) (m : ℕ) (hm : m < n) :
    m + 1 ≤ ((List.ofFn (bounceChildCounts t)).take (m + 1)).sum := by
  have hn : 1 ≤ n := by omega
  have hlen : (bfsList t.1).length = n := by
    rw [bfsList_length t.1, t.2, Nat.add_sub_cancel]
  let P : List (List ℕ) := [] :: (bfsList t.1).take m
  have htake_eq : ((List.ofFn (bounceChildCounts t)).take (m + 1)) = P.map (arityAt t.1) := by
    have heq := congrArg (List.take (m + 1)) (bounceChildCounts_list_eq t hn)
    rw [List.take_append_of_le_length (by simp; omega)] at heq
    simpa [P, List.map_take, arityAt_nil t.1] using heq
  rw [htake_eq]
  have hP_nodup : P.Nodup := List.nodup_cons.mpr
    ⟨fun h ↦ (mem_bfsList_iff.mp (List.mem_of_mem_take h)).1 rfl, (bfsList_nodup t.1).take⟩
  let Q := (bfsList t.1).take (m + 1)
  have hsub_inj : ∀ q ∈ Q, q.dropLast ∈ P ∧
      ∀ hne : q ≠ [], q.getLast hne < arityAt t.1 q.dropLast := by
    intro q hq
    obtain ⟨hne, hval⟩ := mem_bfsList_iff.mp (List.mem_of_mem_take hq)
    have hlast : q.getLast hne < arityAt t.1 q.dropLast := by
      let u : NonRootNode t.1 := ⟨q, hne, hval⟩
      have h0 := getLast_lt_arityAt_parent u
      rw [parentPath_val u] at h0
      exact h0
    refine ⟨?_, fun _ ↦ hlast⟩
    rcases Nat.eq_or_lt_of_le (List.length_pos_iff.mpr hne) with h1 | hgt1
    · have hdl : q.dropLast = [] :=
        List.length_eq_zero_iff.mp (by rw [List.length_dropLast]; omega)
      rw [hdl]
      exact List.mem_cons_self
    · have hpar_bfs : q.dropLast ∈ bfsList t.1 := mem_bfsList_iff.mpr
        ⟨List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega), validPath_dropLast hval⟩
      obtain ⟨r, hr, hr_eq⟩ := List.mem_take_iff_getElem.mp hq
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hpar_bfs
      have hjr : j < r := by
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt
        · have hlen_eq := congrArg List.length (hr_eq.symm.trans hj_eq)
          rw [List.length_dropLast] at hlen_eq
          omega
        · have hord := (List.pairwise_iff_getElem.mp (bfsList_pairwise_order t.1)) r j
            (by omega) hj hlt
          rw [hr_eq, hj_eq, List.length_dropLast] at hord
          rcases hord with h | ⟨h, _⟩ <;> omega
      exact List.mem_cons_of_mem _ (List.mem_take_iff_getElem.mpr ⟨j, by omega, hj_eq⟩)
  have hcard_le : Q.toFinset.card ≤
      (P.toFinset.sigma fun p ↦ Finset.range (arityAt t.1 p)).card := by
    refine Finset.card_le_card_of_injOn
      (fun q ↦ ⟨q.dropLast, if h : q = [] then 0 else q.getLast h⟩)
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
    · rw [Finset.mem_coe, List.mem_toFinset] at hq
      obtain ⟨hp, hlt⟩ := hsub_inj q hq
      have hne := (mem_bfsList_iff.mp (List.mem_of_mem_take hq)).1
      simp only [Finset.mem_coe, Finset.mem_sigma, List.mem_toFinset, Finset.mem_range,
        hne, ↓reduceDIte]
      exact ⟨hp, hlt hne⟩
    · rw [Finset.mem_coe, List.mem_toFinset] at hq₁ hq₂
      have h1 := (mem_bfsList_iff.mp (List.mem_of_mem_take hq₁)).1
      have h2 := (mem_bfsList_iff.mp (List.mem_of_mem_take hq₂)).1
      simp only [h1, h2, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq] at heq
      rw [← List.dropLast_append_getLast h1, ← List.dropLast_append_getLast h2, heq.1, heq.2]
  rw [List.toFinset_card_of_nodup (bfsList_nodup t.1).take,
    show Q.length = m + 1 from List.length_take_of_le (by omega), Finset.card_sigma] at hcard_le
  have hsum_eq : (∑ p ∈ P.toFinset, (Finset.range (arityAt t.1 p)).card) =
      (P.map (arityAt t.1)).sum := by
    simp only [Finset.card_range, ← List.sum_toFinset _ hP_nodup]
  omega

private lemma prefix_count_D_le_count_U (cs : List ℕ) (acc : ℕ)
    (hpref : ∀ m < cs.length, m + 1 ≤ acc + (cs.take (m + 1)).sum) (i : ℕ) :
    ((cs.flatMap fun c ↦ List.replicate c DyckStep.U ++ [DyckStep.D]).take i).count DyckStep.D ≤
    ((cs.flatMap fun c ↦ List.replicate c DyckStep.U ++ [DyckStep.D]).take i).count DyckStep.U +
      acc := by
  induction cs generalizing acc i with
  | nil => simp
  | cons c cs ih =>
    have hc1 : 1 ≤ acc + c := by simpa using hpref 0 (Nat.succ_pos _)
    have hpref' : ∀ m < cs.length, m + 1 ≤ (acc + c - 1) + (cs.take (m + 1)).sum := by
      intro m hm
      have h := hpref (m + 1) (Nat.succ_lt_succ hm)
      simp only [List.take_succ_cons, List.sum_cons] at h
      omega
    rw [List.flatMap_cons]
    by_cases hi : i ≤ c
    · rw [List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega), List.take_replicate]
      simp [List.count_replicate]
    · rw [List.take_append, List.count_append, List.count_append,
        List.take_of_length_le (by simp; omega)]
      have hcD : (List.replicate c DyckStep.U ++ [DyckStep.D]).count DyckStep.D = 1 := by
        simp [List.count_append, List.count_replicate]
      have hcU : (List.replicate c DyckStep.U ++ [DyckStep.D]).count DyckStep.U = c := by
        simp [List.count_append]
      rw [hcD, hcU]
      have ih' := ih (acc + c - 1) hpref'
        (i - (List.replicate c DyckStep.U ++ [DyckStep.D]).length)
      omega

private def runCountsAux (acc : ℕ) : List DyckStep → List ℕ
  | [] => []
  | .U :: rest => runCountsAux (acc + 1) rest
  | .D :: rest => acc :: runCountsAux 0 rest

private lemma runCountsAux_flatMap_exact (cs : List ℕ) :
    runCountsAux 0 (cs.flatMap fun c ↦ List.replicate c DyckStep.U ++ [DyckStep.D]) = cs := by
  have hrep : ∀ (k acc : ℕ) (t : List DyckStep),
      runCountsAux acc (List.replicate k DyckStep.U ++ DyckStep.D :: t) =
        (acc + k) :: runCountsAux 0 t := by
    intro k
    induction k with
    | zero => intro acc t; simp [runCountsAux]
    | succ k ihk =>
      intro acc t
      simp only [List.replicate_succ, List.cons_append, runCountsAux]
      rw [ihk (acc + 1) t, Nat.add_right_comm, Nat.add_assoc]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [hrep c 0 _, Nat.zero_add, ih]

private def assembleLevel : List ℕ → List (OrderedTree Unit) → List (OrderedTree Unit)
  | [], _ => []
  | a :: as, subs => .node () (subs.take a).reverse :: assembleLevel as (subs.drop a)

private lemma assembleLevel_inverse (ts : List (OrderedTree Unit)) :
    assembleLevel (ts.map fun s ↦ s.children.length)
      (ts.flatMap fun s ↦ s.children.reverse) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.flatMap_cons, assembleLevel,
      List.take_left' (by simp : t.children.reverse.length = t.children.length),
      List.drop_left' (by simp : t.children.reverse.length = t.children.length),
      List.reverse_reverse, ih]
    congr 1
    exact OrderedTree.ext (Subsingleton.elim () t.label) rfl

private def levelTrees (t : OrderedTree Unit) (d : ℕ) : List (OrderedTree Unit) :=
  (pathsAtDepth t d).map (subtreeAt t)

private lemma levelTrees_zero (t : OrderedTree Unit) : levelTrees t 0 = [t] := by
  simp [levelTrees]

private lemma levelTrees_succ (t : OrderedTree Unit) (d : ℕ) :
    levelTrees t (d + 1) = (levelTrees t d).flatMap fun s ↦ s.children.reverse := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node l cs =>
      simp only [levelTrees, pathsAtDepth_zero, List.map_singleton, subtreeAt_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, OrderedTree.children_node,
        pathsAtDepth_node_succ]
      have hflat : (List.finRange cs.length).reverse.flatMap (fun i ↦ [[i.1]]) =
          (List.finRange cs.length).reverse.map fun i ↦ [i.1] := by
        clear l
        induction (List.finRange cs.length).reverse <;> simp [*]
      have hsub : ((List.finRange cs.length).reverse.map
          (subtreeAt (OrderedTree.node l cs) ∘ fun i : Fin cs.length ↦ [i.1])) =
          (List.finRange cs.length).reverse.map fun i : Fin cs.length ↦ cs[i.1] :=
        List.map_congr_left fun i _ ↦ by simp [subtreeAt_node_cons_of_lt _ _ i.2]
      have hcs : ((List.finRange cs.length).reverse.map fun i : Fin cs.length ↦ cs[i.1]) =
          cs.reverse := List.ext_getElem (by simp) fun i _ _ ↦ by simp [List.getElem_reverse]
      rw [hflat, List.map_map, hsub, hcs]
  | succ d ih =>
    cases t with
    | node l cs =>
      simp only [levelTrees, pathsAtDepth_node_succ, List.map_flatMap, List.flatMap_assoc]
      apply List.flatMap_congr
      intro i _
      have hsub : ∀ k, ((pathsAtDepth cs[i.1] k).map fun x ↦
          subtreeAt (OrderedTree.node l cs) (i.1 :: x)) = levelTrees cs[i.1] k := fun k ↦ by
        simp [levelTrees, subtreeAt_node_cons_of_lt _ _ i.2]
      simp only [List.map_map, Function.comp_def] at hsub ⊢
      rw [hsub d, hsub (d + 1), ih cs[i.1]]

private lemma levelTrees_children_length (t : OrderedTree Unit) (d : ℕ) :
    (levelTrees t d).map (·.children.length) = (pathsAtDepth t d).map (arityAt t) := by
  simp [levelTrees, List.map_map, arityAt_def]

private lemma range_succ_cons (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ]
    simp

/-- Total number of `U` steps in the `lactobounce` step list equals `n`. -/
theorem bounce_count_U_eq {n : ℕ} (t : PlaneTree n) :
    ((List.finRange n).flatMap fun k ↦
      List.replicate (bounceChildCounts t k) DyckStep.U ++ [DyckStep.D]).count DyckStep.U = n := by
  have hU : ∀ ks : List (Fin n), (ks.flatMap fun k ↦ List.replicate (bounceChildCounts t k)
      DyckStep.U ++ [DyckStep.D]).count DyckStep.U = (ks.map (bounceChildCounts t)).sum := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [List.flatMap_cons, List.count_append, ih]
  rw [hU, ← List.ofFn_eq_map, sum_bounceChildCounts]

/-- Equal total counts of `U` and `D` steps in the `lactobounce` step list. -/
theorem bounce_count_U_eq_count_D {n : ℕ} (t : PlaneTree n) :
    ((List.finRange n).flatMap fun k ↦
      List.replicate (bounceChildCounts t k) DyckStep.U ++ [DyckStep.D]).count DyckStep.U =
    ((List.finRange n).flatMap fun k ↦
      List.replicate (bounceChildCounts t k) DyckStep.U ++ [DyckStep.D]).count DyckStep.D := by
  have hD : ∀ ks : List (Fin n), (ks.flatMap fun k ↦ List.replicate (bounceChildCounts t k)
      DyckStep.U ++ [DyckStep.D]).count DyckStep.D = ks.length := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [List.flatMap_cons, List.count_append, List.count_replicate, ih]
  rw [bounce_count_U_eq, hD, List.length_finRange]

/-- Every prefix of the `lactobounce` step list has at least as many `U`s as `D`s. -/
theorem bounce_count_D_le_count_U {n : ℕ} (t : PlaneTree n) (i : ℕ) :
    (((List.finRange n).flatMap fun k ↦
      List.replicate (bounceChildCounts t k) DyckStep.U ++ [DyckStep.D]).take i).count DyckStep.D ≤
    (((List.finRange n).flatMap fun k ↦
      List.replicate (bounceChildCounts t k) DyckStep.U ++
        [DyckStep.D]).take i).count DyckStep.U := by
  have h := prefix_count_D_le_count_U (List.ofFn (bounceChildCounts t)) 0 (fun m hm ↦ by
    rw [List.length_ofFn] at hm
    simpa using prefix_sum_bounceChildCounts t m hm) i
  rw [List.ofFn_eq_map, List.flatMap_map] at h
  simpa using h

/-! ### 2. Bounce Bijection (`lactobounce` and `bouncetolac`) -/

/-- Underlying map of `lactobounce`, encoding right-to-left BFS degrees as a Dyck word. -/
def lactobounceFun (n : ℕ) (t : PlaneTree n) : { d : DyckWord // d.semilength = n } :=
  ⟨{ toList := (List.finRange n).flatMap fun k ↦
        List.replicate (bounceChildCounts t k) DyckStep.U ++ [DyckStep.D]
     count_U_eq_count_D := bounce_count_U_eq_count_D t
     count_D_le_count_U := bounce_count_D_le_count_U t }, bounce_count_U_eq t⟩

/-- Injectivity of `lactobounceFun n`. -/
theorem lactobounceFun_injective (n : ℕ) : Function.Injective (lactobounceFun n) := by
  intro t₁ t₂ h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (planeTree_zero_eq_root t₁).trans (planeTree_zero_eq_root t₂).symm
  · have htol : (lactobounceFun n t₁).1.toList = (lactobounceFun n t₂).1.toList :=
      congrArg (fun x ↦ x.1.toList) h
    have hbcc : List.ofFn (bounceChildCounts t₁) = List.ofFn (bounceChildCounts t₂) := by
      have h1 := congrArg (runCountsAux 0) htol
      have heq (t : PlaneTree n) : (lactobounceFun n t).1.toList =
          (List.ofFn (bounceChildCounts t)).flatMap
            (fun c ↦ List.replicate c DyckStep.U ++ [DyckStep.D]) := by
        dsimp only [lactobounceFun]
        rw [List.ofFn_eq_map, List.flatMap_map]
      rw [heq t₁, heq t₂, runCountsAux_flatMap_exact, runCountsAux_flatMap_exact] at h1
      exact h1
    let tailFrom (t : PlaneTree n) (d : ℕ) : List ℕ :=
      ((List.range (n + 1 - d)).map (· + d)).flatMap fun e ↦
        (pathsAtDepth t.1 e).map (arityAt t.1)
    have htail_eq (t : PlaneTree n) :
        tailFrom t 0 = List.ofFn (bounceChildCounts t) ++ [0] := by
      rw [bounceChildCounts_list_eq t hn]
      simp only [tailFrom, Nat.sub_zero, range_succ_cons, List.map_cons,
        List.flatMap_cons, pathsAtDepth_zero, arityAt_nil, Nat.add_zero]
      have hid : List.map (fun x : ℕ ↦ x) ((List.range n).map (· + 1)) =
          (List.range n).map (· + 1) := by simp
      simp only [bfsList_def, t.2, Nat.add_sub_cancel, List.map_flatMap]
      rw [hid]
      rfl
    have htail0 : tailFrom t₁ 0 = tailFrom t₂ 0 := by rw [htail_eq, htail_eq, hbcc]
    have hrec : ∀ k d, n + 1 - d = k → tailFrom t₁ d = tailFrom t₂ d →
        (levelTrees t₁.1 d).length = (levelTrees t₂.1 d).length →
        levelTrees t₁.1 d = levelTrees t₂.1 d := by
      intro k
      induction k with
      | zero =>
        intro d hd _ _
        have h1 := pathsAtDepth_eq_nil_of_nodeCount_le (t := t₁.1) (d := d) (by rw [t₁.2]; omega)
        have h2 := pathsAtDepth_eq_nil_of_nodeCount_le (t := t₂.1) (d := d) (by rw [t₂.2]; omega)
        simp [levelTrees, h1, h2]
      | succ k ih =>
        intro d hd htail hlen
        have hstep (t : PlaneTree n) :
            tailFrom t d = (levelTrees t.1 d).map (·.children.length) ++ tailFrom t (d + 1) := by
          simp only [tailFrom, show n + 1 - d = (n + 1 - (d + 1)) + 1 by omega,
            range_succ_cons, List.map_cons, Nat.zero_add, List.flatMap_cons,
            levelTrees_children_length]
          congr 1
          simp only [List.map_map, Function.comp_def]
          rw [show (List.map (fun x ↦ x + 1 + d) (List.range (n + 1 - (d + 1)))) =
              (List.map (fun x ↦ x + (d + 1)) (List.range (n + 1 - (d + 1)))) from
            List.map_congr_left fun x _ ↦ by omega]
        let w := (levelTrees t₁.1 d).length
        have hmap : (levelTrees t₁.1 d).map (·.children.length) =
            (levelTrees t₂.1 d).map (·.children.length) := by
          have ht := congrArg (List.take w) htail
          rw [hstep t₁, hstep t₂, List.take_left' (by simp [w]),
            List.take_left' (by simp [w, hlen])] at ht
          exact ht
        have htail' : tailFrom t₁ (d + 1) = tailFrom t₂ (d + 1) := by
          have hd' := congrArg (List.drop w) htail
          rw [hstep t₁, hstep t₂, List.drop_left' (by simp [w]),
            List.drop_left' (by simp [w, hlen])] at hd'
          exact hd'
        have hlen' : (levelTrees t₁.1 (d + 1)).length = (levelTrees t₂.1 (d + 1)).length := by
          rw [levelTrees_succ, levelTrees_succ, List.length_flatMap, List.length_flatMap]
          have hsum := congrArg List.sum hmap
          simpa [List.map_map, Function.comp_def, List.length_reverse] using hsum
        have hnext := ih (d + 1) (by omega) htail' hlen'
        rw [← assembleLevel_inverse (levelTrees t₁.1 d),
          ← assembleLevel_inverse (levelTrees t₂.1 d), ← levelTrees_succ, ← levelTrees_succ,
          hmap, hnext]
    have h0 := hrec (n + 1) 0 (Nat.sub_zero _) htail0 (by simp [levelTrees_zero])
    simp only [levelTrees_zero, List.cons.injEq, and_true] at h0
    exact PlaneTree.ext h0

/-- Breadth-first degree bijection $\Xi_{\mathrm{bounce}} : \mathcal{T}_n \simeq \mathcal{D}_n$. -/
noncomputable def lactobounce (n : ℕ) : PlaneTree n ≃ { d : DyckWord // d.semilength = n } :=
  Equiv.ofBijective (lactobounceFun n)
    ((Fintype.bijective_iff_injective_and_card (lactobounceFun n)).mpr
      ⟨lactobounceFun_injective n,
        by rw [card_planeTree, DyckWord.card_dyckWord_semilength_eq_catalan]⟩)

/-- Inverse breadth-first degree bijection
$\Lambda_{\mathrm{bounce}} : \mathcal{D}_n \simeq \mathcal{T}_n$. -/
noncomputable def bouncetolac (n : ℕ) : { d : DyckWord // d.semilength = n } ≃ PlaneTree n :=
  (lactobounce n).symm

/-- Definitional expansion of `bouncetolac`. -/
theorem bouncetolac_def (n : ℕ) : bouncetolac n = (lactobounce n).symm := by
  rw [bouncetolac]

@[simp]
theorem lactobounce_symm (n : ℕ) : (lactobounce n).symm = bouncetolac n := by
  rw [bouncetolac]

@[simp]
theorem bouncetolac_symm (n : ℕ) : (bouncetolac n).symm = lactobounce n := by
  rw [bouncetolac, Equiv.symm_symm]

@[simp, grind =]
theorem lactobounce_bouncetolac (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    lactobounce n (bouncetolac n d) = d :=
  (lactobounce n).apply_symm_apply d

@[simp, grind =]
theorem bouncetolac_lactobounce (n : ℕ) (t : PlaneTree n) :
    bouncetolac n (lactobounce n t) = t :=
  (lactobounce n).symm_apply_apply t

/-- Step list of `lactobounce n t` written directly in terms of `bounceChildCounts t`. -/
@[simp]
theorem lactobounce_apply_toList {n : ℕ} (t : PlaneTree n) :
    (lactobounce n t).1.toList = (List.finRange n).flatMap fun k ↦
      List.replicate (bounceChildCounts t k) DyckStep.U ++ [DyckStep.D] := by
  rw [lactobounce, Equiv.ofBijective_apply, lactobounceFun]

/-- Step list of `lactobounce n (bouncetolac n d)` recovers `d.1.toList`. -/
theorem lactobounce_bouncetolac_toList {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    ((List.finRange n).flatMap fun k ↦
      List.replicate (bounceChildCounts (bouncetolac n d) k) DyckStep.U ++ [DyckStep.D]) =
      d.1.toList := by
  simpa only [← lactobounce_apply_toList] using
    congrArg (fun x ↦ x.1.toList) (lactobounce_bouncetolac n d)

/-! ### 3. The Zeta Map and Factorization via Plane Trees -/

/-- Haglund / AKOP sweep step list associated to a Dyck area vector `a : DyckAreaVec n`. -/
def zetaStepList {n : ℕ} (a : DyckAreaVec n) : List DyckStep :=
  ((List.finRange n).flatMap fun i ↦ if a.1 i = 0 then [DyckStep.U] else []) ++
    (List.range n).flatMap fun m ↦ (List.finRange n).flatMap fun i ↦
      if a.1 i = m then [DyckStep.D] else if a.1 i = m + 1 then [DyckStep.U] else []

/-- Definitional expansion of `zetaStepList`. -/
theorem zetaStepList_def {n : ℕ} (a : DyckAreaVec n) :
    zetaStepList a =
      ((List.finRange n).flatMap fun i ↦ if a.1 i = 0 then [DyckStep.U] else []) ++
        (List.range n).flatMap fun m ↦ (List.finRange n).flatMap fun i ↦
          if a.1 i = m then [DyckStep.D] else if a.1 i = m + 1 then [DyckStep.U] else [] := by
  rw [zetaStepList]

private lemma dfsList_flatMap_depth_one (t : OrderedTree Unit) :
    ((dfsList t).flatMap fun p ↦ if p.length = 1 then [DyckStep.U] else []) =
      List.replicate t.children.length DyckStep.U := by
  cases t with
  | node _ cs =>
    rw [dfsList_node, OrderedTree.children_node, List.flatMap_assoc]
    have hmap : ((List.finRange cs.length).reverse.flatMap fun i : Fin cs.length ↦
        ([i.1] :: ((dfsList cs[i.1]).map (i.1 :: ·))).flatMap
          fun p ↦ if p.length = 1 then [DyckStep.U] else []) =
        (List.finRange cs.length).reverse.map fun _ ↦ DyckStep.U := by
      have hflat : ((List.finRange cs.length).reverse.flatMap fun i : Fin cs.length ↦
          ([i.1] :: ((dfsList cs[i.1]).map (i.1 :: ·))).flatMap
            fun p ↦ if p.length = 1 then [DyckStep.U] else []) =
          (List.finRange cs.length).reverse.flatMap fun _ ↦ [DyckStep.U] := by
        apply List.flatMap_congr
        intro i _
        rw [List.flatMap_cons, List.flatMap_map]
        have hhead : (if ([i.1] : List ℕ).length = 1 then [DyckStep.U] else []) =
            [DyckStep.U] := by simp
        have hnil : ((dfsList cs[i.1]).flatMap fun x ↦
            if (i.1 :: x).length = 1 then [DyckStep.U] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro x hx
          have hpos : 1 ≤ x.length := List.length_pos_iff.mpr (mem_dfsList_iff.mp hx).1
          exact ite_eq_right_iff.mpr (fun h ↦ by simp only [List.length_cons] at h; omega)
        rw [hhead, hnil, List.append_nil]
      rw [hflat]
      have hsingle : ∀ xs : List (Fin cs.length),
          (xs.flatMap fun _ ↦ [DyckStep.U]) = xs.map fun _ ↦ DyckStep.U := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ xs ih => simp [List.flatMap_cons, ih]
      exact hsingle (List.finRange cs.length).reverse
    rw [hmap]
    have hrep : ∀ (k : ℕ) (L : List (Fin cs.length)), L.length = k →
        (L.map fun _ ↦ DyckStep.U) = List.replicate k DyckStep.U := by
      intro k
      induction k with
      | zero => intro L hL; rw [List.length_eq_zero_iff.mp hL]; rfl
      | succ k ih =>
        intro L hL
        cases L with
        | nil => simp at hL
        | cons _ L => simp [ih L (by simpa using hL), List.replicate_succ]
    exact hrep cs.length _ (by simp)

private lemma dfsList_flatMap_level_pair (t : OrderedTree Unit) {d : ℕ} (hd : 1 ≤ d) :
    ((dfsList t).flatMap fun p ↦
        if p.length = d then [DyckStep.D] else if p.length = d + 1 then [DyckStep.U] else []) =
      (pathsAtDepth t d).flatMap fun p ↦
        [DyckStep.D] ++ List.replicate (arityAt t p) DyckStep.U := by
  induction t generalizing d with
  | node l cs ih =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    rw [dfsList_node, pathsAtDepth_node_succ, List.flatMap_assoc, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i _
    rw [List.flatMap_cons, List.flatMap_map]
    rcases d' with _ | d''
    · have hhead : (if ([i.1] : List ℕ).length = Nat.succ 0 then [DyckStep.D]
          else if ([i.1] : List ℕ).length = Nat.succ 0 + 1 then [DyckStep.U] else []) =
          [DyckStep.D] := by simp
      rw [hhead, pathsAtDepth_zero, List.map_singleton, List.flatMap_singleton]
      have hroot : arityAt (OrderedTree.node l cs) [i.1] = cs[i.1].children.length := by
        rw [arityAt_node_cons i.2 [], arityAt_nil]
      rw [hroot]
      congr 1
      have hone : ((dfsList cs[i.1]).flatMap fun x ↦
          if (i.1 :: x).length = Nat.succ 0 then [DyckStep.D]
          else if (i.1 :: x).length = Nat.succ 0 + 1 then [DyckStep.U] else []) =
          (dfsList cs[i.1]).flatMap fun x ↦ if x.length = 1 then [DyckStep.U] else [] := by
        apply List.flatMap_congr
        intro x hx
        rcases x with _ | ⟨a, x'⟩
        · exact absurd rfl (mem_dfsList_iff.mp hx).1
        · simp [List.length_cons]
      rw [hone, dfsList_flatMap_depth_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h),
        ite_eq_right_iff.mpr (fun h ↦ by simp at h), List.nil_append]
      have hsub : ((dfsList cs[i.1]).flatMap fun x ↦
          if (i.1 :: x).length = d'' + 2 then [DyckStep.D]
          else if (i.1 :: x).length = d'' + 3 then [DyckStep.U] else []) =
          (dfsList cs[i.1]).flatMap fun x ↦
            if x.length = d'' + 1 then [DyckStep.D]
            else if x.length = d'' + 2 then [DyckStep.U] else [] := by
        apply List.flatMap_congr
        intro x _
        simp [List.length_cons]
      rw [hsub, ih cs[i.1] (List.getElem_mem i.2) (by omega), List.flatMap_map]
      apply List.flatMap_congr
      intro p _
      rw [arityAt_node_cons i.2]

private lemma replicate_append_flatMap_D_U (a₀ : ℕ) (L : List ℕ) :
    List.replicate a₀ DyckStep.U ++
      (L ++ [0]).flatMap (fun a ↦ [DyckStep.D] ++ List.replicate a DyckStep.U) =
      (a₀ :: L).flatMap (fun a ↦ List.replicate a DyckStep.U ++ [DyckStep.D]) := by
  induction L generalizing a₀ with
  | nil => simp
  | cons a₁ L ih =>
    have h1 : (a₀ :: a₁ :: L).flatMap (fun a ↦ List.replicate a DyckStep.U ++ [DyckStep.D]) =
        List.replicate a₀ DyckStep.U ++ DyckStep.D ::
          ((a₁ :: L).flatMap fun a ↦ List.replicate a DyckStep.U ++ [DyckStep.D]) := by
      simp [List.flatMap_cons]
    rw [h1, ← ih a₁]
    simp [List.flatMap_cons]

private lemma hfin_dfs {n : ℕ} {γ : Type*} (L : List (List ℕ)) (hlen : L.length = n)
    (g : List ℕ → List γ) (f : Fin n → List γ)
    (hfg : ∀ i : Fin n, g (L[i.1]'(by rw [hlen]; exact i.2)) = f i) :
    (List.finRange n).flatMap f = L.flatMap g := by
  have hmap : L = (List.finRange n).map fun i : Fin n ↦ L[i.1]'(by rw [hlen]; exact i.2) :=
    List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ by simp
  conv_rhs => rw [hmap, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ (hfg i).symm

/-- The sweep list `zetaStepList` coincides with `lactobounce n (steeptolac n d)`. -/
theorem zetaStepList_eq_lactobounce {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    zetaStepList (DyckWord.equivDyckAreaVec n d) = (lactobounce n (steeptolac n d)).1.toList := by
  let t := steeptolac n d
  have hlen : (dfsList t.1).length = n := by
    rw [dfsList_length t.1, t.2, Nat.add_sub_cancel]
  have hdepth : ∀ i : Fin n, ((dfsList t.1)[i.1]'(by rw [hlen]; exact i.2)).length =
      (DyckWord.equivDyckAreaVec n d).1 i + 1 := fun i ↦ by
    simpa [t, dfsEquiv_apply_val] using depth_dfsEquiv_steeptolac n d i
  have h0 : ((List.finRange n).flatMap fun i ↦
      if (DyckWord.equivDyckAreaVec n d).1 i = 0 then [DyckStep.U] else []) =
      List.replicate t.1.children.length DyckStep.U := by
    rw [hfin_dfs (dfsList t.1) hlen (fun p ↦ if p.length = 1 then [DyckStep.U] else [])
      (fun i ↦ if (DyckWord.equivDyckAreaVec n d).1 i = 0 then [DyckStep.U] else [])
      (fun i ↦ by simp [hdepth i])]
    exact dfsList_flatMap_depth_one t.1
  have hm : ∀ m : ℕ, ((List.finRange n).flatMap fun i ↦
      if (DyckWord.equivDyckAreaVec n d).1 i = m then [DyckStep.D]
      else if (DyckWord.equivDyckAreaVec n d).1 i = m + 1 then [DyckStep.U] else []) =
      (pathsAtDepth t.1 (m + 1)).flatMap fun p ↦
        [DyckStep.D] ++ List.replicate (arityAt t.1 p) DyckStep.U := fun m ↦ by
    rw [hfin_dfs (dfsList t.1) hlen
      (fun p ↦ if p.length = m + 1 then [DyckStep.D]
        else if p.length = m + 2 then [DyckStep.U] else [])
      (fun i ↦ if (DyckWord.equivDyckAreaVec n d).1 i = m then [DyckStep.D]
        else if (DyckWord.equivDyckAreaVec n d).1 i = m + 1 then [DyckStep.U] else [])
      (fun i ↦ by simp [hdepth i])]
    exact dfsList_flatMap_level_pair t.1 (Nat.succ_pos m)
  rw [zetaStepList, h0]
  have hrange : ((List.range n).flatMap fun m ↦ (List.finRange n).flatMap fun i ↦
      if (DyckWord.equivDyckAreaVec n d).1 i = m then [DyckStep.D]
      else if (DyckWord.equivDyckAreaVec n d).1 i = m + 1 then [DyckStep.U] else []) =
      (bfsList t.1).flatMap fun p ↦ [DyckStep.D] ++ List.replicate (arityAt t.1 p) DyckStep.U := by
    rw [bfsList_def, t.2, Nat.add_sub_cancel, List.flatMap_map, List.flatMap_assoc]
    exact List.flatMap_congr fun m _ ↦ hm m
  rw [hrange]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ht0 : t.1.nodeCount = 1 := t.2
    have hch : t.1.children = [] := (OrderedTree.nodeCount_eq_one_iff t.1).mp ht0
    simp [hch, bfsList_def, ht0]
  · have hlen_bfs : (bfsList t.1).length = n := by
      rw [bfsList_length t.1, t.2, Nat.add_sub_cancel]
    have hne : bfsList t.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdrop : bfsList t.1 = (bfsList t.1).dropLast ++ [(bfsList t.1).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    have hmap_ar : (bfsList t.1).map (arityAt t.1) =
        (bfsList t.1).dropLast.map (arityAt t.1) ++ [0] := by
      conv_lhs => rw [hdrop, List.map_append, List.map_singleton, arityAt_bfsList_getLast hne]
    have hbcc : List.ofFn (bounceChildCounts t) =
        t.1.children.length :: (bfsList t.1).dropLast.map (arityAt t.1) := by
      have h := bounceChildCounts_list_eq t hn
      rw [hmap_ar] at h
      exact List.append_cancel_right (by simpa [List.cons_append] using h)
    have hflat_ar : ((bfsList t.1).flatMap fun p ↦
        [DyckStep.D] ++ List.replicate (arityAt t.1 p) DyckStep.U) =
        (((bfsList t.1).dropLast.map (arityAt t.1)) ++ [0]).flatMap
          fun a ↦ [DyckStep.D] ++ List.replicate a DyckStep.U := by
      rw [← hmap_ar, List.flatMap_map]
    rw [hflat_ar, replicate_append_flatMap_D_U, ← hbcc, List.ofFn_eq_map, List.flatMap_map,
      lactobounce_apply_toList]

/-- The classical Haglund / AKOP zeta map $\zeta : \mathcal{D}_n \to \mathcal{D}_n$ defined by
sweeping the area vector of `d` across levels `k = 0, ..., n - 1`. -/
def zetaMap (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    { d : DyckWord // d.semilength = n } :=
  ⟨{ toList := zetaStepList (DyckWord.equivDyckAreaVec n d)
     count_U_eq_count_D := by
       rw [zetaStepList_eq_lactobounce d]
       exact (lactobounce n (steeptolac n d)).1.count_U_eq_count_D
     count_D_le_count_U := by
       intro i
       rw [zetaStepList_eq_lactobounce d]
       exact (lactobounce n (steeptolac n d)).1.count_D_le_count_U i }, by
    change (zetaStepList (DyckWord.equivDyckAreaVec n d)).count DyckStep.U = n
    rw [zetaStepList_eq_lactobounce d]
    exact (lactobounce n (steeptolac n d)).2⟩

/-- Step list of `zetaMap n d` equals `zetaStepList (DyckWord.equivDyckAreaVec n d)`. -/
theorem zetaMap_apply_toList (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    (zetaMap n d).1.toList = zetaStepList (DyckWord.equivDyckAreaVec n d) := by
  rw [zetaMap]

/-- Factorization of the zeta map through plane trees:
$\zeta = \Xi_{\mathrm{bounce}} \circ \Lambda_{\mathrm{steep}}$. -/
theorem zetaMap_eq_lactobounce_comp_steeptolac (n : ℕ)
    (d : { d : DyckWord // d.semilength = n }) :
    zetaMap n d = lactobounce n (steeptolac n d) :=
  Subtype.ext (DyckWord.ext (zetaStepList_eq_lactobounce d))

/-- Functional form of the zeta-map factorization:
`zetaMap n = (lactobounce n) ∘ (steeptolac n)`. -/
theorem zetaMap_eq_comp_lactobounce_steeptolac (n : ℕ) :
    zetaMap n = lactobounce n ∘ steeptolac n :=
  funext (zetaMap_eq_lactobounce_comp_steeptolac n)

/-- The zeta map $\zeta : \mathcal{D}_n \to \mathcal{D}_n$ is bijective. -/
theorem zetaMap_bijective (n : ℕ) : Function.Bijective (zetaMap n) := by
  rw [zetaMap_eq_comp_lactobounce_steeptolac n]
  exact (lactobounce n).bijective.comp (steeptolac n).bijective

end

end Papers.arxiv_2212_13040
