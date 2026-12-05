module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchai Tapanyo, Tanyaton Tongpikul,
   Suphansa Kaewpradit, "gcd-Pairs in $\mathbb{Z}_{n}$ and their graph representations",
   arXiv:2206.01847, https://arxiv.org/abs/2206.01847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.StructuralDecomposition.PathNumber
public import Papers.arxiv_2206_01847.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Structural, Domination, Connectivity, Path, and Cycle Properties of $G_n$ (Section 4, Part 1)

Formalizes Propositions 4.1 and 4.2 of Tapanyo, Tongpikul, and Kaewpradit (`arXiv:2206.01847`),
together with the boundary refinement at $n \le 3$ for Proposition 4.2(3).

## Main declarations

* `gcdGraph_isContained_of_dvd`: $G_m$ embeds as an isomorphic subgraph of $G_n$ whenever
  $m \mid n$ (Proposition 4.1(1)), with `gcdGraph_three_isContained_six` illustrating Figure 2.
* `starGraph_one_le_gcdGraph`, `maximal_isStar_gcdGraph`, `dominationNumber_gcdGraph`,
  `connected_gcdGraph`: spanning star and maximal star subgraph of order $n$ centered at $1$,
  domination number $\gamma(G_n) = 1$, and connectedness of $G_n$ (Proposition 4.1(2)–(4)).
* `exists_triangle_gcdGraph_iff`, `not_cliqueFree_three_gcdGraph_iff`: $G_n$ contains a triangle
  (equivalently, is not $3$-clique-free) if and only if $n \ge 4$ (Proposition 4.2(1)).
* `isTraceable_gcdGraph`, `exists_hamiltonianWalk_gcdGraph`: $G_n$ is traceable via the
  Hamiltonian path $(0, 1, \dots, n - 1)$ (Proposition 4.2(2)).
* `isHamiltonian_gcdGraph_of_even`, `not_isHamiltonian_gcdGraph_of_odd`,
  `cycleGraph_sub_one_isContained_gcdGraph_of_odd`, `exists_isCycle_length_sub_one_of_odd`,
  `not_forall_odd_cycleGraph_sub_one_isContained_gcdGraph`, `isAcyclic_gcdGraph_three`,
  `not_exists_cycle_gcdGraph_three`: Hamiltonian cycle for even $n \ge 4$, non-Hamiltonicity and
  maximum cycle of order $n - 1$ for odd $n \ge 5$, and acyclicity/refutation at the boundary cases
  $n \le 3$ (Proposition 4.2(3)).
-/

public section

namespace Papers.arxiv_2206_01847

open SimpleGraph

/-! ### 1. Subgraph Embedding, Spanning Star, Domination, and Connectivity (Proposition 4.1) -/

/-- If $m \mid n$, then $G_m$ embeds as an isomorphic subgraph of $G_n$ via the canonical
representative map $a \mapsto [a \bmod m]_n$ (Proposition 4.1(1)). -/
theorem gcdGraph_isContained_of_dvd {m n : ℕ} [NeZero n] (hdvd : m ∣ n) :
    have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hdvd⟩
    gcdGraph m ⊑ gcdGraph n := by
  dsimp only
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hdvd⟩
  have hmn : m ≤ n := Nat.le_of_dvd (NeZero.pos n) hdvd
  have hval_cast : ∀ x : ZMod m, ((x.val : ℕ) : ZMod n).val = x.val := fun x ↦
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt x) hmn)
  rw [SimpleGraph.isContained_iff_exists_le_comap]
  refine ⟨⟨fun x ↦ ((x.val : ℕ) : ZMod n),
    fun a b (h : ((a.val : ℕ) : ZMod n) = ((b.val : ℕ) : ZMod n)) ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · have hv := congrArg ZMod.val h
    rw [hval_cast, hval_cast] at hv
    exact ZMod.val_injective m hv
  · rw [SimpleGraph.comap_adj, gcdGraph_adj]
    rw [gcdGraph_adj] at hab
    refine ⟨fun (h : ((a.val : ℕ) : ZMod n) = ((b.val : ℕ) : ZMod n)) ↦ hab.1 ?_, ?_⟩
    · have hv := congrArg ZMod.val h
      rw [hval_cast, hval_cast] at hv
      exact ZMod.val_injective m hv
    · change Nat.gcd ((a.val : ℕ) : ZMod n).val ((b.val : ℕ) : ZMod n).val ∣ n
      rw [hval_cast, hval_cast]
      exact dvd_trans hab.2 hdvd

/-- $G_3$ embeds as a subgraph of $G_6$ (Figure 2 of Section 4). -/
theorem gcdGraph_three_isContained_six : gcdGraph 3 ⊑ gcdGraph 6 :=
  gcdGraph_isContained_of_dvd (by decide : 3 ∣ 6)

/-- The star graph on $\mathbb{Z}_n$ centered at $1$ is a spanning subgraph of $G_n$
(Proposition 4.1(2)). -/
theorem starGraph_one_le_gcdGraph (n : ℕ) [NeZero n] :
    SimpleGraph.starGraph (1 : ZMod n) ≤ gcdGraph n := by
  intro a b hab
  rw [SimpleGraph.starGraph_adj] at hab
  rw [gcdGraph_adj]
  refine ⟨hab.1, ?_⟩
  rcases Nat.eq_zero_or_pos (n - 1) with hn1 | hn2
  · have hn_eq1 : n = 1 := by
      have := NeZero.pos n
      omega
    subst hn_eq1
    exact absurd (Subsingleton.elim a b) hab.1
  · have hval1 : ((1 : ZMod n)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (by omega : 1 < n)
    rcases hab.2 with rfl | rfl
    · rw [hval1, Nat.gcd_one_left]
      exact one_dvd n
    · rw [hval1, Nat.gcd_one_right]
      exact one_dvd n

/-- $G_n$ contains a maximal star subgraph of order $n$, namely the spanning full star subgraph
centered at $1$ (Proposition 4.1(2)). -/
theorem maximal_isStar_gcdGraph (n : ℕ) [NeZero n] :
    ∃ S : (gcdGraph n).Subgraph,
      Maximal (fun T : (gcdGraph n).Subgraph ↦ T.IsStar) S ∧
        S.IsSpanning ∧ S.verts.ncard = n := by
  let S : (gcdGraph n).Subgraph := (gcdGraph n).fullStarSubgraph (1 : ZMod n)
  have hS_star : S.IsStar := SimpleGraph.isStar_fullStarSubgraph (gcdGraph n) (1 : ZMod n)
  have hS_verts : S.verts = Set.univ := by
    ext x
    simp only [S, SimpleGraph.fullStarSubgraph_verts, Set.mem_insert_iff,
      SimpleGraph.mem_neighborSet, Set.mem_univ, iff_true]
    rcases eq_or_ne x 1 with rfl | hx
    · exact Or.inl rfl
    · right
      exact starGraph_one_le_gcdGraph n (SimpleGraph.starGraph_adj.mpr ⟨hx.symm, Or.inl rfl⟩)
  have hS_span : S.IsSpanning := by
    intro v
    rw [hS_verts]
    trivial
  have hS_card : S.verts.ncard = n := by
    rw [hS_verts, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card n]
  have hS_adj_iff : ∀ u v : ZMod n, S.Adj u v ↔ u ≠ v ∧ (u = 1 ∨ v = 1) := by
    intro u v
    rw [SimpleGraph.fullStarSubgraph_adj]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨h.ne, Or.inl rfl⟩
      · exact ⟨h.ne', Or.inr rfl⟩
    · rintro ⟨hne, rfl | rfl⟩
      · exact Or.inl
          ⟨rfl, starGraph_one_le_gcdGraph n (SimpleGraph.starGraph_adj.mpr ⟨hne, Or.inl rfl⟩)⟩
      · exact Or.inr
          ⟨rfl, starGraph_one_le_gcdGraph n (SimpleGraph.starGraph_adj.mpr ⟨hne.symm, Or.inl rfl⟩)⟩
  refine ⟨S, ⟨hS_star, fun T hT_star hST ↦ ?_⟩, hS_span, hS_card⟩
  have hverts_sub : T.verts ⊆ S.verts := by
    rw [hS_verts]
    exact Set.subset_univ _
  refine ⟨hverts_sub, fun u v hTuv ↦ ?_⟩
  have hunev : u ≠ v := (T.adj_sub hTuv).ne
  rw [hS_adj_iff]
  refine ⟨hunev, ?_⟩
  rcases Nat.lt_trichotomy n 2 with hn1 | rfl | hn3
  · have hn_eq1 : n = 1 := by
      have := NeZero.pos n
      omega
    subst hn_eq1
    exact absurd (Subsingleton.elim u v) hunev
  · clear S T hS_star hS_verts hS_span hS_card hS_adj_iff hT_star hST hverts_sub hTuv
    revert u v hunev
    decide
  · obtain ⟨c, _, hc⟩ := SimpleGraph.Subgraph.isStar_iff_exists_center.mp hT_star
    have hval1 : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt (by omega : 1 < n)
    have hval2 : (2 : ZMod n).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < n)
    have h01 : (0 : ZMod n) ≠ 1 := fun h ↦ by
      have := congrArg ZMod.val h
      rw [ZMod.val_zero, hval1] at this
      omega
    have h21 : (2 : ZMod n) ≠ 1 := fun h ↦ by
      have := congrArg ZMod.val h
      rw [hval2, hval1] at this
      omega
    have h02 : (0 : ZMod n) ≠ 2 := fun h ↦ by
      have := congrArg ZMod.val h
      rw [ZMod.val_zero, hval2] at this
      omega
    have hT10 : T.Adj 1 0 := hST.2 ((hS_adj_iff 1 0).mpr ⟨h01.symm, Or.inl rfl⟩)
    have hT12 : T.Adj 1 2 := hST.2 ((hS_adj_iff 1 2).mpr ⟨h21.symm, Or.inl rfl⟩)
    have hc0 : (1 : ZMod n) = c ∨ (0 : ZMod n) = c := ((hc 1 0).mp hT10).2.2.2
    have hc2 : (1 : ZMod n) = c ∨ (2 : ZMod n) = c := ((hc 1 2).mp hT12).2.2.2
    have hc1 : c = 1 := by
      rcases hc0 with rfl | rfl
      · rfl
      · rcases hc2 with h10 | h20
        · exact absurd h10 h01.symm
        · exact absurd h20 h02.symm
    subst hc1
    exact ((hc u v).mp hTuv).2.2.2

/-- The domination number of $G_n$ is $\gamma(G_n) = 1$, witnessed by $\{1\}$
(Proposition 4.1(3)). -/
theorem dominationNumber_gcdGraph (n : ℕ) [NeZero n] :
    (gcdGraph n).dominationNumber = 1 := by
  apply le_antisymm
  · have hdom :
        (gcdGraph n).IsDominatingSet (({(1 : ZMod n)} : Finset (ZMod n)) : Set (ZMod n)) := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro u hu
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu
      refine ⟨1, by simp, starGraph_one_le_gcdGraph n ?_⟩
      rw [SimpleGraph.starGraph_adj]
      exact ⟨hu, Or.inr rfl⟩
    simpa using SimpleGraph.dominationNumber_le_of_isDominatingSet hdom
  · exact SimpleGraph.one_le_dominationNumber_of_nonempty (gcdGraph n)

/-- $G_n$ is connected for every $n \ge 1$ (Proposition 4.1(4)). -/
theorem connected_gcdGraph (n : ℕ) [NeZero n] :
    (gcdGraph n).Connected :=
  (SimpleGraph.connected_starGraph (1 : ZMod n)).mono (starGraph_one_le_gcdGraph n)

/-! ### 2. Triangles, Traceability, and Hamiltonicity (Proposition 4.2) -/

private lemma no_triangle_gcdGraph_one :
    ∀ a b c : ZMod 1,
      ¬ ((gcdGraph 1).Adj a b ∧ (gcdGraph 1).Adj b c ∧ (gcdGraph 1).Adj a c) := by
  decide

private lemma no_triangle_gcdGraph_two :
    ∀ a b c : ZMod 2,
      ¬ ((gcdGraph 2).Adj a b ∧ (gcdGraph 2).Adj b c ∧ (gcdGraph 2).Adj a c) := by
  decide

private lemma no_triangle_gcdGraph_three :
    ∀ a b c : ZMod 3,
      ¬ ((gcdGraph 3).Adj a b ∧ (gcdGraph 3).Adj b c ∧ (gcdGraph 3).Adj a c) := by
  decide

/-- $G_n$ contains a triangle if and only if $n \ge 4$ (Proposition 4.2(1)). -/
theorem exists_triangle_gcdGraph_iff (n : ℕ) [NeZero n] :
    (∃ a b c : ZMod n, (gcdGraph n).Adj a b ∧ (gcdGraph n).Adj b c ∧ (gcdGraph n).Adj a c) ↔
      4 ≤ n := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    by_contra hlt
    have hn_pos : 0 < n := NeZero.pos n
    have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn_cases with rfl | rfl | rfl
    · exact no_triangle_gcdGraph_one a b c ⟨hab, hbc, hac⟩
    · exact no_triangle_gcdGraph_two a b c ⟨hab, hbc, hac⟩
    · exact no_triangle_gcdGraph_three a b c ⟨hab, hbc, hac⟩
  · intro hn
    have hval1 : ((1 : ZMod n)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (by omega : 1 < n)
    have hval2 : ((2 : ZMod n)).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (by omega : 2 < n)
    have hval3 : ((3 : ZMod n)).val = 3 := by
      simpa using ZMod.val_natCast_of_lt (by omega : 3 < n)
    have h12 : (1 : ZMod n) ≠ 2 := fun h ↦ by
      have := congrArg ZMod.val h; rw [hval1, hval2] at this; omega
    have h23 : (2 : ZMod n) ≠ 3 := fun h ↦ by
      have := congrArg ZMod.val h; rw [hval2, hval3] at this; omega
    have h13 : (1 : ZMod n) ≠ 3 := fun h ↦ by
      have := congrArg ZMod.val h; rw [hval1, hval3] at this; omega
    refine ⟨1, 2, 3, ?_, ?_, ?_⟩
    · rw [gcdGraph_adj, hval1, hval2, Nat.gcd_one_left]
      exact ⟨h12, one_dvd n⟩
    · rw [gcdGraph_adj, hval2, hval3, (by decide : Nat.gcd 2 3 = 1)]
      exact ⟨h23, one_dvd n⟩
    · rw [gcdGraph_adj, hval1, hval3, Nat.gcd_one_left]
      exact ⟨h13, one_dvd n⟩

/-- $G_n$ fails to be $3$-clique-free if and only if $n \ge 4$ (Proposition 4.2(1)). -/
theorem not_cliqueFree_three_gcdGraph_iff (n : ℕ) [NeZero n] :
    ¬ (gcdGraph n).CliqueFree 3 ↔ 4 ≤ n := by
  rw [← exists_triangle_gcdGraph_iff n]
  simp only [SimpleGraph.CliqueFree, not_forall, not_not]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact ⟨a, b, c, hab, hbc, hac⟩
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    exact ⟨{a, b, c}, SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩⟩

private lemma isPath_append_cons_nil {V : Type*} {G : SimpleGraph V} {u v w : V} :
    ∀ {p : G.Walk u v}, p.IsPath → (hvw : G.Adj v w) → w ∉ p.support →
      (p.append (Walk.cons hvw Walk.nil)).IsPath := by
  intro p
  induction p with
  | nil =>
    intro _ hvw hw
    simp only [Walk.nil_append, Walk.support_nil, List.mem_singleton] at hw ⊢
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp [Ne.symm hw])
  | cons h p' ih =>
    intro hp hvw hw
    have hu_not_mem : _ ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).1
    have hsupp : (p'.append (Walk.cons hvw Walk.nil)).support = p'.support ++ [w] := by
      simp [Walk.support_append]
    simp only [Walk.cons_append]
    refine Walk.IsPath.cons (ih hp.of_cons hvw ?_) ?_
    · exact fun hmem ↦ hw (List.mem_cons_of_mem _ hmem)
    · rw [hsupp, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hu_not_mem, fun h_eq ↦ hw (h_eq ▸ List.mem_cons_self ..)⟩

private lemma exists_prefix_path_gcdGraph (n : ℕ) [NeZero n] :
    ∀ k, 1 ≤ k → k ≤ n →
      ∃ p : (gcdGraph n).Walk 0 ((k - 1 : ℕ) : ZMod n),
        p.IsPath ∧ ∀ x : ZMod n, x ∈ p.support ↔ ∃ j < k, ((j : ℕ) : ZMod n) = x
  | 0, hk1, _ => by omega
  | 1, _, _ => by
    have h0 : ((1 - 1 : ℕ) : ZMod n) = 0 := by simp
    rw [h0]
    refine ⟨Walk.nil, Walk.IsPath.nil, fun x ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, by decide, by simp⟩
    · rintro ⟨j, hj1, rfl⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp
  | k + 2, _, hkn => by
    obtain ⟨p, hp_path, hp_mem⟩ := exists_prefix_path_gcdGraph n (k + 1) (by omega) (by omega)
    let u : ZMod n := ((k : ℕ) : ZMod n)
    let v : ZMod n := ((k + 1 : ℕ) : ZMod n)
    have hu_val : u.val = k := ZMod.val_natCast_of_lt (by omega)
    have hv_val : v.val = k + 1 := ZMod.val_natCast_of_lt (by omega)
    have hadj : (gcdGraph n).Adj u v := by
      rw [gcdGraph_adj, hu_val, hv_val]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have := congrArg ZMod.val h
        rw [hu_val, hv_val] at this
        omega
      · have hcop : Nat.Coprime k (k + 1) :=
          Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
        rw [hcop.gcd_eq_one]
        exact one_dvd n
    have hv_not_mem : v ∉ p.support := by
      intro hv_mem
      obtain ⟨j, hj, hjeq⟩ := (hp_mem v).mp hv_mem
      have := congrArg ZMod.val hjeq
      rw [ZMod.val_natCast_of_lt (by omega), hv_val] at this
      omega
    let p' : (gcdGraph n).Walk 0 v := p.append (Walk.cons hadj Walk.nil)
    have hsupp : p'.support = p.support ++ [v] := by
      simp [p', Walk.support_append]
    refine ⟨p', isPath_append_cons_nil hp_path hadj hv_not_mem, fun x ↦ ?_⟩
    rw [hsupp, List.mem_append, List.mem_singleton, hp_mem]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨k + 1, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · exact Or.inl ⟨j, hjlt, rfl⟩
      · exact Or.inr rfl

/-- $G_n$ admits the explicit Hamiltonian walk $(0, 1, 2, \dots, n - 1)$ for every $n \ge 1$
(Proposition 4.2(2)). -/
theorem exists_hamiltonianWalk_gcdGraph (n : ℕ) [NeZero n] :
    ∃ u v : ZMod n, ∃ p : (gcdGraph n).Walk u v, p.IsHamiltonian := by
  obtain ⟨p, hp_path, hp_mem⟩ := exists_prefix_path_gcdGraph n n (NeZero.pos n) le_rfl
  refine ⟨0, ((n - 1 : ℕ) : ZMod n), p, hp_path.isHamiltonian_of_mem fun w ↦ ?_⟩
  exact (hp_mem w).mpr ⟨w.val, ZMod.val_lt w, ZMod.natCast_zmod_val w⟩

/-- $G_n$ is traceable for every $n \ge 1$ (Proposition 4.2(2)). -/
theorem isTraceable_gcdGraph (n : ℕ) [NeZero n] :
    (gcdGraph n).IsTraceable :=
  SimpleGraph.isTraceable_iff.mpr (exists_hamiltonianWalk_gcdGraph n)

/-- For every even $n \ge 4$, $G_n$ is Hamiltonian via the cycle
$(0, 2, 3, \dots, n - 1, 1, 0)$ (Proposition 4.2(3), even case). -/
theorem isHamiltonian_gcdGraph_of_even {n : ℕ} [NeZero n] (hn : 4 ≤ n) (heven : Even n) :
    (gcdGraph n).IsHamiltonian := by
  have hcard3 : 3 ≤ Fintype.card (ZMod n) := by simp; omega
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard3,
    SimpleGraph.isContained_iff_exists_le_comap]
  let N := Fintype.card (ZMod n)
  have hN : N = n := ZMod.card n
  let f : Fin N → ZMod n := fun i ↦
    if i.1 = 0 then 0
    else if i.1 = N - 1 then 1
    else ((i.1 + 1 : ℕ) : ZMod n)
  have hf_val : ∀ i : Fin N,
      (f i).val = if i.1 = 0 then 0 else if i.1 = N - 1 then 1 else i.1 + 1 := by
    intro i
    dsimp only [f]
    split_ifs with h0 hlast
    · exact ZMod.val_zero
    · simpa using ZMod.val_natCast_of_lt (by omega : 1 < n)
    · exact ZMod.val_natCast_of_lt (by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hv := congrArg ZMod.val hij
    rw [hf_val, hf_val] at hv
    ext
    split_ifs at hv <;> omega
  refine ⟨⟨f, hf_inj⟩, fun i j hadj ↦ ?_⟩
  rw [SimpleGraph.comap_adj, gcdGraph_adj]
  refine ⟨fun h ↦ hadj.ne (hf_inj h), ?_⟩
  have hadj_symm : ∀ a b : Fin N, a = b + 1 → Nat.gcd (f a).val (f b).val ∣ n := by
    intro a b hab
    have ha_val : a.1 = (b.1 + 1) % N := by
      have := congrArg Fin.val hab
      simpa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)] using this
    have hab_cases : a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 = N - 1) := by
      by_cases hb_last : b.1 = N - 1
      · right
        have hN_eq : b.1 + 1 = N := by omega
        rw [hN_eq, Nat.mod_self] at ha_val
        exact ⟨ha_val, hb_last⟩
      · left
        rwa [Nat.mod_eq_of_lt (by omega)] at ha_val
    rw [hf_val, hf_val]
    rcases hab_cases with ha_eq | ⟨ha0, hb_last⟩
    · rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
      · have ha1 : a.1 = 1 := by omega
        simp only [ha1, hb0, Nat.one_ne_zero, show (1 : ℕ) ≠ N - 1 by omega, ↓reduceIte,
          Nat.gcd_zero_right]
        obtain ⟨m, hm⟩ := heven
        exact ⟨m, by omega⟩
      · by_cases ha_last : a.1 = N - 1
        · have hb_pre : b.1 = N - 2 := by omega
          simp [ha_last, hb_pre, show N - 1 ≠ 0 by omega, show N - 2 ≠ 0 by omega,
            show N - 2 ≠ N - 1 by omega]
        · have hb_not_last : b.1 ≠ N - 1 := by omega
          rw [ha_eq]
          simp only [show b.1 + 1 ≠ 0 by omega, show b.1 ≠ 0 by omega,
            show b.1 + 1 ≠ N - 1 by omega, hb_not_last, ↓reduceIte]
          have hcop : Nat.Coprime (b.1 + 1 + 1) (b.1 + 1) :=
            Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (b.1 + 1))
          rw [hcop.gcd_eq_one]
          exact one_dvd n
    · simp [ha0, hb_last, show N - 1 ≠ 0 by omega]
  rw [SimpleGraph.cycleGraph_adj'] at hadj
  rcases hadj with hab | hba
  · have h1 : i - j = 1 := by
      ext
      rw [hab]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    exact hadj_symm i j (add_comm (1 : Fin N) j ▸ eq_add_of_sub_eq h1)
  · have h1 : j - i = 1 := by
      ext
      rw [hba]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [Nat.gcd_comm]
    exact hadj_symm j i (add_comm (1 : Fin N) i ▸ eq_add_of_sub_eq h1)

/-- For every odd $n \ge 3$, $G_n$ is not Hamiltonian because all even residues form an
independent set of size $(n + 1) / 2 > n / 2$ (Proposition 4.2(3), odd non-Hamiltonicity). -/
theorem not_isHamiltonian_gcdGraph_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ (gcdGraph n).IsHamiltonian := by
  have hcard3 : 3 ≤ Fintype.card (ZMod n) := by simp; omega
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard3,
    SimpleGraph.isContained_iff_exists_le_comap]
  rintro ⟨f, hle⟩
  have hno_even_adj : ∀ a b : ZMod n, (gcdGraph n).Adj a b → ¬ (a.val % 2 = 0 ∧ b.val % 2 = 0) := by
    intro a b hadj ⟨ha2, hb2⟩
    rw [gcdGraph_adj] at hadj
    have h2gcd : 2 ∣ Nat.gcd a.val b.val := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha2)
      (Nat.dvd_of_mod_eq_zero hb2)
    have h2n : 2 ∣ n := dvd_trans h2gcd hadj.2
    rw [Nat.odd_iff] at hodd
    omega
  let N := Fintype.card (ZMod n)
  have hN : N = n := ZMod.card n
  let E : Finset (Fin N) := Finset.univ.filter (fun i ↦ (f i).val % 2 = 0)
  have hE_indep : ∀ i ∈ E, i + 1 ∉ E := by
    intro i hi hi1
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi1
    have hadj_c : (cycleGraph N).Adj i (i + 1) := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      simp [Nat.mod_eq_of_lt (by omega : 1 < N)]
    exact hno_even_adj (f i) (f (i + 1)) (hle hadj_c) ⟨hi, hi1⟩
  have hE_le : 2 * E.card ≤ N := by
    let pairs : Fin N → Finset (Fin N) := fun i ↦ {i, i + 1}
    have hdisj : Set.PairwiseDisjoint (E : Set (Fin N)) pairs := by
      intro i hi j hj hij
      refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
      simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h1 | h2
      · exact hij h1
      · subst h2
        exact hE_indep j hj hi
      · exact hE_indep i hi (h1 ▸ hj)
      · exact hij (add_right_cancel h2)
    have hcard_pair : ∀ i ∈ E, (pairs i).card = 2 := by
      intro i _
      refine Finset.card_pair fun h ↦ ?_
      have hv := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_one'] at hv
      have hi_lt : i.1 < n := hN ▸ i.2
      have hv' : i.1 = (i.1 + 1 % n) % n := hN ▸ hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv'
      clear hv
      generalize i.1 = m at hi_lt hv'
      rcases Nat.lt_or_eq_of_le hi_lt with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv'
        omega
      · subst heq
        rw [Nat.mod_self] at hv'
        omega
    have hsum := Finset.card_biUnion hdisj
    rw [Finset.sum_congr rfl hcard_pair, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    have hsub : (E.biUnion pairs).card ≤ (Finset.univ : Finset (Fin N)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hsub
    omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
  have hE_card : E.card = (Finset.univ.filter (fun x : ZMod n ↦ x.val % 2 = 0)).card := by
    refine Finset.card_bij (fun i _ ↦ f i) ?_ (fun _ _ _ _ h ↦ f.injective h) ?_
    · intro i hi
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro x hx
      obtain ⟨i, rfl⟩ := hf_bij.2 x
      exact ⟨i, by simpa [E] using hx, rfl⟩
  have hZ_even :
      (Finset.univ.filter (fun x : ZMod n ↦ x.val % 2 = 0)).card = (n + 1) / 2 := by
    rw [← Finset.card_range ((n + 1) / 2)]
    refine Finset.card_bij
      (s := Finset.univ.filter (fun x : ZMod n ↦ x.val % 2 = 0))
      (t := Finset.range ((n + 1) / 2))
      (fun x _ ↦ x.val / 2) ?_ ?_ ?_
    · intro x _
      have hxlt := ZMod.val_lt x
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply ZMod.val_injective n
      omega
    · intro r hr
      have hrlt : r < (n + 1) / 2 := Finset.mem_range.mp hr
      have h2r : 2 * r < n := by omega
      refine ⟨((2 * r : ℕ) : ZMod n), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt h2r]
        omega
      · rw [ZMod.val_natCast_of_lt h2r, Nat.mul_div_cancel_left r (by decide)]
  rw [Nat.odd_iff] at hodd
  omega

/-- For every odd $n \ge 5$, $G_n$ contains the cycle $(1, 2, \dots, n - 1, 1)$ of maximum
possible order $n - 1$ (Proposition 4.2(3), repaired for odd $n \ge 5$). -/
theorem cycleGraph_sub_one_isContained_gcdGraph_of_odd {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (hodd : Odd n) :
    cycleGraph (n - 1) ⊑ gcdGraph n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hsub1 : k + 3 - 1 = k + 2 := by omega
  rw [hsub1, SimpleGraph.isContained_iff_exists_le_comap]
  let f : Fin (k + 2) → ZMod (k + 3) := fun i ↦ ((i.1 + 1 : ℕ) : ZMod (k + 3))
  have hf_val : ∀ i : Fin (k + 2), (f i).val = i.1 + 1 := fun i ↦
    ZMod.val_natCast_of_lt (by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hv := congrArg ZMod.val hij
    rw [hf_val, hf_val] at hv
    ext
    omega
  refine ⟨⟨f, hf_inj⟩, fun i j hadj ↦ ?_⟩
  rw [SimpleGraph.comap_adj, gcdGraph_adj]
  refine ⟨fun h ↦ hadj.ne (hf_inj h), ?_⟩
  have hadj_symm : ∀ a b : Fin (k + 2), a = b + 1 → Nat.gcd (f a).val (f b).val ∣ (k + 3) := by
    intro a b hab
    have ha_val : a.1 = (b.1 + 1) % (k + 2) := by
      have := congrArg Fin.val hab
      simpa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k + 2)] using this
    have hab_cases : a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 = k + 1) := by
      by_cases hb_last : b.1 = k + 1
      · right
        have hk_eq : b.1 + 1 = k + 2 := by omega
        rw [hk_eq, Nat.mod_self] at ha_val
        exact ⟨ha_val, hb_last⟩
      · left
        rwa [Nat.mod_eq_of_lt (by omega)] at ha_val
    rw [hf_val, hf_val]
    rcases hab_cases with ha_eq | ⟨ha0, hb_last⟩
    · rw [ha_eq]
      have hcop : Nat.Coprime (b.1 + 1 + 1) (b.1 + 1) :=
        Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (b.1 + 1))
      rw [hcop.gcd_eq_one]
      exact one_dvd (k + 3)
    · rw [ha0, hb_last, Nat.gcd_one_left]
      exact one_dvd (k + 3)
  rw [SimpleGraph.cycleGraph_adj'] at hadj
  rcases hadj with hab | hba
  · have h1 : i - j = 1 := by
      ext
      rw [hab]
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    exact hadj_symm i j (add_comm (1 : Fin (k + 2)) j ▸ eq_add_of_sub_eq h1)
  · have h1 : j - i = 1 := by
      ext
      rw [hba]
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    rw [Nat.gcd_comm]
    exact hadj_symm j i (add_comm (1 : Fin (k + 2)) i ▸ eq_add_of_sub_eq h1)

/-- For every odd $n \ge 3$, $G_n$ contains no cycle of order strictly greater than $n - 1$
(justifying maximality of the $(n - 1)$-cycle in Proposition 4.2(3)). -/
theorem not_cycleGraph_isContained_of_gt_sub_one_of_odd {n m : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hodd : Odd n) (hm : n - 1 < m) :
    ¬ (cycleGraph m ⊑ gcdGraph n) := by
  rintro ⟨f⟩
  have hle : m ≤ Fintype.card (ZMod n) := by
    simpa using Fintype.card_le_of_injective f f.injective
  rw [ZMod.card n] at hle
  have hmn : m = n := by omega
  subst hmn
  have hcard3 : 3 ≤ Fintype.card (ZMod m) := by rw [ZMod.card m]; omega
  have hcard_eq : Fintype.card (ZMod m) = m := ZMod.card m
  have hham : (gcdGraph m).IsHamiltonian := by
    rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard3,
      SimpleGraph.isContained_iff_exists_le_comap]
    refine ⟨⟨fun i ↦ f (Fin.cast hcard_eq i), fun i j hij ↦ Fin.ext ?_⟩, fun i j hadj ↦ ?_⟩
    · have := congrArg Fin.val (f.injective hij)
      simpa using this
    · rw [SimpleGraph.comap_adj]
      apply f.toHom.map_adj
      rw [SimpleGraph.cycleGraph_adj'] at hadj ⊢
      rcases hadj with h | h
      · left
        simpa [Fin.val_sub, Fin.val_one', hcard_eq, Nat.mod_eq_of_lt (by omega : 1 < m)] using h
      · right
        simpa [Fin.val_sub, Fin.val_one', hcard_eq, Nat.mod_eq_of_lt (by omega : 1 < m)] using h
  exact not_isHamiltonian_gcdGraph_of_odd hn hodd hham

/-- Boundary counterexample at $n = 3$ for Proposition 4.2(3): $G_3$ is an acyclic path
$0 - 1 - 2$ and contains no cycle of order $n - 1 = 2$ (nor any cycle of length $\ge 3$). -/
theorem isAcyclic_gcdGraph_three :
    (gcdGraph 3).IsAcyclic := by
  intro u p hp
  rcases p with _ | ⟨huv, _ | ⟨hvw, _ | ⟨hwx, p'⟩⟩⟩
  · exact hp.ne_nil rfl
  · exact huv.ne rfl
  · have hnodup := hp.isTrail.edges_nodup
    simp only [Walk.edges_cons, Walk.edges_nil, Sym2.eq_swap, List.nodup_cons, List.mem_singleton,
      not_true_eq_false, false_and] at hnodup
  · have hlen := hp.support_nodup.length_le_card
    rw [ZMod.card 3] at hlen
    cases p' with
    | cons hxy p'' =>
      let q := Walk.cons huv (Walk.cons hvw (Walk.cons hwx (Walk.cons hxy p'')))
      have h4 : 4 ≤ q.support.tail.length := by simp [q, Walk.support_cons]
      dsimp only [q] at h4
      omega
    | nil =>
      have htri : ∃ a b c : ZMod 3,
          (gcdGraph 3).Adj a b ∧ (gcdGraph 3).Adj b c ∧ (gcdGraph 3).Adj a c :=
        ⟨_, _, _, huv, hvw, hwx.symm⟩
      have h4 := (exists_triangle_gcdGraph_iff 3).mp htri
      omega

/-- Explicit nonexistence of any closed cycle walk in $G_3$ (Proposition 4.2(3), $n = 3$). -/
theorem not_exists_cycle_gcdGraph_three :
    ¬ ∃ (u : ZMod 3) (p : (gcdGraph 3).Walk u u), p.IsCycle := by
  rintro ⟨_, p, hp⟩
  exact isAcyclic_gcdGraph_three p hp

/-- Boundary case $n = 2$ for Proposition 4.2(3): $G_2 \cong K_2$ is acyclic. -/
theorem isAcyclic_gcdGraph_two :
    (gcdGraph 2).IsAcyclic := by
  intro u p hp
  rcases p with _ | ⟨huv, _ | ⟨hvw, _ | ⟨hwx, p'⟩⟩⟩
  · exact hp.ne_nil rfl
  · exact huv.ne rfl
  · have hnodup := hp.isTrail.edges_nodup
    simp only [Walk.edges_cons, Walk.edges_nil, Sym2.eq_swap, List.nodup_cons, List.mem_singleton,
      not_true_eq_false, false_and] at hnodup
  · have hlen := hp.support_nodup.length_le_card
    rw [ZMod.card 2] at hlen
    let q := Walk.cons huv (Walk.cons hvw (Walk.cons hwx p'))
    have h3 : 3 ≤ q.support.tail.length := by
      cases p' <;> simp [q, Walk.support_cons]
    dsimp only [q] at h3
    omega

/-- Explicit nonexistence of any closed cycle walk in $G_2$ (Proposition 4.2(3), $n = 2$). -/
theorem not_exists_cycle_gcdGraph_two :
    ¬ ∃ (u : ZMod 2) (p : (gcdGraph 2).Walk u u), p.IsCycle := by
  rintro ⟨_, p, hp⟩
  exact isAcyclic_gcdGraph_two p hp

/-- Boundary case $n = 1$ for Proposition 4.2(3): $G_1$ has a single vertex and is acyclic. -/
theorem isAcyclic_gcdGraph_one :
    (gcdGraph 1).IsAcyclic := by
  intro u p hp
  rcases p with _ | ⟨huv, _⟩
  · exact hp.ne_nil rfl
  · exact huv.ne (Subsingleton.elim _ _)

/-- Explicit nonexistence of any closed cycle walk in $G_1$ (Proposition 4.2(3), $n = 1$). -/
theorem not_exists_cycle_gcdGraph_one :
    ¬ ∃ (u : ZMod 1) (p : (gcdGraph 1).Walk u u), p.IsCycle := by
  rintro ⟨_, p, hp⟩
  exact isAcyclic_gcdGraph_one p hp

/-- Walk-cycle form of Proposition 4.2(3) for odd $n \ge 5$: $G_n$ contains a simple cycle walk of
length $n - 1$. -/
theorem exists_isCycle_length_sub_one_of_odd {n : ℕ} [NeZero n] (hn : 5 ≤ n) (hodd : Odd n) :
    ∃ (u : ZMod n) (p : (gcdGraph n).Walk u u), p.IsCycle ∧ p.length = n - 1 :=
  (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < n - 1)).mp
    (cycleGraph_sub_one_isContained_gcdGraph_of_odd hn hodd)

/-- Universal refutation of Proposition 4.2(3) (`main.tex:498`) at the boundary $n \le 3$:
it is false that every $n \ge 1$ outside $\{2k : k \ge 2\}$ contains a cycle of order $n - 1$,
witnessed at $n = 3$ (and likewise $n = 1, 2$). -/
theorem not_forall_odd_cycleGraph_sub_one_isContained_gcdGraph :
    ¬ ∀ n : ℕ, 1 ≤ n → ¬ (Even n ∧ 2 < n) →
      ∃ (u : ZMod n) (p : (gcdGraph n).Walk u u), p.IsCycle ∧ p.length = n - 1 := by
  intro hall
  obtain ⟨u, p, hp, _⟩ := hall 3 (by decide) (by decide)
  exact not_exists_cycle_gcdGraph_three ⟨u, p, hp⟩

end Papers.arxiv_2206_01847
