module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2211_09327.PathsCycles

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Domination and Edge Metric Dimension of Ladder and Prism Cartesian Products

Section 4 (`\label{sec4}`) of `arXiv:2211.09327v1` under standard Lean axioms on
`pathGraph n □ pathGraph 2` ($P_n \mathbin{\square} P_2$, ladder graphs) and
`cycleGraph n □ pathGraph 2` ($C_n \mathbin{\square} P_2$, prism graphs), with counterexamples and
sharp repaired formulas where compiled statements differ from the true values:
- **Ladder (`1 ≤ n`)**: `3 * n - 2` edges, $\gamma_{ve} = \lceil n / 3 \rceil = \lfloor (n + 2) / 3
  \rfloor$, $\gamma_{emd}(P_3 \mathbin{\square} P_2) = 2 \ne 3$, and $\gamma_{emd} = 1, 2, 3,
  \lfloor (n + 2) / 3 \rfloor$ on $\{1\}, \{2, 3\}, \{4, 5, 6\}, [7, \infty)$.
- **Prism (`3 ≤ n`)**: `3 * n` edges, $\beta_e = 3$, $\gamma_{ve}(C_9 \mathbin{\square} P_2) = 4
  \ne 3$, $\gamma_{emd}(C_{15} \mathbin{\square} P_2) = 6 \ne 5$, $\gamma_{ve} = \lfloor (n + 2) /
  3 \rfloor + [n \equiv 3 \pmod 6]$, and $\gamma_{emd} = 3, 4, \gamma_{ve}$ on $[3, 6], [7, 9],
  [10, \infty)$.

## Source correspondence

- `\label{propo:vedominationLn}`: `card_edgeFinset_pathGraph_boxProd_pathGraph_two`,
  `veDomNum_pathGraph_boxProd_pathGraph_two`, `veDomNum_pathGraph_boxProd_pathGraph_two_eq_ceil`.
- Ladder $\gamma_{emd}$: `veDomEdgeMetricDim_pathGraph_three_boxProd_two`,
  `veDomEdgeMetricDim_pathGraph_three_boxProd_two_ne_three`,
  `not_isIsolatingSet_pathGraph_five_boxProd_two_paper_witness`,
  `veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two` (and `_one`, `_of_two_le_of_le_three`,
  `_of_four_le_of_le_six`, `_of_seven_le`, `_eq_div_of_seven_le`, `_eq_ceil_of_seven_le`).
- `\label{thm:edimDn}`: `card_edgeFinset_cycleGraph_boxProd_pathGraph_two`,
  `edgeMetricDim_cycleGraph_boxProd_pathGraph_two`.
- `\label{thm:vedominationDn}`: `not_isIsolatingSet_cycleGraph_nine_boxProd_two_paper_witness`,
  `veDomNum_cycleGraph_nine_boxProd_two`, `veDomNum_cycleGraph_nine_boxProd_two_ne`,
  `veDomNum_cycleGraph_boxProd_pathGraph_two`, `veDomNum_cycleGraph_boxProd_pathGraph_two_eq_ceil`.
- Prism $\gamma_{emd}$: `not_isIsolatingSet_cycleGraph_five_boxProd_two_paper_witness`,
  `not_isIsolatingSet_cycleGraph_nine_boxProd_two_even_witness`,
  `veDomEdgeMetricDim_cycleGraph_fifteen_boxProd_two`,
  `veDomEdgeMetricDim_cycleGraph_fifteen_boxProd_two_ne`,
  `veDomEdgeMetricDim_cycleGraph_three_boxProd_two`,
  `veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_four_le_of_le_nine`,
  `veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_ten_le`,
  `veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two`,
  `veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_eq_ceil_of_four_le`.

## Formalization notes

1. **Ladder (`arXiv:2211.09327v1`, lines 620, 639, 657)**: $\gamma_{emd}(P_3 \mathbin{\square} P_2)
   = 2 \ne 3$ via $\{(0, 0), (2, 0)\}$; at $n = 5$, $\{u_1, u_5, v_5\}$ misses $v_2 v_3$.
2. **Prism $\gamma_{ve}$ (`\label{thm:vedominationDn}`, lines 743–771)**: For $n \equiv 3 \pmod 6$,
   row parity forces $\gamma_{ve} = \lceil |E| / 9 \rceil + 1$ ($n = 9$ gives $4 \ne 3$).
3. **Prism $\gamma_{emd}$ (lines 773–814)**: For $n \ge 15$ with $n \equiv 3 \pmod 6$, $\gamma_{emd}
   = \gamma_{ve} = \lceil |E| / 9 \rceil + 1$ ($n = 15$ gives $6 \ne 5$).
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

/-! ### 1. Cartesian Product Distance, Computable Checkers, and Arithmetic Bridges -/

section BoxProdHelpers

/-- Scoped decidable adjacency for the Cartesian (box) product `G □ H`. -/
scoped instance instDecidableRelBoxProdAdj {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableEq α] [DecidableEq β] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _ ∨ _ ∧ _)

private abbrev natDist (a b : ℕ) : ℕ := (b - a) + (a - b)

private lemma fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma dist_boxProd {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) (x y : α × β) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hconn := hG.boxProd hH
  apply Nat.cast_injective (R := ℕ∞)
  rw [(hconn x y).coe_dist_eq_edist, edist_boxProd, Nat.cast_add,
    (hG x.1 y.1).coe_dist_eq_edist, (hH x.2 y.2).coe_dist_eq_edist]

private def boxProdCongr {α₁ α₂ β₁ β₂ : Type*} {G₁ : SimpleGraph α₁} {G₂ : SimpleGraph α₂}
    {H₁ : SimpleGraph β₁} {H₂ : SimpleGraph β₂} (f : G₁ ≃g G₂) (g : H₁ ≃g H₂) :
    (G₁ □ H₁) ≃g (G₂ □ H₂) where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' := by
    intro x y
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, boxProd_adj,
      RelIso.coe_fn_toEquiv, f.map_rel_iff, g.map_rel_iff, f.injective.eq_iff, g.injective.eq_iff]

private lemma connected_pathGraph_two : (pathGraph 2).Connected :=
  connected_pathGraph.mpr (by decide)

private lemma dist_pathGraph_two (b₁ b₂ : Fin 2) :
    (pathGraph 2).dist b₁ b₂ = natDist b₁.val b₂.val := by
  rcases fin2_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one b₂ with rfl | rfl <;> simp [dist_pathGraph, natDist]

private lemma nat_ceil_div_three (n : ℕ) : Nat.ceil ((n : ℚ) / 3) = (n + 2) / 3 := by
  refine le_antisymm ((Nat.ceil_le.mpr <| (div_le_iff₀ (by norm_num)).mpr <|
    by exact_mod_cast (show n ≤ (n + 2) / 3 * 3 by omega))) ?_
  rcases Nat.eq_zero_or_pos ((n + 2) / 3) with h0 | _
  · rw [h0]; exact Nat.zero_le _
  · have hlt : (n + 2) / 3 - 1 < Nat.ceil ((n : ℚ) / 3) :=
      Nat.lt_ceil.mpr <| (lt_div_iff₀ (by norm_num)).mpr <|
        by exact_mod_cast (show ((n + 2) / 3 - 1) * 3 < n by omega)
    omega

private lemma nat_ceil_three_mul_div_nine (n : ℕ) :
    Nat.ceil (((3 * n : ℕ) : ℚ) / 9) = (n + 2) / 3 := by
  have heq : (((3 * n : ℕ) : ℚ) / 9) = (n : ℚ) / 3 := by push_cast; ring
  rw [heq, nat_ceil_div_three]

private def edgeListCheck {V : Type*} [DecidableEq V] (E : List (Sym2 V))
    (ed : V → Sym2 V → ℕ) (L : List V) : Bool :=
  (E.all fun e ↦ L.any fun w ↦ decide (ed w e ≤ 1)) &&
    (E.all fun e₁ ↦ E.all fun e₂ ↦ (e₁ == e₂) || L.any fun v ↦ ed v e₁ != ed v e₂)

private lemma isVEDomEdgeGenerator_of_edgeListCheck_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {E : List (Sym2 V)}
    (hE : ∀ e, e ∈ G.edgeSet ↔ e ∈ E) {ed : V → Sym2 V → ℕ}
    (hed : ∀ w e, G.edgeDist w e = ed w e) (L : List V) :
    IsVEDomEdgeGenerator G {x | x ∈ L} ↔ edgeListCheck E ed L = true := by
  rw [isVEDomEdgeGenerator_def, isIsolatingSet_iff_forall_edgeSet_veDominatesEdge,
    hconn.isEdgeMetricGenerator_iff_dist]
  simp only [edgeListCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Subtype.forall, hE, Set.mem_ofPred_eq,
    veDominatesEdge_iff_edgeDist_le_one hconn, hed]
  refine and_congr Iff.rfl (forall₂_congr fun e₁ _ ↦ forall₂_congr fun e₂ _ ↦ ?_)
  by_cases heq : e₁ = e₂
  · simp [heq]
  · exact ⟨fun h ↦ Or.inr (h fun hs ↦ heq (congrArg Subtype.val hs)), fun h _ ↦ h.resolve_left heq⟩

private lemma veDomEdgeMetricDim_le_of_edgeListCheck {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {E : List (Sym2 V)}
    (hE : ∀ e, e ∈ G.edgeSet ↔ e ∈ E) {ed : V → Sym2 V → ℕ}
    (hed : ∀ w e, G.edgeDist w e = ed w e) (W : Finset V) (L : List V)
    (hWL : ∀ x, x ∈ W ↔ x ∈ L) (hchk : edgeListCheck E ed L = true) :
    veDomEdgeMetricDim G ≤ W.card := by
  have hset : (W : Set V) = {x | x ∈ L} := by ext x; exact hWL x
  exact veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    (by rwa [hset, isVEDomEdgeGenerator_of_edgeListCheck_iff hconn hE hed])

end BoxProdHelpers

/-! ### 2. Ladder Graph `pathGraph n □ pathGraph 2` -/

section LadderGraph

private lemma connected_ladder {n : ℕ} (hn : 1 ≤ n) : (pathGraph n □ pathGraph 2).Connected :=
  (connected_pathGraph.mpr (by omega)).boxProd connected_pathGraph_two

private lemma dist_ladder {n : ℕ} (hn : 1 ≤ n) (x y : Fin n × Fin 2) :
    (pathGraph n □ pathGraph 2).dist x y = natDist x.1.val y.1.val + natDist x.2.val y.2.val := by
  rw [dist_boxProd (connected_pathGraph.mpr (by omega)) connected_pathGraph_two, dist_pathGraph,
    dist_pathGraph_two]
  have h : Int.natAbs ((x.1.val : ℤ) - y.1.val) = natDist x.1.val y.1.val := by
    dsimp only [natDist]; omega
  rw [h]

private def lHoriz {n : ℕ} (i : ℕ) (hi : i + 1 < n) (b : Fin 2) : Sym2 (Fin n × Fin 2) :=
  s((⟨i, by omega⟩, b), (⟨i + 1, hi⟩, b))

private def lRung {n : ℕ} (k : Fin n) : Sym2 (Fin n × Fin 2) := s((k, 0), (k, 1))

private lemma lHoriz_mem_edgeSet {n : ℕ} (i : ℕ) (hi : i + 1 < n) (b : Fin 2) :
    lHoriz i hi b ∈ (pathGraph n □ pathGraph 2).edgeSet :=
  boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inl rfl))

private lemma lRung_mem_edgeSet {n : ℕ} (k : Fin n) :
    lRung k ∈ (pathGraph n □ pathGraph 2).edgeSet :=
  boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl rfl))

private lemma exists_ladder_edge {n : ℕ} {e : Sym2 (Fin n × Fin 2)}
    (he : e ∈ (pathGraph n □ pathGraph 2).edgeSet) :
    (∃ (i : ℕ) (hi : i + 1 < n) (b : Fin 2), e = lHoriz i hi b) ∨ ∃ k : Fin n, e = lRung k := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    rcases boxProd_adj.mp he with ⟨hadj, hb⟩ | ⟨hadj, hk⟩
    · dsimp only at hadj hb; subst hb
      rcases pathGraph_adj.mp hadj with hxy | hyx
      · exact Or.inl ⟨x₁.val, by have := y₁.isLt; omega, x₂, by
          rw [lHoriz, show (⟨x₁.val, _⟩ : Fin n) = x₁ from rfl,
            show (⟨x₁.val + 1, _⟩ : Fin n) = y₁ from Fin.ext hxy]⟩
      · exact Or.inl ⟨y₁.val, by have := x₁.isLt; omega, x₂, by
          rw [lHoriz, show (⟨y₁.val, _⟩ : Fin n) = y₁ from rfl,
            show (⟨y₁.val + 1, _⟩ : Fin n) = x₁ from Fin.ext hyx, Sym2.eq_swap]⟩
    · dsimp only at hadj hk; subst hk
      rcases fin2_eq_zero_or_one x₂ with rfl | rfl <;>
        rcases fin2_eq_zero_or_one y₂ with rfl | rfl
      · exact absurd hadj (by decide)
      · exact Or.inr ⟨x₁, rfl⟩
      · exact Or.inr ⟨x₁, Sym2.eq_swap⟩
      · exact absurd hadj (by decide)

private lemma lHoriz_inj {n i₁ i₂ : ℕ} {b₁ b₂ : Fin 2} (hi₁ : i₁ + 1 < n) (hi₂ : i₂ + 1 < n)
    (heq : lHoriz i₁ hi₁ b₁ = lHoriz i₂ hi₂ b₂) : i₁ = i₂ ∧ b₁ = b₂ := by
  rw [lHoriz, lHoriz] at heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · simp only [Prod.mk.injEq, Fin.ext_iff] at h1; exact ⟨h1.1, Fin.ext h1.2⟩
  · simp only [Prod.mk.injEq, Fin.ext_iff] at h1 h2; omega

private lemma lRung_inj {n : ℕ} {k₁ k₂ : Fin n} (heq : lRung k₁ = lRung k₂) : k₁ = k₂ := by
  rw [lRung, lRung] at heq
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Prod.fst h

private lemma lHoriz_ne_lRung {n i : ℕ} (hi : i + 1 < n) (b : Fin 2) (k : Fin n) :
    lHoriz i hi b ≠ lRung k := fun heq ↦ by
  rw [lHoriz, lRung] at heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    { have hb1 := congrArg Prod.snd h1; have hb2 := congrArg Prod.snd h2
      dsimp only at hb1 hb2; exact absurd (hb1.symm.trans hb2) (by decide) }

/-- For `1 ≤ n`, the ladder graph `pathGraph n □ pathGraph 2` has `3 * n - 2` edges. -/
theorem card_edgeFinset_pathGraph_boxProd_pathGraph_two {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n □ pathGraph 2).edgeFinset.card = 3 * n - 2 := by
  let H : Finset (Sym2 (Fin n × Fin 2)) :=
    (Finset.univ : Finset (Fin (n - 1) × Fin 2)).image fun p ↦ lHoriz p.1.val (by omega) p.2
  let R : Finset (Sym2 (Fin n × Fin 2)) := (Finset.univ : Finset (Fin n)).image lRung
  have hunion : (pathGraph n □ pathGraph 2).edgeFinset = H ∪ R := by
    ext e; simp only [mem_edgeFinset, Finset.mem_union, H, R, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun he ↦ (exists_ladder_edge he).imp
        (fun ⟨i, hi, b, h⟩ ↦ ⟨(⟨i, by omega⟩, b), h.symm⟩) (fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩),
      fun h ↦ h.elim (fun ⟨_, hp⟩ ↦ hp ▸ lHoriz_mem_edgeSet _ _ _)
        (fun ⟨_, hk⟩ ↦ hk ▸ lRung_mem_edgeSet _)⟩
  have hdisj : Disjoint H R := Finset.disjoint_left.mpr fun _ heH heR ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heH; obtain ⟨k, _, heq⟩ := Finset.mem_image.mp heR
    exact lHoriz_ne_lRung _ p.2 k heq.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h ↦ Prod.ext
      (Fin.ext (lHoriz_inj (by omega) (by omega) h).1) (lHoriz_inj (by omega) (by omega) h).2,
    Finset.card_image_of_injective _ fun _ _ ↦ lRung_inj]; simp; omega

private lemma edgeDist_lHoriz {n : ℕ} (hn : 1 ≤ n) (w : Fin n × Fin 2) (i : ℕ) (hi : i + 1 < n)
    (b : Fin 2) : (pathGraph n □ pathGraph 2).edgeDist w (lHoriz i hi b) =
      ((i - w.1.val) + (w.1.val - (i + 1))) + natDist w.2.val b.val := by
  rw [lHoriz, edgeDist_mk, dist_ladder hn, dist_ladder hn]; dsimp only [natDist]; omega

private lemma edgeDist_lRung {n : ℕ} (hn : 1 ≤ n) (w : Fin n × Fin 2) (k : Fin n) :
    (pathGraph n □ pathGraph 2).edgeDist w (lRung k) = natDist w.1.val k.val := by
  have := w.2.isLt; rw [lRung, edgeDist_mk, dist_ladder hn, dist_ladder hn]; dsimp [natDist]; omega

private def ladderEdgeDistComp {n : ℕ} (w : Fin n × Fin 2) (e : Sym2 (Fin n × Fin 2)) : ℕ :=
  let d := fun x y : Fin n × Fin 2 ↦ natDist x.1.val y.1.val + natDist x.2.val y.2.val
  e.lift ⟨fun x y ↦ min (d w x) (d w y), fun _ _ ↦ min_comm _ _⟩

private lemma ladderEdgeDistComp_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n × Fin 2)
    (e : Sym2 (Fin n × Fin 2)) :
    (pathGraph n □ pathGraph 2).edgeDist w e = ladderEdgeDistComp w e := by
  induction e using Sym2.ind with | _ x y => simp [ladderEdgeDistComp, dist_ladder hn]

private def ladderEdges (n : ℕ) : List (Sym2 (Fin n × Fin 2)) :=
  ((List.finRange (n - 1)).flatMap fun i ↦
    [lHoriz i.val (by have := i.isLt; omega) 0, lHoriz i.val (by have := i.isLt; omega) 1]) ++
    (List.finRange n).map lRung

private lemma mem_ladder_edgeSet_iff (n : ℕ) (e : Sym2 (Fin n × Fin 2)) :
    e ∈ (pathGraph n □ pathGraph 2).edgeSet ↔ e ∈ ladderEdges n := by
  simp only [ladderEdges, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  refine ⟨fun he ↦ (exists_ladder_edge he).imp
      (fun ⟨i, hi, b, h⟩ ↦ ⟨⟨i, by omega⟩, by
        subst h; rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp⟩)
      (fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩), ?_⟩
  rintro (⟨_, rfl | rfl⟩ | ⟨_, rfl⟩)
  · exact lHoriz_mem_edgeSet _ _ _
  · exact lHoriz_mem_edgeSet _ _ _
  · exact lRung_mem_edgeSet _

private abbrev ladderCheckList {n : ℕ} (L : List (Fin n × Fin 2)) : Bool :=
  edgeListCheck (ladderEdges n) ladderEdgeDistComp L

private lemma ladder_le_of_list {n : ℕ} (hn : 1 ≤ n) (W : Finset (Fin n × Fin 2))
    (L : List (Fin n × Fin 2)) (hWL : ∀ x, x ∈ W ↔ x ∈ L) (hchk : ladderCheckList L = true) :
    veDomEdgeMetricDim (pathGraph n □ pathGraph 2) ≤ W.card :=
  veDomEdgeMetricDim_le_of_edgeListCheck (connected_ladder hn) (mem_ladder_edgeSet_iff n)
    (ladderEdgeDistComp_eq hn) W L hWL hchk

private lemma lower_ladder_of_listCheck {n k : ℕ} (hn : 2 ≤ n)
    (hk : k ≤ Fintype.card (Fin n × Fin 2))
    (hall : ∀ L : List (Fin n × Fin 2), L.length = k → ladderCheckList L = false) :
    k + 1 ≤ veDomEdgeMetricDim (pathGraph n □ pathGraph 2) := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim (pathGraph n □ pathGraph 2)
  by_contra hlt
  have hno : ¬ ∃ T : Finset (Fin n × Fin 2),
      T.card = k ∧ IsVEDomEdgeGenerator (pathGraph n □ pathGraph 2) (T : Set _) := by
    rintro ⟨T, hTcard, hTgen⟩; obtain ⟨L, hLnodup, rfl⟩ := T.exists_list_nodup_eq
    have hset : (({x | x ∈ L} : Set (Fin n × Fin 2))) = (L.toFinset : Set (Fin n × Fin 2)) := by
      ext x; simp
    rw [← hset, isVEDomEdgeGenerator_of_edgeListCheck_iff (connected_ladder (by omega))
      (mem_ladder_edgeSet_iff n) (ladderEdgeDistComp_eq (by omega))] at hTgen
    rw [List.toFinset_card_of_nodup hLnodup] at hTcard
    exact Bool.false_ne_true ((hall L hTcard).symm.trans hTgen)
  rcases Nat.lt_or_eq_of_le (show S.card ≤ k by omega) with hlt' | heq'
  · exact not_isVEDomEdgeGenerator_of_card_lt (by simpa using hk) hno hlt' hS
  · exact hno ⟨S, heq', hS⟩

/-! #### Proposition 9: `veDomNum (pathGraph n □ pathGraph 2) = (n + 2) / 3` -/

private def ladderVEDomWitness (n : ℕ) (hn : 1 ≤ n) : Finset (Fin n × Fin 2) :=
  (Finset.range ((n + 2) / 3)).image fun m ↦
    (⟨min (n - 1) (3 * m + 1), by omega⟩, ⟨m % 2, by omega⟩)

private lemma card_ladderVEDomWitness {n : ℕ} (hn : 1 ≤ n) :
    (ladderVEDomWitness n hn).card = (n + 2) / 3 := by
  rw [ladderVEDomWitness, Finset.card_image_of_injOn, Finset.card_range]
  intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
  have h1 := congrArg (fun p : Fin n × Fin 2 ↦ p.1.val) heq; dsimp only at h1; omega

private lemma isIsolatingSet_ladderVEDomWitness {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n □ pathGraph 2).IsIsolatingSet (ladderVEDomWitness n hn : Set (Fin n × Fin 2)) := by
  have hconn := connected_ladder hn
  have hmem : ∀ m < (n + 2) / 3,
      (⟨min (n - 1) (3 * m + 1), by omega⟩, (⟨m % 2, by omega⟩ : Fin 2)) ∈
        ladderVEDomWitness n hn := fun m hm ↦ Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  rintro ⟨e, he⟩; rcases exists_ladder_edge he with ⟨i, hi, b, rfl⟩ | ⟨k, rfl⟩
  · have hb_lt := b.isLt; let m₀ := (i + 1) / 3
    by_cases hpar : m₀ % 2 = b.val
    · refine ⟨_, hmem m₀ (by omega), ?_⟩
      rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_lHoriz hn]; dsimp [m₀, natDist]; omega
    · by_cases hdiv : i + 1 = 3 * m₀
      · let m := m₀ - 1; refine ⟨_, hmem m (by dsimp [m, m₀]; omega), ?_⟩
        rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_lHoriz hn]
        dsimp only [m, m₀, natDist] at *; omega
      · refine ⟨_, hmem m₀ (by omega), ?_⟩
        rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_lHoriz hn]
        dsimp only [m₀, natDist] at *; omega
  · have hk := k.isLt; let m := k.val / 3; refine ⟨_, hmem m (by omega), ?_⟩
    rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_lRung hn]; dsimp [m, natDist]; omega

/-- For `1 ≤ n`, the vertex-edge domination number of `pathGraph n □ pathGraph 2` equals
`(n + 2) / 3`. -/
theorem veDomNum_pathGraph_boxProd_pathGraph_two {n : ℕ} (hn : 1 ≤ n) :
    veDomNum (pathGraph n □ pathGraph 2) = (n + 2) / 3 := by
  refine le_antisymm
    ((veDomNum_le_of_isIsolatingSet (isIsolatingSet_ladderVEDomWitness hn)).trans_eq
      (card_ladderVEDomWitness hn)) ?_
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomNum (pathGraph n □ pathGraph 2)
  have hconn := connected_ladder hn; let S₁ : Finset (Fin n) := S.image Prod.fst
  have hdom : (pathGraph n).IsDominatingSet (S₁ : Set (Fin n)) := by
    rw [isDominatingSet_iff]; intro k hk
    obtain ⟨w, hwS, hve⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge _ _).mp hS
      ⟨lRung k, lRung_mem_edgeSet k⟩
    have hw1 : w.1 ∈ S₁ := Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hwS)
    have hne : w.1.val ≠ k.val := fun h ↦ hk (Fin.ext h ▸ hw1)
    rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_lRung hn] at hve
    exact ⟨w.1, hw1, pathGraph_adj.mpr (by dsimp only [natDist] at hve; omega)⟩
  calc (n + 2) / 3 = (pathGraph n).dominationNumber := (dominationNumber_pathGraph hn).symm
    _ ≤ S₁.card := (pathGraph n).dominationNumber_le_of_isDominatingSet hdom
    _ ≤ S.card := Finset.card_image_le
    _ = veDomNum (pathGraph n □ pathGraph 2) := hcard

/-- Rational ceiling form: $\gamma_{ve}(P_n \mathbin{\square} P_2) = \lceil n / 3 \rceil$ for
`1 ≤ n`. -/
theorem veDomNum_pathGraph_boxProd_pathGraph_two_eq_ceil {n : ℕ} (hn : 1 ≤ n) :
    veDomNum (pathGraph n □ pathGraph 2) = Nat.ceil ((n : ℚ) / 3) := by
  rw [veDomNum_pathGraph_boxProd_pathGraph_two hn, nat_ceil_div_three]

/-! #### Ladder $\gamma_{emd}$ Regimes, Counterexample at `n = 3`, and `7 ≤ n` Theorem -/

/-- For `n = 1`, `veDomEdgeMetricDim (pathGraph 1 □ pathGraph 2) = 1`. -/
theorem veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_one :
    veDomEdgeMetricDim (pathGraph 1 □ pathGraph 2) = 1 :=
  le_antisymm ((ladder_le_of_list (by omega) {(0, 0)} [(0, 0)] (fun _ ↦ by simp)
    (by decide)).trans_eq (by decide))
    ((veDomNum_pathGraph_boxProd_pathGraph_two (n := 1) (by omega)).symm.trans_le
      (veDomNum_le_veDomEdgeMetricDim _))

private lemma veDomEdgeMetricDim_ladder_two :
    veDomEdgeMetricDim (pathGraph 2 □ pathGraph 2) = 2 :=
  le_antisymm ((ladder_le_of_list (by omega) {(0, 0), (1, 0)} [(0, 0), (1, 0)] (fun _ ↦ by simp)
    (by decide)).trans_eq (by decide))
    (lower_ladder_of_listCheck (by omega) (by decide) fun L hL ↦ by
      rcases L with _ | ⟨a, _ | _⟩ <;> simp at hL; revert a; decide)

/-- Counterexample to the `n = 3` case of the ladder $\gamma_{emd}$ theorem: on `P_3 □ P_2`, the
2-element set `{(0, 0), (2, 0)}` (`{u_1, u_3}`) simultaneously vertex-edge dominates and resolves
all seven edges, so `veDomEdgeMetricDim (pathGraph 3 □ pathGraph 2) = 2`. -/
theorem veDomEdgeMetricDim_pathGraph_three_boxProd_two :
    veDomEdgeMetricDim (pathGraph 3 □ pathGraph 2) = 2 :=
  le_antisymm ((ladder_le_of_list (by omega) {(0, 0), (2, 0)} [(0, 0), (2, 0)] (fun _ ↦ by simp)
    (by decide)).trans_eq (by decide))
    (lower_ladder_of_listCheck (by omega) (by decide) fun L hL ↦ by
      rcases L with _ | ⟨a, _ | _⟩ <;> simp at hL; revert a; decide)

/-- Explicit refutation of the compiled `n = 3` claim $\gamma_{emd}(P_3 \mathbin{\square} P_2) =
3$. -/
theorem veDomEdgeMetricDim_pathGraph_three_boxProd_two_ne_three :
    veDomEdgeMetricDim (pathGraph 3 □ pathGraph 2) ≠ 3 := by
  rw [veDomEdgeMetricDim_pathGraph_three_boxProd_two]; decide

/-- For `2 ≤ n` and `n ≤ 3`, `veDomEdgeMetricDim (pathGraph n □ pathGraph 2) = 2`. -/
theorem veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_of_two_le_of_le_three {n : ℕ}
    (hn2 : 2 ≤ n) (hn3 : n ≤ 3) : veDomEdgeMetricDim (pathGraph n □ pathGraph 2) = 2 := by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
  · exact veDomEdgeMetricDim_ladder_two
  · exact veDomEdgeMetricDim_pathGraph_three_boxProd_two

/-- On `pathGraph 5 □ pathGraph 2`, `{u_1, u_5, v_5}` (`{(0, 0), (4, 0), (4, 1)}`) fails to
vertex-edge dominate `s((1, 1), (2, 1))` (`v_2 v_3`). -/
theorem not_isIsolatingSet_pathGraph_five_boxProd_two_paper_witness :
    ¬ (pathGraph 5 □ pathGraph 2).IsIsolatingSet
      (({(0, 0), (4, 0), (4, 1)} : Finset (Fin 5 × Fin 2)) : Set (Fin 5 × Fin 2)) := by
  intro hiso
  obtain ⟨w, hw, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge _ _).mp hiso
    ⟨lHoriz 1 (by decide) 1, lHoriz_mem_edgeSet 1 (by decide) 1⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> exact absurd hdom (by decide)

/-- For `4 ≤ n` and `n ≤ 6`, `veDomEdgeMetricDim (pathGraph n □ pathGraph 2) = 3`. -/
theorem veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_of_four_le_of_le_six {n : ℕ}
    (hn4 : 4 ≤ n) (hn6 : n ≤ 6) : veDomEdgeMetricDim (pathGraph n □ pathGraph 2) = 3 := by
  have h3 : ∀ {m : ℕ} (hm : 2 ≤ m), (3 ≤ Fintype.card (Fin m × Fin 2)) →
      ∀ L₀ : List (Fin m × Fin 2), (∀ x, x ∈ L₀ → True) → L₀.length = 3 →
      ladderCheckList L₀ = true →
      (∀ a b : Fin m × Fin 2, ladderCheckList [a, b] = false) →
      veDomEdgeMetricDim (pathGraph m □ pathGraph 2) = 3 := fun hm _ L₀ _ hlen hchk hall ↦
    le_antisymm ((ladder_le_of_list (by omega) L₀.toFinset L₀ (fun _ ↦ by simp) hchk).trans
      ((List.toFinset_card_le L₀).trans_eq hlen))
      (lower_ladder_of_listCheck hm (by simp; omega) fun L hL ↦ by
        rcases L with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hL; exact hall a b)
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl
  · exact h3 (by omega) (by decide) [(0, 0), (3, 0), (3, 1)] (fun _ _ ↦ trivial) rfl
      (by decide) (by decide)
  · exact h3 (by omega) (by decide) [(0, 0), (4, 0), (2, 1)] (fun _ _ ↦ trivial) rfl
      (by decide) (by decide)
  · exact h3 (by omega) (by decide) [(1, 0), (5, 0), (4, 1)] (fun _ _ ↦ trivial) rfl
      (by decide) (by decide)

private lemma ladder_horiz_ne_rung_probe {n i : ℕ} (hn : 7 ≤ n) (hi : i + 1 < n) (b : Fin 2)
    (k : Fin n)
    (hd₀ : (pathGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) (lHoriz i hi b) =
      (pathGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) (lRung k))
    (hd₁ : (pathGraph n □ pathGraph 2).edgeDist (⟨4, by omega⟩, 1) (lHoriz i hi b) =
      (pathGraph n □ pathGraph 2).edgeDist (⟨4, by omega⟩, 1) (lRung k))
    (hd₂ : (pathGraph n □ pathGraph 2).edgeDist (⟨min (n - 1) 7, by omega⟩, 0) (lHoriz i hi b) =
      (pathGraph n □ pathGraph 2).edgeDist (⟨min (n - 1) 7, by omega⟩, 0) (lRung k)) : False := by
  have hn1 : 1 ≤ n := by omega
  have := k.isLt; have := b.isLt; rw [edgeDist_lHoriz hn1, edgeDist_lRung hn1] at hd₀ hd₁ hd₂
  dsimp only [natDist, Fin.val_zero, Fin.val_one] at hd₀ hd₁ hd₂; omega

private lemma ladder_eq_of_three_probe_eq {n : ℕ} (hn : 7 ≤ n) {e₁ e₂ : Sym2 (Fin n × Fin 2)}
    (he₁ : e₁ ∈ (pathGraph n □ pathGraph 2).edgeSet)
    (he₂ : e₂ ∈ (pathGraph n □ pathGraph 2).edgeSet)
    (hd₀ : (pathGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) e₁ =
      (pathGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) e₂)
    (hd₁ : (pathGraph n □ pathGraph 2).edgeDist (⟨4, by omega⟩, 1) e₁ =
      (pathGraph n □ pathGraph 2).edgeDist (⟨4, by omega⟩, 1) e₂)
    (hd₂ : (pathGraph n □ pathGraph 2).edgeDist (⟨min (n - 1) 7, by omega⟩, 0) e₁ =
      (pathGraph n □ pathGraph 2).edgeDist (⟨min (n - 1) 7, by omega⟩, 0) e₂) : e₁ = e₂ := by
  have hn1 : 1 ≤ n := by omega
  rcases exists_ladder_edge he₁ with ⟨i, hi, b₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases exists_ladder_edge he₂ with ⟨j, hj, b₂, rfl⟩ | ⟨k₂, rfl⟩
  · have := b₁.isLt; have := b₂.isLt; rw [edgeDist_lHoriz hn1, edgeDist_lHoriz hn1] at hd₀ hd₁ hd₂
    dsimp only [natDist, Fin.val_zero, Fin.val_one] at hd₀ hd₁ hd₂
    have hij : i = j := by omega
    have hb : b₁ = b₂ := Fin.ext (by omega)
    subst hij hb; rfl
  · exact (ladder_horiz_ne_rung_probe hn hi b₁ k₂ hd₀ hd₁ hd₂).elim
  · exact (ladder_horiz_ne_rung_probe hn hj b₂ k₁ hd₀.symm hd₁.symm hd₂.symm).elim
  · have := k₁.isLt; have := k₂.isLt; rw [edgeDist_lRung hn1, edgeDist_lRung hn1] at hd₀ hd₁
    dsimp only [natDist] at hd₀ hd₁; exact congrArg lRung (Fin.ext (by omega))

private lemma isEdgeMetricGenerator_ladderVEDomWitness {n : ℕ} (hn : 7 ≤ n) :
    (pathGraph n □ pathGraph 2).IsEdgeMetricGenerator
      (ladderVEDomWitness n (by omega) : Set (Fin n × Fin 2)) := by
  have hn1 : 1 ≤ n := by omega
  rw [(connected_ladder hn1).isEdgeMetricGenerator_iff_dist]
  intro e₁ e₂ hne; by_contra hnot; push Not at hnot
  have hm0 : (⟨1, by omega⟩, (0 : Fin 2)) ∈ ladderVEDomWitness n hn1 :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega),
      Prod.ext (Fin.ext (by dsimp; omega)) rfl⟩
  have hm1 : (⟨4, by omega⟩, (1 : Fin 2)) ∈ ladderVEDomWitness n hn1 :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega),
      Prod.ext (Fin.ext (by dsimp; omega)) rfl⟩
  have hm2 : (⟨min (n - 1) 7, by omega⟩, (0 : Fin 2)) ∈ ladderVEDomWitness n hn1 :=
    Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by omega), Prod.ext rfl rfl⟩
  exact hne (Subtype.ext (ladder_eq_of_three_probe_eq hn e₁.2 e₂.2
    (hnot _ hm0) (hnot _ hm1) (hnot _ hm2)))

/-- For `7 ≤ n`, `veDomEdgeMetricDim (pathGraph n □ pathGraph 2)` equals `(n + 2) / 3`. -/
theorem veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_eq_div_of_seven_le {n : ℕ}
    (hn : 7 ≤ n) : veDomEdgeMetricDim (pathGraph n □ pathGraph 2) = (n + 2) / 3 := by
  have hn1 : 1 ≤ n := by omega
  exact le_antisymm
    ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
      ⟨isIsolatingSet_ladderVEDomWitness hn1,
        isEdgeMetricGenerator_ladderVEDomWitness hn⟩).trans_eq (card_ladderVEDomWitness hn1))
    ((veDomNum_pathGraph_boxProd_pathGraph_two hn1).symm.trans_le
      (veDomNum_le_veDomEdgeMetricDim _))

/-- For `7 ≤ n`, `veDomEdgeMetricDim (pathGraph n □ pathGraph 2)` equals
`veDomNum (pathGraph n □ pathGraph 2)`. -/
theorem veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    veDomEdgeMetricDim (pathGraph n □ pathGraph 2) =
      veDomNum (pathGraph n □ pathGraph 2) := by
  rw [veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_eq_div_of_seven_le hn,
    veDomNum_pathGraph_boxProd_pathGraph_two (by omega)]

/-- Rational ceiling form of `veDomEdgeMetricDim (pathGraph n □ pathGraph 2)` for `7 ≤ n`:
$\gamma_{emd}(P_n \mathbin{\square} P_2) = \lceil n / 3 \rceil$. -/
theorem veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_eq_ceil_of_seven_le {n : ℕ}
    (hn : 7 ≤ n) :
    veDomEdgeMetricDim (pathGraph n □ pathGraph 2) = Nat.ceil ((n : ℚ) / 3) := by
  rw [veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_eq_div_of_seven_le hn, nat_ceil_div_three]

/-- Sharp repaired classification of the vertex-edge dominant edge metric dimension of the ladder
graph `pathGraph n □ pathGraph 2` for all `1 ≤ n`. -/
theorem veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two {n : ℕ} (hn : 1 ≤ n) :
    veDomEdgeMetricDim (pathGraph n □ pathGraph 2) =
      if n = 1 then 1
      else if n ≤ 3 then 2
      else if n ≤ 6 then 3
      else (n + 2) / 3 := by
  split_ifs with h1 h3 h6
  · subst h1; exact veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_one
  · exact veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_of_two_le_of_le_three (by omega) h3
  · exact veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_of_four_le_of_le_six (by omega) h6
  · exact veDomEdgeMetricDim_pathGraph_boxProd_pathGraph_two_eq_div_of_seven_le (by omega)

end LadderGraph

/-! ### 3. Prism Graph `cycleGraph n □ pathGraph 2` (`3 ≤ n`) -/

section PrismGraph

private lemma connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma connected_prism {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n □ pathGraph 2).Connected :=
  (connected_cycleGraph_of_three_le hn).boxProd connected_pathGraph_two

private lemma fin_val_one_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_neg_of_ne_zero {n : ℕ} [NeZero n] {z : Fin n} (hz : z ≠ 0) :
    (-z).val = n - z.val := by
  have hz_ne : z.val ≠ 0 := by have h0 := Fin.val_ne_of_ne hz; rwa [Fin.val_zero] at h0
  have := z.isLt; have hadd : (⟨n - z.val, by omega⟩ : Fin n) + z = 0 :=
    Fin.ext (by rw [Fin.val_add, Fin.val_zero]; simp [show n - z.val + z.val = n by omega])
  exact congrArg Fin.val (eq_neg_of_add_eq_zero_left hadd).symm

private def cycDistNat (n a b : ℕ) : ℕ := min (natDist a b) (n - natDist a b)

private lemma cycDistNat_comm (n a b : ℕ) : cycDistNat n a b = cycDistNat n b a := by
  dsimp only [cycDistNat, natDist]; omega

private lemma dist_cycleGraph_eq_cycDistNat {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    (cycleGraph n).dist x y = cycDistNat n x.val y.val := by
  wlog hle : x.val ≤ y.val generalizing x y
  · rw [dist_comm, this y x (by omega), cycDistNat_comm]
  have : NeZero n := ⟨by omega⟩
  rw [dist_cycleGraph, cycDistNat]; by_cases hxy : x = y
  · subst hxy; simp [natDist]
  · have hsub : (y - x).val = y.val - x.val := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hle)
    have hneg : (x - y).val = n - (y.val - x.val) := by
      rw [show x - y = -(y - x) from (neg_sub y x).symm,
        fin_val_neg_of_ne_zero (sub_ne_zero.mpr (Ne.symm hxy)), hsub]
    change min (x - y).val (y - x).val = _; rw [hsub, hneg]; dsimp only [natDist]; omega

private lemma dist_prism {n : ℕ} (hn : 3 ≤ n) (x y : Fin n × Fin 2) :
    (cycleGraph n □ pathGraph 2).dist x y =
      cycDistNat n x.1.val y.1.val + natDist x.2.val y.2.val := by
  rw [dist_boxProd (connected_cycleGraph_of_three_le hn) connected_pathGraph_two,
    dist_cycleGraph_eq_cycDistNat hn, dist_pathGraph_two]

private def pHoriz {n : ℕ} [NeZero n] (i : Fin n) (b : Fin 2) : Sym2 (Fin n × Fin 2) :=
  s((i, b), (i + 1, b))
private def pRung {n : ℕ} (k : Fin n) : Sym2 (Fin n × Fin 2) := s((k, 0), (k, 1))
private lemma pHoriz_mem_edgeSet {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) (b : Fin 2) :
    pHoriz i b ∈ (cycleGraph n □ pathGraph 2).edgeSet :=
  boxProd_adj_left.mpr (TauCeti.cycleGraph_adj_add_one hn i)
private lemma pRung_mem_edgeSet {n : ℕ} (k : Fin n) :
    pRung k ∈ (cycleGraph n □ pathGraph 2).edgeSet :=
  boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl rfl))

private lemma exists_prism_edge {n : ℕ} [NeZero n] {e : Sym2 (Fin n × Fin 2)}
    (he : e ∈ (cycleGraph n □ pathGraph 2).edgeSet) :
    (∃ (i : Fin n) (b : Fin 2), e = pHoriz i b) ∨ ∃ k : Fin n, e = pRung k := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    rcases boxProd_adj.mp he with ⟨hadj, hb⟩ | ⟨hadj, hk⟩
    · dsimp only at hadj hb; subst hb
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact Or.inl ⟨x₁, x₂, rfl⟩
      · exact Or.inl ⟨y₁, x₂, Sym2.eq_swap⟩
    · dsimp only at hadj hk; subst hk
      rcases fin2_eq_zero_or_one x₂ with rfl | rfl <;>
        rcases fin2_eq_zero_or_one y₂ with rfl | rfl
      · exact absurd hadj (by decide)
      · exact Or.inr ⟨x₁, rfl⟩
      · exact Or.inr ⟨x₁, Sym2.eq_swap⟩
      · exact absurd hadj (by decide)

private lemma pHoriz_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i₁ i₂ : Fin n} {b₁ b₂ : Fin 2}
    (heq : pHoriz i₁ b₁ = pHoriz i₂ b₂) : i₁ = i₂ ∧ b₁ = b₂ := by
  rw [pHoriz, pHoriz] at heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Prod.mk.inj h1
  · exfalso; have hi1 : i₁ = i₂ + 1 := congrArg Prod.fst h1
    have hi2 : i₁ + 1 = i₂ := congrArg Prod.fst h2
    have hv := congrArg Fin.val (show (1 : Fin n) + 1 = 0 by
      calc (1 : Fin n) + 1 = (i₂ + 1 + 1) - i₂ := by abel
        _ = 0 := by rw [← hi1, hi2, sub_self])
    rw [Fin.val_add, fin_val_one_of_three_le hn, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega

private lemma pRung_inj {n : ℕ} {k₁ k₂ : Fin n} (heq : pRung k₁ = pRung k₂) : k₁ = k₂ := by
  rw [pRung, pRung] at heq
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Prod.fst h

private lemma pHoriz_ne_pRung {n : ℕ} [NeZero n] (i : Fin n) (b : Fin 2) (k : Fin n) :
    pHoriz i b ≠ pRung k := fun heq ↦ by
  rw [pHoriz, pRung] at heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    { have hb1 := congrArg Prod.snd h1; have hb2 := congrArg Prod.snd h2
      dsimp only at hb1 hb2; exact absurd (hb1.symm.trans hb2) (by decide) }

/-- For `3 ≤ n`, the prism graph `cycleGraph n □ pathGraph 2` has `3 * n` edges. -/
theorem card_edgeFinset_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n □ pathGraph 2).edgeFinset.card = 3 * n := by
  have : NeZero n := ⟨by omega⟩
  let H : Finset (Sym2 (Fin n × Fin 2)) :=
    (Finset.univ : Finset (Fin n × Fin 2)).image fun p ↦ pHoriz p.1 p.2
  let R : Finset (Sym2 (Fin n × Fin 2)) := (Finset.univ : Finset (Fin n)).image pRung
  have hunion : (cycleGraph n □ pathGraph 2).edgeFinset = H ∪ R := by
    ext e; simp only [mem_edgeFinset, Finset.mem_union, H, R, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun he ↦ (exists_prism_edge he).imp
        (fun ⟨i, b, h⟩ ↦ ⟨(i, b), h.symm⟩) (fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩),
      fun h ↦ h.elim (fun ⟨p, hp⟩ ↦ hp ▸ pHoriz_mem_edgeSet hn p.1 p.2)
        (fun ⟨k, hk⟩ ↦ hk ▸ pRung_mem_edgeSet k)⟩
  have hdisj : Disjoint H R := Finset.disjoint_left.mpr fun _ heH heR ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heH; obtain ⟨k, _, heq⟩ := Finset.mem_image.mp heR
    exact pHoriz_ne_pRung p.1 p.2 k heq.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h ↦ Prod.ext (pHoriz_inj hn h).1 (pHoriz_inj hn h).2,
    Finset.card_image_of_injective _ fun _ _ ↦ pRung_inj]
  simp; omega

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [Fin.val_add, fin_val_one_of_three_le hn]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [show i.val + 1 = n by have := i.isLt; omega, Nat.mod_self]

private def cycHorizNat (n a i : ℕ) : ℕ :=
  min ((i - a) + (a - (i + 1))) (n - 1 - ((i - a) + (a - (i + 1))))

private lemma edgeDist_pHoriz {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n × Fin 2) (i : Fin n)
    (b : Fin 2) : (cycleGraph n □ pathGraph 2).edgeDist w (pHoriz i b) =
      cycHorizNat n w.1.val i.val + natDist w.2.val b.val := by
  have := w.1.isLt; have := i.isLt
  rw [pHoriz, edgeDist_mk, dist_prism hn, dist_prism hn, fin_add_one_val hn]
  dsimp only [cycHorizNat, cycDistNat, natDist]; split_ifs <;> omega

private lemma edgeDist_pRung {n : ℕ} (hn : 3 ≤ n) (w : Fin n × Fin 2) (k : Fin n) :
    (cycleGraph n □ pathGraph 2).edgeDist w (pRung k) = cycDistNat n w.1.val k.val := by
  have := w.2.isLt; rw [pRung, edgeDist_mk, dist_prism hn, dist_prism hn]; dsimp [natDist]; omega

private lemma cycDistNat_zero_spec {n k : ℕ} (hk : k < n) :
    2 * cycDistNat n 0 k ≤ n ∧ (cycDistNat n 0 k = k ∨ k + cycDistNat n 0 k = n) := by
  dsimp only [cycDistNat, natDist]; omega

private lemma cycDistNat_spec {n a k : ℕ} (ha : a < n) (hk : k < n) :
    2 * cycDistNat n a k ≤ n ∧ (k + cycDistNat n a k = a ∨ a + cycDistNat n a k = k ∨
      k + cycDistNat n a k = n + a ∨ a + cycDistNat n a k = n + k) := by
  dsimp only [cycDistNat, natDist]; omega

private lemma cycHorizNat_zero_spec {n i : ℕ} (hi : i < n) :
    2 * cycHorizNat n 0 i + 1 ≤ n ∧ (cycHorizNat n 0 i = i ∨ i + cycHorizNat n 0 i + 1 = n) := by
  dsimp only [cycHorizNat]; omega

private lemma cycHorizNat_spec {n a i : ℕ} (ha : a < n) (hi : i < n) :
    2 * cycHorizNat n a i + 1 ≤ n ∧
      ((2 * i + 1) + (2 * cycHorizNat n a i + 1) = 2 * a ∨
        2 * a + (2 * cycHorizNat n a i + 1) = 2 * i + 1 ∨
        (2 * i + 1) + (2 * cycHorizNat n a i + 1) = 2 * n + 2 * a ∨
        2 * a + (2 * cycHorizNat n a i + 1) = 2 * n + (2 * i + 1)) := by
  dsimp only [cycHorizNat]; omega

private lemma cycDistNat_inj {n a k₁ k₂ : ℕ} (ha0 : 0 < a) (han : 2 * a < n)
    (hk₁ : k₁ < n) (hk₂ : k₂ < n) (h0 : cycDistNat n 0 k₁ = cycDistNat n 0 k₂)
    (ha : cycDistNat n a k₁ = cycDistNat n a k₂) : k₁ = k₂ := by
  rcases cycDistNat_zero_spec hk₁ with ⟨_, h10 | h10⟩ <;>
    rcases cycDistNat_zero_spec hk₂ with ⟨_, h20 | h20⟩
  · omega
  · rcases cycDistNat_spec (by omega) hk₁ (a := a) with ⟨_, _ | _ | _ | _⟩ <;>
      rcases cycDistNat_spec (by omega) hk₂ (a := a) with ⟨_, _ | _ | _ | _⟩ <;> omega
  · rcases cycDistNat_spec (by omega) hk₁ (a := a) with ⟨_, _ | _ | _ | _⟩ <;>
      rcases cycDistNat_spec (by omega) hk₂ (a := a) with ⟨_, _ | _ | _ | _⟩ <;> omega
  · omega

private lemma cycHorizNat_inj {n a i j : ℕ} (ha0 : 0 < a) (han : 2 * a < n)
    (hi : i < n) (hj : j < n) (h0 : cycHorizNat n 0 i = cycHorizNat n 0 j)
    (ha : cycHorizNat n a i = cycHorizNat n a j) : i = j := by
  rcases cycHorizNat_zero_spec hi with ⟨_, h10 | h10⟩ <;>
    rcases cycHorizNat_zero_spec hj with ⟨_, h20 | h20⟩
  · omega
  · rcases cycHorizNat_spec (by omega) hi (a := a) with ⟨_, _ | _ | _ | _⟩ <;>
      rcases cycHorizNat_spec (by omega) hj (a := a) with ⟨_, _ | _ | _ | _⟩ <;> omega
  · rcases cycHorizNat_spec (by omega) hi (a := a) with ⟨_, _ | _ | _ | _⟩ <;>
      rcases cycHorizNat_spec (by omega) hj (a := a) with ⟨_, _ | _ | _ | _⟩ <;> omega
  · omega

private def prismEdgeDistComp {n : ℕ} (w : Fin n × Fin 2) (e : Sym2 (Fin n × Fin 2)) : ℕ :=
  let d := fun x y : Fin n × Fin 2 ↦ cycDistNat n x.1.val y.1.val + natDist x.2.val y.2.val
  e.lift ⟨fun x y ↦ min (d w x) (d w y), fun _ _ ↦ min_comm _ _⟩

private lemma prismEdgeDistComp_eq {n : ℕ} (hn : 3 ≤ n) (w : Fin n × Fin 2)
    (e : Sym2 (Fin n × Fin 2)) :
    (cycleGraph n □ pathGraph 2).edgeDist w e = prismEdgeDistComp w e := by
  induction e using Sym2.ind with | _ x y => simp [prismEdgeDistComp, dist_prism hn]

private def prismEdges (n : ℕ) [NeZero n] : List (Sym2 (Fin n × Fin 2)) :=
  ((List.finRange n).flatMap fun i ↦ [pHoriz i 0, pHoriz i 1]) ++ (List.finRange n).map pRung

private lemma mem_prism_edgeSet_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : Sym2 (Fin n × Fin 2)) :
    e ∈ (cycleGraph n □ pathGraph 2).edgeSet ↔ e ∈ prismEdges n := by
  simp only [prismEdges, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
  refine ⟨fun he ↦ (exists_prism_edge he).imp
      (fun ⟨i, b, h⟩ ↦ ⟨i, by subst h; rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp⟩)
      (fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩), ?_⟩
  rintro (⟨i, rfl | rfl⟩ | ⟨k, rfl⟩)
  · exact pHoriz_mem_edgeSet hn i 0
  · exact pHoriz_mem_edgeSet hn i 1
  · exact pRung_mem_edgeSet k

private abbrev prismCheckList {n : ℕ} [NeZero n] (L : List (Fin n × Fin 2)) : Bool :=
  edgeListCheck (prismEdges n) prismEdgeDistComp L

private lemma prism_le_of_list {n : ℕ} [NeZero n] (hn : 3 ≤ n) (W : Finset (Fin n × Fin 2))
    (L : List (Fin n × Fin 2)) (hWL : ∀ x, x ∈ W ↔ x ∈ L) (hchk : prismCheckList L = true) :
    veDomEdgeMetricDim (cycleGraph n □ pathGraph 2) ≤ W.card :=
  veDomEdgeMetricDim_le_of_edgeListCheck (connected_prism hn) (mem_prism_edgeSet_iff hn)
    (prismEdgeDistComp_eq hn) W L hWL hchk

/-! #### Proposition 10: `(cycleGraph n □ pathGraph 2).edgeMetricDim = 3` -/

private lemma three_le_edgeMetricDim_prism {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ (cycleGraph n □ pathGraph 2).edgeMetricDim := by
  have : NeZero n := ⟨by omega⟩
  let P := cycleGraph n □ pathGraph 2; have hconn : P.Connected := connected_prism hn
  obtain ⟨S, hcard, hS⟩ := P.exists_finset_card_eq_edgeMetricDim; by_contra hlt
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    obtain ⟨_, hz, _⟩ := hS (show (⟨pRung ⟨0, by omega⟩, pRung_mem_edgeSet _⟩ : P.edgeSet) ≠
        ⟨pRung ⟨1, by omega⟩, pRung_mem_edgeSet _⟩ from
      fun h ↦ absurd (congrArg Fin.val (pRung_inj (congrArg Subtype.val h))) (by dsimp; omega))
    simp at hz
  obtain ⟨u₀, hu₀⟩ := hS_ne
  let v₁ : Fin n × Fin 2 := (u₀.1 - 1, u₀.2); let v₂ : Fin n × Fin 2 := (u₀.1 + 1, u₀.2)
  let v₃ : Fin n × Fin 2 := (u₀.1, 1 - u₀.2)
  have hadj₁ : P.Adj u₀ v₁ := by
    have h := TauCeti.cycleGraph_adj_add_one hn (u₀.1 - 1); rw [sub_add_cancel] at h
    exact boxProd_adj_left.mpr h.symm
  have hadj₂ : P.Adj u₀ v₂ := boxProd_adj_left.mpr (TauCeti.cycleGraph_adj_add_one hn u₀.1)
  have hadj₃ : P.Adj u₀ v₃ := by
    rcases u₀ with ⟨_, b⟩; rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      { dsimp [P, v₃]; rw [boxProd_adj_right]; decide }
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ by
    have h1 : u₀.1 - 1 = u₀.1 + 1 := congrArg Prod.fst h
    have hv := congrArg Fin.val (show (1 : Fin n) + 1 = 0 by
      calc (1 : Fin n) + 1 = (u₀.1 + 1) - (u₀.1 - 1) := by abel
        _ = 0 := by rw [← h1, sub_self])
    rw [Fin.val_add, fin_val_one_of_three_le hn, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hb_ne : u₀.2 ≠ 1 - u₀.2 := by
    rcases fin2_eq_zero_or_one u₀.2 with h | h <;> { rw [h]; decide }
  let e₁ : P.edgeSet := ⟨s(u₀, v₁), hadj₁⟩; let e₂ : P.edgeSet := ⟨s(u₀, v₂), hadj₂⟩
  let e₃ : P.edgeSet := ⟨s(u₀, v₃), hadj₃⟩
  have he₁₂ : e₁ ≠ e₂ := fun h ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun h' ↦ hv₁₂ h'.2) (fun h' ↦ hadj₂.ne h'.1)
  have he₁₃ : e₁ ≠ e₃ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun h' ↦ hb_ne (congrArg Prod.snd h'.2)) (fun h' ↦ hadj₃.ne h'.1)
  have he₂₃ : e₂ ≠ e₃ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun h' ↦ hb_ne (congrArg Prod.snd h'.2)) (fun h' ↦ hadj₃.ne h'.1)
  obtain ⟨w, hw_sub⟩ := Finset.card_le_one_iff_subset_singleton.mp
    (show (S.erase u₀).card ≤ 1 by rw [Finset.card_erase_of_mem hu₀]; dsimp [P] at hcard; omega)
  have hmemS : ∀ z ∈ S, z = u₀ ∨ z = w := fun z hz ↦
    if hzu : z = u₀ then Or.inl hzu
    else Or.inr (Finset.mem_singleton.mp (hw_sub (Finset.mem_erase.mpr ⟨hzu, hz⟩)))
  have htwo_val : ∀ {v}, P.Adj u₀ v →
      P.edgeDist w s(u₀, v) = P.dist w u₀ - 1 ∨ P.edgeDist w s(u₀, v) = P.dist w u₀ := fun hadj ↦ by
    rw [edgeDist_mk]; have := hadj.diff_dist_adj (u := w); omega
  have := htwo_val hadj₁; have := htwo_val hadj₂; have := htwo_val hadj₃
  rw [hconn.isEdgeMetricGenerator_iff_dist] at hS
  have hcoll : P.edgeDist w e₁.1 = P.edgeDist w e₂.1 ∨ P.edgeDist w e₁.1 = P.edgeDist w e₃.1 ∨
      P.edgeDist w e₂.1 = P.edgeDist w e₃.1 := by dsimp only [e₁, e₂, e₃]; omega
  rcases hcoll with hc | hc | hc
  · obtain ⟨z, hz, hne⟩ := hS he₁₂
    rcases hmemS z hz with rfl | rfl <;> [exact hne (by simp [e₁, e₂]); exact hne hc]
  · obtain ⟨z, hz, hne⟩ := hS he₁₃
    rcases hmemS z hz with rfl | rfl <;> [exact hne (by simp [e₁, e₃]); exact hne hc]
  · obtain ⟨z, hz, hne⟩ := hS he₂₃
    rcases hmemS z hz with rfl | rfl <;> [exact hne (by simp [e₂, e₃]); exact hne hc]

private lemma cycHorizNat_zero_add_half {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    cycHorizNat n 0 i + cycHorizNat n ((n + 1) / 2) i = (n + 1) / 2 - 1 ∨
      cycHorizNat n 0 i + cycHorizNat n ((n + 1) / 2) i = n - 1 - (n + 1) / 2 := by
  dsimp only [cycHorizNat]; omega

private lemma prism_horiz_ne_rung_edgeMetric {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i k : Fin n)
    (b : Fin 2)
    (hd₀ : (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) (pHoriz i b) =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) (pRung k))
    (hd₁ : (cycleGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) (pHoriz i b) =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) (pRung k))
    (hd₂ : (cycleGraph n □ pathGraph 2).edgeDist (⟨(n + 1) / 2, by omega⟩, 0) (pHoriz i b) =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨(n + 1) / 2, by omega⟩, 0) (pRung k)) : False := by
  have hi := i.isLt; have hk := k.isLt; have := b.isLt
  rw [edgeDist_pHoriz hn, edgeDist_pRung hn] at hd₀ hd₁ hd₂
  dsimp only [natDist, Fin.val_zero] at hd₀ hd₁ hd₂
  rcases cycHorizNat_zero_spec hi with ⟨_, hi0 | hi0⟩ <;>
    rcases cycDistNat_zero_spec hk with ⟨_, hk0 | hk0⟩ <;>
    rcases cycHorizNat_spec (by omega) hi (a := 1) with ⟨_, _ | _ | _ | _⟩ <;>
    rcases cycDistNat_spec (by omega) hk (a := 1) with ⟨_, _ | _ | _ | _⟩ <;>
    first
    | omega
    | (rcases cycHorizNat_spec (by omega) hi (a := (n + 1) / 2) with ⟨_, _ | _ | _ | _⟩ <;>
        rcases cycDistNat_spec (by omega) hk (a := (n + 1) / 2) with ⟨_, _ | _ | _ | _⟩ <;> omega)

private lemma prism_eq_of_edgeMetric_witness {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {e₁ e₂ : Sym2 (Fin n × Fin 2)}
    (he₁ : e₁ ∈ (cycleGraph n □ pathGraph 2).edgeSet)
    (he₂ : e₂ ∈ (cycleGraph n □ pathGraph 2).edgeSet)
    (hd₀ : (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) e₁ =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) e₂)
    (hd₁ : (cycleGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) e₁ =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨1, by omega⟩, 0) e₂)
    (hd₂ : (cycleGraph n □ pathGraph 2).edgeDist (⟨(n + 1) / 2, by omega⟩, 0) e₁ =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨(n + 1) / 2, by omega⟩, 0) e₂) : e₁ = e₂ := by
  rcases exists_prism_edge he₁ with ⟨i, b₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases exists_prism_edge he₂ with ⟨j, b₂, rfl⟩ | ⟨k₂, rfl⟩
  · have hi := i.isLt; have hj := j.isLt; have := b₁.isLt; have := b₂.isLt
    rw [edgeDist_pHoriz hn, edgeDist_pHoriz hn] at hd₀ hd₁ hd₂
    dsimp only [natDist, Fin.val_zero] at hd₀ hd₁ hd₂
    by_cases hb : b₁ = b₂
    · subst hb
      exact congrArg (pHoriz · b₁) (Fin.ext (cycHorizNat_inj (a := 1) (by omega) (by omega) hi hj
        (by omega) (by omega)))
    · exfalso; have := Fin.val_ne_of_ne hb
      rcases cycHorizNat_zero_add_half hn hi with _ | _ <;>
        rcases cycHorizNat_zero_add_half hn hj with _ | _ <;> omega
  · exact (prism_horiz_ne_rung_edgeMetric hn i k₂ b₁ hd₀ hd₁ hd₂).elim
  · exact (prism_horiz_ne_rung_edgeMetric hn j k₁ b₂ hd₀.symm hd₁.symm hd₂.symm).elim
  · rw [edgeDist_pRung hn, edgeDist_pRung hn] at hd₀ hd₁
    exact congrArg pRung (Fin.ext (cycDistNat_inj (a := 1) (by omega) (by omega)
      k₁.isLt k₂.isLt hd₀ hd₁))

/-- For `3 ≤ n`, the edge metric dimension of `cycleGraph n □ pathGraph 2` equals `3`. -/
theorem edgeMetricDim_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n □ pathGraph 2).edgeMetricDim = 3 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (three_le_edgeMetricDim_prism hn)
  let A : Finset (Fin n × Fin 2) :=
    {(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0), (⟨(n + 1) / 2, by omega⟩, 0)}
  have hgen : (cycleGraph n □ pathGraph 2).IsEdgeMetricGenerator (A : Set _) := by
    rw [(connected_prism hn).isEdgeMetricGenerator_iff_dist]
    intro e₁ e₂ hne; by_contra hnot; push Not at hnot
    exact hne (Subtype.ext (prism_eq_of_edgeMetric_witness hn e₁.2 e₂.2
      (hnot _ (by simp [A])) (hnot _ (by simp [A])) (hnot _ (by simp [A]))))
  exact ((cycleGraph n □ pathGraph 2).edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans
    Finset.card_le_three

/-! #### Proposition 11: `veDomNum (cycleGraph n □ pathGraph 2)` and `n ≡ 3 (mod 6)` Repair -/

private lemma degree_prism_eq_three {n : ℕ} (hn : 3 ≤ n) (x : Fin n × Fin 2) :
    (cycleGraph n □ pathGraph 2).degree x = 3 := by
  rw [degree_boxProd]
  have h1 : (cycleGraph n).degree x.1 = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact cycleGraph_degree_three_le
  have h2 : (pathGraph 2).degree x.2 = 1 := by
    rcases fin2_eq_zero_or_one x.2 with h | h <;> { rw [h]; decide }
  omega

private lemma maxDegree_prism_eq_three {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n □ pathGraph 2).maxDegree = 3 := by
  have : Nonempty (Fin n × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  obtain ⟨w, hw⟩ := (cycleGraph n □ pathGraph 2).exists_maximal_degree_vertex
  exact hw.trans (by convert degree_prism_eq_three hn w)

private def prismVEDomWitness (n : ℕ) (hn : 3 ≤ n) : Finset (Fin n × Fin 2) :=
  let q := (n + 2) / 3 + if n % 6 = 3 then 1 else 0
  (Finset.range q).image fun m ↦ (⟨min (n - 1) (3 * m), by omega⟩, ⟨m % 2, by omega⟩)

private lemma card_prismVEDomWitness {n : ℕ} (hn : 3 ≤ n) :
    (prismVEDomWitness n hn).card = (n + 2) / 3 + if n % 6 = 3 then 1 else 0 := by
  rw [prismVEDomWitness, Finset.card_image_of_injOn, Finset.card_range]
  intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
  have h1 := congrArg (fun p : Fin n × Fin 2 ↦ p.1.val) heq
  dsimp only at h1; split_ifs at hm₁ hm₂ <;> omega

private lemma isIsolatingSet_prismVEDomWitness {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n □ pathGraph 2).IsIsolatingSet
      (prismVEDomWitness n hn : Set (Fin n × Fin 2)) := by
  have : NeZero n := ⟨by omega⟩
  have hconn := connected_prism hn
  let q := (n + 2) / 3 + if n % 6 = 3 then 1 else 0
  have hmem : ∀ m < q,
      (⟨min (n - 1) (3 * m), by omega⟩, (⟨m % 2, by omega⟩ : Fin 2)) ∈ prismVEDomWitness n hn :=
    fun m hm ↦ Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
  have hw0_mem : (⟨0, by omega⟩, (0 : Fin 2)) ∈ prismVEDomWitness n hn := by
    simpa using hmem 0 (by dsimp [q]; split_ifs <;> omega)
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  rintro ⟨e, he⟩; rcases exists_prism_edge he with ⟨i, b, rfl⟩ | ⟨k, rfl⟩
  · have hi := i.isLt; have hb_lt := b.isLt
    by_cases hi0 : i.val = 0 ∨ i.val = n - 1
    · refine ⟨(⟨0, by omega⟩, 0), hw0_mem, ?_⟩
      rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_pHoriz hn]
      dsimp only [cycHorizNat, natDist, Fin.val_zero]; omega
    · push Not at hi0
      by_cases hn2_b0 : i.val = n - 2 ∧ b = 0
      · refine ⟨(⟨0, by omega⟩, 0), hw0_mem, ?_⟩
        have hb0 : b.val = 0 := congrArg Fin.val hn2_b0.2
        rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_pHoriz hn]
        dsimp only [cycHorizNat, natDist, Fin.val_zero]; omega
      · by_cases hn2_mod3 : i.val = n - 2 ∧ b = 1 ∧ n % 6 = 3
        · let m := q - 1
          have hm_q : q = (n + 2) / 3 + 1 := by dsimp [q]; simp [hn2_mod3.2.2]
          have hb1 : b.val = 1 := congrArg Fin.val hn2_mod3.2.1
          refine ⟨_, hmem m (by omega), ?_⟩
          rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_pHoriz hn]
          dsimp only [m, cycHorizNat, natDist]; have := hn2_mod3.2.2; omega
        · let m₀ := (i.val + 1) / 3
          have hm₀_lt : m₀ < q := by dsimp [m₀, q]; split_ifs <;> omega
          by_cases hcov₀ : m₀ % 2 = b.val ∨ i.val ≤ 3 * m₀
          · refine ⟨_, hmem m₀ hm₀_lt, ?_⟩
            rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_pHoriz hn]
            dsimp only [m₀, cycHorizNat, natDist] at *; omega
          · push Not at hcov₀; let m := m₀ + 1
            have hm_lt : m < q := by
              by_cases hi_n2 : i.val = n - 2
              · exfalso; rcases fin2_eq_zero_or_one b with rfl | rfl
                · exact hn2_b0 ⟨hi_n2, rfl⟩
                · exact hn2_mod3 ⟨hi_n2, rfl, by dsimp [m₀, Fin.val_one] at hcov₀; omega⟩
              · dsimp [m, m₀, q]; split_ifs <;> omega
            refine ⟨_, hmem m hm_lt, ?_⟩
            rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_pHoriz hn]
            dsimp only [m, m₀, cycHorizNat, natDist] at *; omega
  · have hk := k.isLt
    by_cases hkn : k.val = n - 1
    · refine ⟨(⟨0, by omega⟩, 0), hw0_mem, ?_⟩
      rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_pRung hn]
      dsimp only [cycDistNat, natDist]; omega
    · let m := (k.val + 1) / 3
      refine ⟨_, hmem m (by dsimp [m, q]; split_ifs <;> omega), ?_⟩
      rw [veDominatesEdge_iff_edgeDist_le_one hconn, edgeDist_pRung hn]
      dsimp only [m, cycDistNat, natDist]; omega

private lemma exists_common_rung_of_cycDist_le_two {n a b : ℕ} (hn : 9 ≤ n) (ha : a < n)
    (hb : b < n) (hd : cycDistNat n a b ≤ 2) :
    ∃ k < n, cycDistNat n a k ≤ 1 ∧ cycDistNat n b k ≤ 1 := by
  wlog hle : a ≤ b generalizing a b
  · obtain ⟨k, hk, h1, h2⟩ := this hb ha (cycDistNat_comm n a b ▸ hd) (by omega)
    exact ⟨k, hk, h2, h1⟩
  by_cases hmid : b - a ≤ 2
  · exact ⟨(a + b) / 2, by omega, by dsimp only [cycDistNat, natDist]; omega,
      by dsimp only [cycDistNat, natDist]; omega⟩
  · by_cases ha0 : a = 0
    · exact ⟨n - 1, by omega, by dsimp only [cycDistNat, natDist] at hd ⊢; omega,
        by dsimp only [cycDistNat, natDist] at hd ⊢; omega⟩
    · exact ⟨0, by omega, by dsimp only [cycDistNat, natDist] at hd ⊢; omega,
        by dsimp only [cycDistNat, natDist] at hd ⊢; omega⟩

private lemma exists_common_horiz_of_cycDist_eq_three {n a b : ℕ} (hn : 9 ≤ n) (ha : a < n)
    (hb : b < n) (hd : cycDistNat n a b = 3) :
    ∃ i < n, cycHorizNat n a i ≤ 1 ∧ cycHorizNat n b i ≤ 1 := by
  wlog hle : a ≤ b generalizing a b
  · obtain ⟨i, hi, h1, h2⟩ := this hb ha (cycDistNat_comm n a b ▸ hd) (by omega)
    exact ⟨i, hi, h2, h1⟩
  by_cases hd3 : b - a = 3
  · exact ⟨a + 1, by omega, by dsimp only [cycHorizNat]; omega, by dsimp only [cycHorizNat]; omega⟩
  · by_cases hbn : b + 1 < n
    · exact ⟨b + 1, hbn, by dsimp only [cycHorizNat, cycDistNat, natDist] at hd ⊢; omega,
        by dsimp only [cycHorizNat, cycDistNat, natDist] at hd ⊢; omega⟩
    · exact ⟨0, by omega, by dsimp only [cycHorizNat, cycDistNat, natDist] at hd ⊢; omega,
        by dsimp only [cycHorizNat, cycDistNat, natDist] at hd ⊢; omega⟩

private lemma sum_fin_succ_sub_and_le {k : ℕ} (f : Fin (k + 1) → ℕ)
    (hmono : ∀ i : Fin k, f i.castSucc ≤ f i.succ) :
    (∑ i : Fin k, (f i.succ - f i.castSucc)) = f (Fin.last k) - f 0 ∧ f 0 ≤ f (Fin.last k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc]
    obtain ⟨ihs, ihl⟩ := ih (fun j ↦ f j.castSucc) (fun i ↦ hmono i.castSucc)
    simp only [Fin.castSucc_zero] at ihs ihl
    have hstep : f (Fin.last m).castSucc ≤ f (Fin.last (m + 1)) := hmono (Fin.last m)
    rw [ihs]; change _ + (f (Fin.last (m + 1)) - _) = _ ∧ _; omega

private lemma alt_nat_fin2 (g : ℕ → Fin 2) :
    ∀ r : ℕ, (∀ i < 2 * r, g (i + 1) ≠ g i) → g (2 * r) = g 0
  | 0, _ => rfl
  | r + 1, h => by
    have ih := congrArg Fin.val (alt_nat_fin2 g r fun i hi ↦ h i (by omega))
    have := Fin.val_ne_of_ne (h (2 * r) (by omega))
    have := Fin.val_ne_of_ne (h (2 * r + 1) (by omega))
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
    have := (g 0).isLt; have := (g (2 * r)).isLt
    have := (g (2 * r + 1)).isLt; have := (g (2 * r + 1 + 1)).isLt
    exact Fin.ext (by omega)

private lemma not_isIsolatingSet_prism_mod_six_eq_three {r : ℕ}
    (S : Finset (Fin (6 * r + 3) × Fin 2)) (hcard : S.card = 2 * r + 1) :
    ¬ (cycleGraph (6 * r + 3) □ pathGraph 2).IsIsolatingSet (S : Set _) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · intro hiso; obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
    have hall : ∀ w : Fin 3 × Fin 2,
        ((prismEdges 3).all fun e ↦ decide (prismEdgeDistComp w e ≤ 1)) = false := by decide
    rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge] at hiso
    have htrue : ((prismEdges 3).all fun e ↦ decide (prismEdgeDistComp w e ≤ 1)) = true := by
      rw [List.all_eq_true]; intro e he
      obtain ⟨u, hu, hdom⟩ := hiso ⟨e, (mem_prism_edgeSet_iff (by omega) e).mpr he⟩
      obtain rfl : u = w := Finset.mem_singleton.mp hu
      rw [veDominatesEdge_iff_edgeDist_le_one (connected_prism (by omega)),
        prismEdgeDistComp_eq (by omega)] at hdom
      exact decide_eq_true hdom
    exact Bool.false_ne_true (hall w ▸ htrue)
  · intro hiso
    let n := 6 * r + 3; have hn9 : 9 ≤ n := by dsimp [n]; omega
    have hn3 : 3 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    let G := cycleGraph n □ pathGraph 2; have hconn : G.Connected := connected_prism hn3
    let F : Fin n × Fin 2 → Finset (Sym2 (Fin n × Fin 2)) :=
      fun w ↦ G.edgeFinset.filter (VEDominatesEdge G w)
    have hF_le : ∀ w, (F w).card ≤ 9 := fun w ↦ by
      have hle := card_veDominated_edges_le_maxDegree_sq G w
      rwa [maxDegree_prism_eq_three hn3] at hle
    have hcov : G.edgeFinset ⊆ S.biUnion F := fun e he ↦ by
      obtain ⟨w, hwS, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge G _).mp hiso
        ⟨e, G.mem_edgeFinset.mp he⟩
      exact Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_filter.mpr ⟨he, hdom⟩⟩
    have hdisj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → Disjoint (F w₁) (F w₂) := by
      intro w₁ hw₁ w₂ hw₂ hne; rw [Finset.disjoint_left]; intro e he₁ he₂
      have hsub : G.edgeFinset ⊆ (S.erase w₁).biUnion F ∪ (F w₁).erase e := fun x hx ↦ by
        obtain ⟨u, huS, hux⟩ := Finset.mem_biUnion.mp (hcov hx)
        by_cases hu1 : u = w₁
        · subst hu1
          exact if hxe : x = e then Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
            ⟨w₂, Finset.mem_erase.mpr ⟨hne.symm, hw₂⟩, hxe ▸ he₂⟩))
          else Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxe, hux⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
            ⟨u, Finset.mem_erase.mpr ⟨hu1, huS⟩, hux⟩))
      have hcard_er : ((S.erase w₁).biUnion F).card ≤ 2 * r * 9 :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ ↦ hF_le u).trans_eq
          (by simp [Finset.card_erase_of_mem hw₁, hcard]))
      have hcard_Fw : ((F w₁).erase e).card ≤ 8 := by
        rw [Finset.card_erase_of_mem he₁]; have := hF_le w₁; omega
      have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add hcard_er hcard_Fw))
      rw [card_edgeFinset_cycleGraph_boxProd_pathGraph_two hn3] at htot; dsimp [n] at htot; omega
    have hgap3 : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → 3 ≤ cycDistNat n w₁.1.val w₂.1.val := by
      intro w₁ hw₁ w₂ hw₂ hne; by_contra hlt3
      obtain ⟨k, hk, hk₁, hk₂⟩ := exists_common_rung_of_cycDist_le_two hn9 w₁.1.isLt w₂.1.isLt
        (by omega)
      exact Finset.disjoint_left.mp (hdisj w₁ hw₁ w₂ hw₂ hne)
        (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (pRung_mem_edgeSet ⟨k, hk⟩),
          (veDominatesEdge_iff_edgeDist_le_one hconn _ _).mpr
            ((edgeDist_pRung hn3 w₁ ⟨k, hk⟩).trans_le hk₁)⟩)
        (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (pRung_mem_edgeSet ⟨k, hk⟩),
          (veDominatesEdge_iff_edgeDist_le_one hconn _ _).mpr
            ((edgeDist_pRung hn3 w₂ ⟨k, hk⟩).trans_le hk₂)⟩)
    have hgap4 : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → w₁.2 = w₂.2 →
        4 ≤ cycDistNat n w₁.1.val w₂.1.val := by
      intro w₁ hw₁ w₂ hw₂ hne hb_eq; have := hgap3 w₁ hw₁ w₂ hw₂ hne; by_contra hlt4
      obtain ⟨i, hi, hi₁, hi₂⟩ := exists_common_horiz_of_cycDist_eq_three hn9 w₁.1.isLt w₂.1.isLt
        (by omega)
      exact Finset.disjoint_left.mp (hdisj w₁ hw₁ w₂ hw₂ hne)
        (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (pHoriz_mem_edgeSet hn3 ⟨i, hi⟩ w₁.2),
          (veDominatesEdge_iff_edgeDist_le_one hconn _ _).mpr
            (by rw [edgeDist_pHoriz hn3]; dsimp only [natDist]; omega)⟩)
        (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (pHoriz_mem_edgeSet hn3 ⟨i, hi⟩ w₁.2),
          (veDominatesEdge_iff_edgeDist_le_one hconn _ _).mpr
            (by rw [edgeDist_pHoriz hn3, hb_eq]; dsimp only [natDist]; omega)⟩)
    have hinj_fst : Set.InjOn Prod.fst (S : Set (Fin n × Fin 2)) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      by_contra hne; have hge := hgap3 w₁ hw₁ w₂ hw₂ hne
      rw [heq] at hge; dsimp only [cycDistNat, natDist] at hge; omega
    let S₁ : Finset (Fin n) := S.image Prod.fst
    have hS₁_card : S₁.card = 2 * r + 1 := (Finset.card_image_of_injOn hinj_fst).trans hcard
    let emb : Fin (2 * r + 1) ↪o Fin n := S₁.orderEmbOfFin hS₁_card
    have hemb_mem : ∀ j : Fin (2 * r + 1), ∃ b : Fin 2, (emb j, b) ∈ S := fun j ↦ by
      obtain ⟨w, hwS, hfst⟩ := Finset.mem_image.mp (S₁.orderEmbOfFin_mem hS₁_card j)
      exact ⟨w.2, hfst ▸ hwS⟩
    let rowOf : Fin (2 * r + 1) → Fin 2 := fun j ↦ Classical.choose (hemb_mem j)
    have hrow_mem : ∀ j, (emb j, rowOf j) ∈ S := fun j ↦ Classical.choose_spec (hemb_mem j)
    let gap : Fin (2 * r) → ℕ := fun i ↦ (emb i.succ).val - (emb i.castSucc).val
    let wrapGap : ℕ := n + (emb 0).val - (emb (Fin.last (2 * r))).val
    have hmono : ∀ i : Fin (2 * r), (emb i.castSucc).val < (emb i.succ).val := fun _ ↦
      emb.strictMono Fin.castSucc_lt_succ
    have h0_lt_last : (emb 0).val < (emb (Fin.last (2 * r))).val :=
      emb.strictMono (by rw [Fin.lt_def]; dsimp; omega)
    have := (emb (Fin.last (2 * r))).isLt
    have htel : (∑ i : Fin (2 * r), gap i) + wrapGap = n := by
      rw [(sum_fin_succ_sub_and_le (fun j ↦ (emb j).val) (fun i ↦ (hmono i).le)).1]
      dsimp [wrapGap]; omega
    have hgap_ge3 : ∀ i : Fin (2 * r), 3 ≤ gap i := fun i ↦ by
      have hd := hgap3 _ (hrow_mem i.castSucc) _ (hrow_mem i.succ)
        (fun h ↦ (Fin.ne_of_lt (hmono i)) (congrArg Prod.fst h))
      have := hmono i; dsimp only [cycDistNat, natDist, gap] at hd ⊢; omega
    have hwrap_ge3 : 3 ≤ wrapGap := by
      have hd := hgap3 _ (hrow_mem 0) _ (hrow_mem (Fin.last (2 * r)))
        (fun h ↦ (Fin.ne_of_lt h0_lt_last) (congrArg Prod.fst h))
      dsimp only [cycDistNat, natDist, wrapGap] at hd ⊢; omega
    by_cases hwrap_eq : rowOf (Fin.last (2 * r)) = rowOf 0
    · have hd4 := hgap4 _ (hrow_mem 0) _ (hrow_mem (Fin.last (2 * r)))
        (fun h ↦ (Fin.ne_of_lt h0_lt_last) (congrArg Prod.fst h)) hwrap_eq.symm
      have hwrap_ge4 : 4 ≤ wrapGap := by dsimp only [cycDistNat, natDist, wrapGap] at hd4 ⊢; omega
      have hsum_ge : 2 * r * 3 ≤ ∑ i : Fin (2 * r), gap i := by
        calc 2 * r * 3 = ∑ _i : Fin (2 * r), 3 := by simp
          _ ≤ ∑ i : Fin (2 * r), gap i := Finset.sum_le_sum fun i _ ↦ hgap_ge3 i
      dsimp [n] at htel; omega
    · have hex : ∃ i₀ : Fin (2 * r), rowOf i₀.succ = rowOf i₀.castSucc := by
        by_contra hall; push Not at hall
        let g : ℕ → Fin 2 := fun k ↦ if hk : k < 2 * r + 1 then rowOf ⟨k, hk⟩ else 0
        have hg := alt_nat_fin2 g r fun k hk ↦ by
          have hk1 : k < 2 * r + 1 := by omega
          have hk2 : k + 1 < 2 * r + 1 := by omega
          simpa only [g, hk1, hk2, ↓reduceDIte] using hall ⟨k, hk⟩
        have hr0 : 0 < 2 * r + 1 := by omega
        have hr2 : 2 * r < 2 * r + 1 := by omega
        have hg' : rowOf ⟨2 * r, hr2⟩ = rowOf ⟨0, hr0⟩ := by
          simpa only [g, hr0, hr2, ↓reduceDIte] using hg
        exact hwrap_eq hg'
      obtain ⟨i₀, hi₀⟩ := hex
      have hd4 := hgap4 _ (hrow_mem i₀.castSucc) _ (hrow_mem i₀.succ)
        (fun h ↦ (Fin.ne_of_lt (hmono i₀)) (congrArg Prod.fst h)) hi₀.symm
      have hi₀_ge4 : 4 ≤ gap i₀ := by
        have := hmono i₀; dsimp only [cycDistNat, natDist, gap] at hd4 ⊢; omega
      have hsplit := Finset.add_sum_erase Finset.univ gap (Finset.mem_univ i₀)
      have her_ge : (2 * r - 1) * 3 ≤ ∑ i ∈ Finset.univ.erase i₀, gap i := by
        calc (2 * r - 1) * 3 = ∑ _i ∈ Finset.univ.erase i₀, 3 := by simp
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, gap i := Finset.sum_le_sum fun i _ ↦ hgap_ge3 i
      dsimp [n] at htel; omega

/-- Sharp repaired formula for `veDomNum (cycleGraph n □ pathGraph 2)` for all `3 ≤ n`:
`(n + 2) / 3 + 1` when `n % 6 = 3`, and `(n + 2) / 3` otherwise. -/
theorem veDomNum_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 3 ≤ n) :
    veDomNum (cycleGraph n □ pathGraph 2) = (n + 2) / 3 + if n % 6 = 3 then 1 else 0 := by
  refine le_antisymm ((veDomNum_le_of_isIsolatingSet (isIsolatingSet_prismVEDomWitness hn)).trans_eq
    (card_prismVEDomWitness hn)) ?_
  have hbase : (n + 2) / 3 ≤ veDomNum (cycleGraph n □ pathGraph 2) := by
    have hmul := card_edgeFinset_le_veDomNum_mul_maxDegree_sq (cycleGraph n □ pathGraph 2)
    rw [card_edgeFinset_cycleGraph_boxProd_pathGraph_two hn, maxDegree_prism_eq_three hn] at hmul
    omega
  split_ifs with hmod
  · obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomNum (cycleGraph n □ pathGraph 2)
    by_contra hlt; obtain ⟨r, rfl⟩ : ∃ r, n = 6 * r + 3 := ⟨n / 6, by omega⟩
    exact not_isIsolatingSet_prism_mod_six_eq_three S (by omega) hS
  · omega

/-- Rational ceiling form of `veDomNum (cycleGraph n □ pathGraph 2)` for `3 ≤ n`. -/
theorem veDomNum_cycleGraph_boxProd_pathGraph_two_eq_ceil {n : ℕ} (hn : 3 ≤ n) :
    veDomNum (cycleGraph n □ pathGraph 2) =
      Nat.ceil (((cycleGraph n □ pathGraph 2).edgeFinset.card : ℚ) / 9) +
        if n % 6 = 3 then 1 else 0 := by
  rw [veDomNum_cycleGraph_boxProd_pathGraph_two hn,
    card_edgeFinset_cycleGraph_boxProd_pathGraph_two hn, nat_ceil_three_mul_div_nine]

/-- On `cycleGraph 9 □ pathGraph 2`, `{x_1, y_4, x_7}` (`{(0, 0), (3, 1), (6, 0)}`) fails to
vertex-edge dominate `s((7, 1), (8, 1))` (`y_8 y_9`). -/
theorem not_isIsolatingSet_cycleGraph_nine_boxProd_two_paper_witness :
    ¬ (cycleGraph 9 □ pathGraph 2).IsIsolatingSet
      (({(0, 0), (3, 1), (6, 0)} : Finset (Fin 9 × Fin 2)) : Set (Fin 9 × Fin 2)) := by
  intro hiso
  obtain ⟨w, hw, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge _ _).mp hiso
    ⟨pHoriz 7 1, pHoriz_mem_edgeSet (by omega) 7 1⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> exact absurd hdom (by decide)

/-- At `n = 9`, `veDomNum (cycleGraph 9 □ pathGraph 2) = 4`. -/
theorem veDomNum_cycleGraph_nine_boxProd_two : veDomNum (cycleGraph 9 □ pathGraph 2) = 4 := by
  rw [veDomNum_cycleGraph_boxProd_pathGraph_two (by omega)]; decide

/-- On `cycleGraph 9 □ pathGraph 2` (`|E| = 27`), `veDomNum = 4 ≠ 3 = ⌈|E| / 9⌉`. -/
theorem veDomNum_cycleGraph_nine_boxProd_two_ne :
    veDomNum (cycleGraph 9 □ pathGraph 2) ≠
      Nat.ceil (((cycleGraph 9 □ pathGraph 2).edgeFinset.card : ℚ) / 9) := by
  rw [veDomNum_cycleGraph_nine_boxProd_two,
    card_edgeFinset_cycleGraph_boxProd_pathGraph_two (by omega), nat_ceil_three_mul_div_nine]
  decide

/-! #### Prism `veDomEdgeMetricDim` and Parity Repairs -/

/-- For `n = 3`, `veDomEdgeMetricDim (cycleGraph 3 □ pathGraph 2) = 3`. -/
theorem veDomEdgeMetricDim_cycleGraph_three_boxProd_two :
    veDomEdgeMetricDim (cycleGraph 3 □ pathGraph 2) = 3 :=
  le_antisymm ((prism_le_of_list (by omega) {(0, 0), (1, 0), (2, 0)}
    [(0, 0), (1, 0), (2, 0)] (fun _ ↦ by simp) (by decide)).trans_eq (by decide))
    ((edgeMetricDim_cycleGraph_boxProd_pathGraph_two (n := 3) (by omega)).symm.trans_le
      (edgeMetricDim_le_veDomEdgeMetricDim _))

/-- On `cycleGraph 5 □ pathGraph 2`, `{x_1, x_2, x_3}` (`{(0, 0), (1, 0), (2, 0)}`) fails to
vertex-edge dominate `s((3, 1), (4, 1))` (`y_4 y_5`). -/
theorem not_isIsolatingSet_cycleGraph_five_boxProd_two_paper_witness :
    ¬ (cycleGraph 5 □ pathGraph 2).IsIsolatingSet
      (({(0, 0), (1, 0), (2, 0)} : Finset (Fin 5 × Fin 2)) : Set (Fin 5 × Fin 2)) := by
  intro hiso
  obtain ⟨w, hw, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge _ _).mp hiso
    ⟨pHoriz 3 1, pHoriz_mem_edgeSet (by omega) 3 1⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> exact absurd hdom (by decide)

/-- On `cycleGraph 9 □ pathGraph 2`, `{x_1, x_3, x_5, x_7}` (`{(0, 0), (2, 0), (4, 0), (6, 0)}`)
fails to vertex-edge dominate `s((7, 1), (8, 1))` (`y_8 y_9`). -/
theorem not_isIsolatingSet_cycleGraph_nine_boxProd_two_even_witness :
    ¬ (cycleGraph 9 □ pathGraph 2).IsIsolatingSet
      (({(0, 0), (2, 0), (4, 0), (6, 0)} : Finset (Fin 9 × Fin 2)) : Set (Fin 9 × Fin 2)) := by
  intro hiso
  obtain ⟨w, hw, hdom⟩ := (isIsolatingSet_iff_forall_edgeSet_veDominatesEdge _ _).mp hiso
    ⟨pHoriz 7 1, pHoriz_mem_edgeSet (by omega) 7 1⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact absurd hdom (by decide)

private def cycleSubIso {n : ℕ} [NeZero n] (hn : 3 ≤ n) (δ : Fin n) :
    cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.subRight δ
  map_rel_iff' := fun {x y} ↦
    ⟨fun h ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
      · change y - δ = x - δ + 1 at h1
        exact (show y = x + 1 by rw [sub_eq_iff_eq_add.mp h1]; abel) ▸
          TauCeti.cycleGraph_adj_add_one hn x
      · change x - δ = y - δ + 1 at h1
        exact (show x = y + 1 by rw [sub_eq_iff_eq_add.mp h1]; abel) ▸
          (TauCeti.cycleGraph_adj_add_one hn y).symm,
     fun h ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
      · change (cycleGraph n).Adj (x - δ) (x + 1 - δ)
        rw [show x + 1 - δ = (x - δ) + 1 by abel]; exact TauCeti.cycleGraph_adj_add_one hn (x - δ)
      · change (cycleGraph n).Adj (y + 1 - δ) (y - δ)
        rw [show y + 1 - δ = (y - δ) + 1 by abel]
        exact (TauCeti.cycleGraph_adj_add_one hn (y - δ)).symm⟩

private def path2FlipIso (r : Fin 2) : pathGraph 2 ≃g pathGraph 2 where
  toEquiv := Equiv.subRight r
  map_rel_iff' := fun {x y} ↦ by
    rcases fin2_eq_zero_or_one r with rfl | rfl <;>
      rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      rcases fin2_eq_zero_or_one y with rfl | rfl <;> decide

private def prismShiftIso {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n × Fin 2) :
    (cycleGraph n □ pathGraph 2) ≃g (cycleGraph n □ pathGraph 2) :=
  boxProdCongr (cycleSubIso hn w.1) (path2FlipIso w.2)

private lemma prismShiftIso_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n × Fin 2) :
    prismShiftIso hn w w = (0, 0) := Prod.ext (sub_self w.1) (sub_self w.2)

private def prismOrdPairs (n : ℕ) : List ((Fin n × Fin 2) × (Fin n × Fin 2)) :=
  let verts : List (Fin n × Fin 2) :=
    ((List.finRange n).flatMap fun i ↦ [(i, (0 : Fin 2)), (i, (1 : Fin 2))]).filter
      fun u ↦ u != (⟨0, by have := u.1.isLt; omega⟩, 0)
  verts.flatMap fun u ↦
    (verts.filter fun v ↦ decide (2 * u.1.val + u.2.val < 2 * v.1.val + v.2.val)).map (u, ·)

private lemma four_le_prism_of_ordPairs {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hcheck : ((prismOrdPairs n).all fun p ↦ !prismCheckList [(0, 0), p.1, p.2]) = true) :
    4 ≤ veDomEdgeMetricDim (cycleGraph n □ pathGraph 2) := by
  obtain ⟨S₀, hcard₀, hS₀⟩ := exists_finset_card_eq_veDomEdgeMetricDim (cycleGraph n □ pathGraph 2)
  by_contra hlt
  have hno3 : ¬ ∃ S : Finset (Fin n × Fin 2),
      S.card = 3 ∧ IsVEDomEdgeGenerator (cycleGraph n □ pathGraph 2) (S : Set _) := by
    rintro ⟨S, hScard, hSgen⟩; obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let f := prismShiftIso hn w₀; let T : Finset (Fin n × Fin 2) := S.image f
    have hTcard : T.card = 3 := (Finset.card_image_of_injective S f.injective).trans hScard
    have h0T : ((0 : Fin n), (0 : Fin 2)) ∈ T :=
      prismShiftIso_self hn w₀ ▸ Finset.mem_image_of_mem f hw₀
    have hTgen : IsVEDomEdgeGenerator (cycleGraph n □ pathGraph 2) (T : Set _) := by
      rw [Finset.coe_image, isVEDomEdgeGenerator_image_iff]; exact hSgen
    obtain ⟨a, b, hab, her_eq⟩ := Finset.card_eq_two.mp
      (show (T.erase (0, 0)).card = 2 by rw [Finset.card_erase_of_mem h0T, hTcard])
    have ha0 : a ≠ (0, 0) := (Finset.mem_erase.mp (her_eq ▸ Finset.mem_insert_self a {b})).1
    have hb0 : b ≠ (0, 0) :=
      (Finset.mem_erase.mp (her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hT_eq : T = {(0, 0), a, b} := by rw [← Finset.insert_erase h0T, her_eq]
    have hne_code : 2 * a.1.val + a.2.val ≠ 2 * b.1.val + b.2.val := fun h ↦ hab <| by
      have := a.2.isLt; have := b.2.isLt; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    obtain ⟨u, v, hu0, hv0, hlt_c, huv_eq⟩ : ∃ u v : Fin n × Fin 2, u ≠ (0, 0) ∧ v ≠ (0, 0) ∧
        2 * u.1.val + u.2.val < 2 * v.1.val + v.2.val ∧ ({(0, 0), u, v} : Finset _) = T := by
      rcases lt_or_gt_of_ne hne_code with hlt_c | hgt_c
      · exact ⟨a, b, ha0, hb0, hlt_c, hT_eq.symm⟩
      · exact ⟨b, a, hb0, ha0, hgt_c, by rw [hT_eq]; ext z; simp; tauto⟩
    have h0_eq : ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)) = (0, 0) :=
      Prod.ext (Fin.ext (Fin.val_zero n).symm) rfl
    have hpair : ∀ x : Fin n × Fin 2, x = (x.1, 0) ∨ x = (x.1, 1) := fun x ↦
      (fin2_eq_zero_or_one x.2).imp (Prod.ext rfl) (Prod.ext rfl)
    have hp_mem : (u, v) ∈ prismOrdPairs n := by
      simp only [prismOrdPairs, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false, bne_iff_ne, decide_eq_true_eq, List.mem_map,
        Prod.mk.injEq]
      exact ⟨u, ⟨⟨u.1, hpair u⟩, fun h ↦ hu0 (h.trans h0_eq)⟩,
        v, ⟨⟨⟨v.1, hpair v⟩, fun h ↦ hv0 (h.trans h0_eq)⟩, hlt_c⟩, rfl, rfl⟩
    have hfalse : prismCheckList [(0, 0), u, v] = false := by
      simpa using (List.all_eq_true.mp hcheck) (u, v) hp_mem
    rw [show (T : Set _) = {x | x ∈ [(0, 0), u, v]} by rw [← huv_eq]; ext; simp,
      isVEDomEdgeGenerator_of_edgeListCheck_iff (connected_prism hn) (mem_prism_edgeSet_iff hn)
        (prismEdgeDistComp_eq hn)] at hTgen
    exact Bool.false_ne_true (hfalse.symm.trans hTgen)
  rcases Nat.lt_or_eq_of_le (show S₀.card ≤ 3 by omega) with hlt3 | heq3
  · exact not_isVEDomEdgeGenerator_of_card_lt (by simp; omega) hno3 hlt3 hS₀
  · exact hno3 ⟨S₀, heq3, hS₀⟩

/-- For `4 ≤ n` and `n ≤ 9`, `veDomEdgeMetricDim (cycleGraph n □ pathGraph 2) = (n + 2) / 3 + 1`. -/
theorem veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_four_le_of_le_nine {n : ℕ}
    (hn4 : 4 ≤ n) (hn9 : n ≤ 9) :
    veDomEdgeMetricDim (cycleGraph n □ pathGraph 2) = (n + 2) / 3 + 1 := by
  have hle3 : ∀ {m : ℕ} [NeZero m] (hm : 3 ≤ m) (L : List (Fin m × Fin 2)),
      prismCheckList L = true → L.length = 3 →
      veDomEdgeMetricDim (cycleGraph m □ pathGraph 2) = 3 := fun hm L hchk hlen ↦
    le_antisymm ((prism_le_of_list hm L.toFinset L (fun _ ↦ by simp) hchk).trans
      ((List.toFinset_card_le L).trans_eq hlen))
      ((edgeMetricDim_cycleGraph_boxProd_pathGraph_two hm).symm.trans_le
        (edgeMetricDim_le_veDomEdgeMetricDim _))
  have hle4 : ∀ {m : ℕ} [NeZero m] (hm : 3 ≤ m) (L : List (Fin m × Fin 2)),
      prismCheckList L = true → L.length = 4 →
      veDomEdgeMetricDim (cycleGraph m □ pathGraph 2) ≤ 4 := fun hm L hchk hlen ↦
    (prism_le_of_list hm L.toFinset L (fun _ ↦ by simp) hchk).trans
      ((List.toFinset_card_le L).trans_eq hlen)
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact hle3 (by omega) [(0, 0), (1, 0), (2, 0)] (by decide) rfl
  · exact hle3 (by omega) [(0, 0), (1, 0), (3, 0)] (by decide) rfl
  · exact hle3 (by omega) [(0, 0), (2, 0), (4, 0)] (by decide) rfl
  · exact le_antisymm (hle4 (by omega) [(0, 0), (2, 0), (4, 0), (6, 0)] (by decide) rfl)
      (four_le_prism_of_ordPairs (by omega) (by decide))
  · exact le_antisymm (hle4 (by omega) [(0, 0), (2, 0), (4, 0), (6, 0)] (by decide) rfl)
      (four_le_prism_of_ordPairs (by omega) (by decide))
  · exact le_antisymm (hle4 (by omega) [(0, 0), (3, 1), (6, 0), (8, 1)] (by decide) rfl)
      (veDomNum_cycleGraph_nine_boxProd_two.symm.trans_le (veDomNum_le_veDomEdgeMetricDim _))

private lemma prism_horiz_ne_rung_four_probe {n : ℕ} [NeZero n] (hn : 10 ≤ n) (i k : Fin n)
    (b : Fin 2)
    (hd₀ : (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) (pHoriz i b) =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) (pRung k))
    (hd₁ : (cycleGraph n □ pathGraph 2).edgeDist (⟨3, by omega⟩, 1) (pHoriz i b) =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨3, by omega⟩, 1) (pRung k))
    (hd₂ : (cycleGraph n □ pathGraph 2).edgeDist (⟨6, by omega⟩, 0) (pHoriz i b) =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨6, by omega⟩, 0) (pRung k))
    (hd₃ : (cycleGraph n □ pathGraph 2).edgeDist (⟨9, by omega⟩, 1) (pHoriz i b) =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨9, by omega⟩, 1) (pRung k)) : False := by
  have hn3 : 3 ≤ n := by omega
  have hi := i.isLt; have hk := k.isLt; have := b.isLt
  rw [edgeDist_pHoriz hn3, edgeDist_pRung hn3] at hd₀ hd₁ hd₂ hd₃
  dsimp only [natDist, Fin.val_zero, Fin.val_one] at hd₀ hd₁ hd₂ hd₃
  rcases cycHorizNat_zero_spec hi with ⟨_, hi0 | hi0⟩ <;>
    rcases cycDistNat_zero_spec hk with ⟨_, hk0 | hk0⟩ <;>
    rcases cycHorizNat_spec (by omega) hi (a := 3) with ⟨_, _ | _ | _ | _⟩ <;>
    rcases cycDistNat_spec (by omega) hk (a := 3) with ⟨_, _ | _ | _ | _⟩ <;>
    first | omega | (rcases cycHorizNat_spec (by omega) hi (a := 6) with ⟨_, _ | _ | _ | _⟩ <;>
      rcases cycDistNat_spec (by omega) hk (a := 6) with ⟨_, _ | _ | _ | _⟩ <;>
      first | omega | (rcases cycHorizNat_spec (by omega) hi (a := 9) with ⟨_, _ | _ | _ | _⟩ <;>
        rcases cycDistNat_spec (by omega) hk (a := 9) with ⟨_, _ | _ | _ | _⟩ <;> omega))

private lemma prism_eq_of_four_probe_eq {n : ℕ} [NeZero n] (hn : 10 ≤ n)
    {e₁ e₂ : Sym2 (Fin n × Fin 2)} (he₁ : e₁ ∈ (cycleGraph n □ pathGraph 2).edgeSet)
    (he₂ : e₂ ∈ (cycleGraph n □ pathGraph 2).edgeSet)
    (hd₀ : (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) e₁ =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨0, by omega⟩, 0) e₂)
    (hd₁ : (cycleGraph n □ pathGraph 2).edgeDist (⟨3, by omega⟩, 1) e₁ =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨3, by omega⟩, 1) e₂)
    (hd₂ : (cycleGraph n □ pathGraph 2).edgeDist (⟨6, by omega⟩, 0) e₁ =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨6, by omega⟩, 0) e₂)
    (hd₃ : (cycleGraph n □ pathGraph 2).edgeDist (⟨9, by omega⟩, 1) e₁ =
      (cycleGraph n □ pathGraph 2).edgeDist (⟨9, by omega⟩, 1) e₂) : e₁ = e₂ := by
  have hn3 : 3 ≤ n := by omega
  rcases exists_prism_edge he₁ with ⟨i, b₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases exists_prism_edge he₂ with ⟨j, b₂, rfl⟩ | ⟨k₂, rfl⟩
  · have hi := i.isLt; have hj := j.isLt; have := b₁.isLt; have := b₂.isLt
    rw [edgeDist_pHoriz hn3, edgeDist_pHoriz hn3] at hd₀ hd₁ hd₂
    dsimp only [natDist, Fin.val_zero, Fin.val_one] at hd₀ hd₁ hd₂
    by_cases hb : b₁ = b₂
    · subst hb; exact congrArg (pHoriz · b₁) (Fin.ext (cycHorizNat_inj (a := 3) (by omega)
        (by omega) hi hj (by omega) (by omega)))
    · exfalso; have := Fin.val_ne_of_ne hb
      rcases cycHorizNat_zero_spec hi with ⟨_, hi0 | hi0⟩ <;>
        rcases cycHorizNat_zero_spec hj with ⟨_, hj0 | hj0⟩ <;>
        rcases cycHorizNat_spec (by omega) hi (a := 3) with ⟨_, _ | _ | _ | _⟩ <;>
        rcases cycHorizNat_spec (by omega) hj (a := 3) with ⟨_, _ | _ | _ | _⟩ <;>
        first | omega | (rcases cycHorizNat_spec (by omega) hi (a := 6) with ⟨_, _ | _ | _ | _⟩ <;>
          rcases cycHorizNat_spec (by omega) hj (a := 6) with ⟨_, _ | _ | _ | _⟩ <;> omega)
  · exact (prism_horiz_ne_rung_four_probe hn i k₂ b₁ hd₀ hd₁ hd₂ hd₃).elim
  · exact (prism_horiz_ne_rung_four_probe hn j k₁ b₂ hd₀.symm hd₁.symm hd₂.symm hd₃.symm).elim
  · rw [edgeDist_pRung hn3, edgeDist_pRung hn3] at hd₀ hd₁
    exact congrArg pRung (Fin.ext (cycDistNat_inj (a := 3) (by omega) (by omega)
      k₁.isLt k₂.isLt hd₀ hd₁))

private lemma isEdgeMetricGenerator_prismVEDomWitness {n : ℕ} (hn : 10 ≤ n) :
    (cycleGraph n □ pathGraph 2).IsEdgeMetricGenerator
      (prismVEDomWitness n (by omega) : Set (Fin n × Fin 2)) := by
  have : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  rw [(connected_prism hn3).isEdgeMetricGenerator_iff_dist]
  intro e₁ e₂ hne; by_contra hnot; push Not at hnot
  let q := (n + 2) / 3 + if n % 6 = 3 then 1 else 0
  have h4q : 4 ≤ q := by dsimp [q]; split_ifs <;> omega
  have hm : ∀ (m c : ℕ) (b : Fin 2) (hc : c < n), m < 4 → min (n - 1) (3 * m) = c → m % 2 = b.val →
      ((⟨c, hc⟩ : Fin n), b) ∈ prismVEDomWitness n hn3 := fun m _ _ _ hm4 h1 h2 ↦
    Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
  exact hne (Subtype.ext (prism_eq_of_four_probe_eq hn e₁.2 e₂.2
    (hnot _ (hm 0 0 0 _ (by omega) (by omega) rfl))
    (hnot _ (hm 1 3 1 _ (by omega) (by omega) rfl))
    (hnot _ (hm 2 6 0 _ (by omega) (by omega) rfl))
    (hnot _ (hm 3 9 1 _ (by omega) (by omega) rfl))))

/-- For `10 ≤ n`, `veDomEdgeMetricDim (cycleGraph n □ pathGraph 2)` equals
`veDomNum (cycleGraph n □ pathGraph 2)`. -/
theorem veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    veDomEdgeMetricDim (cycleGraph n □ pathGraph 2) =
      veDomNum (cycleGraph n □ pathGraph 2) := by
  have hn3 : 3 ≤ n := by omega
  exact le_antisymm ((veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    ⟨isIsolatingSet_prismVEDomWitness hn3, isEdgeMetricGenerator_prismVEDomWitness hn⟩).trans_eq
    ((card_prismVEDomWitness hn3).trans (veDomNum_cycleGraph_boxProd_pathGraph_two hn3).symm))
    (veDomNum_le_veDomEdgeMetricDim _)

/-- At `n = 15` (`10 ≤ 15`), `veDomEdgeMetricDim (cycleGraph 15 □ pathGraph 2) = 6`. -/
theorem veDomEdgeMetricDim_cycleGraph_fifteen_boxProd_two :
    veDomEdgeMetricDim (cycleGraph 15 □ pathGraph 2) = 6 := by
  rw [veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_ten_le (by omega),
    veDomNum_cycleGraph_boxProd_pathGraph_two (by omega)]; decide

/-- Counterexample to the `10 ≤ n` prism $\gamma_{emd}$ claim at `n = 15` (`|E| = 45`):
`veDomEdgeMetricDim (cycleGraph 15 □ pathGraph 2) = 6 ≠ 5 = ⌈|E| / 9⌉`. -/
theorem veDomEdgeMetricDim_cycleGraph_fifteen_boxProd_two_ne :
    veDomEdgeMetricDim (cycleGraph 15 □ pathGraph 2) ≠
      Nat.ceil (((cycleGraph 15 □ pathGraph 2).edgeFinset.card : ℚ) / 9) := by
  rw [veDomEdgeMetricDim_cycleGraph_fifteen_boxProd_two,
    card_edgeFinset_cycleGraph_boxProd_pathGraph_two (by omega), nat_ceil_three_mul_div_nine]
  decide

/-- Sharp repaired classification of the vertex-edge dominant edge metric dimension of the prism
graph `cycleGraph n □ pathGraph 2` for all `3 ≤ n`. -/
theorem veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 3 ≤ n) :
    veDomEdgeMetricDim (cycleGraph n □ pathGraph 2) =
      if n ≤ 6 then 3 else if n ≤ 9 then 4 else (n + 2) / 3 + if n % 6 = 3 then 1 else 0 := by
  by_cases h6 : n ≤ 6
  · simp only [h6, ↓reduceIte]; rcases eq_or_ne n 3 with rfl | hne3
    · exact veDomEdgeMetricDim_cycleGraph_three_boxProd_two
    · rw [veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_four_le_of_le_nine (by omega)
        (by omega)]; omega
  · simp only [h6, ↓reduceIte]; by_cases h9 : n ≤ 9
    · simp only [h9, ↓reduceIte]
      rw [veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_four_le_of_le_nine (by omega) h9]
      omega
    · simp only [h9, ↓reduceIte]
      rw [veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_ten_le (by omega),
        veDomNum_cycleGraph_boxProd_pathGraph_two hn]

/-- Rational ceiling form of `veDomEdgeMetricDim (cycleGraph n □ pathGraph 2)` for `4 ≤ n`. -/
theorem veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_eq_ceil_of_four_le {n : ℕ}
    (hn : 4 ≤ n) : veDomEdgeMetricDim (cycleGraph n □ pathGraph 2) =
      if n ≤ 9 then Nat.ceil (((cycleGraph n □ pathGraph 2).edgeFinset.card : ℚ) / 9) + 1
      else Nat.ceil (((cycleGraph n □ pathGraph 2).edgeFinset.card : ℚ) / 9) +
        if n % 6 = 3 then 1 else 0 := by
  rw [card_edgeFinset_cycleGraph_boxProd_pathGraph_two (by omega), nat_ceil_three_mul_div_nine]
  by_cases h9 : n ≤ 9
  · simp only [h9, ↓reduceIte]
    exact veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_four_le_of_le_nine hn h9
  · simp only [h9, ↓reduceIte]
    rw [veDomEdgeMetricDim_cycleGraph_boxProd_pathGraph_two_of_ten_le (by omega),
      veDomNum_cycleGraph_boxProd_pathGraph_two (by omega)]

end PrismGraph

end Papers.arxiv_2211_09327
