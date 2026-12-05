module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2202_06234.CircuitBoardThreePrefix

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-!
# Three-Row Circuit Board Intermediate Frontier Graph Lemmas

This module defines the intermediate single-column graph `cb3Gmid` (`prefixWithCut T c.1` plus
the vertical edges of column `c`) and proves the acyclicity, reachability, and pendant-edge
lemmas needed for the forward and backward frontier step theorems in
`Papers.arxiv_2202_06234.CircuitBoardThreeStep`.

## Main declarations

- `Papers.arxiv_2202_06234.cb3Gmid`, `Papers.arxiv_2202_06234.cb3Gmid_def`
- `Papers.arxiv_2202_06234.adj_vert_edges_of_col`,
  `Papers.arxiv_2202_06234.prefixWithCut_succ_eq`,
  `Papers.arxiv_2202_06234.cb3_hIn_eq`
- `Papers.arxiv_2202_06234.cb3_G0_acyc_and_reach`,
  `Papers.arxiv_2202_06234.cb3Gmid_acyc_of_localAcyclic`,
  `Papers.arxiv_2202_06234.cb3Gmid_reach_iff`,
  `Papers.arxiv_2202_06234.cb3Gmid_hu_reaches_c`,
  `Papers.arxiv_2202_06234.prefixWithCut_succ_pendant_props`

## Source correspondence

- `main.tex` (Section 6, lines 155–165):
  inductive maintenance of prefix acyclicity and active-column component partitions along a
  $3 \times k$ grid.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2202_06234

open Combinatorics.Grid SimpleGraph Finset

public section

section FrontierGraphLemmas

private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma ne_of_fst_ne {k : ℕ} {a b : Fin 3} {c : Fin k} (h : a ≠ b) :
    (a, c) ≠ (b, c) :=
  fun heq ↦ h (congrArg Prod.fst heq)

private lemma ne_of_snd_ne {k : ℕ} {a b : Fin 3} {c c' : Fin k} (h : c ≠ c') :
    (a, c) ≠ (b, c') :=
  fun heq ↦ h (congrArg Prod.snd heq)

/-- The intermediate prefix graph at column `c`: `prefixWithCut T c.1` together with the vertical
edges in column `c`. -/
def cb3Gmid {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) [DecidableRel T.Adj] (c : Fin k) :
    SimpleGraph (Fin 3 × Fin k) :=
  prefixWithCut T c.1 ⊔
    (if T.Adj (0, c) (1, c) then SimpleGraph.edge (0, c) (1, c) else ⊥) ⊔
    (if T.Adj (1, c) (2, c) then SimpleGraph.edge (1, c) (2, c) else ⊥)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.cb3Gmid`. -/
theorem cb3Gmid_def {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) [DecidableRel T.Adj] (c : Fin k) :
    cb3Gmid T c =
      prefixWithCut T c.1 ⊔
        (if T.Adj (0, c) (1, c) then SimpleGraph.edge (0, c) (1, c) else ⊥) ⊔
        (if T.Adj (1, c) (2, c) then SimpleGraph.edge (1, c) (2, c) else ⊥) := by
  rfl

/-- Any edge of `T ≤ rectGridGraph 3 k` joining two vertices in column `c` appears among the two
vertical edge gadgets of column `c`. -/
theorem adj_vert_edges_of_col {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) [DecidableRel T.Adj]
    (c : Fin k) {u v : Fin 3 × Fin k} (hadj : T.Adj u v) (huc : u.2 = c) (hvc : v.2 = c)
    (hle : T ≤ rectGridGraph 3 k) :
    ((if T.Adj (0, c) (1, c) then SimpleGraph.edge (0, c) (1, c) else ⊥) ⊔
      (if T.Adj (1, c) (2, c) then SimpleGraph.edge (1, c) (2, c) else ⊥)).Adj u v := by
  have hrect := rectGridGraph_adj_iff.mp (hle hadj)
  rcases hrect with ⟨_, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · omega
  · omega
  · rcases fin3_eq_cases u.1 with hu0 | hu1 | hu2 <;>
      rcases fin3_eq_cases v.1 with hv0 | hv1 | hv2
    all_goals
      try (exfalso; rw [hu0, hv0] at h1; simp at h1)
      try (exfalso; rw [hu0, hv2] at h1; simp at h1)
      try (exfalso; rw [hu1, hv0] at h1; simp at h1)
      try (exfalso; rw [hu1, hv1] at h1; simp at h1)
      try (exfalso; rw [hu2, hv0] at h1; simp at h1)
      try (exfalso; rw [hu2, hv1] at h1; simp at h1)
      try (exfalso; rw [hu2, hv2] at h1; simp at h1)
    · have hu_eq : u = (0, c) := Prod.ext hu0 huc
      have hv_eq : v = (1, c) := Prod.ext hv1 hvc
      have hadj' : T.Adj (0, c) (1, c) := by rw [← hu_eq, ← hv_eq]; exact hadj
      rw [hu_eq, hv_eq]; left; rw [ite_eq_left hadj', SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, ne_of_fst_ne (by decide)⟩
    · have hu_eq : u = (1, c) := Prod.ext hu1 huc
      have hv_eq : v = (2, c) := Prod.ext hv2 hvc
      have hadj' : T.Adj (1, c) (2, c) := by rw [← hu_eq, ← hv_eq]; exact hadj
      rw [hu_eq, hv_eq]; right; rw [ite_eq_left hadj', SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, ne_of_fst_ne (by decide)⟩
  · rcases fin3_eq_cases u.1 with hu0 | hu1 | hu2 <;>
      rcases fin3_eq_cases v.1 with hv0 | hv1 | hv2
    all_goals
      try (exfalso; rw [hu0, hv0] at h2; simp at h2)
      try (exfalso; rw [hu0, hv1] at h2; simp at h2)
      try (exfalso; rw [hu0, hv2] at h2; simp at h2)
      try (exfalso; rw [hu1, hv1] at h2; simp at h2)
      try (exfalso; rw [hu1, hv2] at h2; simp at h2)
      try (exfalso; rw [hu2, hv0] at h2; simp at h2)
      try (exfalso; rw [hu2, hv2] at h2; simp at h2)
    · have hu_eq : u = (1, c) := Prod.ext hu1 huc
      have hv_eq : v = (0, c) := Prod.ext hv0 hvc
      have hadj' : T.Adj (0, c) (1, c) := by
        have hs := hadj.symm; rw [← hu_eq, ← hv_eq]; exact hs
      rw [hu_eq, hv_eq]; left; rw [ite_eq_left hadj', SimpleGraph.edge_adj]
      exact ⟨Or.inr ⟨rfl, rfl⟩, ne_of_fst_ne (by decide)⟩
    · have hu_eq : u = (2, c) := Prod.ext hu2 huc
      have hv_eq : v = (1, c) := Prod.ext hv1 hvc
      have hadj' : T.Adj (1, c) (2, c) := by
        have hs := hadj.symm; rw [← hu_eq, ← hv_eq]; exact hs
      rw [hu_eq, hv_eq]; right; rw [ite_eq_left hadj', SimpleGraph.edge_adj]
      exact ⟨Or.inr ⟨rfl, rfl⟩, ne_of_fst_ne (by decide)⟩

private lemma adj_horiz_cut_of_row {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) [DecidableRel T.Adj]
    (c : Fin k) (hlt_k : c.1 + 1 < k) (i : Fin 3) :
    let c' : Fin k := ⟨c.1 + 1, hlt_k⟩
    let H :=
      (if T.Adj (0, c) (0, c') then SimpleGraph.edge (0, c) (0, c') else ⊥) ⊔
      (if T.Adj (1, c) (1, c') then SimpleGraph.edge (1, c) (1, c') else ⊥) ⊔
      (if T.Adj (2, c) (2, c') then SimpleGraph.edge (2, c) (2, c') else ⊥)
    T.Adj (i, c) (i, c') → H.Adj (i, c) (i, c') := by
  intro c' H hadj
  have hne : (i, c) ≠ (i, c') := ne_of_snd_ne (fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [c'] at hv; omega)
  rcases fin3_eq_cases i with rfl | rfl | rfl
  · left; left; rw [ite_eq_left hadj, SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  · left; right; rw [ite_eq_left hadj, SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  · right; rw [ite_eq_left hadj, SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩

/-- Decompose `prefixWithCut T (c.1 + 1)` into `cb3Gmid T c` plus horizontal cut edges `c → c + 1`.
-/
theorem prefixWithCut_succ_eq {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k))
    [DecidableRel T.Adj] (hle : T ≤ rectGridGraph 3 k) (c : Fin k) :
    prefixWithCut T (c.1 + 1) = cb3Gmid T c ⊔
      (if h : c.1 + 1 < k then
        (if T.Adj (0, c) (0, ⟨c.1 + 1, h⟩) then
          SimpleGraph.edge (0, c) (0, ⟨c.1 + 1, h⟩) else ⊥) ⊔
        (if T.Adj (1, c) (1, ⟨c.1 + 1, h⟩) then
          SimpleGraph.edge (1, c) (1, ⟨c.1 + 1, h⟩) else ⊥) ⊔
        (if T.Adj (2, c) (2, ⟨c.1 + 1, h⟩) then
          SimpleGraph.edge (2, c) (2, ⟨c.1 + 1, h⟩) else ⊥)
       else ⊥) := by
  rw [cb3Gmid_def]
  ext u v
  constructor
  · intro h
    by_cases hlt : u.2.1 < c.1 ∨ v.2.1 < c.1
    · left; left; left; exact ⟨h.1, hlt⟩
    · push Not at hlt
      have hcol_eq : u.2 = c ∨ v.2 = c := by
        rcases h.2 with hu | hv
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
      have hrect := rectGridGraph_adj_iff.mp (hle h.1)
      rcases hrect with ⟨hrow, h1 | h2⟩ | ⟨hcol, _⟩
      · have huc : u.2 = c := hcol_eq.elim id (fun hv ↦ by omega)
        have hlt_k : c.1 + 1 < k := by have := v.2.isLt; omega
        have hv2 : v.2 = ⟨c.1 + 1, hlt_k⟩ := Fin.ext (by dsimp only; rw [← huc]; exact h1.symm)
        have hu_eq : u = (u.1, c) := Prod.ext rfl huc
        have hv_eq : v = (u.1, ⟨c.1 + 1, hlt_k⟩) := Prod.ext hrow.symm hv2
        have hadj : T.Adj (u.1, c) (u.1, ⟨c.1 + 1, hlt_k⟩) := by rw [← hu_eq, ← hv_eq]; exact h.1
        rw [hu_eq, hv_eq]; right; rw [dite_eq_left hlt_k]
        exact adj_horiz_cut_of_row T c hlt_k u.1 hadj
      · have hvc : v.2 = c := hcol_eq.elim (fun hu ↦ by omega) id
        have hlt_k : c.1 + 1 < k := by have := u.2.isLt; omega
        have hu2 : u.2 = ⟨c.1 + 1, hlt_k⟩ := Fin.ext (by dsimp only; rw [← hvc]; exact h2.symm)
        have hu_eq : u = (v.1, ⟨c.1 + 1, hlt_k⟩) := Prod.ext hrow hu2
        have hv_eq : v = (v.1, c) := Prod.ext rfl hvc
        have hadj : T.Adj (v.1, c) (v.1, ⟨c.1 + 1, hlt_k⟩) := by
          have hs := h.1.symm; rw [← hu_eq, ← hv_eq]; exact hs
        rw [hu_eq, hv_eq]; right; rw [dite_eq_left hlt_k]
        exact (adj_horiz_cut_of_row T c hlt_k v.1 hadj).symm
      · have huc : u.2 = c := hcol_eq.elim id (fun hv ↦ hcol.trans hv)
        have hvc : v.2 = c := hcol.symm.trans huc
        have hvert := adj_vert_edges_of_col T c h.1 huc hvc hle
        left; rcases hvert with h01 | h12
        · left; right; exact h01
        · right; exact h12
  · intro h
    rcases h with ((hpre | hv01) | hv12) | hhout
    · exact prefixWithCut_mono T (Nat.le_succ c.1) hpre
    · split_ifs at hv01 with hadj
      · rw [SimpleGraph.edge_adj] at hv01
        rcases hv01 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact ⟨hadj, Or.inl (Nat.lt_succ_self _)⟩
        · exact ⟨hadj.symm, Or.inl (Nat.lt_succ_self _)⟩
      · exact hv01.elim
    · split_ifs at hv12 with hadj
      · rw [SimpleGraph.edge_adj] at hv12
        rcases hv12 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact ⟨hadj, Or.inl (Nat.lt_succ_self _)⟩
        · exact ⟨hadj.symm, Or.inl (Nat.lt_succ_self _)⟩
      · exact hv12.elim
    · by_cases hlt : c.1 + 1 < k
      · simp only [hlt, ↓reduceDIte] at hhout
        rcases hhout with (hh0 | hh1) | hh2
        · split_ifs at hh0 with hadj
          · rw [SimpleGraph.edge_adj] at hh0
            rcases hh0 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
            · exact ⟨hadj, Or.inl (Nat.lt_succ_self _)⟩
            · exact ⟨hadj.symm, Or.inr (Nat.lt_succ_self _)⟩
          · exact hh0.elim
        · split_ifs at hh1 with hadj
          · rw [SimpleGraph.edge_adj] at hh1
            rcases hh1 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
            · exact ⟨hadj, Or.inl (Nat.lt_succ_self _)⟩
            · exact ⟨hadj.symm, Or.inr (Nat.lt_succ_self _)⟩
          · exact hh1.elim
        · split_ifs at hh2 with hadj
          · rw [SimpleGraph.edge_adj] at hh2
            rcases hh2 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
            · exact ⟨hadj, Or.inl (Nat.lt_succ_self _)⟩
            · exact ⟨hadj.symm, Or.inr (Nat.lt_succ_self _)⟩
          · exact hh2.elim
      · simp only [hlt, ↓reduceDIte] at hhout
        exact hhout.elim

private lemma reachable_sup_edge_iff {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (G ⊔ SimpleGraph.edge u v).Reachable x y ↔
      G.Reachable x y ∨
      (G.Reachable x u ∧ G.Reachable v y) ∨
      (G.Reachable x v ∧ G.Reachable u y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b d hab _ ih =>
      rcases hab with habG | habE
      · rcases ih with hbd | ⟨hbu, hvd⟩ | ⟨hbv, hud⟩
        · exact Or.inl (habG.reachable.trans hbd)
        · exact Or.inr (Or.inl ⟨habG.reachable.trans hbu, hvd⟩)
        · exact Or.inr (Or.inr ⟨habG.reachable.trans hbv, hud⟩)
      · rw [SimpleGraph.edge_adj] at habE
        rcases habE with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · rcases ih with hvd | ⟨_, hvd⟩ | ⟨_, hud⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hvd⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hvd⟩)
          · exact Or.inl hud
        · rcases ih with hud | ⟨_, hvd⟩ | ⟨_, hud⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, hud⟩)
          · exact Or.inl hvd
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, hud⟩)
  · intro h
    have hleG : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
    have hleE : SimpleGraph.edge u v ≤ G ⊔ SimpleGraph.edge u v := le_sup_right
    rcases h with hxy | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
    · exact hxy.mono hleG
    · by_cases huv : u = v
      · subst huv; exact (hxu.trans hvy).mono hleG
      · exact (hxu.mono hleG).trans
          ((hleE ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)).reachable.trans
            (hvy.mono hleG))
    · by_cases huv : u = v
      · subst huv; exact (hxv.trans huy).mono hleG
      · exact (hxv.mono hleG).trans
          ((hleE ((SimpleGraph.edge_adj u v v u).mpr
            ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm huv⟩)).reachable.trans (huy.mono hleG))

private lemma sup_pendant_edge_props {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hiso : ∀ w, ¬ G.Adj b w) :
    ((G ⊔ SimpleGraph.edge a b).IsAcyclic ↔ G.IsAcyclic) ∧
    (∀ x y : V, x ≠ b → y ≠ b → ((G ⊔ SimpleGraph.edge a b).Reachable x y ↔ G.Reachable x y)) := by
  have hnb : ∀ w : V, G.Reachable w b → w = b := by
    rintro w ⟨p⟩
    cases p with
    | nil => rfl
    | @cons w z _ hwz q =>
      have hrev := (SimpleGraph.Walk.cons hwz q).reverse
      cases hrev with
      | nil => rfl
      | cons hbz _ => exact (hiso _ hbz).elim
  refine ⟨SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable a b (fun hr ↦ hab (hnb a hr)), ?_⟩
  intro x y hxb hyb
  rw [reachable_sup_edge_iff]
  constructor
  · rintro (hxy | ⟨_, hby⟩ | ⟨hxb', _⟩)
    · exact hxy
    · exact (hyb (hnb y hby.symm)).elim
    · exact (hxb (hnb x hxb')).elim
  · exact Or.inl

private lemma prefixWithCut_isolated_of_hMask_false {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)}
    (hle : T ≤ rectGridGraph 3 k) {c : Fin k} {s : CB3State}
    (hfront : MatchesFrontier T c.1 s) {i : Fin 3} (hfalse : s.hMask i = false) :
    ∀ w : Fin 3 × Fin k, ¬ (prefixWithCut T c.1).Adj (i, c) w := by
  intro w hadj
  by_cases hc0 : c.1 = 0
  · rw [hc0, prefixWithCut_zero] at hadj; exact hadj
  · have hprops := prefixWithCut_adj_at_col hle hadj
    obtain ⟨hw2, hiw⟩ := hprops.2.2.1 rfl
    have hc_lt : c.1 < k := c.isLt
    simp only [matchesFrontier_def, hc0, ↓reduceIte, hc_lt, ↓reduceDIte] at hfront
    have hw_eq : w = (i, ⟨c.1 - 1, by omega⟩) :=
      Prod.ext hiw.symm (Fin.ext (by dsimp only at hw2 ⊢; omega))
    rw [hw_eq] at hadj
    have htrue := (hfront.2.2.1 i).mpr hadj.1.symm
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

private lemma cb3Gmid_isolated_gt {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)} [DecidableRel T.Adj]
    (hle : T ≤ rectGridGraph 3 k) {c c' : Fin k} (hlt : c.1 < c'.1) (i : Fin 3) :
    ∀ w : Fin 3 × Fin k, ¬ (cb3Gmid T c).Adj (i, c') w := by
  rw [cb3Gmid_def]
  intro w hadj
  rcases hadj with (hpre | he01) | he12
  · have hcol := (prefixWithCut_adj_at_col hle hpre).1; dsimp only at hcol; omega
  · split_ifs at he01
    · rw [SimpleGraph.edge_adj] at he01
      rcases he01 with ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩ <;>
        have hvc := congrArg (fun x : Fin 3 × Fin k ↦ x.2.1) h1 <;> dsimp only at hvc <;> omega
    · exact he01
  · split_ifs at he12
    · rw [SimpleGraph.edge_adj] at he12
      rcases he12 with ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩ <;>
        have hvc := congrArg (fun x : Fin 3 × Fin k ↦ x.2.1) h1 <;> dsimp only at hvc <;> omega
    · exact he12

/-- Under `MatchesFrontier T c.1 s`, the incoming horizontal edge flag at row `i` matches
`s.hMask i`. -/
theorem cb3_hIn_eq {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)} [DecidableRel T.Adj]
    {c : Fin k} {s : CB3State} (hfront : MatchesFrontier T c.1 s) (i : Fin 3) :
    (if h : 0 < c.1 then decide (T.Adj (i, ⟨c.1 - 1, by omega⟩) (i, c)) else false) =
      s.hMask i := by
  by_cases hc0 : c.1 = 0
  · simp only [matchesFrontier_def, hc0, ↓reduceIte] at hfront
    subst hfront
    simp [cb3State_hMask_start, hc0]
  · have hpos : 0 < c.1 := by omega
    have hlt : c.1 < k := c.isLt
    simp only [matchesFrontier_def, hc0, ↓reduceIte, hlt, ↓reduceDIte] at hfront
    simp only [hpos, ↓reduceDIte]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (hfront.2.2.1 i).symm

/-- Acyclicity and column-`c` reachability characterization of `prefixWithCut T c.1` under
`MatchesFrontier T c.1 s`. -/
theorem cb3_G0_acyc_and_reach {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)}
    (hle : T ≤ rectGridGraph 3 k) {c : Fin k} {s : CB3State}
    (hfront : MatchesFrontier T c.1 s) :
    (prefixWithCut T c.1).IsAcyclic ∧
      (∀ a b : Fin 3, (prefixWithCut T c.1).Reachable (a, c) (b, c) ↔
        a = b ∨ (s.hMask a = true ∧ s.hMask b = true ∧ s.compId a = s.compId b)) := by
  refine ⟨?_, fun a b ↦ ?_⟩
  · by_cases hc0 : c.1 = 0
    · rw [hc0, prefixWithCut_zero]; exact SimpleGraph.isAcyclic_bot
    · have hlt : c.1 < k := c.isLt
      simp only [matchesFrontier_def, hc0, ↓reduceIte, hlt, ↓reduceDIte] at hfront
      exact hfront.2.2.2.1
  · by_cases hab : a = b
    · subst hab; simp
    · constructor
      · intro hr
        by_cases ha : s.hMask a = true
        · by_cases hb : s.hMask b = true
          · by_cases hc0 : c.1 = 0
            · simp only [matchesFrontier_def, hc0, ↓reduceIte] at hfront
              subst hfront; simp [cb3State_hMask_start] at ha
            · have hlt : c.1 < k := c.isLt
              simp only [matchesFrontier_def, hc0, ↓reduceIte, hlt, ↓reduceDIte] at hfront
              exact Or.inr ⟨ha, hb, (hfront.2.2.2.2.2 a b ha hb).mp hr⟩
          · exfalso
            have hiso := prefixWithCut_isolated_of_hMask_false hle hfront (Bool.eq_false_iff.mpr hb)
            obtain ⟨p⟩ := hr.symm
            cases p with
            | nil => exact hab rfl
            | cons hbw _ => exact hiso _ hbw
        · exfalso
          have hiso := prefixWithCut_isolated_of_hMask_false hle hfront (Bool.eq_false_iff.mpr ha)
          obtain ⟨p⟩ := hr
          cases p with
          | nil => exact hab rfl
          | cons haw _ => exact hiso _ haw
      · rintro (rfl | ⟨ha, hb, hcid⟩)
        · exact SimpleGraph.Reachable.refl _
        · by_cases hc0 : c.1 = 0
          · simp only [matchesFrontier_def, hc0, ↓reduceIte] at hfront
            subst hfront; simp [cb3State_hMask_start] at ha
          · have hlt : c.1 < k := c.isLt
            simp only [matchesFrontier_def, hc0, ↓reduceIte, hlt, ↓reduceDIte] at hfront
            exact (hfront.2.2.2.2.2 a b ha hb).mpr hcid

/-- Local acyclicity `cb3LocalAcyclic s (colOfGraph T c) = true` implies `(cb3Gmid T c).IsAcyclic`.
-/
theorem cb3Gmid_acyc_of_localAcyclic {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)}
    [DecidableRel T.Adj] (hle : T ≤ rectGridGraph 3 k) {c : Fin k} {s : CB3State}
    (hfront : MatchesFrontier T c.1 s) (hac : cb3LocalAcyclic s (colOfGraph T c) = true) :
    (cb3Gmid T c).IsAcyclic := by
  obtain ⟨hG0_acyc, hG0_reach⟩ := cb3_G0_acyc_and_reach hle hfront
  let e01 : SimpleGraph (Fin 3 × Fin k) :=
    if T.Adj (0, c) (1, c) then SimpleGraph.edge (0, c) (1, c) else ⊥
  let G01 : SimpleGraph (Fin 3 × Fin k) := prefixWithCut T c.1 ⊔ e01
  have hG01_acyc : G01.IsAcyclic := by
    dsimp only [G01, e01]
    split_ifs with h01
    · rw [SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable]
      · exact hG0_acyc
      · intro hr
        rw [hG0_reach] at hr
        rcases hr with h0 | ⟨hm0, hm1, hcid⟩
        · exact absurd h0 (by decide)
        · have hv01 : (colOfGraph T c).v01 = true := by simp [colOfGraph_def, h01]
          rw [cb3LocalAcyclic_def] at hac
          simp only [hv01, hm0, hm1, hcid, Bool.not_true, Bool.false_or,
            bne_self_eq_false, Bool.false_and] at hac
          exact Bool.false_ne_true hac
    · simpa using hG0_acyc
  rw [cb3Gmid_def]
  change (G01 ⊔ (if T.Adj (1, c) (2, c) then SimpleGraph.edge (1, c) (2, c) else ⊥)).IsAcyclic
  split_ifs with h12
  · rw [SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable]
    · exact hG01_acyc
    · intro hr
      dsimp only [G01, e01] at hr
      split_ifs at hr with h01
      · rw [reachable_sup_edge_iff] at hr
        rcases hr with hr12 | ⟨hr10, _⟩ | ⟨_, hr02⟩
        · rw [hG0_reach] at hr12
          rcases hr12 with h0 | ⟨hm1, hm2, hcid⟩
          · exact absurd h0 (by decide)
          · have hv12 : (colOfGraph T c).v12 = true := by simp [colOfGraph_def, h12]
            rw [cb3LocalAcyclic_def] at hac
            simp only [hv12, hm1, hm2, hcid, Bool.not_true, Bool.false_or,
              bne_self_eq_false, Bool.and_false, Bool.false_and] at hac
            exact Bool.false_ne_true hac
        · rw [hG0_reach] at hr10
          rcases hr10 with h0 | ⟨hm1, hm0, hcid⟩
          · exact absurd h0 (by decide)
          · have hv01 : (colOfGraph T c).v01 = true := by simp [colOfGraph_def, h01]
            rw [cb3LocalAcyclic_def] at hac
            simp only [hv01, hm0, hm1, hcid.symm, Bool.not_true, Bool.false_or,
              bne_self_eq_false, Bool.false_and] at hac
            exact Bool.false_ne_true hac
        · rw [hG0_reach] at hr02
          rcases hr02 with h0 | ⟨hm0, hm2, hcid⟩
          · exact absurd h0 (by decide)
          · have hv01 : (colOfGraph T c).v01 = true := by simp [colOfGraph_def, h01]
            have hv12 : (colOfGraph T c).v12 = true := by simp [colOfGraph_def, h12]
            rw [cb3LocalAcyclic_def] at hac
            simp only [hv01, hv12, hm0, hm2, hcid, Bool.not_true, Bool.false_or,
              bne_self_eq_false, Bool.and_false] at hac
            exact Bool.false_ne_true hac
      · simp only [sup_bot_eq] at hr
        rw [hG0_reach] at hr
        rcases hr with h0 | ⟨hm1, hm2, hcid⟩
        · exact absurd h0 (by decide)
        · have hv12 : (colOfGraph T c).v12 = true := by simp [colOfGraph_def, h12]
          rw [cb3LocalAcyclic_def] at hac
          simp only [hv12, hm1, hm2, hcid, Bool.not_true, Bool.false_or,
            bne_self_eq_false, Bool.and_false, Bool.false_and] at hac
          exact Bool.false_ne_true hac
  · simpa using hG01_acyc

/-- Reachability between rows of column `c` in `cb3Gmid T c` matches the decidable relation
`cb3LocalReach s (colOfGraph T c)`. -/
theorem cb3Gmid_reach_iff {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)} [DecidableRel T.Adj]
    (hle : T ≤ rectGridGraph 3 k) {c : Fin k} {s : CB3State}
    (hfront : MatchesFrontier T c.1 s) (a b : Fin 3) :
    (cb3Gmid T c).Reachable (a, c) (b, c) ↔ cb3LocalReach s (colOfGraph T c) a b = true := by
  have hG0_reach := (cb3_G0_acyc_and_reach hle hfront).2
  let e01 : SimpleGraph (Fin 3 × Fin k) :=
    if T.Adj (0, c) (1, c) then SimpleGraph.edge (0, c) (1, c) else ⊥
  let G01 : SimpleGraph (Fin 3 × Fin k) := prefixWithCut T c.1 ⊔ e01
  have hrel_sound : ∀ x y : Fin 3,
      cb3LocalRel s (colOfGraph T c) x y = true → (cb3Gmid T c).Reachable (x, c) (y, c) := by
    intro x y hrel
    simp only [cb3LocalRel_def, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrel
    rcases hrel with ((rfl | ⟨⟨hx, hy⟩, hcid⟩) | ⟨hv01, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
        ⟨hv12, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact SimpleGraph.Reachable.refl _
    · rw [cb3Gmid_def]
      exact ((hG0_reach x y).mpr (Or.inr ⟨hx, hy, hcid⟩)).mono (le_trans le_sup_left le_sup_left)
    · have h01 : T.Adj (0, c) (1, c) := by simpa [colOfGraph_def] using hv01
      exact (show (cb3Gmid T c).Adj (0, c) (1, c) from by
        rw [cb3Gmid_def]; left; right; simp [h01, SimpleGraph.edge_adj]).reachable
    · have h01 : T.Adj (0, c) (1, c) := by simpa [colOfGraph_def] using hv01
      exact (show (cb3Gmid T c).Adj (1, c) (0, c) from by
        rw [cb3Gmid_def]; left; right; simp [h01, SimpleGraph.edge_adj]).reachable
    · have h12 : T.Adj (1, c) (2, c) := by simpa [colOfGraph_def] using hv12
      exact (show (cb3Gmid T c).Adj (1, c) (2, c) from by
        rw [cb3Gmid_def]; right; simp [h12, SimpleGraph.edge_adj]).reachable
    · have h12 : T.Adj (1, c) (2, c) := by simpa [colOfGraph_def] using hv12
      exact (show (cb3Gmid T c).Adj (2, c) (1, c) from by
        rw [cb3Gmid_def]; right; simp [h12, SimpleGraph.edge_adj]).reachable
  have hG0_to_reach : ∀ x y : Fin 3,
      (prefixWithCut T c.1).Reachable (x, c) (y, c) →
        cb3LocalReach s (colOfGraph T c) x y = true := by
    intro x y hr
    rw [hG0_reach] at hr
    simp only [cb3LocalReach_def, cb3LocalRel_def, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases hr with rfl | ⟨hx, hy, hcid⟩
    · left; left; left; left; left; left; rfl
    · left; left; left; left; left; right; exact ⟨⟨hx, hy⟩, hcid⟩
  have hG01_to_reach : ∀ x y : Fin 3,
      G01.Reachable (x, c) (y, c) → cb3LocalReach s (colOfGraph T c) x y = true := by
    intro x y hr
    dsimp only [G01, e01] at hr
    split_ifs at hr with h01
    · rw [reachable_sup_edge_iff] at hr
      have h01r : cb3LocalReach s (colOfGraph T c) 0 1 = true := by
        have hv01 : (colOfGraph T c).v01 = true := by simp [colOfGraph_def, h01]
        simp [cb3LocalReach_def, cb3LocalRel_def, hv01]
      have h10r : cb3LocalReach s (colOfGraph T c) 1 0 = true := by
        have hv01 : (colOfGraph T c).v01 = true := by simp [colOfGraph_def, h01]
        simp [cb3LocalReach_def, cb3LocalRel_def, hv01]
      rcases hr with hxy | ⟨hx0, h1y⟩ | ⟨hx1, h0y⟩
      · exact hG0_to_reach x y hxy
      · exact cb3LocalReach_trans s (colOfGraph T c) x 0 y (hG0_to_reach x 0 hx0)
          (cb3LocalReach_trans s (colOfGraph T c) 0 1 y h01r (hG0_to_reach 1 y h1y))
      · exact cb3LocalReach_trans s (colOfGraph T c) x 1 y (hG0_to_reach x 1 hx1)
          (cb3LocalReach_trans s (colOfGraph T c) 1 0 y h10r (hG0_to_reach 0 y h0y))
    · simp only [sup_bot_eq] at hr
      exact hG0_to_reach x y hr
  constructor
  · intro hr
    rw [cb3Gmid_def] at hr
    change (G01 ⊔ (if T.Adj (1, c) (2, c) then SimpleGraph.edge (1, c) (2, c) else ⊥)).Reachable
      (a, c) (b, c) at hr
    split_ifs at hr with h12
    · rw [reachable_sup_edge_iff] at hr
      have h12r : cb3LocalReach s (colOfGraph T c) 1 2 = true := by
        have hv12 : (colOfGraph T c).v12 = true := by simp [colOfGraph_def, h12]
        simp [cb3LocalReach_def, cb3LocalRel_def, hv12]
      have h21r : cb3LocalReach s (colOfGraph T c) 2 1 = true := by
        have hv12 : (colOfGraph T c).v12 = true := by simp [colOfGraph_def, h12]
        simp [cb3LocalReach_def, cb3LocalRel_def, hv12]
      rcases hr with hab | ⟨ha1, h2b⟩ | ⟨ha2, h1b⟩
      · exact hG01_to_reach a b hab
      · exact cb3LocalReach_trans s (colOfGraph T c) a 1 b (hG01_to_reach a 1 ha1)
          (cb3LocalReach_trans s (colOfGraph T c) 1 2 b h12r (hG01_to_reach 2 b h2b))
      · exact cb3LocalReach_trans s (colOfGraph T c) a 2 b (hG01_to_reach a 2 ha2)
          (cb3LocalReach_trans s (colOfGraph T c) 2 1 b h21r (hG01_to_reach 1 b h1b))
    · simp only [sup_bot_eq] at hr
      exact hG01_to_reach a b hr
  · intro hr
    simp only [cb3LocalReach_def, Bool.or_eq_true, Bool.and_eq_true] at hr
    rcases hr with ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hrel_sound a b h
    · exact (hrel_sound a 0 h1).trans (hrel_sound 0 b h2)
    · exact (hrel_sound a 1 h1).trans (hrel_sound 1 b h2)
    · exact (hrel_sound a 2 h1).trans (hrel_sound 2 b h2)

/-- Every vertex in columns `≤ c.1` is reachable in `cb3Gmid T c` from some row of column `c`. -/
theorem cb3Gmid_hu_reaches_c {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)} [DecidableRel T.Adj]
    {c : Fin k} {s : CB3State} (hfront : MatchesFrontier T c.1 s)
    (u : Fin 3 × Fin k) (hu : u.2.1 < c.1 + 1) :
    ∃ a : Fin 3, (cb3Gmid T c).Reachable u (a, c) := by
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
  · have hc0 : c.1 ≠ 0 := by omega
    have hck : c.1 < k := c.isLt
    simp only [matchesFrontier_def, hc0, ↓reduceIte, hck, ↓reduceDIte] at hfront
    obtain ⟨a, _, hra⟩ := hfront.2.2.2.2.1 u hlt
    rw [cb3Gmid_def]
    exact ⟨a, hra.mono (le_trans le_sup_left le_sup_left)⟩
  · have hu_eq : u = (u.1, c) := Prod.ext rfl (Fin.ext heq)
    exact ⟨u.1, hu_eq ▸ SimpleGraph.Reachable.refl _⟩

/-- Pendant-edge preservation of acyclicity and prior-column reachability when adding the
horizontal cut edges from `c` to `c + 1`. -/
theorem prefixWithCut_succ_pendant_props {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k))
    [DecidableRel T.Adj] (hle : T ≤ rectGridGraph 3 k) (c : Fin k) (hnext : c.1 + 1 < k) :
    let c' : Fin k := ⟨c.1 + 1, hnext⟩
    ((cb3Gmid T c).IsAcyclic → (prefixWithCut T (c.1 + 1)).IsAcyclic) ∧
    (∀ x y : Fin 3 × Fin k, x.2 ≠ c' → y.2 ≠ c' →
      ((prefixWithCut T (c.1 + 1)).Reachable x y ↔ (cb3Gmid T c).Reachable x y)) := by
  intro c'
  let e0 : SimpleGraph (Fin 3 × Fin k) :=
    if T.Adj (0, c) (0, c') then SimpleGraph.edge (0, c) (0, c') else ⊥
  let e1 : SimpleGraph (Fin 3 × Fin k) :=
    if T.Adj (1, c) (1, c') then SimpleGraph.edge (1, c) (1, c') else ⊥
  let e2 : SimpleGraph (Fin 3 × Fin k) :=
    if T.Adj (2, c) (2, c') then SimpleGraph.edge (2, c) (2, c') else ⊥
  let G₁ : SimpleGraph (Fin 3 × Fin k) := cb3Gmid T c ⊔ e0
  let G₂ : SimpleGraph (Fin 3 × Fin k) := G₁ ⊔ e1
  let G₃ : SimpleGraph (Fin 3 × Fin k) := G₂ ⊔ e2
  have hpre_eq : prefixWithCut T (c.1 + 1) = G₃ := by
    have h1 := prefixWithCut_succ_eq T hle c
    rw [dite_eq_left hnext] at h1
    simpa only [G₃, G₂, G₁, e0, e1, e2, sup_assoc] using h1
  have hc_lt : c.1 < c'.1 := Nat.lt_succ_self c.1
  have hiso0 : ∀ w, ¬ (cb3Gmid T c).Adj (0, c') w := cb3Gmid_isolated_gt hle hc_lt 0
  have hiso1 : ∀ w, ¬ (cb3Gmid T c).Adj (1, c') w := cb3Gmid_isolated_gt hle hc_lt 1
  have hiso2 : ∀ w, ¬ (cb3Gmid T c).Adj (2, c') w := cb3Gmid_isolated_gt hle hc_lt 2
  have hne_c : ∀ i : Fin 3, (i, c) ≠ (i, c') := fun i heq ↦ by
    have h2 := congrArg (fun x : Fin 3 × Fin k ↦ x.2.1) heq
    dsimp only [c'] at h2; omega
  have hiso_edge_col : ∀ {i j : Fin 3} (hi : j ≠ i) (P : Prop) [Decidable P] (w : Fin 3 × Fin k),
      ¬ (if P then SimpleGraph.edge (i, c) (i, c') else ⊥).Adj (j, c') w := by
    intro i j hi P _ w he
    split_ifs at he
    · rw [SimpleGraph.edge_adj] at he
      rcases he with ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩ <;> exact hi (congrArg Prod.fst h1)
    · exact he
  have hiso1_G1 : ∀ w, ¬ G₁.Adj (1, c') w := by
    intro w hw
    rcases hw with hwG | hwe0
    · exact hiso1 w hwG
    · exact hiso_edge_col (by decide : (1 : Fin 3) ≠ 0) _ w hwe0
  have hiso2_G2 : ∀ w, ¬ G₂.Adj (2, c') w := by
    intro w hw
    rcases hw with (hwG | hwe0) | hwe1
    · exact hiso2 w hwG
    · exact hiso_edge_col (by decide : (2 : Fin 3) ≠ 0) _ w hwe0
    · exact hiso_edge_col (by decide : (2 : Fin 3) ≠ 1) _ w hwe1
  have hp0 : (G₁.IsAcyclic ↔ (cb3Gmid T c).IsAcyclic) ∧
      (∀ x y, x.2 ≠ c' → y.2 ≠ c' → (G₁.Reachable x y ↔ (cb3Gmid T c).Reachable x y)) := by
    dsimp only [G₁, e0]
    split_ifs
    · have hp := sup_pendant_edge_props (hne_c 0) hiso0
      exact ⟨hp.1, fun x y hx hy ↦ hp.2 x y (fun h ↦ hx (congrArg Prod.snd h))
        (fun h ↦ hy (congrArg Prod.snd h))⟩
    · simp
  have hp1 : (G₂.IsAcyclic ↔ G₁.IsAcyclic) ∧
      (∀ x y, x.2 ≠ c' → y.2 ≠ c' → (G₂.Reachable x y ↔ G₁.Reachable x y)) := by
    dsimp only [G₂, e1]
    split_ifs
    · have hp := sup_pendant_edge_props (hne_c 1) hiso1_G1
      exact ⟨hp.1, fun x y hx hy ↦ hp.2 x y (fun h ↦ hx (congrArg Prod.snd h))
        (fun h ↦ hy (congrArg Prod.snd h))⟩
    · simp
  have hp2 : (G₃.IsAcyclic ↔ G₂.IsAcyclic) ∧
      (∀ x y, x.2 ≠ c' → y.2 ≠ c' → (G₃.Reachable x y ↔ G₂.Reachable x y)) := by
    dsimp only [G₃, e2]
    split_ifs
    · have hp := sup_pendant_edge_props (hne_c 2) hiso2_G2
      exact ⟨hp.1, fun x y hx hy ↦ hp.2 x y (fun h ↦ hx (congrArg Prod.snd h))
        (fun h ↦ hy (congrArg Prod.snd h))⟩
    · simp
  rw [hpre_eq]
  refine ⟨fun hG ↦ hp2.1.mpr (hp1.1.mpr (hp0.1.mpr hG)), fun x y hx hy ↦ ?_⟩
  exact (hp2.2 x y hx hy).trans ((hp1.2 x y hx hy).trans (hp0.2 x y hx hy))

end FrontierGraphLemmas

end

end Papers.arxiv_2202_06234
