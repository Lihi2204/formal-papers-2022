module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Jarosław Grytczuk,
   Bartłomiej Pawlik, "Extensions and reductions of squarefree words", arXiv:2209.08507,
   https://arxiv.org/abs/2209.08507, DOI: https://doi.org/10.1016/j.disc.2023.113825. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08507.Defs
public import Papers.arxiv_2209_08507.DyadicGraphs
public import PaperLib.Combinatorics.SimpleGraph.NonrepetitiveColoring
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.NonrepetitiveColoring

import Mathlib.Data.Rat.Cast.Order

/-!
# Complete Bifurcate Trees Over 12 Letters and the 4-Letter Obstruction (Section 2.4)

Formalization of Section 2.4 of Michał Dębski, Jarosław Grytczuk, and Bartłomiej Pawlik,
*"Extensions and reductions of square-free words"* (`arXiv:2209.08507`), under standard Lean
axioms: Kündgen–Pelsmajer (`kundgen_pelsmajer`), complete finite and bi-infinite bifurcate trees
over `12` letters via `dyadicGraph` / `dyadicLineGraph`, and the `4`-letter length-`6` lower
bound via a `{a, b}` / `{c, d}` seam partition invariant.

## Main declarations

* `Papers.arxiv_2209_08507.kundgen_pelsmajer`: Theorem 4.
* `Papers.arxiv_2209_08507.exists_completeBifurcateTree_fin12`,
  `Papers.arxiv_2209_08507.exists_completeBifurcateTree_of_twelve_le_card`: Theorem 5.
* `Papers.arxiv_2209_08507.exists_completeBifurcateTreeBiInfinite_fin12`,
  `Papers.arxiv_2209_08507.exists_completeBifurcateTreeBiInfinite_of_twelve_le_card`: Theorem 6.
* `Papers.arxiv_2209_08507.not_exists_squareFreeExtTree_completeBelow_seven`,
  `Papers.arxiv_2209_08507.not_exists_completeBifurcateTree_of_card_le_four`: Theorem 7.

## Source correspondence

`Jumping_Thue_18.09_arxiv.tex`, Section 2.4 (L292–331):
* L300–301: `kundgen_pelsmajer`.
* L312–318: `exists_completeBifurcateTree_fin12`,
  `exists_completeBifurcateTree_of_twelve_le_card`.
* L320–325:
  `exists_completeBifurcateTreeBiInfinite_fin12`,
  `exists_completeBifurcateTreeBiInfinite_of_twelve_le_card`.
* L327–331:
  `not_exists_squareFreeExtTree_completeBelow_seven`,
  `not_exists_completeBifurcateTree_of_card_le_four`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_08507

universe u

section KundgenPelsmajer

/-- **Theorem 4 (Kündgen–Pelsmajer)**: every outerplanar
simple graph `G` admits a square-free `12`-coloring. -/
theorem kundgen_pelsmajer {V : Type*} {G : SimpleGraph V} (hG : G.IsOuterplanar) :
    G.HasSquareFreeColoring 12 :=
  hG.hasSquareFreeColoring_twelve

end KundgenPelsmajer

section SharedHelpers

private lemma exists_walk_of_isChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (rest : List V), (u :: rest).IsChain G.Adj →
      ∃ w : V, ∃ p : G.Walk u w, p.support = u :: rest
  | u, [], _ => ⟨u, SimpleGraph.Walk.nil, rfl⟩
  | u, v :: rest, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨w, p, hp⟩ := exists_walk_of_isChain v rest h.2
    exact ⟨w, SimpleGraph.Walk.cons h.1 p, by simp [hp]⟩

private lemma isSquareFree_map_of_chain {V α : Type*} {G : SimpleGraph V} {c : V → α}
    (hc : G.IsSquareFreeColoring c) {l : List V} (hnodup : l.Nodup)
    (hchain : l.IsChain G.Adj) : (l.map c).IsSquareFree := by
  cases l with
  | nil => simp
  | cons u rest =>
    obtain ⟨w, p, hp⟩ := exists_walk_of_isChain u rest hchain
    simpa [hp] using (SimpleGraph.isSquareFreeColoring_iff.mp hc) p
      ((SimpleGraph.Walk.isPath_def p).mpr (hp.symm ▸ hnodup))

private lemma exists_inj_fin_of_le_enatCard {α : Type u} {n : ℕ}
    (hα : (n : ℕ∞) ≤ ENat.card α) : ∃ f : Fin n → α, Function.Injective f := by
  by_cases hfin : Finite α
  · obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    have hcard : ENat.card α = (m : ℕ∞) := by
      rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hnm : n ≤ m := WithTop.coe_le_coe.mp (hα.trans_eq hcard)
    exact ⟨e.symm ∘ Fin.castLE hnm, e.symm.injective.comp (Fin.castLE_injective hnm)⟩
  · have : Infinite α := not_finite_iff_infinite.mp hfin
    exact ⟨(Infinite.natEmbedding α) ∘ Fin.val,
      (Infinite.natEmbedding α).injective.comp Fin.val_injective⟩

private lemma extendAt_map {α β : Type*} (f : α → β) (w : List α) (i : ℕ) (x : α) :
    (extendAt w i x).map f = extendAt (w.map f) i (f x) := by
  simp [extendAt_apply, List.map_take, List.map_drop]

private lemma mem_extendAt {α : Type*} {w : List α} {i : ℕ} {x y : α}
    (hy : y ∈ extendAt w i x) : y = x ∨ y ∈ w := by
  rw [extendAt_apply, List.mem_append, List.mem_cons] at hy
  rcases hy with h | rfl | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_drop h)

private lemma getElem_extendAt_lt {α : Type*} {w : List α} {i j : ℕ} (hi : i ≤ w.length)
    (hji : j < i) (x : α) (hj : j < (extendAt w i x).length) :
    (extendAt w i x)[j] = w[j]'(by omega) := by
  simp only [extendAt_apply]
  rw [List.getElem_append_left (by simp [List.length_take_of_le hi, hji])]; simp

private lemma getElem_extendAt_eq {α : Type*} {w : List α} {i : ℕ} (hi : i ≤ w.length)
    (x : α) (h : i < (extendAt w i x).length) : (extendAt w i x)[i] = x := by
  simp only [extendAt_apply]
  rw [List.getElem_append_right (by simp [List.length_take_of_le hi])]
  simp [List.length_take_of_le hi]

private lemma getElem_extendAt_gt {α : Type*} {w : List α} {i j : ℕ} (hi : i ≤ w.length)
    (hij : i < j) (x : α) (hj : j < (extendAt w i x).length) :
    (extendAt w i x)[j] = w[j - 1]'(by rw [length_extendAt hi] at hj; omega) := by
  simp only [extendAt_apply]
  rw [List.getElem_append_right (by simp [List.length_take_of_le hi]; omega)]
  rcases Nat.exists_eq_add_of_lt hij with ⟨m, rfl⟩
  simp [List.length_take_of_le hi, show i + m + 1 - i = m + 1 by omega,
    show i + m + 1 - 1 = i + m by omega]

private lemma isChain_extendAt {α : Type*} {R : α → α → Prop} {w : List α} (hw : w.IsChain R)
    {i : ℕ} (hi : i ≤ w.length) (x : α) (hleft : ∀ h : 0 < i, R (w[i - 1]'(by omega)) x)
    (hright : ∀ h : i < w.length, R x (w[i]'h)) : (extendAt w i x).IsChain R := by
  rw [List.isChain_iff_getElem] at hw ⊢
  intro j hj; have hj_len : j + 1 < w.length + 1 := by rwa [length_extendAt hi] at hj
  by_cases hj1 : j + 1 < i
  · rw [getElem_extendAt_lt hi (by omega), getElem_extendAt_lt hi hj1]; exact hw j (by omega)
  · by_cases hj2 : j + 1 = i
    · have h2 : (extendAt w i x)[j + 1] = x := by
        simp only [hj2]; exact getElem_extendAt_eq hi x _
      rw [getElem_extendAt_lt hi (by omega), h2]
      exact (show i - 1 = j by omega) ▸ hleft (by omega)
    · by_cases hj3 : j = i
      · subst hj3; rw [getElem_extendAt_eq hi, getElem_extendAt_gt hi (by omega)]
        exact hright (by omega)
      · rw [getElem_extendAt_gt hi (by omega), getElem_extendAt_gt hi (by omega)]
        simpa [show j - 1 + 1 = j by omega] using hw (j - 1) (by omega)

private lemma ulift_parent_down {V : Type 0} {parent : V → Option V} {u v : ULift.{u} V}
    (h : (parent u.down).map ULift.up = some v) : parent u.down = some v.down := by
  cases hp : parent u.down <;> simp_all [eq_comm]

private lemma ulift_reaches_root {V : Type 0} {root : V} {parent : V → Option V}
    (hreach : ∀ v : V, ∃ d : ℕ, (fun o : Option V ↦ o.bind parent)^[d] (some v) = some root)
    (v : ULift.{u} V) : ∃ d : ℕ, (fun o : Option (ULift.{u} V) ↦
      o.bind (fun w ↦ (parent w.down).map ULift.up))^[d] (some v) = some (ULift.up root) := by
  obtain ⟨d, hd⟩ := hreach v.down
  have hcomm : ∀ k o, (fun x : Option (ULift.{u} V) ↦ x.bind (fun w ↦
      (parent w.down).map ULift.up))^[k] (o.map ULift.up) =
      ((fun x : Option V ↦ x.bind parent)^[k] o).map ULift.up := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro o; simp only [Function.iterate_succ_apply, ← ih]; cases o <;> rfl
  exact ⟨d, by simpa [Option.map_some] using (hcomm d (some v.down)).trans (congrArg _ hd)⟩

end SharedHelpers

section FiniteBifurcateTree

private def dyadicUnitOf (d k : ℕ) : DyadicUnit :=
  if hk : k ≤ 2 ^ d then dyadicUnitVal d ⟨k, Nat.lt_succ_of_le hk⟩ else dyadicUnitVal 0 0

private lemma dyadicUnitOf_val {d k : ℕ} (hk : k ≤ 2 ^ d) :
    (dyadicUnitOf d k).1 = (k : ℚ) / (2 ^ d : ℚ) := by simp [dyadicUnitOf, hk, dyadicUnitVal_val]

private lemma dyadicUnitOf_succ_two_mul {d k : ℕ} (hk : k ≤ 2 ^ d) :
    dyadicUnitOf (d + 1) (2 * k) = dyadicUnitOf d k := by
  have hk2 : 2 * k ≤ 2 ^ (d + 1) := by rw [pow_succ']; omega
  apply Subtype.ext; rw [dyadicUnitOf_val hk2, dyadicUnitOf_val hk, pow_succ']; push_cast
  field_simp

private inductive DyadicWordTreeAt : ℕ → Type
  | root : DyadicWordTreeAt 0
  | child {d : ℕ} (v : DyadicWordTreeAt d) (i : Fin (d + 2)) : DyadicWordTreeAt (d + 1)

private abbrev DyadicWordTreeNode : Type := Σ d : ℕ, DyadicWordTreeAt d

private def dyadicIdxNew (d : ℕ) (ks : List ℕ) (i : Fin (d + 2)) : ℕ :=
  if i.val = 0 then 2 * ks.getD 0 1 - 1
  else if i.val = d + 1 then 2 * ks.getD d 1 + 1
  else ks.getD (i.val - 1) 1 + ks.getD i.val 1

private def dyadicIdx : {d : ℕ} → DyadicWordTreeAt d → List ℕ
  | 0, .root => [1]
  | d + 1, .child v i =>
    extendAt ((dyadicIdx v).map (2 * ·)) i.val (dyadicIdxNew d (dyadicIdx v) i)

private def dyadicPts {d : ℕ} (v : DyadicWordTreeAt d) : List DyadicUnit :=
  (dyadicIdx v).map (dyadicUnitOf (d + 1))

private lemma dyadicGraph_adj_of_mid_rat {a b m : DyadicUnit} (hadj : dyadicGraph.Adj a b)
    (hlt : a.1 < b.1) (hm : m.1 = (a.1 + b.1) / 2) :
    dyadicGraph.Adj a m ∧ dyadicGraph.Adj m b := by
  rw [dyadicGraph_adj_iff] at hadj
  rcases hadj with ⟨n, k, hk, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
  · have h2n : (2 ^ n : ℚ) ≠ 0 := by positivity
    have h2n1 : (2 ^ (n + 1) : ℚ) ≠ 0 := by positivity
    have ha' : a.1 = ((2 * k : ℕ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
      rw [ha, div_eq_div_iff h2n h2n1, pow_succ']; push_cast; ring
    have hb' : b.1 = ((2 * k + 1 + 1 : ℕ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
      rw [hb, div_eq_div_iff h2n h2n1, pow_succ']; push_cast; ring
    have hm' : m.1 = ((2 * k + 1 : ℕ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
      rw [hm, ha, hb, pow_succ']; push_cast; field_simp; ring
    exact ⟨dyadicGraph_adj_iff.mpr ⟨n + 1, 2 * k, by rw [pow_succ']; omega, Or.inl ⟨ha', hm'⟩⟩,
      dyadicGraph_adj_iff.mpr ⟨n + 1, 2 * k + 1, by rw [pow_succ']; omega, Or.inl ⟨hm', hb'⟩⟩⟩
  · exfalso
    have : (k : ℚ) / (2 ^ n : ℚ) < ((k + 1 : ℕ) : ℚ) / (2 ^ n : ℚ) :=
      div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
    linarith

private lemma dyadicPts_child_eq {d : ℕ} (v : DyadicWordTreeAt d) (i : Fin (d + 2))
    (hden : ∀ k ∈ dyadicIdx v, k < 2 ^ (d + 1)) :
    dyadicPts (.child v i) =
      extendAt (dyadicPts v) i.val (dyadicUnitOf (d + 2) (dyadicIdxNew d (dyadicIdx v) i)) := by
  have hmap : ((dyadicIdx v).map (2 * ·)).map (dyadicUnitOf (d + 2)) = dyadicPts v := by
    rw [dyadicPts, List.map_map]
    exact List.map_congr_left fun k hk ↦ dyadicUnitOf_succ_two_mul (hden k hk).le
  simp only [dyadicPts, dyadicIdx, extendAt_map, hmap]

private lemma dyadicPts_spec : ∀ {d : ℕ} (v : DyadicWordTreeAt d),
    (dyadicIdx v).length = d + 1 ∧ (∀ k ∈ dyadicIdx v, 0 < k ∧ k < 2 ^ (d + 1)) ∧
      (dyadicIdx v).IsChain (· < ·) ∧ (dyadicPts v).IsChain dyadicGraph.Adj
  | 0, .root => ⟨rfl, by simp [dyadicIdx], List.isChain_singleton _, List.isChain_singleton _⟩
  | d + 1, .child v i => by
    obtain ⟨hlen, hden, hlt, hadj⟩ := dyadicPts_spec v
    set ks := dyadicIdx v; set ds := ks.map (2 * ·); set kNew := dyadicIdxNew d ks i
    have hds_len : ds.length = d + 1 := by simp [ds, hlen]
    have hpts_len : (dyadicPts v).length = d + 1 := by rw [dyadicPts, List.length_map]; exact hlen
    have hpts_val : ∀ j (hj : j < d + 1),
        ((dyadicPts v)[j]'(by omega)).1 = ((ks[j]'(by omega) : ℕ) : ℚ) / (2 ^ (d + 1) : ℚ) := by
      intro j hj; simp only [dyadicPts, List.getElem_map]
      exact dyadicUnitOf_val (hden (ks[j]'(by omega)) (List.getElem_mem (by omega))).2.le
    have hnew : (0 < kNew ∧ kNew < 2 ^ (d + 2)) ∧
        (∀ h : 0 < i.val, ks[i.val - 1]'(by omega) * 2 < kNew ∧
          dyadicGraph.Adj ((dyadicPts v)[i.val - 1]'(by omega)) (dyadicUnitOf (d + 2) kNew)) ∧
        (∀ h : i.val < d + 1, kNew < ks[i.val]'(by omega) * 2 ∧
          dyadicGraph.Adj (dyadicUnitOf (d + 2) kNew) ((dyadicPts v)[i.val]'(by omega))) := by
      by_cases hi0 : i.val = 0
      · have hk0 := hden (ks[0]'(by omega)) (List.getElem_mem (by omega))
        have hkNew : kNew = 2 * ks[0]'(by omega) - 1 := by
          simp [kNew, dyadicIdxNew, hi0, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 0 < ks.length)]
        have hkNew_bd : 0 < kNew ∧ kNew < 2 ^ (d + 2) := by rw [hkNew, pow_succ']; omega
        have h0_val : ((dyadicPts v)[0]'(by omega)).1 =
            ((kNew + 1 : ℕ) : ℚ) / (2 ^ (d + 2) : ℚ) := by
          rw [hpts_val 0 (by omega), div_eq_div_iff (by positivity) (by positivity), pow_succ',
            show kNew + 1 = 2 * ks[0]'(by omega) by omega]; push_cast; ring
        refine ⟨hkNew_bd, fun _ ↦ by omega, fun _ ↦ ⟨by simp only [hi0]; omega, ?_⟩⟩
        exact dyadicGraph_adj_iff.mpr ⟨d + 2, kNew, hkNew_bd.2,
          Or.inl ⟨dyadicUnitOf_val hkNew_bd.2.le, by simpa [hi0] using h0_val⟩⟩
      · by_cases hid : i.val = d + 1
        · have hkd := hden (ks[d]'(by omega)) (List.getElem_mem (by omega))
          have hkNew : kNew = 2 * ks[d]'(by omega) + 1 := by
            simp [kNew, dyadicIdxNew, hid, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : d < ks.length)]
          have hkNew_bd : 0 < kNew ∧ kNew < 2 ^ (d + 2) := by rw [hkNew, pow_succ']; omega
          have hd_val : ((dyadicPts v)[d]'(by omega)).1 =
              ((2 * ks[d]'(by omega) : ℕ) : ℚ) / (2 ^ (d + 2) : ℚ) := by
            rw [hpts_val d (by omega), div_eq_div_iff (by positivity) (by positivity), pow_succ']
            push_cast; ring
          have hid_sub : i.val - 1 = d := by omega
          refine ⟨hkNew_bd, fun _ ↦ ⟨by simp only [hid_sub, hkNew]; omega, ?_⟩, fun _ ↦ by omega⟩
          refine dyadicGraph_adj_iff.mpr ⟨d + 2, 2 * ks[d]'(by omega), by rw [pow_succ']; omega,
            Or.inl ⟨by simpa [hid_sub] using hd_val, ?_⟩⟩
          rw [show 2 * ks[d]'(by omega) + 1 = kNew by omega]; exact dyadicUnitOf_val hkNew_bd.2.le
        · have hka := hden (ks[i.val - 1]'(by omega)) (List.getElem_mem (by omega))
          have hkb := hden (ks[i.val]'(by omega)) (List.getElem_mem (by omega))
          have hkNew : kNew = ks[i.val - 1]'(by omega) + ks[i.val]'(by omega) := by
            simp [kNew, dyadicIdxNew, hi0, hid, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i.val - 1 < ks.length),
              List.getElem?_eq_getElem (by omega : i.val < ks.length)]
          have hkNew_bd : 0 < kNew ∧ kNew < 2 ^ (d + 2) := by rw [hkNew, pow_succ']; omega
          have hkab_lt : ks[i.val - 1]'(by omega) < ks[i.val]'(by omega) := by
            simpa [show i.val - 1 + 1 = i.val by omega] using
              List.isChain_iff_getElem.mp hlt (i.val - 1) (by omega)
          have hpts_lt : ((dyadicPts v)[i.val - 1]'(by omega)).1 <
              ((dyadicPts v)[i.val]'(by omega)).1 := by
            rw [hpts_val (i.val - 1) (by omega), hpts_val i.val (by omega)]
            exact div_lt_div_of_pos_right (by exact_mod_cast hkab_lt) (by positivity)
          have hpts_adj : dyadicGraph.Adj ((dyadicPts v)[i.val - 1]'(by omega))
              ((dyadicPts v)[i.val]'(by omega)) := by
            simpa [show i.val - 1 + 1 = i.val by omega] using
              List.isChain_iff_getElem.mp hadj (i.val - 1) (by omega)
          have hm_eq : (dyadicUnitOf (d + 2) kNew).1 = (((dyadicPts v)[i.val - 1]'(by omega)).1 +
              ((dyadicPts v)[i.val]'(by omega)).1) / 2 := by
            rw [dyadicUnitOf_val hkNew_bd.2.le, hpts_val (i.val - 1) (by omega),
              hpts_val i.val (by omega), hkNew, pow_succ']; push_cast; field_simp
          have hadj_mid := dyadicGraph_adj_of_mid_rat hpts_adj hpts_lt hm_eq
          exact ⟨hkNew_bd, fun _ ↦ ⟨by omega, hadj_mid.1⟩, fun _ ↦ ⟨by omega, hadj_mid.2⟩⟩
    have hds_lt : ds.IsChain (· < ·) := List.isChain_iff_getElem.mpr fun j hj ↦ by
      simp only [ds, List.getElem_map]; have := List.isChain_iff_getElem.mp hlt j
        (by simpa [ds] using hj); omega
    refine ⟨(by change (extendAt ds i.val kNew).length = d + 2
                rw [length_extendAt (by omega), hds_len]), fun k hk ↦ ?_, ?_, ?_⟩
    · rcases mem_extendAt hk with rfl | hk_ds
      · exact hnew.1
      · obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk_ds; have := hden k' hk'; rw [pow_succ']; omega
    · refine isChain_extendAt hds_lt (by omega) kNew
        (fun h ↦ by simp only [ds, List.getElem_map]; have := (hnew.2.1 h).1; omega)
        (fun h ↦ by simp only [ds, List.getElem_map]; have := (hnew.2.2 (by omega)).1; omega)
    · rw [dyadicPts_child_eq v i (fun k hk ↦ (hden k hk).2)]
      exact isChain_extendAt hadj (by omega) (dyadicUnitOf (d + 2) kNew)
        (fun h ↦ (hnew.2.1 h).2) (fun h ↦ (hnew.2.2 (by omega)).2)

private lemma length_dyadicPts {d : ℕ} (v : DyadicWordTreeAt d) : (dyadicPts v).length = d + 1 :=
  by simp [dyadicPts, (dyadicPts_spec v).1]

private lemma dyadicPts_child_map {α : Type*} (c : DyadicUnit → α) {d : ℕ}
    (v : DyadicWordTreeAt d) (i : Fin (d + 2)) :
    (dyadicPts (.child v i)).map c = extendAt ((dyadicPts v).map c) i.val
      (c (dyadicUnitOf (d + 2) (dyadicIdxNew d (dyadicIdx v) i))) := by
  rw [dyadicPts_child_eq v i (fun k hk ↦ ((dyadicPts_spec v).2.1 k hk).2), extendAt_map]

private lemma isSquareFree_map_dyadicPts {c : DyadicUnit → Fin 12}
    (hc : dyadicGraph.IsSquareFreeColoring c) {d : ℕ} (v : DyadicWordTreeAt d) :
    ((dyadicPts v).map c).IsSquareFree := by
  obtain ⟨_, hden, hlt, hadj⟩ := dyadicPts_spec v
  have hlt_trans : Trans (α := ℕ) (· < ·) (· < ·) (· < ·) := ⟨fun {_ _ _} ↦ lt_trans⟩
  have hnodup_idx : (dyadicIdx v).Nodup := hlt.pairwise.imp ne_of_lt
  have hnodup : (dyadicPts v).Nodup := hnodup_idx.map_on fun a ha b hb heq ↦ by
    have hval := congrArg Subtype.val heq
    rw [dyadicUnitOf_val (hden a ha).2.le, dyadicUnitOf_val (hden b hb).2.le] at hval
    have h2 : (2 ^ (d + 1) : ℚ) ≠ 0 := by positivity
    exact_mod_cast mul_right_cancel₀ h2 ((div_eq_div_iff h2 h2).mp hval)
  exact isSquareFree_map_of_chain hc hnodup hadj

private noncomputable def completeBifurcateTreeFin12 : BifurcateTree (Fin 12) := by
  classical
  have hc_ex := SimpleGraph.hasSquareFreeColoring_iff.mp dyadicGraph_hasSquareFreeColoring_twelve
  let c : DyadicUnit → Fin 12 := hc_ex.choose
  have hc : dyadicGraph.IsSquareFreeColoring c := hc_ex.choose_spec
  let parentFn : DyadicWordTreeNode → Option DyadicWordTreeNode
    | ⟨0, .root⟩ => none | ⟨d + 1, .child v _⟩ => some ⟨d, v⟩
  let wordFn : DyadicWordTreeNode → List (Fin 12) := fun v ↦ (dyadicPts v.2).map c
  have hreaches : ∀ v : DyadicWordTreeNode, ∃ k : ℕ,
      (fun o : Option DyadicWordTreeNode ↦ o.bind parentFn)^[k] (some v) = some ⟨0, .root⟩ := by
    rintro ⟨d, v⟩; induction v with
    | root => exact ⟨0, rfl⟩
    | child _ _ ih => exact ⟨ih.choose + 1, by simpa [parentFn] using ih.choose_spec⟩
  have hword_len : ∀ v : DyadicWordTreeNode, (wordFn v).length = v.1 + 1 := fun v ↦ by
    simp [wordFn, length_dyadicPts]
  let posVal : ∀ {u v : DyadicWordTreeNode}, parentFn u = some v → ℕ
    | ⟨0, .root⟩, _, h => nomatch h | ⟨_ + 1, .child _ i⟩, _, _ => i.val
  have hpos_lt : ∀ {u v : DyadicWordTreeNode} (h : parentFn u = some v),
      posVal h < (wordFn v).length + 1 := by
    rintro ⟨_ | d, vu⟩ v h
    · cases vu; simp [parentFn] at h
    · cases vu with | child v' i =>
        have hv : (⟨d, v'⟩ : DyadicWordTreeNode) = v := Option.some.inj h
        subst hv; rw [hword_len]; exact i.isLt
  refine
    { Vertex := DyadicWordTreeNode, root := ⟨0, .root⟩, parent := parentFn, parent_root := rfl,
      reaches_root := hreaches, word := wordFn, isBifurcate_word := fun ⟨d, v⟩ ↦ ?_,
      posOfChild := fun h ↦ ⟨posVal h, hpos_lt h⟩,
      posOfChild_injective := fun {v u₁ u₂} h₁ h₂ heq ↦ ?_,
      word_child := fun {u v} h ↦ ?_ }
  · rw [isBifurcate_iff]
    refine ⟨isSquareFree_map_dyadicPts hc v, fun i hi ↦ ?_⟩
    have hi' : i < d + 2 := by have hlen := hword_len ⟨d, v⟩; dsimp at hlen; omega
    let iFin : Fin (d + 2) := ⟨i, hi'⟩
    refine ⟨c (dyadicUnitOf (d + 2) (dyadicIdxNew d (dyadicIdx v) iFin)), ?_⟩
    change (extendAt ((dyadicPts v).map c) i _).IsSquareFree
    rw [← dyadicPts_child_map c v iFin]; exact isSquareFree_map_dyadicPts hc (.child v iFin)
  · rcases u₁ with ⟨_ | d₁, vu₁⟩
    · cases vu₁; exact nomatch h₁
    rcases u₂ with ⟨_ | d₂, vu₂⟩
    · cases vu₂; exact nomatch h₂
    cases vu₁ with | child v₁ i₁ => cases vu₂ with | child v₂ i₂ =>
      have hv₁ : (⟨d₁, v₁⟩ : DyadicWordTreeNode) = v := Option.some.inj h₁
      have hv₂ : (⟨d₂, v₂⟩ : DyadicWordTreeNode) = v := Option.some.inj h₂
      have hval : i₁.val = i₂.val := congrArg Fin.val heq
      cases hv₁; cases hv₂; have hi : i₁ = i₂ := Fin.ext hval; subst hi; rfl
  · rcases u with ⟨_ | d, vu⟩
    · cases vu; exact nomatch h
    · cases vu with | child v' i =>
        have hv : (⟨d, v'⟩ : DyadicWordTreeNode) = v := Option.some.inj h; subst hv
        exact ⟨c (dyadicUnitOf (d + 2) (dyadicIdxNew d (dyadicIdx v') i)),
          dyadicPts_child_map c v' i⟩

private lemma completeBifurcateTreeFin12_isComplete : completeBifurcateTreeFin12.IsComplete := by
  rw [BifurcateTree.isComplete_iff]; rintro ⟨d, v⟩ i
  have hlen : (completeBifurcateTreeFin12.word ⟨d, v⟩).length = d + 1 := by
    change ((dyadicPts v).map _).length = d + 1; rw [List.length_map, length_dyadicPts]
  exact ⟨⟨d + 1, .child v ⟨i.val, by have := i.isLt; omega⟩⟩, rfl, Fin.ext rfl⟩

/-- **Theorem 5 (`\label{Theorem Bifurcate Tree}`, `Fin 12` form)**: there exists a complete
bifurcate tree over `Fin 12`. -/
theorem exists_completeBifurcateTree_fin12 : ∃ T : BifurcateTree (Fin 12), T.IsComplete :=
  ⟨completeBifurcateTreeFin12, completeBifurcateTreeFin12_isComplete⟩

private def mapBifurcateTree {α : Type 0} {β : Type u} (T : BifurcateTree α)
    {f : α → β} (hf : Function.Injective f) : BifurcateTree β where
  Vertex := ULift.{u} T.Vertex; root := ULift.up T.root
  parent v := (T.parent v.down).map ULift.up; parent_root := by simp [T.parent_root]
  reaches_root := ulift_reaches_root T.reaches_root; word v := (T.word v.down).map f
  isBifurcate_word v := (T.isBifurcate_word v.down).map_of_injective hf
  posOfChild {u v} h := Fin.cast (by simp) (T.posOfChild (ulift_parent_down h))
  posOfChild_injective {v u₁ u₂} h₁ h₂ heq := by
    cases u₁ with | up u₁ => cases u₂ with | up u₂ =>
      exact congrArg ULift.up (T.posOfChild_injective (ulift_parent_down h₁)
        (ulift_parent_down h₂) (Fin.ext (by simpa using congrArg Fin.val heq)))
  word_child {u v} h := by
    obtain ⟨x, hx⟩ := T.word_child (ulift_parent_down h); refine ⟨f x, ?_⟩
    rw [show (T.word u.down).map f = _ from congrArg (List.map f) hx, extendAt_map]; rfl

/-- **Theorem 5 (`\label{Theorem Bifurcate Tree}`, arbitrary alphabet form)**: over any alphabet
`α` with `12 ≤ ENat.card α`, there exists a complete bifurcate tree. -/
theorem exists_completeBifurcateTree_of_twelve_le_card {α : Type u} (hα : 12 ≤ ENat.card α) :
    ∃ T : BifurcateTree α, T.IsComplete := by
  obtain ⟨f, hf⟩ := exists_inj_fin_of_le_enatCard (α := α) (n := 12) hα
  let T := mapBifurcateTree completeBifurcateTreeFin12 hf
  refine ⟨T, BifurcateTree.isComplete_iff.mpr fun v i ↦ ?_⟩
  cases v with | up v =>
    obtain ⟨u, hu, hpos⟩ := BifurcateTree.isComplete_iff.mp completeBifurcateTreeFin12_isComplete
      v ⟨i.val, by simpa [T, mapBifurcateTree] using i.isLt⟩
    exact ⟨ULift.up u, by simp [T, mapBifurcateTree, hu],
      Fin.ext (by simpa [T, mapBifurcateTree] using congrArg Fin.val hpos)⟩

end FiniteBifurcateTree

section BiInfiniteBifurcateTree

private noncomputable def dyadicRealMid (a b : DyadicReal) : DyadicReal :=
  ⟨(a.1 + b.1) / 2, by
    classical
    obtain ⟨n₁, k₁, ha⟩ := a.2; obtain ⟨n₂, k₂, hb⟩ := b.2; let m : ℕ := max n₁ n₂
    refine ⟨m + 1, k₁ * (2 ^ (m - n₁) : ℤ) + k₂ * (2 ^ (m - n₂) : ℤ), ?_⟩
    have hp1 : (2 ^ m : ℚ) = (2 ^ n₁ : ℚ) * (2 ^ (m - n₁) : ℚ) := by
      norm_cast; rw [← pow_add, Nat.add_sub_cancel' (le_max_left n₁ n₂)]
    have hp2 : (2 ^ m : ℚ) = (2 ^ n₂ : ℚ) * (2 ^ (m - n₂) : ℚ) := by
      norm_cast; rw [← pow_add, Nat.add_sub_cancel' (le_max_right n₁ n₂)]
    rw [ha, hb, pow_succ']; push_cast; field_simp
    linear_combination (k₁ : ℚ) * (2 ^ n₂ : ℚ) * hp1 + (k₂ : ℚ) * (2 ^ n₁ : ℚ) * hp2⟩

private lemma dyadicRealMid_val (a b : DyadicReal) :
    (dyadicRealMid a b).1 = (a.1 + b.1) / 2 := rfl

private inductive BiInfDyadicNode : Type
  | root : BiInfDyadicNode
  | child (v : BiInfDyadicNode) (j : ℤ) : BiInfDyadicNode

private noncomputable def biSeq : BiInfDyadicNode → ℤ → DyadicReal
  | .root => dyadicRealOfInt
  | .child v j => extendBiInfinite (biSeq v) j (dyadicRealMid (biSeq v (j - 1)) (biSeq v j))

private lemma dyadicLineGraph_adj_mid {a b : DyadicReal} (hadj : dyadicLineGraph.Adj a b)
    (hlt : a.1 < b.1) :
    dyadicLineGraph.Adj a (dyadicRealMid a b) ∧ dyadicLineGraph.Adj (dyadicRealMid a b) b := by
  rw [dyadicLineGraph_adj_iff] at hadj
  rcases hadj with ⟨n, k, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
  · have h2n : (2 ^ n : ℚ) ≠ 0 := by positivity
    have h2n1 : (2 ^ (n + 1) : ℚ) ≠ 0 := by positivity
    have ha' : a.1 = ((2 * k : ℤ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
      rw [ha, div_eq_div_iff h2n h2n1, pow_succ']; push_cast; ring
    have hb' : b.1 = (((2 * k + 1) + 1 : ℤ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
      rw [hb, div_eq_div_iff h2n h2n1, pow_succ']; push_cast; ring
    have hm : (dyadicRealMid a b).1 = ((2 * k + 1 : ℤ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
      rw [dyadicRealMid_val, ha, hb, pow_succ']; push_cast; field_simp; ring
    exact ⟨dyadicLineGraph_adj_iff.mpr ⟨n + 1, 2 * k, Or.inl ⟨ha', hm⟩⟩,
      dyadicLineGraph_adj_iff.mpr ⟨n + 1, 2 * k + 1, Or.inl ⟨hm, hb'⟩⟩⟩
  · exfalso
    have : (k : ℚ) / (2 ^ n : ℚ) < ((k + 1 : ℤ) : ℚ) / (2 ^ n : ℚ) :=
      div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
    linarith

private lemma strictMono_extendBiInfinite {f : ℤ → DyadicReal} (hf : StrictMono f) {j : ℤ}
    {m : DyadicReal} (hm1 : f (j - 1) < m) (hm2 : m < f j) :
    StrictMono (extendBiInfinite f j m) := by
  intro a b hab; simp only [extendBiInfinite_apply]
  by_cases hbj : b < j
  · simp only [show a < j by omega, hbj, ↓reduceIte]; exact hf hab
  · by_cases hbe : b = j
    · subst hbe; simp only [show a < b by omega, lt_irrefl b, ↓reduceIte]
      exact lt_of_le_of_lt (hf.le_iff_le.mpr (by omega)) hm1
    · simp only [hbj, hbe, ↓reduceIte]
      by_cases haj : a < j
      · simp only [haj, ↓reduceIte]; exact lt_of_lt_of_le (hf haj) (hf.le_iff_le.mpr (by omega))
      · by_cases hae : a = j
        · subst hae; simp only [lt_irrefl a, ↓reduceIte]
          exact lt_of_lt_of_le hm2 (hf.le_iff_le.mpr (by omega))
        · simp only [haj, hae, ↓reduceIte]; exact hf (by omega)

private lemma adj_extendBiInfinite {f : ℤ → DyadicReal} (hf : StrictMono f)
    (hadj : ∀ z : ℤ, dyadicLineGraph.Adj (f z) (f (z + 1))) (j : ℤ) :
    ∀ z : ℤ, dyadicLineGraph.Adj (extendBiInfinite f j (dyadicRealMid (f (j - 1)) (f j)) z)
      (extendBiInfinite f j (dyadicRealMid (f (j - 1)) (f j)) (z + 1)) := by
  intro z
  have hadj_j : dyadicLineGraph.Adj (f (j - 1)) (f j) := by
    simpa [sub_add_cancel] using hadj (j - 1)
  have hmid := dyadicLineGraph_adj_mid hadj_j (hf (by omega))
  by_cases hz1 : z + 1 < j
  · simp only [extendBiInfinite_apply, show z < j by omega, hz1, ↓reduceIte]; exact hadj z
  · by_cases hz2 : z + 1 = j
    · have hz_eq : z = j - 1 := by omega
      subst hz_eq; simp only [extendBiInfinite_apply, show j - 1 < j by omega, lt_irrefl j,
        sub_add_cancel, ↓reduceIte]; exact hmid.1
    · by_cases hz3 : z = j
      · subst hz3; simp only [extendBiInfinite_apply, lt_irrefl z, show ¬ z + 1 < z by omega,
          show z + 1 ≠ z by omega, add_sub_cancel_right, ↓reduceIte]; exact hmid.2
      · simp only [extendBiInfinite_apply, show ¬ z < j by omega, hz3,
          show ¬ z + 1 < j by omega, hz2, ↓reduceIte]
        rw [show z + 1 - 1 = (z - 1) + 1 by omega]; exact hadj (z - 1)

private lemma biSeq_spec (v : BiInfDyadicNode) :
    StrictMono (biSeq v) ∧ ∀ z : ℤ, dyadicLineGraph.Adj (biSeq v z) (biSeq v (z + 1)) := by
  induction v with
  | root =>
    refine ⟨fun a b hab ↦ ?_,
      fun z ↦ dyadicLineGraph_adj_iff.mpr ⟨0, z, Or.inl (by simp [biSeq])⟩⟩
    change (dyadicRealOfInt a).1 < (dyadicRealOfInt b).1
    rw [dyadicRealOfInt_val, dyadicRealOfInt_val]; exact Int.cast_lt.mpr hab
  | child v j ih =>
    obtain ⟨hmono, hadj⟩ := ih
    have hfj_lt : (biSeq v (j - 1)).1 < (biSeq v j).1 := hmono (by omega : j - 1 < j)
    have hm1 : biSeq v (j - 1) < dyadicRealMid (biSeq v (j - 1)) (biSeq v j) :=
      show (biSeq v (j - 1)).1 < _ by rw [dyadicRealMid_val]; linarith
    have hm2 : dyadicRealMid (biSeq v (j - 1)) (biSeq v j) < biSeq v j :=
      show _ < (biSeq v j).1 by rw [dyadicRealMid_val]; linarith
    exact ⟨strictMono_extendBiInfinite hmono hm1 hm2, adj_extendBiInfinite hmono hadj j⟩

private lemma isSquareFreeBiInfinite_comp_biSeq {c : DyadicReal → Fin 12}
    (hc : dyadicLineGraph.IsSquareFreeColoring c) (v : BiInfDyadicNode) :
    InfiniteWord.IsSquareFreeBiInfinite (c ∘ biSeq v) := by
  intro a L; obtain ⟨hmono, hadj⟩ := biSeq_spec v
  let l : List DyadicReal := InfiniteWord.biSlice (biSeq v) a L
  have hmap : InfiniteWord.biSlice (c ∘ biSeq v) a L = l.map c :=
    List.ext_getElem (by simp [l]) fun i hi _ ↦ by simp [l, InfiniteWord.getElem_biSlice]
  have hnodup : l.Nodup := List.nodup_iff_injective_getElem.mpr fun i j hij ↦ Fin.ext (by
    simp only [l, InfiniteWord.getElem_biSlice] at hij; have := hmono.injective hij; omega)
  have hchain : l.IsChain dyadicLineGraph.Adj := List.isChain_iff_getElem.mpr fun i hi ↦ by
    simp only [l, InfiniteWord.getElem_biSlice]
    have hstep := hadj (a + (i : ℤ))
    rwa [show a + ((i + 1 : ℕ) : ℤ) = a + (i : ℤ) + 1 by push_cast; ring]
  rw [hmap]; exact isSquareFree_map_of_chain hc hnodup hchain

private lemma biSeq_child_comp {α : Type*} (c : DyadicReal → α) (v : BiInfDyadicNode) (j : ℤ) :
    c ∘ biSeq (.child v j) =
      extendBiInfinite (c ∘ biSeq v) j (c (dyadicRealMid (biSeq v (j - 1)) (biSeq v j))) := by
  ext z; simp only [Function.comp_apply, extendBiInfinite_apply, biSeq]; split_ifs <;> rfl

private noncomputable def completeBifurcateTreeBiInfFin12 :
    BifurcateTreeBiInfinite (Fin 12) := by
  classical
  have hc_ex :=
    SimpleGraph.hasSquareFreeColoring_iff.mp dyadicLineGraph_hasSquareFreeColoring_twelve
  let c : DyadicReal → Fin 12 := hc_ex.choose
  have hc : dyadicLineGraph.IsSquareFreeColoring c := hc_ex.choose_spec
  let parentFn : BiInfDyadicNode → Option BiInfDyadicNode
    | .root => none | .child v _ => some v
  have hreaches : ∀ v : BiInfDyadicNode,
      ∃ d : ℕ, (fun o : Option BiInfDyadicNode ↦ o.bind parentFn)^[d] (some v) = some .root := by
    intro v; induction v with
    | root => exact ⟨0, rfl⟩
    | child v j ih => exact ⟨ih.choose + 1, by simpa [parentFn] using ih.choose_spec⟩
  refine
    { Vertex := BiInfDyadicNode, root := .root, parent := parentFn, parent_root := rfl,
      reaches_root := hreaches, word := fun v ↦ c ∘ biSeq v, isBifurcate_word := fun v ↦ ?_,
      posOfChild := fun {u _} h ↦ match u, h with | .child _ j, _ => j,
      posOfChild_injective := fun {v u₁ u₂} h₁ h₂ heq ↦ ?_,
      word_child := fun {u v} h ↦ ?_ }
  · rw [isBifurcateBiInfinite_iff]
    refine ⟨isSquareFreeBiInfinite_comp_biSeq hc v, fun j ↦
      ⟨c (dyadicRealMid (biSeq v (j - 1)) (biSeq v j)), ?_⟩⟩
    rw [← biSeq_child_comp c v j]; exact isSquareFreeBiInfinite_comp_biSeq hc (.child v j)
  · rcases u₁ with _ | ⟨v₁, j₁⟩; · exact nomatch h₁
    rcases u₂ with _ | ⟨v₂, j₂⟩; · exact nomatch h₂
    have hv₁ : v₁ = v := Option.some.inj h₁; have hv₂ : v₂ = v := Option.some.inj h₂
    have hj : j₁ = j₂ := heq; subst hv₁ hv₂ hj; rfl
  · rcases u with _ | ⟨v', j⟩; · exact nomatch h
    have hv : v' = v := Option.some.inj h; subst hv
    exact ⟨c (dyadicRealMid (biSeq v' (j - 1)) (biSeq v' j)), biSeq_child_comp c v' j⟩

private lemma completeBifurcateTreeBiInfFin12_isComplete :
    completeBifurcateTreeBiInfFin12.IsComplete :=
  BifurcateTreeBiInfinite.isComplete_iff.mpr fun v j ↦ ⟨.child v j, rfl, rfl⟩

/-- **Theorem 6 (`\label{Theorem Bifurcate Tree Infinite}`, `Fin 12` form)**: there exists a
complete bifurcate tree of doubly infinite words over `Fin 12`. -/
theorem exists_completeBifurcateTreeBiInfinite_fin12 :
    ∃ T : BifurcateTreeBiInfinite (Fin 12), T.IsComplete :=
  ⟨completeBifurcateTreeBiInfFin12, completeBifurcateTreeBiInfFin12_isComplete⟩

private def mapBifurcateTreeBiInfinite {α : Type 0} {β : Type u}
    (T : BifurcateTreeBiInfinite α) {f : α → β} (hf : Function.Injective f) :
    BifurcateTreeBiInfinite β where
  Vertex := ULift.{u} T.Vertex; root := ULift.up T.root
  parent v := (T.parent v.down).map ULift.up; parent_root := by simp [T.parent_root]
  reaches_root := ulift_reaches_root T.reaches_root; word v := f ∘ T.word v.down
  isBifurcate_word v := (T.isBifurcate_word v.down).comp_of_injective hf
  posOfChild {u v} h := T.posOfChild (ulift_parent_down h)
  posOfChild_injective {v u₁ u₂} h₁ h₂ heq := by
    cases u₁; cases u₂
    exact congrArg ULift.up (T.posOfChild_injective (ulift_parent_down h₁)
      (ulift_parent_down h₂) heq)
  word_child {u v} h := by
    obtain ⟨x, hx⟩ := T.word_child (ulift_parent_down h); refine ⟨f x, ?_⟩; ext z
    change f (T.word u.down z) =
      extendBiInfinite (f ∘ T.word v.down) (T.posOfChild (ulift_parent_down h)) (f x) z
    rw [hx]; simp only [Function.comp_apply, extendBiInfinite_apply]; split_ifs <;> rfl

/-- **Theorem 6 (`\label{Theorem Bifurcate Tree Infinite}`, arbitrary alphabet form)**: over any
alphabet `α` with `12 ≤ ENat.card α`, there exists a complete bifurcate tree of doubly infinite
words. -/
theorem exists_completeBifurcateTreeBiInfinite_of_twelve_le_card {α : Type u}
    (hα : 12 ≤ ENat.card α) : ∃ T : BifurcateTreeBiInfinite α, T.IsComplete := by
  obtain ⟨f, hf⟩ := exists_inj_fin_of_le_enatCard (α := α) (n := 12) hα
  let T := mapBifurcateTreeBiInfinite completeBifurcateTreeBiInfFin12 hf
  refine ⟨T, BifurcateTreeBiInfinite.isComplete_iff.mpr fun v j ↦ ?_⟩
  cases v with | up v =>
    obtain ⟨u, hu, hpos⟩ :=
      BifurcateTreeBiInfinite.isComplete_iff.mp completeBifurcateTreeBiInfFin12_isComplete v j
    exact ⟨ULift.up u, by simp [T, mapBifurcateTreeBiInfinite, hu], hpos⟩

end BiInfiniteBifurcateTree

section FourLetterLowerBound

private lemma finite_and_natCard_le_of_enatCard_le {α : Type u} {k : ℕ}
    (h : ENat.card α ≤ k) : Finite α ∧ Nat.card α ≤ k := by
  have hfin : Finite α := ENat.card_lt_top.mp (lt_of_le_of_lt h (WithTop.coe_lt_top k))
  refine ⟨hfin, ?_⟩; rw [ENat.card_eq_coe_natCard α] at h; exact WithTop.coe_le_coe.mp h

private lemma length_le_three_of_subset_card_le_two {α : Type u} [Finite α] {S : Set α}
    (hS : Nat.card ↥S ≤ 2) {w : List α} (hw : w.IsSquareFree) (hwS : ∀ x ∈ w, x ∈ S) :
    w.length ≤ 3 := by
  let w' : List ↥S := w.attach.map fun ⟨x, hx⟩ ↦ ⟨x, hwS x hx⟩
  have hmap : w'.map Subtype.val = w := List.ext_getElem (by simp [w']) fun i hi _ ↦ by simp [w']
  have hsf' : w'.IsSquareFree :=
    (List.isSquareFree_map_iff_of_injective Subtype.coe_injective).mp (hmap ▸ hw)
  simpa [w'] using hsf'.length_le_three_of_card_le_two hS

private lemma exists_partition_le_two_of_card_le_four {α : Type u} [Finite α]
    (hα : Nat.card α ≤ 4) {a c : α} (hac : a ≠ c) :
    ∃ A B : Set α, a ∈ A ∧ c ∈ B ∧ (∀ x : α, x ∈ A ∨ x ∈ B) ∧
      Nat.card ↥A ≤ 2 ∧ Nat.card ↥B ≤ 2 := by
  classical
  by_cases hex : ∃ b : α, b ≠ a ∧ b ≠ c
  · obtain ⟨b, hba, hbc⟩ := hex
    let A : Set α := {a, b}; let B : Set α := Aᶜ
    have hA_card : A.ncard = 2 := Set.ncard_pair (Ne.symm hba)
    have hsum : A.ncard + B.ncard = Nat.card α := Set.ncard_add_ncard_compl A
    refine ⟨A, B, Or.inl rfl, by rintro (rfl | rfl) <;> contradiction,
      fun x ↦ by by_cases hx : x ∈ A <;> simp [B, hx],
      by rw [Nat.card_coe_set_eq, hA_card], by rw [Nat.card_coe_set_eq]; omega⟩
  · let A : Set α := {a}; let B : Set α := Aᶜ
    have hB_card : Nat.card ↥B ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ((by by_contra h; exact hex ⟨x, hx, h⟩ : x = c).trans
        (by by_contra h; exact hex ⟨y, hy, h⟩ : y = c).symm)⟩
    refine ⟨A, B, rfl, hac.symm, fun x ↦ by by_cases hx : x ∈ A <;> simp [B, hx],
      by rw [Nat.card_coe_set_eq, Set.ncard_singleton]; decide, by omega⟩

private def SeamInv {α : Type u} (T : SquareFreeExtTree α) (A B : Set α)
    (v : T.Vertex) (l seam r : ℕ) : Prop :=
  l < seam ∧ seam < r ∧ r ≤ (T.word v).length ∧
    (∀ i : ℕ, l ≤ i → i < seam → ∀ hi : i < (T.word v).length, (T.word v)[i]'hi ∈ A) ∧
    (∀ i : ℕ, seam ≤ i → i < r → ∀ hi : i < (T.word v).length, (T.word v)[i]'hi ∈ B)

private lemma seamSlice_length_le_three {α : Type u} [Finite α] {w : List α}
    (hw : w.IsSquareFree) {S : Set α} (hS : Nat.card ↥S ≤ 2) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.length) (hmem : ∀ i : ℕ, a ≤ i → i < b → ∀ hi : i < w.length, w[i]'hi ∈ S) :
    b - a ≤ 3 := by
  let sl : List α := (w.drop a).take (b - a)
  have hlen : sl.length = b - a := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hsub : ∀ x ∈ sl, x ∈ S := fun x hx ↦ by
    rw [List.mem_iff_getElem] at hx; obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j < b - a := hlen ▸ hj
    rw [List.getElem_take, List.getElem_drop]; exact hmem (a + j) (by omega) (by omega) (by omega)
  exact hlen ▸ length_le_three_of_subset_card_le_two hS
    (hw.of_infix ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)) hsub

private lemma seamInv_span_le_six {α : Type u} [Finite α] {T : SquareFreeExtTree α}
    {A B : Set α} (hA : Nat.card ↥A ≤ 2) (hB : Nat.card ↥B ≤ 2)
    {v : T.Vertex} {l seam r : ℕ} (h : SeamInv T A B v l seam r) : r - l ≤ 6 := by
  obtain ⟨hl, hr, hle, hleft, hright⟩ := h
  have h1 := seamSlice_length_le_three (T.isSquareFree_word v) hA hl.le (hr.le.trans hle) hleft
  have h2 := seamSlice_length_le_three (T.isSquareFree_word v) hB hr.le hle hright; omega

private lemma seamInv_step {α : Type u} {T : SquareFreeExtTree α} {A B : Set α}
    (hpart : ∀ x : α, x ∈ A ∨ x ∈ B) {v u : T.Vertex} {l seam r : ℕ}
    (h : SeamInv T A B v l seam r) (hp : T.parent u = some v)
    (hpos : (T.posOfChild hp).val = seam) :
    ∃ seam' : ℕ, SeamInv T A B u l seam' (r + 1) := by
  obtain ⟨hl, hr, hle, hleft, hright⟩ := h
  obtain ⟨x, hx⟩ := T.word_child hp
  have hseam_le : seam ≤ (T.word v).length := by omega
  have hwu : T.word u = extendAt (T.word v) seam x := by rwa [← hpos]
  have hlen_u : (T.word u).length = (T.word v).length + 1 := by rw [hwu, length_extendAt hseam_le]
  have hlt : ∀ {i} (_ : i < seam) (hi : i < (T.word u).length),
      (T.word u)[i]'hi = (T.word v)[i]'(by omega) := fun his _ ↦ by
    simp only [hwu]; exact getElem_extendAt_lt hseam_le his x _
  have heq : ∀ (hi : seam < (T.word u).length), (T.word u)[seam]'hi = x := fun _ ↦ by
    simp only [hwu]; exact getElem_extendAt_eq hseam_le x _
  have hgt : ∀ {i} (_ : seam < i) (hi : i < (T.word u).length),
      (T.word u)[i]'hi = (T.word v)[i - 1]'(by omega) := fun hsi _ ↦ by
    simp only [hwu]; exact getElem_extendAt_gt hseam_le hsi x _
  rcases hpart x with hxA | hxB
  · refine ⟨seam + 1, by omega, by omega, by omega, fun i hi1 hi2 hi ↦ ?_, fun i hi1 hi2 hi ↦ ?_⟩
    · by_cases his : i < seam
      · rw [hlt his hi]; exact hleft i hi1 his (by omega)
      · have his_eq : i = seam := by omega
        subst his_eq; rwa [heq hi]
    · rw [hgt (by omega) hi]; exact hright (i - 1) (by omega) (by omega) (by omega)
  · refine ⟨seam, by omega, by omega, by omega, fun i hi1 hi2 hi ↦ ?_, fun i hi1 hi2 hi ↦ ?_⟩
    · rw [hlt hi2 hi]; exact hleft i hi1 hi2 (by omega)
    · by_cases his : i = seam
      · subst his; rwa [heq hi]
      · rw [hgt (by omega) hi]; exact hright (i - 1) (by omega) (by omega) (by omega)

private lemma child_length_eq {α : Type u} {T : SquareFreeExtTree α} {u v : T.Vertex}
    (hp : T.parent u = some v) : (T.word u).length = (T.word v).length + 1 := by
  obtain ⟨_, hx⟩ := T.word_child hp
  rw [hx, length_extendAt (Nat.le_of_lt_succ (T.posOfChild hp).isLt)]

private lemma seamInv_iterate {α : Type u} {T : SquareFreeExtTree α} {A B : Set α}
    (hpart : ∀ x : α, x ∈ A ∨ x ∈ B) {m : ℕ} (hm : T.IsCompleteBelow m) :
    ∀ k : ℕ, ∀ {v : T.Vertex} {l seam r : ℕ},
      SeamInv T A B v l seam r → (T.word v).length + k ≤ m →
      ∃ (v' : T.Vertex) (seam' : ℕ),
        SeamInv T A B v' l seam' (r + k) ∧ (T.word v').length = (T.word v).length + k
  | 0, v, l, seam, r, h, _ => ⟨v, seam, by simpa using h, by simp⟩
  | k + 1, v, l, seam, r, h, hbd => by
    obtain ⟨v₁, seam₁, h₁, hlen₁⟩ := seamInv_iterate hpart hm k h (by omega)
    have hseam₁_lt : seam₁ < (T.word v₁).length + 1 := by have := h₁.2.1; have := h₁.2.2.1; omega
    obtain ⟨u, hu, hpos⟩ :=
      (SquareFreeExtTree.isCompleteBelow_iff.mp hm) v₁ (by omega) ⟨seam₁, hseam₁_lt⟩
    obtain ⟨seam₂, h₂⟩ := seamInv_step hpart h₁ hu (congrArg Fin.val hpos)
    exact ⟨u, seam₂, by simpa [Nat.add_assoc] using h₂, by rw [child_length_eq hu, hlen₁]; omega⟩

private lemma not_isCompleteBelow_add_five_of_exists_two_le {α : Type u}
    (hα : ENat.card α ≤ 4) (T : SquareFreeExtTree α) (v₀ : T.Vertex)
    (hv₀ : 2 ≤ (T.word v₀).length) : ¬ T.IsCompleteBelow ((T.word v₀).length + 5) := by
  intro hm; obtain ⟨hfin, hcard⟩ := finite_and_natCard_le_of_enatCard_le hα
  have hac : (T.word v₀)[0]'(by omega) ≠ (T.word v₀)[1]'(by omega) :=
    (T.isSquareFree_word v₀).ne_getElem_succ 0 (by omega)
  obtain ⟨A, B, haA, hcB, hpart, hA, hB⟩ := exists_partition_le_two_of_card_le_four hcard hac
  have hinit : SeamInv T A B v₀ 0 1 2 := by
    refine ⟨by omega, by omega, hv₀, fun i _ hi2 _ ↦ ?_, fun i hi1 _ _ ↦ ?_⟩
    · have h0 : i = 0 := by omega
      subst h0; exact haA
    · have h1 : i = 1 := by omega
      subst h1; exact hcB
  obtain ⟨v', seam', hv', _⟩ := seamInv_iterate hpart hm 5 hinit le_rfl
  have := seamInv_span_le_six hA hB hv'; omega

/-- **Theorem 7 (`\label{Theorem Bifurcate Tree Lower Bound}`, `SquareFreeExtTree` form)**:
over any alphabet `α` with `ENat.card α ≤ 4`, no `SquareFreeExtTree` whose root has length at
most `2` can be complete up to length `7`. -/
theorem not_exists_squareFreeExtTree_completeBelow_seven {α : Type u} (hα : ENat.card α ≤ 4)
    (T : SquareFreeExtTree α) (hroot : (T.word T.root).length ≤ 2) :
    ¬ T.IsCompleteBelow 7 := by
  intro hT; have hT' := SquareFreeExtTree.isCompleteBelow_iff.mp hT
  have hgo := fun (v₀ : T.Vertex) (hv₀ : (T.word v₀).length = 2) ↦
    not_isCompleteBelow_add_five_of_exists_two_le hα T v₀ (by omega) (by simpa [hv₀] using hT)
  rcases Nat.lt_trichotomy (T.word T.root).length 1 with h0 | h1 | h2
  · obtain ⟨v₁, hv₁, _⟩ := hT' T.root (by omega) ⟨0, by omega⟩
    obtain ⟨v₂, hv₂, _⟩ := hT' v₁ (by rw [child_length_eq hv₁]; omega) ⟨0, by omega⟩
    exact hgo v₂ (by rw [child_length_eq hv₂, child_length_eq hv₁]; omega)
  · obtain ⟨v₁, hv₁, _⟩ := hT' T.root (by omega) ⟨0, by omega⟩
    exact hgo v₁ (by rw [child_length_eq hv₁, h1])
  · exact hgo T.root (by omega)

/-- **Theorem 7 (`\label{Theorem Bifurcate Tree Lower Bound}`, unconditional `BifurcateTree`
form)**: over any alphabet `α` with `ENat.card α ≤ 4`, no complete bifurcate tree exists. -/
theorem not_exists_completeBifurcateTree_of_card_le_four {α : Type u} (hα : ENat.card α ≤ 4) :
    ¬ ∃ T : BifurcateTree α, T.IsComplete := by
  rintro ⟨T, hT⟩
  let T' : SquareFreeExtTree α :=
    { Vertex := T.Vertex, root := T.root, parent := T.parent, parent_root := T.parent_root,
      reaches_root := T.reaches_root, word := T.word,
      isSquareFree_word := fun v ↦ (isBifurcate_iff.mp (T.isBifurcate_word v)).1,
      posOfChild := T.posOfChild, posOfChild_injective := T.posOfChild_injective,
      word_child := T.word_child }
  have hc : ∀ m, T'.IsCompleteBelow m := fun _ ↦
    SquareFreeExtTree.isCompleteBelow_iff.mpr fun v _ i ↦ (BifurcateTree.isComplete_iff.mp hT) v i
  by_cases hroot : (T'.word T'.root).length ≤ 2
  · exact not_exists_squareFreeExtTree_completeBelow_seven hα T' hroot (hc 7)
  · exact not_isCompleteBelow_add_five_of_exists_two_le hα T' T'.root (by omega) (hc _)

end FourLetterLowerBound

end Papers.arxiv_2209_08507
