module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.GraphFormula
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Soundness and Polynomial-Time Complexity of Bounded-Degree FO Model Checking

This module proves soundness (`evalBoundedDegreePad_eq_true_iff`), elementariness
(`isElementary_seeseBudget`), and multi-tape Turing machine polynomial-time computability
(`computableInPolyTime_evalBoundedDegreePad`) for the two-pass similarity-pruned first-order graph
evaluator built on `GraphFormula`, discharging the bounded-degree model-checking step of Theorem
 (`fopathwidth.tex:1624–1635`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_09899

open scoped List

open PaperLib Cslib.Complexity Turing.MultiTapeTM FirstOrder Language Cslib.Logic.FO

/-- Tree-locality of `neededTuplesPass`: running the reverse fold across any subformula block
`ψ.toNodes off` starting at index `off` only modifies entries strictly inside `[off, root)` (never
touching `root` or any index outside `[off, root)`), and sets child-root tuple lists directly from
`req[root]`. -/
private lemma toNodes_targets_in_range : ∀ {k : ℕ} (ψ : GraphFormula k) (off idx : ℕ)
    (h1 : off ≤ idx) (h2 : idx < off + (ψ.toNodes off).length),
    let nd := (ψ.toNodes off)[idx - off]'(by omega)
    (nd.tag = 3 → off ≤ nd.arg1 ∧ nd.arg1 < idx ∧ off ≤ nd.arg2 ∧ nd.arg2 < idx) ∧
    (nd.tag = 4 → off ≤ nd.arg1 ∧ nd.arg1 < idx)
  | _, .falsum, off, idx, h1, h2 => by
    have : idx - off = 0 := by simp [GraphFormula.toNodes_falsum] at h2; omega
    simp [GraphFormula.toNodes_falsum, this]
  | _, .equal _ _, off, idx, h1, h2 => by
    have : idx - off = 0 := by simp [GraphFormula.toNodes_equal] at h2; omega
    simp [GraphFormula.toNodes_equal, this]
  | _, .adj _ _, off, idx, h1, h2 => by
    have : idx - off = 0 := by simp [GraphFormula.toNodes_adj] at h2; omega
    simp [GraphFormula.toNodes_adj, this]
  | _, .imp a b, off, idx, h1, h2 => by
    have ha := a.toNodes_length_pos off
    have hb := b.toNodes_length_pos (off + (a.toNodes off).length)
    simp only [GraphFormula.toNodes_imp, List.length_append, List.length_singleton] at h2 ⊢
    by_cases hc1 : idx < off + (a.toNodes off).length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      exact toNodes_targets_in_range a off idx h1 hc1
    · by_cases hc2 : idx < off + (a.toNodes off).length + (b.toNodes (off +
        (a.toNodes off).length)).length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        have hrec := toNodes_targets_in_range b (off + (a.toNodes off).length) idx (by omega) hc2
        have hget : (b.toNodes (off + (a.toNodes off).length))[idx - off -
            (a.toNodes off).length]'(by omega) =
            (b.toNodes (off + (a.toNodes off).length))[idx -
            (off + (a.toNodes off).length)]'(by omega) := by congr 1; omega
        dsimp only at hrec ⊢
        rw [hget]
        exact ⟨fun ht ↦ let ⟨g1, g2, g3, g4⟩ := hrec.1 ht; ⟨by omega, g2, by omega, g4⟩,
          fun ht ↦ let ⟨g1, g2⟩ := hrec.2 ht; ⟨by omega, g2⟩⟩
      · have heq : idx = off + (a.toNodes off).length +
            (b.toNodes (off + (a.toNodes off).length)).length := by omega
        have hsing (x : FormulaNode) (i : ℕ) (hi : i < ([x] : List FormulaNode).length) :
            ([x] : List FormulaNode)[i] = x := by
          cases i with | zero => rfl | succ _ => simp at hi
        rw [List.getElem_append_right (by simp; omega), hsing]
        exact ⟨fun _ ↦ by dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩,
          fun h ↦ by dsimp at h; omega⟩
  | _, .all a, off, idx, h1, h2 => by
    have ha := a.toNodes_length_pos off
    simp only [GraphFormula.toNodes_all, List.length_append, List.length_singleton] at h2 ⊢
    by_cases hc : idx < off + (a.toNodes off).length
    · rw [List.getElem_append_left (by omega)]
      exact toNodes_targets_in_range a off idx h1 hc
    · have hsing (x : FormulaNode) (i : ℕ) (hi : i < ([x] : List FormulaNode).length) :
          ([x] : List FormulaNode)[i] = x := by
        cases i with | zero => rfl | succ _ => simp at hi
      rw [List.getElem_append_right (by omega), hsing]
      exact ⟨fun h ↦ by dsimp at h; omega, fun _ ↦ by dsimp only; exact ⟨by omega, by omega⟩⟩

/-- Child-root inheritance in `req := neededTuplesPass G nodes budget` for every embedded
subformula `ψ` inside an acyclic postfix array `nodes = pre ++ ψ.toNodes pre.length ++ suf`. -/
private lemma neededTuplesPass_children (G : Graph) (nodes : List FormulaNode) (budget : ℕ)
    (hacyc : ∀ idx < nodes.length,
      let nd := nodes.getD idx defaultFormulaNode
      (nd.tag = 3 → nd.arg1 < idx ∧ nd.arg2 < idx) ∧ (nd.tag = 4 → nd.arg1 < idx)) :
    let req := neededTuplesPass G nodes budget
    req.length = nodes.length ∧
    (nodes ≠ [] → 1 ≤ budget → req.getD (nodes.length - 1) [] = [ [] ]) ∧
    (∀ {k : ℕ} (ψ : GraphFormula k) (pre suf : List FormulaNode),
      nodes = pre ++ ψ.toNodes pre.length ++ suf →
      let off := pre.length
      let root := off + (ψ.toNodes off).length - 1
      match ψ with
      | .imp a b =>
        let l1 := (a.toNodes off).length
        let l2 := (b.toNodes (off + l1)).length
        req.getD (off + l1 - 1) [] = (req.getD root []).take budget ∧
        req.getD (off + l1 + l2 - 1) [] = (req.getD root []).take budget
      | .all a =>
        let l1 := (a.toNodes off).length
        req.getD (off + l1 - 1) [] =
          (((req.getD root []).take budget).filter (fun tup ↦ decide (tup.length < nodes.length))
            |>.flatMap fun tup ↦
              (extendDomainCap G tup (a.qrank + 1) budget).map fun v ↦ tup ++ [v]).take budget
      | _ => True) := by
  let m := nodes.length
  let init : List (List (List ℕ)) :=
    (List.range m).map fun i ↦ if i + 1 == m then ([ [] ] : List (List ℕ)).take budget else []
  let rstep (req : List (List (List ℕ))) (idx : ℕ) : List (List (List ℕ)) :=
    let nd := nodes.getD idx defaultFormulaNode
    let tups := (req.getD idx []).take budget
    if nd.tag == 3 then
      listUpdateAt [] (listUpdateAt [] req nd.arg1 tups) nd.arg2 tups
    else if nd.tag == 4 then
      let small := tups.filter fun tup ↦ decide (tup.length < m)
      let child := (small.flatMap fun tup ↦
        (extendDomainCap G tup nd.qrank budget).map fun v ↦ tup ++ [v]).take budget
      listUpdateAt [] req nd.arg1 child
    else req
  have hrstep_len (r : List (List (List ℕ))) (idx : ℕ) : (rstep r idx).length = r.length := by
    dsimp [rstep]; split_ifs <;> simp
  have hfold_len : ∀ (l : List ℕ) (r : List (List (List ℕ))),
      (l.foldl rstep r).length = r.length := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons i ls ih => intro r; rw [List.foldl_cons, ih, hrstep_len]
  have hpres : ∀ (l : List ℕ) (r : List (List (List ℕ))) (j : ℕ),
      r.length = m → j < m → (∀ idx ∈ l, idx ≤ j) →
      (l.foldl rstep r).getD j [] = r.getD j [] := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; rfl
    | cons idx ls ih =>
      intro r j hr hj hle
      have hi := hle idx List.mem_cons_self
      have hac := hacyc idx (lt_of_le_of_lt hi hj)
      have hstep_eq : (rstep r idx).getD j [] = r.getD j [] := by
        dsimp only [rstep]
        split_ifs with h3 h4
        · have ⟨g1, g2⟩ := hac.1 (beq_iff_eq.mp h3)
          rw [listUpdateAt_getD _ _ _ _ j (by simp [hr, hj]), ite_eq_right (by omega),
            listUpdateAt_getD _ _ _ _ j (by rw [hr]; exact hj), ite_eq_right (by omega)]
        · have g1 := hac.2 (beq_iff_eq.mp h4)
          rw [listUpdateAt_getD _ _ _ _ j (by rw [hr]; exact hj), ite_eq_right (by omega)]
        · rfl
      rw [List.foldl_cons, ih _ j (by rw [hrstep_len, hr]) hj
        (fun i h ↦ hle i (List.mem_cons_of_mem _ h)), hstep_eq]
  have hsplit_rev (c : ℕ) (hc : c < m) :
      neededTuplesPass G nodes budget =
        (List.range c).reverse.foldl rstep
          (rstep (((List.range (m - c - 1)).map (· + (c + 1))).reverse.foldl rstep init) c) := by
    have hrg : List.range m =
        List.range c ++ [c] ++ (List.range (m - c - 1)).map (· + (c + 1)) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases h1 : i < c
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_range]
      · by_cases h2 : i = c
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
          simp; omega
    change (List.range m).reverse.foldl rstep init = _
    rw [hrg]; simp [List.reverse_append, List.foldl_append]
  have hinit_len : init.length = m := by simp [init]
  refine ⟨by change ((List.range m).reverse.foldl rstep init).length = m
             rw [hfold_len, hinit_len],
    fun hne hbud ↦ ?_, fun {k} ψ pre suf hn ↦ ?_⟩
  · have hm_pos : 1 ≤ m := List.length_pos_of_ne_nil hne
    change ((List.range m).reverse.foldl rstep init).getD (m - 1) [] = [ [] ]
    rw [hpres (List.range m).reverse init (m - 1) hinit_len (by omega)
      (fun idx h ↦ by have := List.mem_range.mp (List.mem_reverse.mp h); omega)]
    have hlt : m - 1 < m := by omega
    simp only [init, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some, show m - 1 + 1 = m by omega, beq_self_eq_true, ↓reduceIte]
    exact List.take_of_length_le (by simpa using hbud)
  · cases ψ with
    | falsum | equal _ _ | adj _ _ => trivial
    | imp a b =>
      let off := pre.length
      let l1 := (a.toNodes off).length
      let l2 := (b.toNodes (off + l1)).length
      have hp1 := a.toNodes_length_pos off
      have hp2 := b.toNodes_length_pos (off + l1)
      let root := off + (l1 + l2 + 1) - 1
      have hroot_lt : root < m := by
        dsimp [m]; rw [hn]; simp [GraphFormula.toNodes_imp, root, off, l1, l2]
      let rpre := ((List.range (m - root - 1)).map (· + (root + 1))).reverse.foldl rstep init
      have hrpre_len : rpre.length = m := (hfold_len _ init).trans hinit_len
      have hnd_root : nodes.getD root defaultFormulaNode =
          ⟨3, k, off + l1 - 1, off + l1 + l2 - 1, max a.qrank b.qrank⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hroot_lt, Option.getD_some]
        simp only [hn, GraphFormula.toNodes_imp]
        rw [List.getElem_append_left (by simp [off, root, l1, l2]),
          List.getElem_append_right (by dsimp [root, off]; omega),
          List.getElem_append_right (by simp [off, root, l1, l2])]
        have h0 : root - off - (l1 + l2) = 0 := by dsimp [root]; omega
        simp [h0, off, l1, l2]
      have hreq_root : (neededTuplesPass G nodes budget).getD root [] = rpre.getD root [] := by
        rw [hsplit_rev root hroot_lt,
          hpres _ _ root (by rw [hrstep_len, hrpre_len]) hroot_lt
            (fun idx h ↦ (List.mem_range.mp (List.mem_reverse.mp h)).le)]
        dsimp only [rstep]; rw [hnd_root]; dsimp only
        simp only [show (3 == 3) = true from rfl, ↓reduceIte]
        rw [listUpdateAt_getD _ _ _ _ root (by rw [listUpdateAt_length, hrpre_len]; exact hroot_lt),
          ite_eq_right (by dsimp [root]; omega),
          listUpdateAt_getD _ _ _ _ root (by rw [hrpre_len]; exact hroot_lt),
          ite_eq_right (by dsimp [root]; omega)]
      have hstep_r : rstep rpre root = listUpdateAt []
          (listUpdateAt [] rpre (off + l1 - 1) ((rpre.getD root []).take budget))
          (off + l1 + l2 - 1) ((rpre.getD root []).take budget) := by
        dsimp only [rstep]; rw [hnd_root]; rfl
      have hc2_eq : (neededTuplesPass G nodes budget).getD (off + l1 + l2 - 1) [] =
          (rpre.getD root []).take budget := by
        have hroot_eq : root = off + l1 + l2 := by dsimp [root]; omega
        rw [hsplit_rev root hroot_lt, hstep_r,
          hpres _ _ (off + l1 + l2 - 1) (by simp [hrpre_len]) (by omega)
            (fun idx h ↦ by have := List.mem_range.mp (List.mem_reverse.mp h); omega),
          listUpdateAt_getD _ _ _ _ (off + l1 +
            l2 - 1) (by simp [hrpre_len]; omega), ite_eq_left rfl]
      -- For `c1 = off + l1 - 1`, indices in `[off + l1, root - 1]` belong to `b.toNodes (off +
      -- l1)`,
      -- whose targets are all `≥ off + l1 > c1`, and indices `≤ c1` have targets `< c1`!
      have hc1_eq : (neededTuplesPass G nodes budget).getD (off + l1 - 1) [] =
          (rpre.getD root []).take budget := by
        rw [hsplit_rev root hroot_lt, hstep_r]
        set r1 := listUpdateAt []
          (listUpdateAt [] rpre (off + l1 - 1) ((rpre.getD root []).take budget))
          (off + l1 + l2 - 1) ((rpre.getD root []).take budget)
        have hr1_len : r1.length = m := by simp [r1, hrpre_len]
        have hno_touch : ∀ (l : List ℕ) (r : List (List (List ℕ))), r.length = m →
            (∀ idx ∈ l, idx < root) →
            (l.foldl rstep r).getD (off + l1 - 1) [] = r.getD (off + l1 - 1) [] := by
          intro l; induction l with
          | nil => intro _ _ _; rfl
          | cons idx ls ih =>
            intro r hr hl
            have hi := hl idx List.mem_cons_self
            have hse : (rstep r idx).getD (off + l1 - 1) [] = r.getD (off + l1 - 1) [] := by
              by_cases hlow : idx ≤ off + l1 - 1
              · have hac := hacyc idx (by omega)
                dsimp only [rstep]; split_ifs with h3 h4
                · have ⟨g1, g2⟩ := hac.1 (beq_iff_eq.mp h3)
                  rw [listUpdateAt_getD _ _ _ _ _ (by simp [hr]; omega), ite_eq_right (by omega),
                    listUpdateAt_getD _ _ _ _ _ (by rw [hr]; omega), ite_eq_right (by omega)]
                · have g1 := hac.2 (beq_iff_eq.mp h4)
                  rw [listUpdateAt_getD _ _ _ _ _ (by rw [hr]; omega), ite_eq_right (by omega)]
                · rfl
              · have hnd_b : nodes.getD idx defaultFormulaNode =
                    (b.toNodes (off + l1))[idx - (off + l1)]'(by dsimp [l2, root] at *; omega) := by
                  have hilt : idx < m := by omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
                  simp only [hn, GraphFormula.toNodes_imp]
                  have hlt1 : idx < (pre ++ (a.toNodes pre.length ++
                      b.toNodes (pre.length + (a.toNodes pre.length).length) ++
                      [FormulaNode.mk 3 k (pre.length + (a.toNodes pre.length).length - 1)
                        (pre.length + (a.toNodes pre.length).length +
                          (b.toNodes (pre.length + (a.toNodes pre.length).length)).length - 1)
                        (max a.qrank b.qrank)])).length := by
                    simp only [List.length_append, List.length_singleton]
                    dsimp [off, l1, l2, root] at *; omega
                  have hlt2 : idx - pre.length < (a.toNodes pre.length ++
                      b.toNodes (pre.length + (a.toNodes pre.length).length)).length := by
                    simp only [List.length_append]
                    dsimp [off, l1, l2, root] at *; omega
                  have hge1 : pre.length ≤ idx := by dsimp [off] at *; omega
                  have hge2 : (a.toNodes pre.length).length ≤ idx - pre.length := by
                    dsimp [off, l1] at *; omega
                  rw [List.getElem_append_left hlt1, List.getElem_append_right hge1,
                    List.getElem_append_left hlt2, List.getElem_append_right hge2]
                  have hidx_eq : idx - pre.length - (a.toNodes pre.length).length =
                      idx - (off + l1) := by dsimp [off, l1]; omega
                  congr 1
                have htb1 : off + l1 ≤ idx := by omega
                have htb2 : idx < off + l1 + (b.toNodes (off + l1)).length := by
                  dsimp [l2, root] at *; omega
                have ht := toNodes_targets_in_range b (off + l1) idx htb1 htb2
                dsimp only [rstep]; rw [hnd_b]
                split_ifs with h3 h4
                · have ⟨g1, _, g3, _⟩ := ht.1 (beq_iff_eq.mp h3)
                  rw [listUpdateAt_getD _ _ _ _ _ (by rw [listUpdateAt_length, hr]; omega),
                    ite_eq_right (by omega),
                    listUpdateAt_getD _ _ _ _ _ (by rw [hr]; omega), ite_eq_right (by omega)]
                · have ⟨g1, _⟩ := ht.2 (beq_iff_eq.mp h4)
                  rw [listUpdateAt_getD _ _ _ _ _ (by rw [hr]; omega), ite_eq_right (by omega)]
                · rfl
            rw [List.foldl_cons, ih _ (by rw [hrstep_len, hr])
              (fun i h ↦ hl i (List.mem_cons_of_mem _ h)), hse]
        rw [hno_touch _ r1 hr1_len (fun idx h ↦ List.mem_range.mp (List.mem_reverse.mp h)),
          listUpdateAt_getD _ _ _ _ (off + l1 - 1) (by simp [hrpre_len]; omega),
          ite_eq_right (by omega),
          listUpdateAt_getD _ _ _ _ (off + l1 - 1) (by rw [hrpre_len]; omega), ite_eq_left rfl]
      have hroot_len : off + ((a.imp b).toNodes off).length - 1 = root := by
        rw [GraphFormula.toNodes_imp]
        dsimp only [root, l1, l2]
        simp only [List.length_append, List.length_singleton]
      dsimp only; rw [hroot_len, hreq_root]
      exact ⟨hc1_eq, hc2_eq⟩
    | all a =>
      let off := pre.length
      let l1 := (a.toNodes off).length
      have hp1 := a.toNodes_length_pos off
      let root := off + l1
      have hroot_lt : root < m := by
        dsimp [m]; rw [hn]; simp [GraphFormula.toNodes_all, root, off, l1]
      let rpre := ((List.range (m - root - 1)).map (· + (root + 1))).reverse.foldl rstep init
      have hrpre_len : rpre.length = m := (hfold_len _ init).trans hinit_len
      have hnd_root : nodes.getD root defaultFormulaNode =
          ⟨4, k, off + l1 - 1, 0, a.qrank + 1⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hroot_lt, Option.getD_some]
        simp only [hn, GraphFormula.toNodes_all]
        have hr1 : off ≤ root := by dsimp [root]; omega
        have hr2 : l1 ≤ root - off := by dsimp [root]; omega
        rw [List.getElem_append_left (by simp [off, root, l1]),
          List.getElem_append_right hr1, List.getElem_append_right hr2]
        have h0 : root - off - l1 = 0 := by dsimp [root]; omega
        simp [h0, off, l1]
      have hreq_root : (neededTuplesPass G nodes budget).getD root [] = rpre.getD root [] := by
        rw [hsplit_rev root hroot_lt,
          hpres _ _ root (by rw [hrstep_len, hrpre_len]) hroot_lt
            (fun idx h ↦ (List.mem_range.mp (List.mem_reverse.mp h)).le)]
        dsimp only [rstep]; rw [hnd_root]; dsimp only
        simp only [show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show (4 == 4) = true from rfl]
        rw [listUpdateAt_getD _ _ _ _ root (by rw [hrpre_len]; exact hroot_lt),
          ite_eq_right (by dsimp [root]; omega)]
      have hc1_eq : (neededTuplesPass G nodes budget).getD (off + l1 - 1) [] =
          (((rpre.getD root []).take budget).filter (fun tup ↦ decide (tup.length < m))
            |>.flatMap fun tup ↦
              (extendDomainCap G tup (a.qrank + 1) budget).map fun v ↦ tup ++ [v]).take budget := by
        rw [hsplit_rev root hroot_lt,
          hpres _ _ (off + l1 - 1) (by rw [hrstep_len, hrpre_len]) (by omega)
            (fun idx h ↦ by
              have hrg := List.mem_range.mp (List.mem_reverse.mp h)
              dsimp [root] at hrg; omega)]
        dsimp only [rstep]; rw [hnd_root]; dsimp only
        simp only [show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show (4 == 4) = true from rfl]
        rw [listUpdateAt_getD _ _ _ _ (off + l1 - 1) (by rw [hrpre_len]; omega), ite_eq_left rfl]
      have hroot_len : off + (a.all.toNodes off).length - 1 = root := by
        simp [GraphFormula.toNodes_all, root, l1]
      dsimp only; rw [hroot_len, hreq_root]; exact hc1_eq

private lemma evalNodesPass_row (G : Graph) (nodes : List FormulaNode)
    (req : List (List (List ℕ))) (budget : ℕ) :
    let vals := evalNodesPass G nodes req budget
    vals.length = nodes.length ∧
    ∀ idx < nodes.length, ∀ tup ∈ (req.getD idx []).take budget,
      lookupNodeVal vals idx tup =
        evalSingleNode G (vals.take idx) (nodes.getD idx defaultFormulaNode) tup budget := by
  let estep (vals : List (List (List ℕ × Bool))) (idx : ℕ) : List (List (List ℕ × Bool)) :=
    let nd := nodes.getD idx defaultFormulaNode
    let tups := (req.getD idx []).take budget
    vals ++ [tups.map fun tup ↦ (tup, evalSingleNode G vals nd tup budget)]
  have hinv : ∀ m ≤ nodes.length,
      let vm := (List.range m).foldl estep []
      vm.length = m ∧
      ∀ idx < m, vm.getD idx [] = ((req.getD idx []).take budget).map
        fun tup ↦ (tup, evalSingleNode G (vm.take idx) (nodes.getD idx defaultFormulaNode)
          tup budget) := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨rfl, fun _ h ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlen, hrow⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set vm := (List.range m).foldl estep []
      refine ⟨by dsimp [estep]; simp [hlen], fun idx hidx ↦ ?_⟩
      have htake_eq (j : ℕ) (hj : j ≤ m) : (estep vm m).take j = vm.take j := by
        dsimp [estep]; rw [List.take_append_of_le_length (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · rw [htake_eq idx hlt.le]
        dsimp only [estep]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show idx < vm.length by omega),
          ← List.getD_eq_getElem?_getD]
        exact hrow idx hlt
      · have htm : (estep vm idx).take idx = vm := by
          rw [htake_eq idx le_rfl, List.take_of_length_le hlen.le]
        rw [htm]
        dsimp only [estep]
        simp [List.getD_eq_getElem?_getD, hlen]
  obtain ⟨hlen, hrow⟩ := hinv nodes.length le_rfl
  exact ⟨hlen, fun idx hidx tup htup ↦ lookupNodeVal_of_getD_map (hrow idx hidx) htup⟩

/-- **Exact soundness of `evalBoundedDegreePad`**: for every graph `G` of maximum degree at most
`D`, every graph FO sentence `φ`, and every unary `budget ≥ seeseBudget D (quantifierRank φ)`,
`evalBoundedDegreePad G φ budget = true ↔ modelsSentence G.induced φ.toSentence`. -/
theorem evalBoundedDegreePad_eq_true_iff {G : Graph} {D : ℕ}
    (hdeg : ∀ x : {u // u ∈ G.vertices}, G.induced.degree x ≤ D)
    (φ : GraphSentence) {budget : ℕ}
    (hbud : seeseBudget D (quantifierRank φ.toSentence) ≤ budget) :
    evalBoundedDegreePad G φ budget = true ↔ modelsSentence G.induced φ.toSentence := by
  let q := φ.qrank
  have hbud' : seeseBudget D q ≤ budget := by dsimp [q]; rwa [φ.qrank_eq_quantifierRank]
  let nodes := φ.toNodes 0
  let m := nodes.length
  have hm_pos : 1 ≤ m := φ.toNodes_length_pos 0
  have hacyc : ∀ idx < m,
      let nd := nodes.getD idx defaultFormulaNode
      (nd.tag = 3 → nd.arg1 < idx ∧ nd.arg2 < idx) ∧ (nd.tag = 4 → nd.arg1 < idx) := by
    intro idx hidx
    have ht := toNodes_targets_in_range φ 0 idx (Nat.zero_le _) (by simpa [m, nodes] using hidx)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      Nat.sub_zero] at ht ⊢
    exact ⟨fun h3 ↦ ⟨(ht.1 h3).2.1, (ht.1 h3).2.2.2⟩, fun h4 ↦ (ht.2 h4).2⟩
  obtain ⟨hreq_len, hreq_root, hreq_ch⟩ := neededTuplesPass_children G nodes budget hacyc
  set req := neededTuplesPass G nodes budget
  obtain ⟨hvals_len, hvals_row⟩ := evalNodesPass_row G nodes req budget
  set vals := evalNodesPass G nodes req budget
  let M := (D + 1) ^ (2 ^ q)
  let domMax := q + (M + 1) * 2 ^ (q * M + M * M) + 1
  have hdomPow_bud (k : ℕ) (hk : k ≤ q) : domMax ^ k ≤ budget := by
    have h1 : domMax ^ k ≤ domMax ^ (q + 1) :=
      Nat.pow_le_pow_right (by dsimp [domMax]; omega) (by omega)
    have h2 : domMax ^ (q + 1) ≤ seeseBudget D q :=
      Nat.le_add_right_of_le (Nat.le_add_left _ _)
    exact h1.trans (h2.trans hbud')
  -- Structural induction on any embedded subformula `ψ : GraphFormula k` of `φ`!
  have hsub_sound : ∀ {k : ℕ} (ψ : GraphFormula k) (pre suf : List FormulaNode),
      nodes = pre ++ ψ.toNodes pre.length ++ suf →
      k + ψ.qrank ≤ q → k ≤ m →
      (req.getD (pre.length + (ψ.toNodes pre.length).length - 1) []).length ≤ domMax ^ k ∧
        (∀ tup ∈ req.getD (pre.length + (ψ.toNodes pre.length).length - 1) [],
          tup.length = k ∧ ∀ u ∈ tup, u ∈ G.vertices) →
      ∀ (tup : List ℕ),
        tup ∈ req.getD (pre.length + (ψ.toNodes pre.length).length - 1) [] →
        ∀ (T : Fin k → {u // u ∈ G.vertices}),
        (∀ i : Fin k, (T i).val = tup.getD i.val 0) →
        (lookupNodeVal vals (pre.length + (ψ.toNodes pre.length).length - 1) tup = true ↔
          models G.induced T ψ.toBoundedFormula) := by
    intro k ψ; induction ψ with
    | @falsum k =>
      intro pre suf hn hkq _ ⟨hlen, _⟩ tup htm T _
      have hr_lt : pre.length < m := by dsimp [m]; rw [hn]; simp [GraphFormula.toNodes_falsum]
      have hroot : pre.length + (GraphFormula.falsum (k := k).toNodes pre.length).length - 1 =
          pre.length := by simp [GraphFormula.toNodes_falsum]
      have hnd : nodes.getD pre.length defaultFormulaNode = ⟨0, k, 0, 0, 0⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
        simp only [hn, GraphFormula.toNodes_falsum]
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
      have htk : tup ∈ (req.getD pre.length []).take budget := by
        rw [List.take_of_length_le ((hroot ▸ hlen).trans (hdomPow_bud k (by omega)))]
        exact hroot ▸ htm
      rw [hroot, hvals_row pre.length hr_lt tup htk, hnd]
      simp [evalSingleNode_tag_zero, GraphFormula.toBoundedFormula_falsum]
    | @equal k i j =>
      intro pre suf hn hkq _ ⟨hlen, _⟩ tup htm T hT
      have hr_lt : pre.length < m := by dsimp [m]; rw [hn]; simp [GraphFormula.toNodes_equal]
      have hroot : pre.length + ((GraphFormula.equal i j).toNodes pre.length).length - 1 =
          pre.length := by simp [GraphFormula.toNodes_equal]
      have hnd : nodes.getD pre.length defaultFormulaNode = ⟨1, k, i.val, j.val, 0⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
        simp only [hn, GraphFormula.toNodes_equal]
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
      have htk : tup ∈ (req.getD pre.length []).take budget := by
        rw [List.take_of_length_le ((hroot ▸ hlen).trans (hdomPow_bud k (by omega)))]
        exact hroot ▸ htm
      rw [hroot, hvals_row pre.length hr_lt tup htk, hnd]
      simp only [evalSingleNode_tag_one, ← hT i, ← hT j, beq_iff_eq,
        GraphFormula.toBoundedFormula_equal, models_equal, Subtype.ext_iff]
    | @adj k i j =>
      intro pre suf hn hkq _ ⟨hlen, _⟩ tup htm T hT
      have hr_lt : pre.length < m := by dsimp [m]; rw [hn]; simp [GraphFormula.toNodes_adj]
      have hroot : pre.length + ((GraphFormula.adj i j).toNodes pre.length).length - 1 =
          pre.length := by simp [GraphFormula.toNodes_adj]
      have hnd : nodes.getD pre.length defaultFormulaNode = ⟨2, k, i.val, j.val, 0⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
        simp only [hn, GraphFormula.toNodes_adj]
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
      have htk : tup ∈ (req.getD pre.length []).take budget := by
        rw [List.take_of_length_le ((hroot ▸ hlen).trans (hdomPow_bud k (by omega)))]
        exact hroot ▸ htm
      rw [hroot, hvals_row pre.length hr_lt tup htk, hnd]
      simp only [evalSingleNode_tag_two, ← hT i, ← hT j, Graph.adjBool_eq_true_iff,
        GraphFormula.toBoundedFormula_adj, models_adj, Graph.induced_adj]
    | @imp k a b iha ihb =>
      intro pre suf hn hkq hkm ⟨hlen, hwf⟩ tup htm T hT
      have hkq_ab : k + max a.qrank b.qrank ≤ q := hkq
      let off := pre.length
      let l1 := (a.toNodes off).length
      let l2 := (b.toNodes (off + l1)).length
      have hp1 := a.toNodes_length_pos off
      have hp2 := b.toNodes_length_pos (off + l1)
      let root := off + (l1 + l2 + 1) - 1
      have hroot_eq : off + ((a.imp b).toNodes off).length - 1 = root := by
        rw [GraphFormula.toNodes_imp]; dsimp only [root, l1, l2]
        simp only [List.length_append, List.length_singleton]
      have hr_lt : root < m := by
        dsimp [m]; rw [hn]; simp [GraphFormula.toNodes_imp, root, off, l1, l2]
      have hch := hreq_ch (a.imp b) pre suf hn
      dsimp only at hch
      have hqa : k + a.qrank ≤ q := (Nat.add_le_add_left (le_max_left _ _) k).trans hkq_ab
      have hqb : k + b.qrank ≤ q := (Nat.add_le_add_left (le_max_right _ _) k).trans hkq_ab
      have htake_r : (req.getD root []).take budget = req.getD root [] :=
        List.take_of_length_le ((hroot_eq ▸ hlen).trans (hdomPow_bud k (by omega)))
      rw [hroot_eq, htake_r] at hch
      have hna : nodes = pre ++ a.toNodes pre.length ++
          (b.toNodes (off + l1) ++ [⟨3, k, off + l1 - 1, off + l1 + l2 - 1, max a.qrank b.qrank⟩]
            ++ suf) := by
        rw [hn]; simp [GraphFormula.toNodes_imp, off, l1, l2, List.append_assoc]
      have hnb : nodes = (pre ++ a.toNodes off) ++ b.toNodes (pre ++ a.toNodes off).length ++
          ([⟨3, k, off + l1 - 1, off + l1 + l2 - 1, max a.qrank b.qrank⟩] ++ suf) := by
        rw [hn]; simp [GraphFormula.toNodes_imp, off, l1, l2, List.append_assoc]
      have hia := iha pre _ hna hqa hkm ⟨by rw [hch.1]; exact hroot_eq ▸ hlen,
        fun t ht ↦ hwf t (hroot_eq.symm ▸ (hch.1 ▸ ht))⟩ tup
        (hch.1.symm ▸ (hroot_eq ▸ htm)) T hT
      have hrb_eq : (pre ++ a.toNodes off).length +
          (b.toNodes (pre ++ a.toNodes off).length).length - 1 = off + l1 + l2 - 1 := by
        simp [off, l1, l2]
      have hib := ihb (pre ++ a.toNodes off) _ hnb hqb hkm
        ⟨by rw [hrb_eq, hch.2]; exact hroot_eq ▸ hlen,
         fun t ht ↦ hwf t (hroot_eq.symm ▸ (hch.2 ▸ (hrb_eq ▸ ht)))⟩
        tup (hrb_eq.symm ▸ (hch.2.symm ▸ (hroot_eq ▸ htm))) T hT
      have hnd : nodes.getD root defaultFormulaNode =
          ⟨3, k, off + l1 - 1, off + l1 + l2 - 1, max a.qrank b.qrank⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
        simp only [hn, GraphFormula.toNodes_imp]
        rw [List.getElem_append_left (by simp [off, root, l1, l2]),
          List.getElem_append_right (by dsimp [root, off]; omega),
          List.getElem_append_right (by simp [off, root, l1, l2])]
        have h0 : root - off - (l1 + l2) = 0 := by dsimp [root]; omega
        simp [h0, off, l1, l2]
      rw [hrb_eq] at hib
      have htk_r : tup ∈ (req.getD root []).take budget := htake_r.symm ▸ (hroot_eq ▸ htm)
      change lookupNodeVal vals (off + ((a.imp b).toNodes off).length - 1) tup = true ↔ _
      rw [hroot_eq, hvals_row root hr_lt tup htk_r, hnd]
      simp only [evalSingleNode_tag_three,
        lookupNodeVal_take vals (show off + l1 - 1 < root by dsimp [root]; omega),
        lookupNodeVal_take vals (show off + l1 + l2 - 1 < root by dsimp [root]; omega),
        Bool.or_eq_true, Bool.not_eq_true', GraphFormula.toBoundedFormula_imp, models_imp]
      exact ⟨fun h ha ↦ hib.mp (h.resolve_left fun hf ↦ Bool.false_ne_true (hf ▸ hia.mpr ha)),
        fun h ↦ by
          by_cases hb' : lookupNodeVal vals (off + l1 - 1) tup = true
          · exact Or.inr (hib.mpr (h (hia.mp hb')))
          · exact Or.inl (Bool.eq_false_iff.mpr hb')⟩
    | @all k a ih =>
      intro pre suf hn hkq hkm ⟨hlen, hwf⟩ tup htm T hT
      let off := pre.length
      let l1 := (a.toNodes off).length
      have hp1 := a.toNodes_length_pos off
      let root := off + l1
      have hroot_eq : off + (a.all.toNodes off).length - 1 = root := by
        simp [GraphFormula.toNodes_all, root, l1]
      have hr_lt : root < m := by
        dsimp [m]; rw [hn]; simp [GraphFormula.toNodes_all, root, off, l1]
      -- Note `k + 1 ≤ m` since `k + (a.qrank + 1) ≤ q` and `q ≤ m`!
      have hq_le_m : q ≤ m := by
        have hqr_le : ∀ {r : ℕ} (θ : GraphFormula r) (o : ℕ), θ.qrank ≤ (θ.toNodes o).length := by
          intro r θ; induction θ with
          | falsum => intro _; simp
          | equal _ _ => intro _; simp
          | adj _ _ => intro _; simp
          | imp x y ihx ihy =>
            intro o; have hx := ihx o; have hy := ihy (o + (x.toNodes o).length)
            simp only [GraphFormula.qrank_imp, GraphFormula.toNodes_imp, List.length_append,
              List.length_singleton]
            exact max_le (by omega) (by omega)
          | all x ihx =>
            intro o; have hx := ihx o
            simp only [GraphFormula.qrank_all, GraphFormula.toNodes_all, List.length_append,
              List.length_singleton]; omega
        exact hqr_le φ 0
      have hkq_all : k + (a.qrank + 1) ≤ q := hkq
      have hk_lt_m : k < m := by omega
      have hkq' : k + 1 + a.qrank ≤ q := by omega
      have haqr_le : a.qrank + 1 ≤ q := by omega
      have hk_le_q : k ≤ q := by omega
      have hch := hreq_ch a.all pre suf hn
      dsimp only at hch
      have htake_r : (req.getD root []).take budget = req.getD root [] :=
        List.take_of_length_le ((hroot_eq ▸ hlen).trans (hdomPow_bud k hk_le_q))
      have hfilt_r : (req.getD root []).filter (fun t ↦ decide (t.length < m)) = req.getD root [] :=
        List.filter_eq_self.mpr fun t ht ↦ decide_eq_true <| by
          rw [(hwf t (hroot_eq.symm ▸ ht)).1]; exact hk_lt_m
      let rawC := (req.getD root []).flatMap fun t ↦
        (extendDomainCap G t (a.qrank + 1) budget).map fun v ↦ t ++ [v]
      have hrawC_len : rawC.length ≤ domMax ^ (k + 1) := by
        have hfl : ∀ l : List (List ℕ),
            (∀ t ∈ l, (extendDomainCap G t (a.qrank + 1) budget).length ≤ domMax) →
            (l.flatMap fun t ↦
              (extendDomainCap G t (a.qrank + 1) budget).map fun v ↦ t ++ [v]).length ≤
              l.length * domMax := by
          intro l hl; induction l with
          | nil => simp
          | cons t ls ihl =>
            have h1 := hl t List.mem_cons_self
            have h2 := ihl fun t' h ↦ hl t' (List.mem_cons_of_mem _ h)
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
            nlinarith
        refine (hfl _ fun t ht ↦ ?_).trans
          (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (hroot_eq ▸ hlen))
        have hi := hwf t (hroot_eq.symm ▸ ht)
        exact (extendDomainCap_spec hdeg hbud' hi.2 (Nat.succ_pos _) (hi.1.symm ▸ hkq_all)).2.1
      have hch_eq : req.getD (off + l1 - 1) [] = rawC := by
        rw [hch, hroot_eq, htake_r, hfilt_r]
        exact List.take_of_length_le (hrawC_len.trans (hdomPow_bud (k + 1) (by omega)))
      have hch_len : (req.getD (off + l1 - 1) []).length ≤ domMax ^ (k + 1) := by
        rw [hch_eq]; exact hrawC_len
      have hch_wf : ∀ t' ∈ req.getD (off + l1 - 1) [],
          t'.length = k + 1 ∧ ∀ u ∈ t', u ∈ G.vertices := by
        rw [hch_eq]; intro t' ht'
        obtain ⟨t, htr, htm'⟩ := List.mem_flatMap.mp ht'
        obtain ⟨v, hvd, rfl⟩ := List.mem_map.mp htm'
        have hi := hwf t (hroot_eq.symm ▸ htr)
        have hds := extendDomainCap_spec hdeg hbud' hi.2 (Nat.succ_pos _)
          (by rw [hi.1]; exact hkq_all)
        exact ⟨by simp [hi.1], fun u hu ↦ (List.mem_append.mp hu).elim (hi.2 u)
          fun h ↦ (List.mem_singleton.mp h) ▸ hds.1 v hvd⟩
      let sufa : List FormulaNode := [⟨4, k, off + l1 - 1, 0, a.qrank + 1⟩] ++ suf
      have hna : nodes = pre ++ a.toNodes pre.length ++ sufa := by
        rw [hn]; simp [GraphFormula.toNodes_all, off, l1, sufa, List.append_assoc]
      have hnd : nodes.getD root defaultFormulaNode =
          ⟨4, k, off + l1 - 1, 0, a.qrank + 1⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
        simp only [hn, GraphFormula.toNodes_all]
        have hr1 : off ≤ root := by dsimp [root]; omega
        have hr2 : l1 ≤ root - off := by dsimp [root]; omega
        rw [List.getElem_append_left (by simp [off, root, l1]),
          List.getElem_append_right hr1, List.getElem_append_right hr2]
        have h0 : root - off - l1 = 0 := by dsimp [root]; omega
        simp [h0, off, l1]
      have hinfo := hwf tup htm
      have hT_elem (i : Fin k) : T i =
          ⟨tup[i.val]'(hinfo.1 ▸ i.isLt), hinfo.2 _ (List.getElem_mem _)⟩ := by
        apply Subtype.ext
        rw [hT i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinfo.1 ▸ i.isLt),
          Option.getD_some]
      have hds := extendDomainCap_spec hdeg hbud' hinfo.2 (Nat.succ_pos _)
        (by rw [hinfo.1]; exact hkq_all)
      have htk_r : tup ∈ (req.getD root []).take budget := htake_r.symm ▸ (hroot_eq ▸ htm)
      change lookupNodeVal vals (off + (a.all.toNodes off).length - 1) tup = true ↔ _
      rw [hroot_eq, hvals_row root hr_lt tup htk_r, hnd]
      simp only [evalSingleNode_tag_four, List.all_eq_true,
        lookupNodeVal_take vals (show off + l1 - 1 < root by dsimp [root]; omega),
        GraphFormula.toBoundedFormula_all, models_all]
      have hchild_iff (v : ℕ) (hv : v ∈ extendDomainCap G tup (a.qrank + 1) budget) :
          lookupNodeVal vals (off + l1 - 1) (tup ++ [v]) = true ↔
            models G.induced (Fin.snoc T ⟨v, hds.1 v hv⟩) a.toBoundedFormula := by
        have hmem_c : tup ++ [v] ∈ req.getD (off + l1 - 1) [] := by
          rw [hch_eq]
          exact List.mem_flatMap.mpr ⟨tup, hroot_eq ▸ htm, List.mem_map_of_mem hv⟩
        refine ih pre sufa hna hkq' hk_lt_m ⟨hch_len, hch_wf⟩
          (tup ++ [v]) hmem_c (Fin.snoc T ⟨v, hds.1 v hv⟩) fun i ↦ ?_
        refine i.lastCases ?_ fun j ↦ ?_
        · simp [Fin.snoc_last, hinfo.1, List.getD_eq_getElem?_getD]
        · have hjlt : j.val < tup.length := hinfo.1 ▸ j.isLt
          simp only [Fin.snoc_castSucc, hT j, List.getD_eq_getElem?_getD, Fin.val_castSucc,
            List.getElem?_append_left hjlt]
      constructor
      · intro hall x
        by_cases hxt : x.val ∈ tup
        · exact (hchild_iff x.val (hds.2.2.1 x.val hxt)).mp (hall x.val (hds.2.2.1 x.val hxt))
        · obtain ⟨u, huV, hud, hunt, hsim⟩ := hds.2.2.2 x hxt
          have hu_mod := (hchild_iff u hud).mp (hall u hud)
          have hT_cast : ∀ {u₁ u₂ : {y // y ∈ G.vertices}},
              IsRSimilar G.induced
                (fun i : Fin tup.length ↦ ⟨tup[i.val], hinfo.2 _ (List.getElem_mem i.isLt)⟩)
                G.induced
                (fun i : Fin tup.length ↦ ⟨tup[i.val], hinfo.2 _ (List.getElem_mem i.isLt)⟩)
                (2 ^ (a.qrank + 1) - 1) u₁ u₂ →
              IsRSimilar G.induced T G.induced T (2 ^ (a.qrank + 1) - 1) u₁ u₂ := by
            intro _ _ hsim0
            have hkl := hinfo.1
            subst hkl
            have hfe : T = fun i : Fin tup.length ↦
                ⟨tup[i.val], hinfo.2 _ (List.getElem_mem i.isLt)⟩ := funext hT_elem
            rw [hfe]; exact hsim0
          have hunt_T : (⟨u, huV⟩ : {y // y ∈ G.vertices}) ∉ terminalSet T :=
            fun ⟨i, hi⟩ ↦ hunt (by
              have he : u = tup[i.val]'(hinfo.1 ▸ i.isLt) :=
                congrArg Subtype.val (hi.symm.trans (hT_elem i))
              rw [he]; exact List.getElem_mem _)
          have hxnt_T : x ∉ terminalSet T :=
            fun ⟨i, hi⟩ ↦ hxt (by
              have he : x.val = tup[i.val]'(hinfo.1 ▸ i.isLt) :=
                congrArg Subtype.val (hi.symm.trans (hT_elem i))
              rw [he]; exact List.getElem_mem _)
          exact (models_snoc_iff_of_isRSimilar G.induced T hunt_T hxnt_T (hT_cast hsim)
            (a.qrank_eq_quantifierRank ▸ le_rfl)).mp hu_mod
      · intro hall v hv
        exact (hchild_iff v hv).mpr (hall ⟨v, hds.1 v hv⟩)
  have hbud1 : 1 ≤ budget := (show 1 ≤ seeseBudget D q from Nat.le_add_left 2 _ |>
    Nat.le_of_succ_le).trans hbud'
  have hroot_eq : req.getD (m - 1) [] = [ [] ] :=
    hreq_root (List.ne_nil_of_length_pos hm_pos) hbud1
  have hrm : ([] : List FormulaNode).length +
      (φ.toNodes ([] : List FormulaNode).length).length - 1 = m - 1 := by simp [m, nodes]
  have htop := hsub_sound φ [] [] (by simp [nodes]) (Nat.zero_add q).le (Nat.zero_le m)
    ⟨by rw [hrm, hroot_eq]; simp,
     fun t ht ↦ by rw [hrm, hroot_eq] at ht; simp [List.mem_singleton.mp ht]⟩
    [] (by rw [hrm, hroot_eq]; exact List.mem_singleton.mpr rfl) Fin.elim0 fun i ↦ Fin.elim0 i
  rw [hrm] at htop
  exact htop.trans (modelsSentence_iff_models _ _).symm

/-! ### Polynomial-time computability of `evalBoundedDegreePad` -/

section PolyTime

open ComputableInPolyTime

private lemma length_encList_le_mul' {α : Type} (enc : α ↪ List Bool) (l : List α) (K : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ K) :
    (encList enc l).length ≤ l.length * (2 * K + 2) := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    have ha := h a List.mem_cons_self
    have hr := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private theorem computableInPolyTime_nontermReachList :
    ComputableInPolyTime
      (fun x : ((Graph × List ℕ) × ℕ) × ℕ ↦ nontermReachList x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encNat)
      (encList encNat) := by
  let T := ((Graph × List ℕ) × ℕ) × ℕ
  let encT : T ↪ List Bool :=
    encPair (encPair (encPair encGraph (encList encNat)) encUnary) encNat
  have hG : ComputableInPolyTime (fun x : T ↦ x.1.1.1) encT encGraph :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have htup : ComputableInPolyTime (fun x : T ↦ x.1.1.2) encT (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hrad : ComputableInPolyTime (fun x : T ↦ x.1.2) encT encUnary :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun x : T ↦ x.2) encT encNat := snd _ _
  have hN : ComputableInPolyTime
      (fun x : T ↦ x.1.1.1.distinctVertices.filter fun u ↦ !x.1.1.2.elem u)
      encT (encList encNat) :=
    filterWithInput (test := fun x u ↦ !x.1.1.2.elem u)
      (Graph.computableInPolyTime_distinctVertices.comp hG)
      ((bool_not.comp (contains (htup.comp (fst _ _)) (snd _ _))).of_enc_eq fun _ ↦ rfl)
  have hstep : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × List ℕ ↦
        q.1.2.filter fun w ↦ q.2.elem w || q.2.any fun u ↦ q.1.1.adjBool u w)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
    let Q := (Graph × List ℕ) × List ℕ
    let encQ : Q ↪ List Bool :=
      encPair (encPair encGraph (encList encNat)) (encList encNat)
    have hqG : ComputableInPolyTime (fun q : Q ↦ q.1.1) encQ encGraph :=
      (fst _ _).comp (fst _ _)
    have hqN : ComputableInPolyTime (fun q : Q ↦ q.1.2) encQ (encList encNat) :=
      (snd _ _).comp (fst _ _)
    have hqB : ComputableInPolyTime (fun q : Q ↦ q.2) encQ (encList encNat) := snd _ _
    have hmem : ComputableInPolyTime (fun p : Q × ℕ ↦ p.1.2.contains p.2)
        (encPair encQ encNat) encBool :=
      (contains (hqB.comp (fst _ _)) (snd _ _)).of_enc_eq fun _ ↦ rfl
    have hany : ComputableInPolyTime (fun p : Q × ℕ ↦ p.1.2.any fun u ↦ p.1.1.1.adjBool u p.2)
        (encPair encQ encNat) encBool :=
      (anyWithInput (test := fun p u ↦ p.1.1.1.adjBool u p.2) (hqB.comp (fst _ _))
        ((Graph.computableInPolyTime_adjBool_comp
          ((hqG.comp (fst _ _)).comp (fst _ _)) (snd _ _)
          ((snd _ _).comp (fst _ _))).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
    exact filterWithInput (test := fun q w ↦ q.2.elem w ||
        q.2.any fun u ↦ q.1.1.adjBool u w) hqN
      ((bool_or.comp (hmem.prod hany)).of_enc_eq fun _ ↦ rfl)
  refine iterateWith (step := fun par b ↦
      par.2.filter fun w ↦ b.elem w || b.any fun u ↦ par.1.adjBool u w)
    (hG.prod hN) hrad
    (filterWithInput (test := fun x u ↦ u == x.2) hN (beq (snd _ _) (hv.comp (fst _ _))))
    hstep hN.polyBounded_length fun x k _ ↦ ?_
  have hsub : (fun b : List ℕ ↦
      (x.1.1.1.distinctVertices.filter fun u ↦ !x.1.1.2.elem u).filter fun w ↦
        b.elem w || b.any fun u ↦ x.1.1.1.adjBool u w)^[k]
      ((x.1.1.1.distinctVertices.filter fun u ↦ !x.1.1.2.elem u).filter fun u ↦ u == x.2) <+
      (x.1.1.1.distinctVertices.filter fun u ↦ !x.1.1.2.elem u) := by
    cases k with
    | zero => exact List.filter_sublist
    | succ k => rw [Function.iterate_succ_apply']; exact List.filter_sublist
  exact length_encList_sublist encNat hsub

private theorem computableInPolyTime_decodeDigit :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ decodeDigit x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encD : (ℕ × ℕ) × ℕ ↪ List Bool := encPair (encPair encUnary encUnary) encUnary
  have hcode : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ x.1.1) encD encUnary :=
    (fst _ _).comp (fst _ _)
  have hbase : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ x.1.2) encD encUnary :=
    (snd _ _).comp (fst _ _)
  have hidx : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ x.2) encD encUnary := snd _ _
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.2 / q.1)
      (encPair encUnary encUnary) encUnary := unary_div' (snd _ _) (fst _ _)
  have hiter : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ ↦ (fun y ↦ y / x.1.2)^[x.2] x.1.1)
      encD encUnary := by
    refine iterateWith (step := fun par y ↦ y / par) hbase hidx hcode hstep
      hcode.polyBounded fun x k _ ↦ ?_
    simp only [encUnary_apply, List.length_replicate]
    have : ∀ m, (fun y ↦ y / x.1.2)^[m] x.1.1 ≤ x.1.1 := fun m ↦ by
      induction m with
      | zero => exact le_rfl
      | succ m ih => rw [Function.iterate_succ_apply']; exact (Nat.div_le_self _ _).trans ih
    exact this k
  exact (unary_mod' hiter hbase).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_isSimilarCodeBool :
    ComputableInPolyTime
      (fun w : (((((Graph × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
        isSimilarCodeBool w.1.1.1.1.1.1 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encGraph (encList encNat))
        (encList encNat)) (encList encNat)) encNat) encNat) encUnary) encBool := by
  let S := (((((Graph × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ)
  let W := S × ℕ
  let encL := encList encNat
  let encS : S ↪ List Bool :=
    encPair (encPair (encPair (encPair (encPair encGraph encL) encL) encL) encNat) encNat
  let encW : W ↪ List Bool := encPair encS encUnary
  have p0 := fst encS encUnary
  have p1 := (fst _ _).comp p0
  have p2 := (fst _ _).comp p1
  have p3 := (fst _ _).comp p2
  have p4 := (fst _ _).comp p3
  have wG : ComputableInPolyTime (fun w : W ↦ w.1.1.1.1.1.1) encW encGraph :=
    ((fst _ _).comp p4).of_enc_eq fun _ ↦ rfl
  have wtup : ComputableInPolyTime (fun w : W ↦ w.1.1.1.1.1.2) encW encL :=
    ((snd _ _).comp p4).of_enc_eq fun _ ↦ rfl
  have wr1 : ComputableInPolyTime (fun w : W ↦ w.1.1.1.1.2) encW encL :=
    ((snd _ _).comp p3).of_enc_eq fun _ ↦ rfl
  have wr2 : ComputableInPolyTime (fun w : W ↦ w.1.1.1.2) encW encL :=
    ((snd _ _).comp p2).of_enc_eq fun _ ↦ rfl
  have wv1 : ComputableInPolyTime (fun w : W ↦ w.1.1.2) encW encNat :=
    ((snd _ _).comp p1).of_enc_eq fun _ ↦ rfl
  have wv2 : ComputableInPolyTime (fun w : W ↦ w.1.2) encW encNat :=
    ((snd _ _).comp p0).of_enc_eq fun _ ↦ rfl
  have wcode : ComputableInPolyTime (fun w : W ↦ w.2) encW encUnary := snd _ _
  have ws : ComputableInPolyTime (fun w : W ↦ w.1.1.1.1.2.length) encW encUnary :=
    ((length_list encNat).comp wr1).of_enc_eq fun _ ↦ rfl
  have wrng : ComputableInPolyTime (fun w : W ↦ List.range w.1.1.1.1.2.length) encW
      (encList encUnary) := (range.comp ws).of_enc_eq fun _ ↦ rfl
  have hc1 : ComputableInPolyTime (fun w : W ↦ w.1.1.1.1.2.length == w.1.1.1.2.length)
      encW encBool := (unary_beq ws ((length_list encNat).comp wr2)).of_enc_eq fun _ ↦ rfl
  have hc2 : ComputableInPolyTime
      (fun w : W ↦ decodeDigit w.2 w.1.1.1.1.2.length (w.1.1.1.1.2.idxOf w.1.1.2) ==
        w.1.1.1.2.idxOf w.1.2) encW encBool :=
    (unary_beq
      (computableInPolyTime_decodeDigit.comp ((wcode.prod ws).prod (idxOfWithInput wr1 wv1)))
      (idxOfWithInput wr2 wv2)).of_enc_eq fun _ ↦ rfl
  let encUU := encPair (encPair encW encUnary) encUnary
  have qW : ComputableInPolyTime (fun q : (W × ℕ) × ℕ ↦ q.1.1) encUU encW :=
    ((fst _ _).comp (fst _ _)).of_enc_eq fun _ ↦ rfl
  have qa : ComputableInPolyTime (fun q : (W × ℕ) × ℕ ↦ q.1.2) encUU encUnary :=
    ((snd _ _).comp (fst _ _)).of_enc_eq fun _ ↦ rfl
  have qb : ComputableInPolyTime (fun q : (W × ℕ) × ℕ ↦ q.2) encUU encUnary := snd _ _
  have qfa : ComputableInPolyTime
      (fun q : (W × ℕ) × ℕ ↦ decodeDigit q.1.1.2 q.1.1.1.1.1.1.2.length q.1.2) encUU encUnary :=
    (computableInPolyTime_decodeDigit.comp
      (((wcode.comp qW).prod (ws.comp qW)).prod qa)).of_enc_eq fun _ ↦ rfl
  have qfb : ComputableInPolyTime
      (fun q : (W × ℕ) × ℕ ↦ decodeDigit q.1.1.2 q.1.1.1.1.1.1.2.length q.2) encUU encUnary :=
    (computableInPolyTime_decodeDigit.comp
      (((wcode.comp qW).prod (ws.comp qW)).prod qb)).of_enc_eq fun _ ↦ rfl
  have hc3 := allWithInput
    (test := fun w a ↦ (List.range w.1.1.1.1.2.length).all fun b ↦
      (a == b) || !(decodeDigit w.2 w.1.1.1.1.2.length a ==
        decodeDigit w.2 w.1.1.1.1.2.length b)) wrng
    ((allWithInput
      (test := fun wa b ↦ (wa.2 == b) ||
        !(decodeDigit wa.1.2 wa.1.1.1.1.1.2.length wa.2 ==
          decodeDigit wa.1.2 wa.1.1.1.1.1.2.length b))
      ((wrng.comp (fst _ _)).of_enc_eq fun _ ↦ rfl)
      ((bool_or.comp ((unary_beq qa qb).prod
        (bool_not.comp (unary_beq qfa qfb)))).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl)
  let encNU := encPair (encPair encW encNat) encUnary
  have rW : ComputableInPolyTime (fun q : (W × ℕ) × ℕ ↦ q.1.1) encNU encW :=
    ((fst _ _).comp (fst _ _)).of_enc_eq fun _ ↦ rfl
  have rt : ComputableInPolyTime (fun q : (W × ℕ) × ℕ ↦ q.1.2) encNU encNat :=
    ((snd _ _).comp (fst _ _)).of_enc_eq fun _ ↦ rfl
  have ra : ComputableInPolyTime (fun q : (W × ℕ) × ℕ ↦ q.2) encNU encUnary := snd _ _
  have rfa : ComputableInPolyTime
      (fun q : (W × ℕ) × ℕ ↦ decodeDigit q.1.1.2 q.1.1.1.1.1.1.2.length q.2) encNU encUnary :=
    (computableInPolyTime_decodeDigit.comp
      (((wcode.comp rW).prod (ws.comp rW)).prod ra)).of_enc_eq fun _ ↦ rfl
  have hc4 := allWithInput
    (test := fun w t ↦ (List.range w.1.1.1.1.2.length).all fun a ↦
      w.1.1.1.1.1.1.adjBool t (w.1.1.1.1.2.getD a 0) ==
        w.1.1.1.1.1.1.adjBool t (w.1.1.1.2.getD (decodeDigit w.2 w.1.1.1.1.2.length a) 0)) wtup
    ((allWithInput
      (test := fun wt a ↦ wt.1.1.1.1.1.1.1.adjBool wt.2 (wt.1.1.1.1.1.2.getD a 0) ==
        wt.1.1.1.1.1.1.1.adjBool wt.2
          (wt.1.1.1.1.2.getD (decodeDigit wt.1.2 wt.1.1.1.1.1.2.length a) 0))
      ((wrng.comp (fst _ _)).of_enc_eq fun _ ↦ rfl)
      ((beq (Graph.computableInPolyTime_adjBool_comp (wG.comp rW) rt
              (listGetDWithInput (wr1.comp rW) ra 0))
            (Graph.computableInPolyTime_adjBool_comp (wG.comp rW) rt
              (listGetDWithInput (wr2.comp rW) rfa 0))).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl)
  have hc5 := allWithInput
    (test := fun w a ↦ (List.range w.1.1.1.1.2.length).all fun b ↦
      w.1.1.1.1.1.1.adjBool (w.1.1.1.1.2.getD a 0) (w.1.1.1.1.2.getD b 0) ==
        w.1.1.1.1.1.1.adjBool (w.1.1.1.2.getD (decodeDigit w.2 w.1.1.1.1.2.length a) 0)
          (w.1.1.1.2.getD (decodeDigit w.2 w.1.1.1.1.2.length b) 0)) wrng
    ((allWithInput
      (test := fun wa b ↦
        wa.1.1.1.1.1.1.1.adjBool (wa.1.1.1.1.1.2.getD wa.2 0) (wa.1.1.1.1.1.2.getD b 0) ==
          wa.1.1.1.1.1.1.1.adjBool
            (wa.1.1.1.1.2.getD (decodeDigit wa.1.2 wa.1.1.1.1.1.2.length wa.2) 0)
            (wa.1.1.1.1.2.getD (decodeDigit wa.1.2 wa.1.1.1.1.1.2.length b) 0))
      ((wrng.comp (fst _ _)).of_enc_eq fun _ ↦ rfl)
      ((beq (Graph.computableInPolyTime_adjBool_comp (wG.comp qW)
              (listGetDWithInput (wr1.comp qW) qa 0) (listGetDWithInput (wr1.comp qW) qb 0))
            (Graph.computableInPolyTime_adjBool_comp (wG.comp qW)
              (listGetDWithInput (wr2.comp qW) qfa 0) (listGetDWithInput (wr2.comp qW) qfb 0)))
        |>.of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl)
  have h123 : ComputableInPolyTime
      (fun w : W ↦ ((w.1.1.1.1.2.length == w.1.1.1.2.length) &&
        (decodeDigit w.2 w.1.1.1.1.2.length (w.1.1.1.1.2.idxOf w.1.1.2) ==
          w.1.1.1.2.idxOf w.1.2)) &&
        ((List.range w.1.1.1.1.2.length).all fun a ↦ (List.range w.1.1.1.1.2.length).all fun b ↦
          (a == b) || !(decodeDigit w.2 w.1.1.1.1.2.length a ==
            decodeDigit w.2 w.1.1.1.1.2.length b))) encW encBool :=
    bool_and' (bool_and' hc1 hc2) hc3
  have h1234 := bool_and' h123 hc4
  exact bool_and' h1234 hc5

private theorem computableInPolyTime_areSimilarCapBool :
    ComputableInPolyTime
      (fun x : (((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) ↦
        areSimilarCapBool x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair (encPair (encPair encGraph (encList encNat))
        encUnary) encUnary) encNat) encNat) encBool := by
  let T := (((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  let encT : T ↪ List Bool :=
    encPair (encPair (encPair (encPair (encPair encGraph (encList encNat))
      encUnary) encUnary) encNat) encNat
  have h1 := fst (encPair (encPair (encPair (encPair encGraph (encList encNat))
    encUnary) encUnary) encNat) encNat
  have h2 := (fst _ _).comp h1
  have h3 := (fst _ _).comp h2
  have h4 := (fst _ _).comp h3
  have hG : ComputableInPolyTime (fun x : T ↦ x.1.1.1.1.1) encT encGraph :=
    ((fst _ _).comp h4).of_enc_eq fun _ ↦ rfl
  have htup : ComputableInPolyTime (fun x : T ↦ x.1.1.1.1.2) encT (encList encNat) :=
    ((snd _ _).comp h4).of_enc_eq fun _ ↦ rfl
  have hrad : ComputableInPolyTime (fun x : T ↦ x.1.1.1.2) encT encUnary :=
    ((snd _ _).comp h3).of_enc_eq fun _ ↦ rfl
  have hbud : ComputableInPolyTime (fun x : T ↦ x.1.1.2) encT encUnary :=
    ((snd _ _).comp h2).of_enc_eq fun _ ↦ rfl
  have hv1 : ComputableInPolyTime (fun x : T ↦ x.1.2) encT encNat :=
    ((snd _ _).comp h1).of_enc_eq fun _ ↦ rfl
  have hv2 : ComputableInPolyTime (fun x : T ↦ x.2) encT encNat := snd _ _
  have hmrad : ComputableInPolyTime (fun x : T ↦ min x.1.1.2 x.1.1.1.2) encT encUnary :=
    (unary_min.comp (hbud.prod hrad)).of_enc_eq fun _ ↦ rfl
  have hr1 : ComputableInPolyTime
      (fun x : T ↦ nontermReachList x.1.1.1.1.1 x.1.1.1.1.2 (min x.1.1.2 x.1.1.1.2) x.1.2)
      encT (encList encNat) :=
    (computableInPolyTime_nontermReachList.comp
      (((hG.prod htup).prod hmrad).prod hv1)).of_enc_eq fun _ ↦ rfl
  have hr2 : ComputableInPolyTime
      (fun x : T ↦ nontermReachList x.1.1.1.1.1 x.1.1.1.1.2 (min x.1.1.2 x.1.1.1.2) x.2)
      encT (encList encNat) :=
    (computableInPolyTime_nontermReachList.comp
      (((hG.prod htup).prod hmrad).prod hv2)).of_enc_eq fun _ ↦ rfl
  let S := (((((Graph × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ)
  let encL := encList encNat
  let encS : S ↪ List Bool :=
    encPair (encPair (encPair (encPair (encPair encGraph encL) encL) encL) encNat) encNat
  let sFn (x : T) : S :=
    (((((x.1.1.1.1.1, x.1.1.1.1.2),
        nontermReachList x.1.1.1.1.1 x.1.1.1.1.2 (min x.1.1.2 x.1.1.1.2) x.1.2),
       nontermReachList x.1.1.1.1.1 x.1.1.1.1.2 (min x.1.1.2 x.1.1.1.2) x.2),
      x.1.2), x.2)
  have hbase : ComputableInPolyTime sFn encT encS :=
    ((((((hG.prod htup).prod hr1).prod hr2).prod hv1).prod hv2).of_enc_eq fun _ ↦ rfl)
  have htest : ComputableInPolyTime
      (fun p : T × ℕ ↦
        let s := sFn p.1
        isSimilarCodeBool s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2 s.1.2 s.2 p.2)
      (encPair encT encUnary) encBool :=
    (computableInPolyTime_isSimilarCodeBool.comp
      ((hbase.comp (fst encT encUnary)).prod (snd encT encUnary))).of_enc_eq fun _ ↦ rfl
  exact anyWithInput
    (test := fun x code ↦
      let s := sFn x
      isSimilarCodeBool s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2 s.1.2 s.2 code)
    (range.comp hbud) htest

private theorem computableInPolyTime_extendDomainCap :
    ComputableInPolyTime
      (fun x : ((Graph × List ℕ) × ℕ) × ℕ ↦ extendDomainCap x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary)
      (encList encNat) := by
  let T := ((Graph × List ℕ) × ℕ) × ℕ
  let encT : T ↪ List Bool :=
    encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary
  have hG : ComputableInPolyTime (fun x : T ↦ x.1.1.1) encT encGraph :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have htup : ComputableInPolyTime (fun x : T ↦ x.1.1.2) encT (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hqr : ComputableInPolyTime (fun x : T ↦ x.1.2) encT encUnary := (snd _ _).comp (fst _ _)
  have hbud : ComputableInPolyTime (fun x : T ↦ x.2) encT encUnary := snd _ _
  have hpow : ComputableInPolyTime
      (fun x : T ↦ (fun y ↦ min x.2 (y + y))^[min x.2 x.1.2] (min x.2 1)) encT encUnary := by
    have hst : ComputableInPolyTime (fun q : ℕ × ℕ ↦ min q.1 (q.2 + q.2))
        (encPair encUnary encUnary) encUnary :=
      unary_min.comp ((fst _ _).prod (unary_add' (snd _ _) (snd _ _)))
    refine iterateWith (step := fun par y ↦ min par (y + y)) hbud (unary_min.comp (hbud.prod hqr))
      (unary_min.comp (hbud.prod (const (encOut := encUnary) 1))) hst
      hbud.polyBounded fun x k _ ↦ ?_
    simp only [encUnary_apply, List.length_replicate]
    cases k with | zero => exact min_le_left _ _ | succ k =>
      rw [Function.iterate_succ_apply']; exact min_le_left _ _
  have hrad := unary_sub' hpow (const (encOut := encUnary) 1)
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hN : ComputableInPolyTime
      (fun x : T ↦ x.1.1.1.distinctVertices.filter fun u ↦ !x.1.1.2.elem u)
      encT (encList encNat) :=
    filterWithInput (test := fun x u ↦ !x.1.1.2.elem u) hV
      ((bool_not.comp (contains (htup.comp (fst _ _)) (snd _ _))).of_enc_eq fun _ ↦ rfl)
  have hreps : ComputableInPolyTime
      (fun x : T ↦ nontermRepsCap x.1.1.1 x.1.1.2
        ((fun y ↦ min x.2 (y + y))^[min x.2 x.1.2] (min x.2 1) - 1) x.2)
      encT (encList encNat) := by
    let encS : (T × List ℕ) × ℕ ↪ List Bool := encPair (encPair encT (encList encNat)) encNat
    have hstep : ComputableInPolyTime
        (fun q : (T × List ℕ) × ℕ ↦
          if decide (q.1.2.length < q.1.1.2) &&
             !(q.1.2.any fun u ↦
               areSimilarCapBool q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 u q.2)
          then q.1.2 ++ [q.2] else q.1.2)
        encS (encList encNat) := by
      have hpT : ComputableInPolyTime (fun q : (T × List ℕ) × ℕ ↦ q.1.1) encS encT :=
        (fst _ _).comp (fst _ _)
      have hpr : ComputableInPolyTime (fun q : (T × List ℕ) × ℕ ↦ q.1.2) encS (encList encNat) :=
        (snd _ _).comp (fst _ _)
      have hpv : ComputableInPolyTime (fun q : (T × List ℕ) × ℕ ↦ q.2) encS encNat := snd _ _
      have hc1 := unary_lt' ((length_list encNat).comp hpr) (hbud.comp hpT)
      have hc2 := bool_not.comp <| anyWithInput
        (test := fun q u ↦ areSimilarCapBool q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 u q.2)
        hpr <|
        (computableInPolyTime_areSimilarCapBool.comp
          (((((((hG.comp hpT).comp (fst _ _)).prod ((htup.comp hpT).comp (fst _ _))).prod
            ((hqr.comp hpT).comp (fst _ _))).prod ((hbud.comp hpT).comp (fst _ _))).prod
            (snd _ _)).prod (hpv.comp (fst _ _)))).of_enc_eq fun _ ↦ rfl
      exact ((bool_and' hc1 hc2).ite'
        (listAppend' hpr (cons' hpv (const (encOut := encList encNat) []))) hpr).of_enc_eq
        fun _ ↦ rfl
    refine foldlWith (step := fun par reps v ↦
        if decide (reps.length < par.2) &&
           !(reps.any fun u ↦ areSimilarCapBool par.1.1.1 par.1.1.2 par.1.2 par.2 u v)
        then reps ++ [v] else reps)
      (((hG.prod htup).prod hrad).prod hbud) hN
      (const (encOut := encList encNat) []) hstep hN.polyBounded_length fun x k _ ↦ ?_
    have hsub : ∀ (l acc : List ℕ) (f : List ℕ → ℕ → Bool),
        (l.foldl (fun a v ↦ if f a v then a ++ [v] else a) acc) <+ acc ++ l := by
      intro l; induction l with
      | nil => intro acc _; simp
      | cons v ls ih =>
        intro acc f; rw [List.foldl_cons]
        refine (ih _ f).trans ?_
        by_cases hfv : f acc v = true
        · simp [hfv, List.append_assoc]
        · simp only [hfv, Bool.false_eq_true, ↓reduceIte]
          exact List.Sublist.append_left (List.sublist_cons_self v ls) acc
    have hsub0 := hsub ((x.1.1.1.distinctVertices.filter fun u ↦ !x.1.1.2.elem u).take k) []
      fun reps v ↦ decide (reps.length < x.2) &&
        !(reps.any fun u ↦ areSimilarCapBool x.1.1.1 x.1.1.2
          ((fun y ↦ min x.2 (y + y))^[min x.2 x.1.2] (min x.2 1) - 1) x.2 u v)
    rw [List.nil_append] at hsub0
    exact (length_encList_sublist encNat hsub0).trans (length_encList_take_le encNat _ k)
  exact listTakeWithInput
    (filterWithInput (test := fun x u ↦ x.1.1.2.elem u ||
        (nontermRepsCap x.1.1.1 x.1.1.2
          ((fun y ↦ min x.2 (y + y))^[min x.2 x.1.2] (min x.2 1) - 1) x.2).elem u) hV <|
      (bool_or.comp <|
        (contains (htup.comp (fst _ _)) (snd _ _)).prod
        (contains (hreps.comp (fst _ _)) (snd _ _))).of_enc_eq fun _ ↦ rfl)
    hbud

/-- **Polynomial-time complexity of `evalBoundedDegreePad`**: `evalBoundedDegreePad` is computable
in deterministic polynomial time on multi-tape Turing machines on inputs `((G, φ), budget)` with
`budget` encoded in unary. -/
theorem computableInPolyTime_evalBoundedDegreePad :
    ComputableInPolyTime
      (fun x : (Graph × GraphSentence) × ℕ ↦ evalBoundedDegreePad x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph encGraphSentence) encUnary) encBool := by
  let In := (Graph × GraphSentence) × ℕ
  let encIn : In ↪ List Bool := encPair (encPair encGraph encGraphSentence) encUnary
  let encTup := encList encNat
  let encRow := encList encTup
  let encReq := encList encRow
  let encValRow := encList (encPair encTup encBool)
  let encVals := encList encValRow
  have hG : ComputableInPolyTime (fun x : In ↦ x.1.1) encIn encGraph := (fst _ _).comp (fst _ _)
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hnodes : ComputableInPolyTime (fun x : In ↦ x.1.2.toNodes 0) encIn
      (encList encFormulaNode) :=
    (computableInPolyTime_toNodes 0).comp ((snd _ _).comp (fst _ _))
  have hbud : ComputableInPolyTime (fun x : In ↦ x.2) encIn encUnary := snd _ _
  have hm := (length_list encFormulaNode).comp hnodes
  have hupd : ComputableInPolyTime
      (fun q : (List (List (List ℕ)) × ℕ) × List (List ℕ) ↦ listUpdateAt [] q.1.1 q.1.2 q.2)
      (encPair (encPair encReq encUnary) encRow) encReq := by
    let encU : (List (List (List ℕ)) × ℕ) × List (List ℕ) ↪ List Bool :=
      encPair (encPair encReq encUnary) encRow
    have hl : ComputableInPolyTime (fun q : (List (List (List ℕ)) × ℕ) × List (List ℕ) ↦ q.1.1)
        encU encReq := (fst _ _).comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : (List (List (List ℕ)) × ℕ) × List (List ℕ) ↦ q.1.2)
        encU encUnary := (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : (List (List (List ℕ)) × ℕ) × List (List ℕ) ↦ q.2)
        encU encRow := snd _ _
    exact (mapWithInput (range.comp ((length_list encRow).comp hl)) <|
      (unary_beq (snd _ _) (hi.comp (fst _ _))).ite' (hv.comp (fst _ _))
        (listGetDWithInput (hl.comp (fst _ _)) (snd _ _) [])).of_enc_eq fun _ ↦ rfl
  -- Pass 1: `neededTuplesPass`
  have hreq : ComputableInPolyTime
      (fun x : In ↦ neededTuplesPass x.1.1 (x.1.2.toNodes 0) x.2) encIn encReq := by
    let initFn (x : In) : List (List (List ℕ)) :=
      (List.range (x.1.2.toNodes 0).length).map fun i ↦
        if i + 1 == (x.1.2.toNodes 0).length then ([ [] ] : List (List ℕ)).take x.2 else []
    have hinit : ComputableInPolyTime initFn encIn encReq :=
      mapWithInput (range.comp hm) <|
        (unary_beq (unary_add' (snd _ _) (const (encOut := encUnary) 1))
          (hm.comp (fst _ _))).ite'
          (listTakeWithInput (const (encOut := encRow) ([ [] ] : List (List ℕ)))
            (hbud.comp (fst _ _)))
          (const (encOut := encRow) [])
    let Par := (Graph × List FormulaNode) × ℕ
    let encPar : Par ↪ List Bool := encPair (encPair encGraph (encList encFormulaNode)) encUnary
    let encS1 : (Par × List (List (List ℕ))) × ℕ ↪ List Bool :=
      encPair (encPair encPar encReq) encUnary
    have hstep : ComputableInPolyTime
        (fun q : (Par × List (List (List ℕ))) × ℕ ↦
          let nd := q.1.1.1.2.getD q.2 defaultFormulaNode
          let tups := (q.1.2.getD q.2 []).take q.1.1.2
          if nd.tag == 3 then
            listUpdateAt [] (listUpdateAt [] q.1.2 nd.arg1 tups) nd.arg2 tups
          else if nd.tag == 4 then
            let small := tups.filter fun tup ↦ decide (tup.length < q.1.1.1.2.length)
            let child := (small.flatMap fun tup ↦
              (extendDomainCap q.1.1.1.1 tup nd.qrank q.1.1.2).map fun v ↦ tup ++ [v]).take
              q.1.1.2
            listUpdateAt [] q.1.2 nd.arg1 child
          else q.1.2)
        encS1 encReq := by
      have hqPar : ComputableInPolyTime (fun q : (Par × _) × ℕ ↦ q.1.1) encS1 encPar :=
        (fst _ _).comp (fst _ _)
      have hqG : ComputableInPolyTime (fun q : (Par × _) × ℕ ↦ q.1.1.1.1) encS1 encGraph :=
        (fst _ _).comp ((fst _ _).comp hqPar)
      have hqN : ComputableInPolyTime (fun q : (Par × _) × ℕ ↦ q.1.1.1.2) encS1
          (encList encFormulaNode) := (snd _ _).comp ((fst _ _).comp hqPar)
      have hqB : ComputableInPolyTime (fun q : (Par × _) × ℕ ↦ q.1.1.2) encS1 encUnary :=
        (snd _ _).comp hqPar
      have hqR : ComputableInPolyTime (fun q : (Par × _) × ℕ ↦ q.1.2) encS1 encReq :=
        (snd _ _).comp (fst _ _)
      have hqi : ComputableInPolyTime (fun q : (Par × _) × ℕ ↦ q.2) encS1 encUnary := snd _ _
      have hnd := listGetDWithInput hqN hqi defaultFormulaNode
      have htag := encFormulaNode_tag_polyTime hnd
      have ha1 := encFormulaNode_arg1_polyTime hnd
      have ha2 := encFormulaNode_arg2_polyTime hnd
      have hqr := encFormulaNode_qrank_polyTime hnd
      have htups := listTakeWithInput (listGetDWithInput hqR hqi []) hqB
      have hc3 := hupd.comp (((hupd.comp ((hqR.prod ha1).prod htups)).prod ha2).prod htups)
      have hsm := filterWithInput
        (test := fun q tup ↦ decide (tup.length < q.1.1.1.2.length)) htups
        ((unary_lt' ((length_list encNat).comp (snd _ _))
          ((length_list encFormulaNode).comp (hqN.comp (fst _ _)))).of_enc_eq fun _ ↦ rfl)
      have hch := listTakeWithInput (flatMapWithInput
        (f := fun q tup ↦
          (extendDomainCap q.1.1.1.1 tup (q.1.1.1.2.getD q.2 defaultFormulaNode).qrank
            q.1.1.2).map fun v ↦ tup ++ [v]) hsm <|
        mapWithInput (f := fun qt v ↦ qt.2 ++ [v])
          (computableInPolyTime_extendDomainCap.comp
            ((((hqG.comp (fst _ _)).prod (snd _ _)).prod (hqr.comp (fst _ _))).prod
              (hqB.comp (fst _ _))))
          ((listAppend' ((snd _ _).comp (fst _ _))
            (cons' (snd _ _) (const (encOut := encTup) []))).of_enc_eq fun _ ↦ rfl)) hqB
      exact ((unary_beq htag (const (encOut := encUnary) 3)).ite' hc3
        ((unary_beq htag (const (encOut := encUnary) 4)).ite'
          (hupd.comp ((hqR.prod ha1).prod hch)) hqR)).of_enc_eq fun _ ↦ rfl
    let Breq (x : In) : ℕ :=
      let ml := (x.1.2.toNodes 0).length
      let eV := (encList encNat x.1.1.distinctVertices).length
      let tupB := (ml + 1) * (2 * eV + 2)
      let rowB := (x.2 + 1) * (2 * tupB + 2)
      (ml + 1) * (2 * rowB + 2)
    have hBreq : PolyBounded (fun x : In ↦ (encIn x).length) Breq := by
      have pm := hm.polyBounded; have pV := hV.polyBounded_length; have pb := hbud.polyBounded
      have pt := (pm.add (.const 1)).mul (((PolyBounded.const 2).mul pV).add (.const 2))
      have pr := (pb.add (.const 1)).mul (((PolyBounded.const 2).mul pt).add (.const 2))
      exact (pm.add (.const 1)).mul (((PolyBounded.const 2).mul pr).add (.const 2))
    refine foldlWith (step := fun par req idx ↦
        let nd := par.1.2.getD idx defaultFormulaNode
        let tups := (req.getD idx []).take par.2
        if nd.tag == 3 then
          listUpdateAt [] (listUpdateAt [] req nd.arg1 tups) nd.arg2 tups
        else if nd.tag == 4 then
          let small := tups.filter fun tup ↦ decide (tup.length < par.1.2.length)
          let child := (small.flatMap fun tup ↦
            (extendDomainCap par.1.1 tup nd.qrank par.2).map fun v ↦ tup ++ [v]).take par.2
          listUpdateAt [] req nd.arg1 child
        else req)
      ((hG.prod hnodes).prod hbud) ((listReverse encUnary).comp (range.comp hm))
      hinit hstep hBreq fun x k _ ↦ ?_
    let ml := (x.1.2.toNodes 0).length
    let V := x.1.1.distinctVertices
    have hmem_nat {u : ℕ} (hu : u ∈ V) : (encNat u).length ≤ (encList encNat V).length := by
      have := length_encList_sublist encNat (List.singleton_sublist.mpr hu)
      simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
        at this
      omega
    let fstep1 (req : List (List (List ℕ))) (idx : ℕ) : List (List (List ℕ)) :=
      let nd := (x.1.2.toNodes 0).getD idx defaultFormulaNode
      let tups := (req.getD idx []).take x.2
      if nd.tag == 3 then
        listUpdateAt [] (listUpdateAt [] req nd.arg1 tups) nd.arg2 tups
      else if nd.tag == 4 then
        let small := tups.filter fun tup ↦ decide (tup.length < ml)
        let child := (small.flatMap fun tup ↦
          (extendDomainCap x.1.1 tup nd.qrank x.2).map fun v ↦ tup ++ [v]).take x.2
        listUpdateAt [] req nd.arg1 child
      else req
    have hinv : ∀ (l : List ℕ),
        let rk := l.foldl fstep1 (initFn x)
        rk.length = ml ∧ ∀ row ∈ rk, row.length ≤ x.2 ∧
          ∀ tup ∈ row, tup.length ≤ ml ∧ ∀ u ∈ tup, u ∈ V := by
      have hupd_ok {r : List (List (List ℕ))} {c : ℕ} {val : List (List ℕ)}
          (hr : ∀ row ∈ r, row.length ≤ x.2 ∧ ∀ tup ∈ row, tup.length ≤ ml ∧ ∀ u ∈ tup, u ∈ V)
          (hv : val.length ≤ x.2 ∧ ∀ tup ∈ val, tup.length ≤ ml ∧ ∀ u ∈ tup, u ∈ V) :
          ∀ row ∈ listUpdateAt [] r c val,
            row.length ≤ x.2 ∧ ∀ tup ∈ row, tup.length ≤ ml ∧ ∀ u ∈ tup, u ∈ V := by
        intro row hrow
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
        split_ifs
        · exact hv
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.mp hi)]
          exact hr _ (List.getElem_mem _)
      intro l; induction l using List.reverseRecOn with
      | nil =>
        refine ⟨by simp [initFn, ml], fun row hrow ↦ ?_⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
        split_ifs
        · exact ⟨List.length_take_le _ _, fun tup ht ↦ by
            have := List.mem_singleton.mp (List.mem_of_mem_take ht); subst this; simp⟩
        · simp
      | append_singleton ls idx ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hl, hrows⟩ := ih
        have hget_ok : let tups := ((ls.foldl fstep1 (initFn x)).getD idx []).take x.2
            tups.length ≤ x.2 ∧ ∀ tup ∈ tups, tup.length ≤ ml ∧ ∀ u ∈ tup, u ∈ V := by
          refine ⟨List.length_take_le _ _, fun tup ht ↦ ?_⟩
          have hm' := List.mem_of_mem_take ht
          by_cases hi : idx < (ls.foldl fstep1 (initFn x)).length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              Option.getD_some] at hm'
            exact (hrows _ (List.getElem_mem hi)).2 tup hm'
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm'
            simp at hm'
        dsimp only [fstep1]
        split_ifs
        · exact ⟨by rw [listUpdateAt_length, listUpdateAt_length, hl],
            hupd_ok (hupd_ok hrows hget_ok) hget_ok⟩
        · refine ⟨by rw [listUpdateAt_length, hl],
            hupd_ok hrows ⟨List.length_take_le _ _, fun tup ht ↦ ?_⟩⟩
          obtain ⟨t0, ht0, htm⟩ := List.mem_flatMap.mp (List.mem_of_mem_take ht)
          obtain ⟨v, hvd, rfl⟩ := List.mem_map.mp htm
          obtain ⟨ht0m, hlt⟩ := List.mem_filter.mp ht0
          have hlt' : t0.length < ml := of_decide_eq_true hlt
          have hvV : v ∈ V := (List.mem_filter.mp (List.mem_of_mem_take hvd)).1
          exact ⟨by simp; omega, fun u hu ↦ (List.mem_append.mp hu).elim
            ((hget_ok.2 t0 ht0m).2 u) fun h ↦ (List.mem_singleton.mp h) ▸ hvV⟩
        · exact ⟨hl, hrows⟩
    obtain ⟨hl, hrows⟩ := hinv (((List.range ml).reverse).take k)
    let eV := (encList encNat V).length
    let tupB := (ml + 1) * (2 * eV + 2)
    let rowB := (x.2 + 1) * (2 * tupB + 2)
    exact (length_encList_le_mul' encRow _ rowB fun row hrow ↦
      (length_encList_le_mul' encTup row tupB fun tup htup ↦
        (length_encList_le_mul' encNat tup eV fun u hu ↦
          hmem_nat (((hrows row hrow).2 tup htup).2 u hu)).trans
          (Nat.mul_le_mul_right _ (Nat.le_succ_of_le ((hrows row hrow).2 tup htup).1))).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hrows row hrow).1))).trans
      (Nat.mul_le_mul_right _ (by rw [hl]; omega))
  -- Pass 2: `evalNodesPass`
  have hlk : ComputableInPolyTime
      (fun q : (List (List (List ℕ × Bool)) × ℕ) × List ℕ ↦ lookupNodeVal q.1.1 q.1.2 q.2)
      (encPair (encPair encVals encUnary) encTup) encBool := by
    let encL : (List (List (List ℕ × Bool)) × ℕ) × List ℕ ↪ List Bool :=
      encPair (encPair encVals encUnary) encTup
    have hvl : ComputableInPolyTime (fun q : (List (List (List ℕ × Bool)) × ℕ) × List ℕ ↦ q.1.1)
        encL encVals := (fst _ _).comp (fst _ _)
    have hix : ComputableInPolyTime (fun q : (List (List (List ℕ × Bool)) × ℕ) × List ℕ ↦ q.1.2)
        encL encUnary := (snd _ _).comp (fst _ _)
    have htp : ComputableInPolyTime (fun q : (List (List (List ℕ × Bool)) × ℕ) × List ℕ ↦ q.2)
        encL encTup := snd _ _
    have hrow := listGetDWithInput hvl hix []
    have hf := findWithInput (test := fun q tb ↦ decide (tb.1 = q.2)) hrow
      ((beq ((fst encTup encBool).comp (snd _ _)) (htp.comp (fst _ _))).of_enc_eq fun q ↦ by
        congr 1; dsimp only [Function.comp_apply]
        by_cases he : q.2.1 = q.1.2 <;> simp [he])
    refine ((optionIsSome hf).ite'
      ((snd encTup encBool).comp
        (optionGetDWithInput hf (const (encOut := encPair encTup encBool) ([], false))))
      (const (encOut := encBool) false)).of_enc_eq fun q ↦ ?_
    congr 1
    rw [lookupNodeVal_eq_ite_isSome]
    dsimp only [Function.comp_apply]
  have hvals : ComputableInPolyTime
      (fun x : In ↦ evalNodesPass x.1.1 (x.1.2.toNodes 0)
        (neededTuplesPass x.1.1 (x.1.2.toNodes 0) x.2) x.2) encIn encVals := by
    let Par2 := ((Graph × List FormulaNode) × List (List (List ℕ))) × ℕ
    let encPar2 : Par2 ↪ List Bool :=
      encPair (encPair (encPair encGraph (encList encFormulaNode)) encReq) encUnary
    let encS2 : (Par2 × List (List (List ℕ × Bool))) × ℕ ↪ List Bool :=
      encPair (encPair encPar2 encVals) encUnary
    have hstep2 : ComputableInPolyTime
        (fun q : (Par2 × List (List (List ℕ × Bool))) × ℕ ↦
          let nd := q.1.1.1.1.2.getD q.2 defaultFormulaNode
          let tups := (q.1.1.1.2.getD q.2 []).take q.1.1.2
          q.1.2 ++ [tups.map fun tup ↦
            (tup, evalSingleNode q.1.1.1.1.1 q.1.2 nd tup q.1.1.2)])
        encS2 encVals := by
      have hqP2 : ComputableInPolyTime (fun q : (Par2 × _) × ℕ ↦ q.1.1) encS2 encPar2 :=
        (fst _ _).comp (fst _ _)
      have hqG : ComputableInPolyTime (fun q : (Par2 × _) × ℕ ↦ q.1.1.1.1.1) encS2 encGraph :=
        (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hqP2))
      have hqN : ComputableInPolyTime (fun q : (Par2 × _) × ℕ ↦ q.1.1.1.1.2) encS2
          (encList encFormulaNode) := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hqP2))
      have hqR : ComputableInPolyTime (fun q : (Par2 × _) × ℕ ↦ q.1.1.1.2) encS2 encReq :=
        (snd _ _).comp ((fst _ _).comp hqP2)
      have hqB : ComputableInPolyTime (fun q : (Par2 × _) × ℕ ↦ q.1.1.2) encS2 encUnary :=
        (snd _ _).comp hqP2
      have hqV : ComputableInPolyTime (fun q : (Par2 × _) × ℕ ↦ q.1.2) encS2 encVals :=
        (snd _ _).comp (fst _ _)
      have hqi : ComputableInPolyTime (fun q : (Par2 × _) × ℕ ↦ q.2) encS2 encUnary := snd _ _
      have hnd := listGetDWithInput hqN hqi defaultFormulaNode
      have htups := listTakeWithInput (listGetDWithInput hqR hqi []) hqB
      have hev : ComputableInPolyTime
          (fun p : ((Par2 × List (List (List ℕ × Bool))) × ℕ) × List ℕ ↦
            evalSingleNode p.1.1.1.1.1.1 p.1.1.2
              (p.1.1.1.1.1.2.getD p.1.2 defaultFormulaNode) p.2 p.1.1.1.2)
          (encPair encS2 encTup) encBool := by
        have hq := fst encS2 encTup
        have ht := snd encS2 encTup
        have pnd := hnd.comp hq
        have ptag := encFormulaNode_tag_polyTime pnd
        have pa1 := encFormulaNode_arg1_polyTime pnd
        have pa2 := encFormulaNode_arg2_polyTime pnd
        have pqr := encFormulaNode_qrank_polyTime pnd
        have pG := hqG.comp hq; have pV := hqV.comp hq; have pB := hqB.comp hq
        have c1 := beq (listGetDWithInput ht pa1 0) (listGetDWithInput ht pa2 0)
        have c2 := Graph.computableInPolyTime_adjBool_comp pG
          (listGetDWithInput ht pa1 0) (listGetDWithInput ht pa2 0)
        have c3 := bool_or.comp
          ((bool_not.comp (hlk.comp ((pV.prod pa1).prod ht))).prod
           (hlk.comp ((pV.prod pa2).prod ht)))
        have c4 := allWithInput
          (test := fun p v ↦ lookupNodeVal p.1.1.2
            (p.1.1.1.1.1.2.getD p.1.2 defaultFormulaNode).arg1 (p.2 ++ [v]))
          (computableInPolyTime_extendDomainCap.comp (((pG.prod ht).prod pqr).prod pB))
          ((hlk.comp ((((pV.comp (fst _ _)).prod (pa1.comp (fst _ _))).prod
            (listAppend' (ht.comp (fst _ _))
              (cons' (snd _ _) (const (encOut := encTup) [])))))).of_enc_eq fun _ ↦ rfl)
        exact ((unary_beq ptag (const (encOut := encUnary) 0)).ite'
            (const (encOut := encBool) false) <|
          (unary_beq ptag (const (encOut := encUnary) 1)).ite' c1 <|
          (unary_beq ptag (const (encOut := encUnary) 2)).ite' c2 <|
          (unary_beq ptag (const (encOut := encUnary) 3)).ite' c3 <|
          (unary_beq ptag (const (encOut := encUnary) 4)).ite' c4
            (const (encOut := encBool) false)).of_enc_eq fun _ ↦ rfl
      have hrow := mapWithInput
        (f := fun q tup ↦ (tup, evalSingleNode q.1.1.1.1.1 q.1.2
          (q.1.1.1.1.2.getD q.2 defaultFormulaNode) tup q.1.1.2))
        htups (((snd _ _).prod hev).of_enc_eq fun _ ↦ rfl)
      exact (listAppend' hqV (cons' hrow (const (encOut := encVals) []))).of_enc_eq fun _ ↦ rfl
    let Bval (x : In) : ℕ :=
      let ml := (x.1.2.toNodes 0).length
      let eR := (encReq (neededTuplesPass x.1.1 (x.1.2.toNodes 0) x.2)).length
      let pairB := 2 * eR + 4
      let rowB := (x.2 + 1) * (2 * pairB + 2)
      (ml + 1) * (2 * rowB + 2)
    have hBval : PolyBounded (fun x : In ↦ (encIn x).length) Bval := by
      have pm := hm.polyBounded; have pR := hreq.polyBounded_length; have pb := hbud.polyBounded
      have pp := ((PolyBounded.const 2).mul pR).add (.const 4)
      have pr := (pb.add (.const 1)).mul (((PolyBounded.const 2).mul pp).add (.const 2))
      exact (pm.add (.const 1)).mul (((PolyBounded.const 2).mul pr).add (.const 2))
    refine foldlWith (step := fun par vals idx ↦
        let nd := par.1.1.2.getD idx defaultFormulaNode
        let tups := (par.1.2.getD idx []).take par.2
        vals ++ [tups.map fun tup ↦ (tup, evalSingleNode par.1.1.1 vals nd tup par.2)])
      (((hG.prod hnodes).prod hreq).prod hbud) (range.comp hm)
      (const (encOut := encVals) []) hstep2 hBval fun x k _ ↦ ?_
    let reqx := neededTuplesPass x.1.1 (x.1.2.toNodes 0) x.2
    let eR := (encReq reqx).length
    let pairB := 2 * eR + 4
    let rowB := (x.2 + 1) * (2 * pairB + 2)
    have htup_le {idx : ℕ} {tup : List ℕ} (ht : tup ∈ (reqx.getD idx []).take x.2) :
        (encTup tup).length ≤ eR := by
      have hm1 := List.mem_of_mem_take ht
      by_cases hi : idx < reqx.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some] at hm1
        have h1 := length_encList_sublist encTup (List.singleton_sublist.mpr hm1)
        have h2 := length_encList_sublist encRow
          (List.singleton_sublist.mpr (List.getElem_mem hi))
        dsimp only [encRow, encTup] at h1 h2
        simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
          at h1 h2
        change (encList encNat tup).length ≤ (encList (encList (encList encNat)) reqx).length
        omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm1
        simp at hm1
    have hinv : ∀ (l : List ℕ),
        let vl := l.foldl (fun vals idx ↦
          vals ++ [((reqx.getD idx []).take x.2).map fun tup ↦
            (tup, evalSingleNode x.1.1 vals ((x.1.2.toNodes 0).getD idx defaultFormulaNode)
              tup x.2)]) []
        vl.length = l.length ∧
        ∀ row ∈ vl, row.length ≤ x.2 ∧ ∀ tb ∈ row, (encPair encTup encBool tb).length ≤ pairB := by
      intro l; induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton ls idx ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_singleton]
        refine ⟨by rw [ih.1], fun row hrow ↦ (List.mem_append.mp hrow).elim (ih.2 row) fun h ↦ ?_⟩
        rw [List.mem_singleton.mp h]
        refine ⟨by simp, fun tb htb ↦ ?_⟩
        obtain ⟨tup, ht, rfl⟩ := List.mem_map.mp htb
        have htl := htup_le ht
        have hbl (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
        rw [length_encPair, hbl]
        dsimp only [pairB]; omega
    obtain ⟨hl, hrows⟩ := hinv ((List.range (x.1.2.toNodes 0).length).take k)
    have hkl : ((List.range (x.1.2.toNodes 0).length).take k).length ≤
        (x.1.2.toNodes 0).length := by simp
    exact (length_encList_le_mul' encValRow _ rowB fun row hrow ↦
      (length_encList_le_mul' (encPair encTup encBool) row pairB (hrows row hrow).2).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (hrows row hrow).1))).trans
      (Nat.mul_le_mul_right _ (by rw [hl]; omega))
  exact hlk.comp
    ((hvals.prod (unary_sub' hm (const (encOut := encUnary) 1))).prod
      (const (encOut := encTup) []))

end PolyTime

end Papers.arxiv_2210_09899
