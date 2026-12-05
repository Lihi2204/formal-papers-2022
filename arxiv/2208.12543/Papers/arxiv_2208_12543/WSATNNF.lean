module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.NormalizedSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Step 1 of `W[SAT]` Anti-Monotone Normalization: Formula Tree Checking & NNF

This module implements the first half of the Abrahamson–Downey–Fellows normalization reduction
(`WeightedFormulaSAT` → `WeightedAntiMonotoneSAT`) used in Appendix A (`lemma:fvs-hardness`):

* Step-by-step evaluation lemmas for `evalFormulaNodes` and `evalFormulaTree`.
* Polynomial-time decidable checker `checkFormulaTree` for `IsFormulaTree`.
* Linear-size Negation Normal Form conversion `toNNF` preserving `IsFormulaTree` and semantics.
* Polynomial-time computability of `evalFormulaTree (·) (fun _ => false)`, `checkFormulaTree`,
  and `toNNF`, together with reusable binary-arithmetic `ComputableInPolyTime` helpers
  (`poly_binary_mul`, `poly_binary_le`, `poly_binary_beq`).
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Reusable binary-arithmetic `ComputableInPolyTime` helpers -/

theorem poly_binary_mul {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => f x * g x) encIn encNat :=
  ComputableInPolyTime.binary_mul.comp (hf.prod hg)

theorem poly_binary_le {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool :=
  ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
    (ComputableInPolyTime.binary_lt' hg hf)).of_enc_eq fun x => congrArg encBool <| by
      dsimp only [Function.comp_apply]
      by_cases h : f x ≤ g x
      · have hlt : ¬(g x < f x) := by omega
        simp [h, hlt]
      · have hlt : g x < f x := by omega
        simp [h, hlt]

theorem poly_binary_beq {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool :=
  ((ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p => p.1 && p.2)).comp
    ((poly_binary_le hf hg).prod (poly_binary_le hg hf))).of_enc_eq fun x => congrArg encBool <| by
      dsimp only [Function.comp_apply]
      by_cases h : f x = g x
      · rw [h]; simp
      · have hne : (f x == g x) = false := beq_false_of_ne h
        rw [hne]
        by_cases hle : f x ≤ g x
        · have hge : ¬(g x ≤ f x) := by omega
          simp [hle, hge]
        · simp [hle]

/-! ### Step-by-step evaluation semantics of `evalFormulaNodes` -/

/-- Evaluate a single `FormulaNode` given the already-computed Boolean prefix `vals`. -/
@[expose] def evalOneNode (α : ℕ → Bool) (vals : List Bool) (nd : FormulaNode) : Bool :=
  if nd.1 == 0 then nd.2.all (fun i => vals.getD i false)
  else if nd.1 == 1 then nd.2.any (fun i => vals.getD i false)
  else if nd.1 == 2 then !(vals.getD (nd.2.headD 0) false)
  else if (nd.1 - 3) % 2 == 0 then !(α ((nd.1 - 3) / 2))
  else α ((nd.1 - 3) / 2)

theorem foldl_evalOneNode_length (nodes : List FormulaNode) (α : ℕ → Bool)
    (init : List Bool) :
    (nodes.foldl (fun vals nd => vals ++ [evalOneNode α vals nd]) init).length =
      init.length + nodes.length := by
  induction nodes generalizing init with
  | nil => simp
  | cons nd rest ih =>
    rw [List.foldl_cons, ih]
    simp; omega

theorem evalFormulaNodes_length (nodes : List FormulaNode) (α : ℕ → Bool) :
    (evalFormulaNodes nodes α).length = nodes.length := by
  simpa [evalFormulaNodes_eq, evalOneNode] using foldl_evalOneNode_length nodes α []

private theorem foldl_evalOneNode_getD_lt (nodes : List FormulaNode) (α : ℕ → Bool)
    (init : List Bool) {j : ℕ} (hj : j < init.length) :
    (nodes.foldl (fun vals nd => vals ++ [evalOneNode α vals nd]) init).getD j false =
      init.getD j false := by
  induction nodes generalizing init with
  | nil => rfl
  | cons nd rest ih =>
    rw [List.foldl_cons, ih _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
      List.getElem_append_left hj]

theorem evalFormulaNodes_getD_take (nodes : List FormulaNode) (α : ℕ → Bool)
    {i j : ℕ} (hj : j < i) (hi : i ≤ nodes.length) :
    (evalFormulaNodes (nodes.take i) α).getD j false =
      (evalFormulaNodes nodes α).getD j false := by
  have hsplit : nodes = nodes.take i ++ nodes.drop i := (List.take_append_drop i nodes).symm
  conv_rhs => rw [hsplit]
  simp only [evalFormulaNodes_eq, List.foldl_append]
  have hlen : (evalFormulaNodes (nodes.take i) α).length = i := by
    rw [evalFormulaNodes_length, List.length_take, Nat.min_eq_left hi]
  symm
  exact foldl_evalOneNode_getD_lt (nodes.drop i) α (evalFormulaNodes (nodes.take i) α)
    (by omega)

/-- Value of node `i` in `evalFormulaNodes nodes α` in terms of the prefix `nodes.take i`. -/
theorem evalFormulaNodes_getD (nodes : List FormulaNode) (α : ℕ → Bool)
    {i : ℕ} (hi : i < nodes.length) :
    (evalFormulaNodes nodes α).getD i false =
      evalOneNode α (evalFormulaNodes (nodes.take i) α) nodes[i] := by
  have hsplit : nodes = nodes.take i ++ nodes[i] :: nodes.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hfold_eq : evalFormulaNodes nodes α =
      (nodes.drop (i + 1)).foldl (fun vals nd => vals ++ [evalOneNode α vals nd])
        (evalFormulaNodes (nodes.take i) α ++
          [evalOneNode α (evalFormulaNodes (nodes.take i) α) nodes[i]]) := by
    conv_lhs => rw [hsplit]
    simp only [evalFormulaNodes_eq, evalOneNode, List.foldl_append, List.foldl_cons]
  rw [hfold_eq]
  have hlen : (evalFormulaNodes (nodes.take i) α).length = i := by
    rw [evalFormulaNodes_length, List.length_take, Nat.min_eq_left hi.le]
  have hlt : i < (evalFormulaNodes (nodes.take i) α ++
      [evalOneNode α (evalFormulaNodes (nodes.take i) α) nodes[i]]).length := by
    simp [hlen]
  rw [foldl_evalOneNode_getD_lt (nodes.drop (i + 1)) α _ hlt]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
  simp [hlen]

/-- For a topologically ordered `FormulaNode` list (`∀ c ∈ nodes[i].2, c < i`), node `i` reads
directly from the full evaluation vector `evalFormulaNodes nodes α`. -/
theorem evalFormulaNodes_getD_topo {nodes : List FormulaNode}
    (htopo : ∀ i (hi : i < nodes.length), ∀ c ∈ nodes[i].2, c < i)
    (α : ℕ → Bool) {i : ℕ} (hi : i < nodes.length) :
    (evalFormulaNodes nodes α).getD i false =
      if nodes[i].1 == 0 then nodes[i].2.all (fun c => (evalFormulaNodes nodes α).getD c false)
      else if nodes[i].1 == 1 then nodes[i].2.any (fun c => (evalFormulaNodes nodes α).getD c false)
      else if nodes[i].1 == 2 then
        !(if nodes[i].2.isEmpty then
            (if i == 0 then false else (evalFormulaNodes nodes α).getD 0 false)
          else (evalFormulaNodes nodes α).getD (nodes[i].2.headD 0) false)
      else if (nodes[i].1 - 3) % 2 == 0 then !(α ((nodes[i].1 - 3) / 2))
      else α ((nodes[i].1 - 3) / 2) := by
  rw [evalFormulaNodes_getD nodes α hi]
  unfold evalOneNode
  by_cases h0 : (nodes[i].1 == 0) = true
  · simp only [h0, ↓reduceIte]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    refine forall_congr' fun c => imp_congr_right fun hc => ?_
    rw [evalFormulaNodes_getD_take nodes α (htopo i hi c hc) hi.le]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (nodes[i].1 == 1) = true
    · simp only [h1, ↓reduceIte]
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
      refine exists_congr fun c => and_congr_right fun hc => ?_
      rw [evalFormulaNodes_getD_take nodes α (htopo i hi c hc) hi.le]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (nodes[i].1 == 2) = true
      · simp only [h2, ↓reduceIte]
        congr 1
        cases hcs : nodes[i].2 with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, List.headD_nil]
          cases i with
          | zero => simp [evalFormulaNodes_eq]
          | succ i' =>
            simp only [show ((i' + 1) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            exact evalFormulaNodes_getD_take nodes α (Nat.zero_lt_succ i') hi.le
        | cons c rest =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
          have hc : c ∈ nodes[i].2 := by rw [hcs]; exact List.mem_cons_self
          exact evalFormulaNodes_getD_take nodes α (htopo i hi c hc) hi.le
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]

/-! ### Characterizations and polynomial-time decision of `IsFormulaTree` -/

private theorem length_filter_zipIdx {α : Type*} (l : List α) (p : α → Bool) (k : ℕ) :
    ((l.zipIdx k).filter fun x => p x.1).length = (l.filter p).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.filter_cons]
    cases p a <;> simp [ih]

private theorem mem_zipIdx_le {α : Type*} (l : List α) (k : ℕ) {p : α × ℕ}
    (hp : p ∈ l.zipIdx k) : k ≤ p.2 := by
  induction l generalizing k with
  | nil => simp at hp
  | cons a t ih =>
    rw [List.zipIdx_cons, List.mem_cons] at hp
    rcases hp with rfl | ht
    · exact le_refl k
    · have := ih (k + 1) ht; omega

private theorem nodup_zipIdx {α : Type*} (l : List α) (k : ℕ) : (l.zipIdx k).Nodup := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    rw [List.zipIdx_cons, List.nodup_cons]
    refine ⟨?_, ih (k + 1)⟩
    intro hmem
    have hge := mem_zipIdx_le t (k + 1) hmem
    omega

/-- Fan-out `≤ 1` for index `c` is equivalent to uniqueness of the parent index containing `c`. -/
theorem fanOut_le_one_iff (nodes : List FormulaNode) (c : ℕ) :
    ((nodes.zipIdx.filter fun p => c ∈ p.1.2).map Prod.snd).length ≤ 1 ↔
      ∀ j₁ j₂ (h₁ : j₁ < nodes.length) (h₂ : j₂ < nodes.length),
        c ∈ nodes[j₁].2 → c ∈ nodes[j₂].2 → j₁ = j₂ := by
  rw [List.length_map]
  constructor
  · intro hlen j₁ j₂ h₁ h₂ hc₁ hc₂
    by_contra hne
    have hm₁ : (nodes[j₁], j₁) ∈ nodes.zipIdx.filter (fun p => decide (c ∈ p.1.2)) := by
      rw [List.mem_filter]
      exact ⟨by rw [List.mem_zipIdx_iff_getElem?]; simp [h₁], decide_eq_true hc₁⟩
    have hm₂ : (nodes[j₂], j₂) ∈ nodes.zipIdx.filter (fun p => decide (c ∈ p.1.2)) := by
      rw [List.mem_filter]
      exact ⟨by rw [List.mem_zipIdx_iff_getElem?]; simp [h₂], decide_eq_true hc₂⟩
    have hnd : (nodes.zipIdx.filter (fun p => decide (c ∈ p.1.2))).Nodup :=
      List.Nodup.filter _ (nodup_zipIdx nodes 0)
    have hcard : 2 ≤ (nodes.zipIdx.filter (fun p => decide (c ∈ p.1.2))).length := by
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_mem hm₁) with ⟨x, xs, hxs⟩
      rw [hxs] at hm₁ hm₂ hnd ⊢
      simp only [List.length_cons]
      have hne' : (nodes[j₁], j₁) ≠ (nodes[j₂], j₂) := fun heq =>
        hne (congrArg Prod.snd heq)
      rcases List.mem_cons.1 hm₁ with rfl | h1'
      · rcases List.mem_cons.1 hm₂ with h2 | h2'
        · exact (hne' h2.symm).elim
        · have := List.length_pos_of_mem h2'; omega
      · have := List.length_pos_of_mem h1'; omega
    omega
  · intro huniq
    by_contra hgt
    have h2 : 2 ≤ (nodes.zipIdx.filter (fun p => decide (c ∈ p.1.2))).length := by omega
    set L := nodes.zipIdx.filter (fun p => decide (c ∈ p.1.2))
    have hnd : L.Nodup := List.Nodup.filter _ (nodup_zipIdx nodes 0)
    have hmem0 : L[0]'(by omega) ∈ L := List.getElem_mem (by omega)
    have hmem1 : L[1]'(by omega) ∈ L := List.getElem_mem (by omega)
    have hne : L[0]'(by omega) ≠ L[1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd).1 h; omega
    obtain ⟨hz0, hc0⟩ := List.mem_filter.1 hmem0
    obtain ⟨hz1, hc1⟩ := List.mem_filter.1 hmem1
    have hget0 : nodes[(L[0]'(by omega)).2]? = some (L[0]'(by omega)).1 :=
      List.mem_zipIdx_iff_getElem?.1 hz0
    have hget1 : nodes[(L[1]'(by omega)).2]? = some (L[1]'(by omega)).1 :=
      List.mem_zipIdx_iff_getElem?.1 hz1
    have hlt0 : (L[0]'(by omega)).2 < nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget0; simp at hget0
    have hlt1 : (L[1]'(by omega)).2 < nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget1; simp at hget1
    rw [List.getElem?_eq_getElem hlt0] at hget0
    rw [List.getElem?_eq_getElem hlt1] at hget1
    have heq0 : nodes[(L[0]'(by omega)).2]'hlt0 = (L[0]'(by omega)).1 := Option.some.inj hget0
    have heq1 : nodes[(L[1]'(by omega)).2]'hlt1 = (L[1]'(by omega)).1 := Option.some.inj hget1
    have hj := huniq (L[0]'(by omega)).2 (L[1]'(by omega)).2 hlt0 hlt1
      (by rw [heq0]; exact of_decide_eq_true hc0)
      (by rw [heq1]; exact of_decide_eq_true hc1)
    have heq1' : (L[0]'(by omega)).1 = (L[1]'(by omega)).1 := by
      rw [← heq0, ← heq1]; congr 1
    exact hne (Prod.ext heq1' hj)

private theorem nodup_iff_filter_length_le_one {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    l.Nodup ↔ ∀ x ∈ l, (l.filter (· == x)).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons, ih]
    constructor
    · rintro ⟨ha, ht⟩ x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
        have hemp : t.filter (· == x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hya
          exact ha (by rwa [beq_iff_eq.1 hya] at hy)
        rw [hemp]; simp
      · have hne : (a == x) = false := beq_false_of_ne (fun h => ha (h ▸ hx'))
        simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
        exact ht x hx'
    · intro h
      have ha : a ∉ t := by
        intro hmem
        have hle := h a List.mem_cons_self
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hle
        have hpos : 0 < (t.filter (· == a)).length :=
          List.length_pos_of_mem (List.mem_filter.2 ⟨hmem, beq_self_eq_true _⟩)
        omega
      refine ⟨ha, fun x hx => ?_⟩
      have hne : (a == x) = false := beq_false_of_ne (fun h => ha (h ▸ hx))
      have hle := h x (List.mem_cons_of_mem a hx)
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte] at hle
      exact hle

/-- Decidable polynomial-time checker for `IsFormulaTree`. -/
@[expose] def checkFormulaTree (nodes : List FormulaNode) : Bool :=
  let cTopo := (List.range nodes.length).all fun i =>
    (nodes.getD i (0, [])).2.all fun c => decide (c < i)
  let cFan := (List.range nodes.length).all fun c =>
    decide ((nodes.filter fun nd => nd.2.any (· == c)).length ≤ 1)
  let cNodup := nodes.all fun nd =>
    nd.2.all fun x => decide ((nd.2.filter (· == x)).length ≤ 1)
  cTopo && cFan && cNodup

theorem checkFormulaTree_eq_true_iff (nodes : List FormulaNode) :
    checkFormulaTree nodes = true ↔ IsFormulaTree nodes := by
  simp only [checkFormulaTree, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, IsFormulaTree_eq]
  have hfan_eq : ∀ c, (nodes.zipIdx.filter fun p => decide (c ∈ p.1.2)).length =
      (nodes.filter fun nd => nd.2.any (· == c)).length := by
    intro c
    have hfn : (fun p : FormulaNode × ℕ => decide (c ∈ p.1.2)) =
        (fun p => p.1.2.any (· == c)) := by
      funext p
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
      exact ⟨fun hc => ⟨c, hc, rfl⟩, fun ⟨y, hy, heq⟩ => heq ▸ hy⟩
    rw [hfn]
    exact length_filter_zipIdx nodes (fun nd => nd.2.any (· == c)) 0
  constructor
  · rintro ⟨⟨hT, hF⟩, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi c hc
      exact hT i hi c (by rwa [List.getD_eq_getElem _ _ hi])
    · intro c hc
      rw [List.length_map, hfan_eq c]
      exact hF c hc
    · intro i hi
      rw [nodup_iff_filter_length_le_one]
      exact hN nodes[i] (List.getElem_mem hi)
  · rintro ⟨hT, hF, hN⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi c hc
      rw [List.getD_eq_getElem _ _ hi] at hc
      exact hT i hi c hc
    · intro c hc
      have hlen := hF c hc
      rw [List.length_map, hfan_eq c] at hlen
      exact hlen
    · intro nd hnd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hnd
      exact (nodup_iff_filter_length_le_one _).1 (hN i hi)

/-! ### Step 1: Negation Normal Form (`toNNF`) preserving `IsFormulaTree` -/

/-- A formula node list is in Negation Normal Form when it contains no `¬`-gate (`2`). -/
@[expose] def IsNNF (nodes : List FormulaNode) : Prop :=
  ∀ nd ∈ nodes, nd.1 ≠ 2

/-- Inline `(neg0, pos0)` leaves matching `(!val(0), val(0))` of `nodes[0]` (which has no children
under `IsFormulaTree`). -/
@[expose] def rootZeroLeaf (nodes : List FormulaNode) : FormulaNode × FormulaNode :=
  match nodes with
  | [] => ((1, []), (0, []))
  | nd :: _ =>
    if nd.1 == 0 then ((1, []), (0, []))
    else if nd.1 == 1 then ((0, []), (1, []))
    else if nd.1 == 2 then ((1, []), (0, []))
    else if (nd.1 - 3) % 2 == 0 then
      ((4 + 2 * ((nd.1 - 3) / 2), []), (3 + 2 * ((nd.1 - 3) / 2), []))
    else
      ((3 + 2 * ((nd.1 - 3) / 2), []), (4 + 2 * ((nd.1 - 3) / 2), []))

/-- Convert a formula tree `nodes` to NNF in one linear pass, placing `neg(i)` at index `2 * i`
and `pos(i)` at index `2 * i + 1`. -/
@[expose] def toNNF (nodes : List FormulaNode) : List FormulaNode :=
  let r0 := rootZeroLeaf nodes
  (List.range nodes.length).flatMap fun i =>
    let nd := nodes.getD i (0, [])
    let negNd : FormulaNode :=
      if nd.1 == 0 then (1, nd.2.map (2 * ·))
      else if nd.1 == 1 then (0, nd.2.map (2 * ·))
      else if nd.1 == 2 then
        if nd.2.isEmpty then (if i == 0 then (1, []) else r0.2)
        else (0, [2 * nd.2.headD 0 + 1])
      else if (nd.1 - 3) % 2 == 0 then (4 + 2 * ((nd.1 - 3) / 2), [])
      else (3 + 2 * ((nd.1 - 3) / 2), [])
    let posNd : FormulaNode :=
      if nd.1 == 0 then (0, nd.2.map (fun c => 2 * c + 1))
      else if nd.1 == 1 then (1, nd.2.map (fun c => 2 * c + 1))
      else if nd.1 == 2 then
        if nd.2.isEmpty then (if i == 0 then (0, []) else r0.1)
        else (0, [2 * nd.2.headD 0])
      else if (nd.1 - 3) % 2 == 0 then (3 + 2 * ((nd.1 - 3) / 2), [])
      else (4 + 2 * ((nd.1 - 3) / 2), [])
    [negNd, posNd]

private theorem flatMap_pair_length {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun a => [f a, g a]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

private theorem flatMap_pair_getElem {α β : Type*} (l : List α) (f g : α → β)
    {j : ℕ} (hj : j < (l.flatMap fun a => [f a, g a]).length) :
    (l.flatMap fun a => [f a, g a])[j] =
      if j % 2 = 0 then f (l[j / 2]'(by rw [flatMap_pair_length] at hj; omega))
      else g (l[j / 2]'(by rw [flatMap_pair_length] at hj; omega)) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    match j with
    | 0 => simp
    | 1 => simp
    | j' + 2 =>
      simp only [List.getElem_cons_succ]
      have hj' : j' < (t.flatMap fun a => [f a, g a]).length := by
        rw [flatMap_pair_length] at hj ⊢; simp at hj; omega
      rw [ih hj']
      have hm : (j' + 2) % 2 = j' % 2 := by omega
      have hd : (j' + 2) / 2 = j' / 2 + 1 := by omega
      simp only [hm, hd, List.getElem_cons_succ]

theorem toNNF_length (nodes : List FormulaNode) : (toNNF nodes).length = 2 * nodes.length := by
  unfold toNNF
  rw [flatMap_pair_length, List.length_range]

private theorem rootZeroLeaf_isNNF (nodes : List FormulaNode) :
    (rootZeroLeaf nodes).1.1 ≠ 2 ∧ (rootZeroLeaf nodes).2.1 ≠ 2 ∧
    (rootZeroLeaf nodes).1.2 = [] ∧ (rootZeroLeaf nodes).2.2 = [] := by
  cases nodes with
  | nil => simp [rootZeroLeaf]
  | cons nd rest =>
    dsimp only [rootZeroLeaf]
    split_ifs <;> (dsimp only; refine ⟨by omega, by omega, rfl, rfl⟩)

theorem toNNF_isNNF (nodes : List FormulaNode) : IsNNF (toNNF nodes) := by
  have ⟨h1, h2, _, _⟩ := rootZeroLeaf_isNNF nodes
  intro nd hnd
  unfold toNNF at hnd
  rw [List.mem_flatMap] at hnd
  obtain ⟨i, _, hmem⟩ := hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> (split_ifs <;> first | exact h1 | exact h2 | omega)

private theorem toNNF_getElem_even (nodes : List FormulaNode) {i : ℕ} (hi : i < nodes.length) :
    (toNNF nodes)[2 * i]'(by rw [toNNF_length]; omega) =
      let nd := nodes[i]
      if nd.1 == 0 then (1, nd.2.map (2 * ·))
      else if nd.1 == 1 then (0, nd.2.map (2 * ·))
      else if nd.1 == 2 then
        if nd.2.isEmpty then (if i == 0 then (1, []) else (rootZeroLeaf nodes).2)
        else (0, [2 * nd.2.headD 0 + 1])
      else if (nd.1 - 3) % 2 == 0 then (4 + 2 * ((nd.1 - 3) / 2), [])
      else (3 + 2 * ((nd.1 - 3) / 2), []) := by
  unfold toNNF
  rw [flatMap_pair_getElem]
  have hm : (2 * i) % 2 = 0 := by omega
  have hd : (2 * i) / 2 = i := by omega
  simp only [hm, ↓reduceIte, hd, List.getElem_range, List.getD_eq_getElem _ _ hi]

private theorem toNNF_getElem_odd (nodes : List FormulaNode) {i : ℕ} (hi : i < nodes.length) :
    (toNNF nodes)[2 * i + 1]'(by rw [toNNF_length]; omega) =
      let nd := nodes[i]
      if nd.1 == 0 then (0, nd.2.map (fun c => 2 * c + 1))
      else if nd.1 == 1 then (1, nd.2.map (fun c => 2 * c + 1))
      else if nd.1 == 2 then
        if nd.2.isEmpty then (if i == 0 then (0, []) else (rootZeroLeaf nodes).1)
        else (0, [2 * nd.2.headD 0])
      else if (nd.1 - 3) % 2 == 0 then (3 + 2 * ((nd.1 - 3) / 2), [])
      else (4 + 2 * ((nd.1 - 3) / 2), []) := by
  unfold toNNF
  rw [flatMap_pair_getElem]
  have hm : (2 * i + 1) % 2 ≠ 0 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  simp only [hm, ↓reduceIte, hd, List.getElem_range, List.getD_eq_getElem _ _ hi]

theorem toNNF_isFormulaTree {nodes : List FormulaNode} (ht : IsFormulaTree nodes) :
    IsFormulaTree (toNNF nodes) := by
  obtain ⟨hTopo, hFan, hNodup⟩ := ht
  have ⟨_, _, hr1, hr2⟩ := rootZeroLeaf_isNNF nodes
  have hChildOrigin : ∀ (j : ℕ) (hj : j < (toNNF nodes).length) (c : ℕ),
      c ∈ (toNNF nodes)[j].2 →
        let i := j / 2
        ∃ hi : i < nodes.length, c / 2 ∈ nodes[i].2 ∧
          ((j % 2 = 0 ∧ c % 2 = 0 ∧ (nodes[i].1 = 0 ∨ nodes[i].1 = 1)) ∨
           (j % 2 = 0 ∧ c % 2 = 1 ∧ nodes[i].1 = 2) ∨
           (j % 2 = 1 ∧ c % 2 = 1 ∧ (nodes[i].1 = 0 ∨ nodes[i].1 = 1)) ∨
           (j % 2 = 1 ∧ c % 2 = 0 ∧ nodes[i].1 = 2)) := by
    intro j hj c hc
    have hi : j / 2 < nodes.length := by rw [toNNF_length] at hj; omega
    rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
    · have hj_eq : j = 2 * (j / 2) := by omega
      have hget : (toNNF nodes)[j] =
          (toNNF nodes)[2 * (j / 2)]'(by rw [toNNF_length]; omega) := by congr 1
      have hc' : c ∈ ((toNNF nodes)[2 * (j / 2)]'(by rw [toNNF_length]; omega)).2 := by
        rwa [← hget]
      rw [toNNF_getElem_even nodes hi] at hc'
      dsimp only at hc'
      split_ifs at hc' with h0 h1 h2 hemp hi0 hpar
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
        exact ⟨hi, by simpa using hc₀, Or.inl ⟨hev, by omega, Or.inl (beq_iff_eq.1 h0)⟩⟩
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
        exact ⟨hi, by simpa using hc₀, Or.inl ⟨hev, by omega, Or.inr (beq_iff_eq.1 h1)⟩⟩
      · simp at hc'
      · rw [hr2] at hc'; simp at hc'
      · simp only [List.mem_singleton] at hc'
        subst hc'
        cases hcs : nodes[j / 2].2 with
        | nil => simp [hcs] at hemp
        | cons c₀ rest =>
          have hhd : (c₀ :: rest).headD 0 = c₀ := rfl
          refine ⟨hi, ?_, Or.inr (Or.inl ⟨hev, by omega, beq_iff_eq.1 h2⟩)⟩
          rw [hcs, hhd, show (2 * c₀ + 1) / 2 = c₀ by omega]; simp
      · simp at hc'
      · simp at hc'
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have hget : (toNNF nodes)[j] =
          (toNNF nodes)[2 * (j / 2) + 1]'(by rw [toNNF_length]; omega) := by congr 1
      have hc' : c ∈ ((toNNF nodes)[2 * (j / 2) + 1]'(by rw [toNNF_length]; omega)).2 := by
        rwa [← hget]
      rw [toNNF_getElem_odd nodes hi] at hc'
      dsimp only at hc'
      split_ifs at hc' with h0 h1 h2 hemp hi0 hpar
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
        exact ⟨hi, by rwa [show (2 * c₀ + 1) / 2 = c₀ by omega],
          Or.inr (Or.inr (Or.inl ⟨hodd, by omega, Or.inl (beq_iff_eq.1 h0)⟩))⟩
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
        exact ⟨hi, by rwa [show (2 * c₀ + 1) / 2 = c₀ by omega],
          Or.inr (Or.inr (Or.inl ⟨hodd, by omega, Or.inr (beq_iff_eq.1 h1)⟩))⟩
      · simp at hc'
      · rw [hr1] at hc'; simp at hc'
      · simp only [List.mem_singleton] at hc'
        subst hc'
        cases hcs : nodes[j / 2].2 with
        | nil => simp [hcs] at hemp
        | cons c₀ rest =>
          have hhd : (c₀ :: rest).headD 0 = c₀ := rfl
          refine ⟨hi, ?_, Or.inr (Or.inr (Or.inr ⟨hodd, by omega, beq_iff_eq.1 h2⟩))⟩
          rw [hcs, hhd]; simp
      · simp at hc'
      · simp at hc'
  refine ⟨?_, ?_, ?_⟩
  · intro j hj c hc
    obtain ⟨hi, hc0, _⟩ := hChildOrigin j hj c hc
    have hlt := hTopo (j / 2) hi (c / 2) hc0
    omega
  · intro c hc
    rw [fanOut_le_one_iff]
    intro j₁ j₂ h₁ h₂ hc₁ hc₂
    obtain ⟨hi₁, hm₁, hcase₁⟩ := hChildOrigin j₁ h₁ c hc₁
    obtain ⟨hi₂, hm₂, hcase₂⟩ := hChildOrigin j₂ h₂ c hc₂
    have hltc : c / 2 < nodes.length := by rw [toNNF_length] at hc; omega
    have hdiv : j₁ / 2 = j₂ / 2 :=
      (fanOut_le_one_iff nodes (c / 2)).1 (hFan (c / 2) hltc) (j₁ / 2) (j₂ / 2) hi₁ hi₂ hm₁ hm₂
    have htag : nodes[j₁ / 2].1 = nodes[j₂ / 2].1 := congrArg Prod.fst (by simp only [hdiv])
    rw [htag] at hcase₁
    have hmod : j₁ % 2 = j₂ % 2 := by
      rcases hcase₁ with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ <;>
      rcases hcase₂ with ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ <;> omega
    omega
  · intro j hj
    have hi : j / 2 < nodes.length := by rw [toNNF_length] at hj; omega
    rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
    · have hj_eq : j = 2 * (j / 2) := by omega
      have hget : (toNNF nodes)[j] =
          (toNNF nodes)[2 * (j / 2)]'(by rw [toNNF_length]; omega) := by congr 1
      rw [hget, toNNF_getElem_even nodes hi]
      dsimp only
      split_ifs
      · exact (hNodup (j / 2) hi).map (fun _ _ h => by omega)
      · exact (hNodup (j / 2) hi).map (fun _ _ h => by omega)
      · exact List.nodup_nil
      · rw [hr2]; exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_nil
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have hget : (toNNF nodes)[j] =
          (toNNF nodes)[2 * (j / 2) + 1]'(by rw [toNNF_length]; omega) := by congr 1
      rw [hget, toNNF_getElem_odd nodes hi]
      dsimp only
      split_ifs
      · exact (hNodup (j / 2) hi).map (fun _ _ h => by omega)
      · exact (hNodup (j / 2) hi).map (fun _ _ h => by omega)
      · exact List.nodup_nil
      · rw [hr1]; exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_nil

private theorem evalOneNode_lit_neg (α : ℕ → Bool) (v : ℕ) :
    evalOneNode α [] (3 + 2 * v, []) = !(α v) := by
  unfold evalOneNode
  have h0 : (3 + 2 * v == 0) = false := beq_false_of_ne (by omega)
  have h1 : (3 + 2 * v == 1) = false := beq_false_of_ne (by omega)
  have h2 : (3 + 2 * v == 2) = false := beq_false_of_ne (by omega)
  simp [h0, h1, h2]

private theorem evalOneNode_lit_pos (α : ℕ → Bool) (v : ℕ) :
    evalOneNode α [] (4 + 2 * v, []) = α v := by
  unfold evalOneNode
  have h0 : (4 + 2 * v == 0) = false := beq_false_of_ne (by omega)
  have h1 : (4 + 2 * v == 1) = false := beq_false_of_ne (by omega)
  have h2 : (4 + 2 * v == 2) = false := beq_false_of_ne (by omega)
  have hp : ((4 + 2 * v - 3) % 2 == 0) = false := beq_false_of_ne (by omega)
  have hd : (4 + 2 * v - 3) / 2 = v := by omega
  simp [h0, h1, h2, hp, hd]

private theorem rootZeroLeaf_eval {nodes : List FormulaNode} (ht : IsFormulaTree nodes)
    (hne : 0 < nodes.length) (α : ℕ → Bool) :
    evalOneNode α [] (rootZeroLeaf nodes).1 = !((evalFormulaNodes nodes α).getD 0 false) ∧
    evalOneNode α [] (rootZeroLeaf nodes).2 = (evalFormulaNodes nodes α).getD 0 false := by
  cases nodes with
  | nil => simp at hne
  | cons nd rest =>
    have hcs : nd.2 = [] := by
      cases h : nd.2 with
      | nil => rfl
      | cons c _ =>
        have hlt := ht.1 0 (by simp) c (by simp [h])
        omega
    have hv0 : (evalFormulaNodes (nd :: rest) α).getD 0 false = evalOneNode α [] nd := by
      have h := evalFormulaNodes_getD (nd :: rest) α (i := 0) (by simp)
      simpa [evalFormulaNodes_eq] using h
    rw [hv0]
    dsimp only [rootZeroLeaf]
    by_cases h0 : (nd.1 == 0) = true
    · simp only [h0, ↓reduceIte, evalOneNode, hcs]; simp
    · by_cases h1 : (nd.1 == 1) = true
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, evalOneNode, hcs]; simp
      · by_cases h2 : (nd.1 == 2) = true
        · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, evalOneNode, hcs]; simp
        · by_cases hpar : ((nd.1 - 3) % 2 == 0) = true
          · simp only [h0, h1, h2, hpar, Bool.false_eq_true, ↓reduceIte]
            rw [evalOneNode_lit_pos, evalOneNode_lit_neg]
            unfold evalOneNode
            simp [h0, h1, h2, hpar]
          · simp only [h0, h1, h2, hpar, Bool.false_eq_true, ↓reduceIte]
            rw [evalOneNode_lit_neg, evalOneNode_lit_pos]
            unfold evalOneNode
            simp [h0, h1, h2, hpar]

theorem evalFormulaNodes_toNNF {nodes : List FormulaNode} (ht : IsFormulaTree nodes)
    (α : ℕ → Bool) :
    ∀ i, i < nodes.length →
      (evalFormulaNodes (toNNF nodes) α).getD (2 * i) false =
        !((evalFormulaNodes nodes α).getD i false) ∧
      (evalFormulaNodes (toNNF nodes) α).getD (2 * i + 1) false =
        (evalFormulaNodes nodes α).getD i false := by
  have htNNF := toNNF_isFormulaTree ht
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have h2i : 2 * i < (toNNF nodes).length := by rw [toNNF_length]; omega
    have h2i1 : 2 * i + 1 < (toNNF nodes).length := by rw [toNNF_length]; omega
    have hev := evalFormulaNodes_getD_topo htNNF.1 α h2i
    have hodd := evalFormulaNodes_getD_topo htNNF.1 α h2i1
    have horig := evalFormulaNodes_getD_topo ht.1 α hi
    rw [toNNF_getElem_even nodes hi] at hev
    rw [toNNF_getElem_odd nodes hi] at hodd
    dsimp only at hev hodd
    have ⟨h0neg, h0pos⟩ := rootZeroLeaf_eval ht (by omega) α
    have ⟨hr1n, hr2n, hr1c, hr2c⟩ := rootZeroLeaf_isNNF nodes
    rw [horig]
    by_cases h0 : (nodes[i].1 == 0) = true
    · simp only [h0, ↓reduceIte] at hev hodd ⊢
      constructor
      · rw [hev]
        simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, List.any_map]
        rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.not_eq_true',
          List.all_eq_false, Function.comp_apply]
        refine exists_congr fun c => and_congr_right fun hc => ?_
        have hlt := ht.1 i hi c hc
        rw [(ih c hlt (by omega)).1, Bool.not_eq_true', Bool.eq_false_iff]
      · rw [hodd]
        simp only [beq_self_eq_true, ↓reduceIte, List.all_map]
        rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, Function.comp_apply]
        refine forall_congr' fun c => imp_congr_right fun hc => ?_
        have hlt := ht.1 i hi c hc
        rw [(ih c hlt (by omega)).2]
    · by_cases h1 : (nodes[i].1 == 1) = true
      · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hev hodd ⊢
        constructor
        · rw [hev]
          simp only [beq_self_eq_true, ↓reduceIte, List.all_map]
          rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, Bool.not_eq_true',
            List.any_eq_false, Function.comp_apply]
          refine forall_congr' fun c => imp_congr_right fun hc => ?_
          have hlt := ht.1 i hi c hc
          rw [(ih c hlt (by omega)).1, Bool.not_eq_true', Bool.eq_false_iff]
        · rw [hodd]
          simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, List.any_map]
          rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Function.comp_apply]
          refine exists_congr fun c => and_congr_right fun hc => ?_
          have hlt := ht.1 i hi c hc
          rw [(ih c hlt (by omega)).2]
      · by_cases h2 : (nodes[i].1 == 2) = true
        · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hev hodd ⊢
          cases hemp : nodes[i].2 with
          | nil =>
            rw [hemp] at hev hodd
            simp only [List.isEmpty_nil, ↓reduceIte] at hev hodd ⊢
            cases i with
            | zero =>
              simp only [beq_self_eq_true, ↓reduceIte] at hev hodd ⊢
              rw [hev, hodd]; simp
            | succ i' =>
              simp only [show ((i' + 1) == 0) = false from rfl, Bool.false_eq_true,
                ↓reduceIte] at hev hodd ⊢
              rw [hev, hodd]
              have hne1 : ((rootZeroLeaf nodes).1.1 == 2) = false := beq_false_of_ne hr1n
              have hne2 : ((rootZeroLeaf nodes).2.1 == 2) = false := beq_false_of_ne hr2n
              constructor
              · rw [Bool.not_not, ← h0pos]
                unfold evalOneNode; rw [hr2c]; simp only [hne2, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> rfl
              · rw [← h0neg]
                unfold evalOneNode; rw [hr1c]; simp only [hne1, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> rfl
          | cons c rest =>
            rw [hemp] at hev hodd
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons] at hev hodd ⊢
            have hc : c ∈ nodes[i].2 := by rw [hemp]; exact List.mem_cons_self
            have hlt := ht.1 i hi c hc
            rw [hev, hodd]
            simp only [beq_self_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true,
              Bool.not_not]
            exact ⟨(ih c hlt (by omega)).2, (ih c hlt (by omega)).1⟩
        · by_cases hpar : ((nodes[i].1 - 3) % 2 == 0) = true
          · simp only [h0, h1, h2, hpar, Bool.false_eq_true, ↓reduceIte] at hev hodd ⊢
            rw [hev, hodd]
            have h40 : (4 + 2 * ((nodes[i].1 - 3) / 2) == 0) = false := beq_false_of_ne (by omega)
            have h41 : (4 + 2 * ((nodes[i].1 - 3) / 2) == 1) = false := beq_false_of_ne (by omega)
            have h42 : (4 + 2 * ((nodes[i].1 - 3) / 2) == 2) = false := beq_false_of_ne (by omega)
            have h4p : ((4 + 2 * ((nodes[i].1 - 3) / 2) - 3) % 2 == 0) = false :=
              beq_false_of_ne (by omega)
            have h4d : (4 + 2 * ((nodes[i].1 - 3) / 2) - 3) / 2 = (nodes[i].1 - 3) / 2 := by omega
            have h30 : (3 + 2 * ((nodes[i].1 - 3) / 2) == 0) = false := beq_false_of_ne (by omega)
            have h31 : (3 + 2 * ((nodes[i].1 - 3) / 2) == 1) = false := beq_false_of_ne (by omega)
            have h32 : (3 + 2 * ((nodes[i].1 - 3) / 2) == 2) = false := beq_false_of_ne (by omega)
            simp [h40, h41, h42, h4p, h4d, h30, h31, h32]
          · simp only [h0, h1, h2, hpar, Bool.false_eq_true, ↓reduceIte] at hev hodd ⊢
            rw [hev, hodd]
            have h40 : (4 + 2 * ((nodes[i].1 - 3) / 2) == 0) = false := beq_false_of_ne (by omega)
            have h41 : (4 + 2 * ((nodes[i].1 - 3) / 2) == 1) = false := beq_false_of_ne (by omega)
            have h42 : (4 + 2 * ((nodes[i].1 - 3) / 2) == 2) = false := beq_false_of_ne (by omega)
            have h4p : ((4 + 2 * ((nodes[i].1 - 3) / 2) - 3) % 2 == 0) = false :=
              beq_false_of_ne (by omega)
            have h4d : (4 + 2 * ((nodes[i].1 - 3) / 2) - 3) / 2 = (nodes[i].1 - 3) / 2 := by omega
            have h30 : (3 + 2 * ((nodes[i].1 - 3) / 2) == 0) = false := beq_false_of_ne (by omega)
            have h31 : (3 + 2 * ((nodes[i].1 - 3) / 2) == 1) = false := beq_false_of_ne (by omega)
            have h32 : (3 + 2 * ((nodes[i].1 - 3) / 2) == 2) = false := beq_false_of_ne (by omega)
            simp [h40, h41, h42, h4p, h4d, h30, h31, h32]

theorem evalFormulaTree_toNNF {nodes : List FormulaNode} (ht : IsFormulaTree nodes)
    (α : ℕ → Bool) :
    evalFormulaTree (toNNF nodes) α = evalFormulaTree nodes α := by
  cases h : nodes with
  | nil => simp [evalFormulaTree_eq, toNNF]
  | cons nd rest =>
    rw [← h]
    have hpos : 0 < nodes.length := by rw [h]; simp
    have hne1 : (toNNF nodes).isEmpty = false := by
      cases hto : (toNNF nodes).isEmpty
      · rfl
      · exfalso; have := List.isEmpty_iff_length_eq_zero.1 hto; rw [toNNF_length] at this; omega
    have hne2 : nodes.isEmpty = false := by rw [h]; rfl
    simp only [evalFormulaTree_eq, hne1, hne2, Bool.false_eq_true, ↓reduceIte, toNNF_length]
    have hidx : 2 * nodes.length - 1 = 2 * (nodes.length - 1) + 1 := by omega
    rw [hidx]
    exact (evalFormulaNodes_toNNF ht α (nodes.length - 1) (by omega)).2

/-! ### Polynomial-time computability of Step 1 operations -/

theorem computableInPolyTime_allWithInput {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {list : γ → List α} {test : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool := by
  have hneg : ComputableInPolyTime (fun p : γ × α => !(test p.1 p.2))
      (encPair encIn encA) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp htest
  have hany : ComputableInPolyTime (fun x => (list x).any (fun a => !(test x a)))
      encIn encBool :=
    ComputableInPolyTime.anyWithInput (test := fun x a => !(test x a)) hlist hneg
  exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
    hany).of_enc_eq fun x => congrArg encBool <| by
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]; simp

theorem computableInPolyTime_evalOneNodeFalse :
    ComputableInPolyTime (fun p : List Bool × FormulaNode => evalOneNode (fun _ => false) p.1 p.2)
      (encPair (encList encBool) encFormulaNode) encBool := by
  unfold evalOneNode
  let encIn := encPair (encList encBool) encFormulaNode
  have hvals : ComputableInPolyTime (fun p : List Bool × FormulaNode => p.1)
      encIn (encList encBool) := ComputableInPolyTime.fst _ _
  have hnd : ComputableInPolyTime (fun p : List Bool × FormulaNode => p.2)
      encIn encFormulaNode := ComputableInPolyTime.snd _ _
  have h1 : ComputableInPolyTime (fun p : List Bool × FormulaNode => p.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hnd
  have h2 : ComputableInPolyTime (fun p : List Bool × FormulaNode => p.2.2)
      encIn (encList encNat) := (ComputableInPolyTime.snd _ _).comp hnd
  have hgetIdx : ComputableInPolyTime
      (fun x : (List Bool × FormulaNode) × ℕ => x.1.1.getD x.2 false)
      (encPair encIn encNat) encBool := by
    have hv : ComputableInPolyTime (fun x : (List Bool × FormulaNode) × ℕ => x.1.1)
        (encPair encIn encNat) (encList encBool) := hvals.comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun x : (List Bool × FormulaNode) × ℕ => x.2)
        (encPair encIn encNat) encNat := ComputableInPolyTime.snd _ _
    have hlenU : ComputableInPolyTime (fun x : (List Bool × FormulaNode) × ℕ => x.1.1.length)
        (encPair encIn encNat) encUnary := (ComputableInPolyTime.length_list encBool).comp hv
    have hlt := ComputableInPolyTime.binary_lt' hi (ComputableInPolyTime.unary_to_binary.comp hlenU)
    have hmin := ComputableInPolyTime.binary_min_unary' hlenU hi
    have hget := ComputableInPolyTime.listGetDWithInput (fallback := false) hv hmin
    exact (ComputableInPolyTime.ite' hlt hget
      (ComputableInPolyTime.const (encOut := encBool) false)).of_enc_eq fun x =>
        congrArg encBool <| by
          by_cases h : x.2 < x.1.1.length
          · simp [h, Nat.min_eq_right h.le]
          · simp [h]
  have hall : ComputableInPolyTime
      (fun p : List Bool × FormulaNode => p.2.2.all fun i => p.1.getD i false) encIn encBool :=
    computableInPolyTime_allWithInput h2 hgetIdx
  have hany : ComputableInPolyTime
      (fun p : List Bool × FormulaNode => p.2.2.any fun i => p.1.getD i false) encIn encBool :=
    ComputableInPolyTime.anyWithInput h2 hgetIdx
  have hnot : ComputableInPolyTime
      (fun p : List Bool × FormulaNode => !(p.1.getD (p.2.2.headD 0) false)) encIn encBool := by
    have hhd : ComputableInPolyTime (fun p : List Bool × FormulaNode => p.2.2.headD 0)
        encIn encNat :=
      (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp h2
    have hlenU : ComputableInPolyTime (fun p : List Bool × FormulaNode => p.1.length)
        encIn encUnary := (ComputableInPolyTime.length_list encBool).comp hvals
    have hlt := ComputableInPolyTime.binary_lt' hhd
      (ComputableInPolyTime.unary_to_binary.comp hlenU)
    have hmin := ComputableInPolyTime.binary_min_unary' hlenU hhd
    have hget := ComputableInPolyTime.listGetDWithInput (fallback := false) hvals hmin
    have hval : ComputableInPolyTime
        (fun p : List Bool × FormulaNode => p.1.getD (p.2.2.headD 0) false) encIn encBool :=
      (ComputableInPolyTime.ite' hlt hget
        (ComputableInPolyTime.const (encOut := encBool) false)).of_enc_eq fun x =>
          congrArg encBool <| by
            dsimp only [Function.comp_apply]
            by_cases h : x.2.2.headD 0 < x.1.length
            · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_right h.le]
            · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    exact (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp hval
  have heq0 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 0)
  have heq1 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 1)
  have heq2 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 2)
  have hpar : ComputableInPolyTime (fun p : List Bool × FormulaNode => (p.2.1 - 3) % 2 == 0)
      encIn encBool := by
    have hsub := ComputableInPolyTime.binary_sub' h1
      (ComputableInPolyTime.const (encOut := encNat) 3)
    have hand := ComputableInPolyTime.binary_and' hsub
      (ComputableInPolyTime.const (encOut := encNat) 1)
    exact (poly_binary_beq hand (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq
      fun p => congrArg encBool <| by rw [Nat.and_one_is_mod]
  exact ComputableInPolyTime.ite' heq0 hall
    (ComputableInPolyTime.ite' heq1 hany
      (ComputableInPolyTime.ite' heq2 hnot
        (ComputableInPolyTime.ite' hpar
          (ComputableInPolyTime.const (encOut := encBool) true)
          (ComputableInPolyTime.const (encOut := encBool) false))))

theorem computableInPolyTime_evalFormulaTreeFalse :
    ComputableInPolyTime (fun nodes : List FormulaNode => evalFormulaTree nodes (fun _ => false))
      (encList encFormulaNode) encBool := by
  have hstep : ComputableInPolyTime
      (fun p : List Bool × FormulaNode => p.1 ++ [evalOneNode (fun _ => false) p.1 p.2])
      (encPair (encList encBool) encFormulaNode) (encList encBool) :=
    (ComputableInPolyTime.fst _ _).listAppend'
      (ComputableInPolyTime.cons' computableInPolyTime_evalOneNodeFalse
        (ComputableInPolyTime.const (encOut := encList encBool) []))
  obtain ⟨dS, eS, hstepD⟩ := hstep.exists_degree
  obtain ⟨dI, eI, hidD⟩ :=
    (ComputableInPolyTime.id' (encIn := encList encFormulaNode)).exists_degree
  have hlen_enc : ∀ l : List Bool, (encList encBool l).length ≤ 6 * l.length + 2 := by
    intro l
    induction l with
    | nil => decide
    | cons b t ih =>
      have hstep_len : (encList encBool (b :: t)).length =
          (encList encBool [b]).length + (encList encBool t).length := by
        change (List.flatMap (frame ∘ encBool) (b :: t)).length =
          (List.flatMap (frame ∘ encBool) [b]).length +
          (List.flatMap (frame ∘ encBool) t).length
        simp; omega
      have hb : (encList encBool [b]).length ≤ 6 := by cases b <;> decide
      simp only [List.length_cons]
      omega
  have hfold := ComputableInDegree.foldl'
    (encIn := encList encFormulaNode) (encA := encFormulaNode) (encB := encList encBool)
    (encL := encList encFormulaNode)
    (step := fun vals nd => vals ++ [evalOneNode (fun _ => false) vals nd])
    hidD
    (ComputableInDegree.const (encIn := encList encFormulaNode) (encMid := encList encBool) [])
    hstepD
    (B := fun nodes => 6 * (encList encFormulaNode nodes).length + 2)
    (b := 1)
    ⟨8, fun nodes => by dsimp only; simp only [pow_one]; omega⟩
    (fun nodes i _ => by
      have h1 := hlen_enc ((nodes.take i).foldl
        (fun vals nd => vals ++ [evalOneNode (fun _ => false) vals nd]) [])
      have h2 := foldl_evalOneNode_length (nodes.take i) (fun _ => false) []
      have h3 : (nodes.take i).length ≤ nodes.length := by simp
      have h4 : nodes.length ≤ (encList encFormulaNode nodes).length :=
        @SizedListEncoding.length_le _ encFormulaNode (encList encFormulaNode) _ nodes
      simp only [List.length_nil, Nat.zero_add] at h2
      omega)
  have heval : ComputableInPolyTime
      (fun nodes : List FormulaNode => evalFormulaNodes nodes (fun _ => false))
      (encList encFormulaNode) (encList encBool) := hfold.computableInPolyTime
  have hemp := ComputableInPolyTime.listIsEmpty' encFormulaNode
  have hlen := (ComputableInPolyTime.length_list encFormulaNode).comp .id'
  have hidx := ComputableInPolyTime.unary_sub' hlen
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hget := ComputableInPolyTime.listGetDWithInput (fallback := false) heval hidx
  exact ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const (encOut := encBool) true) hget

theorem computableInPolyTime_checkFormulaTree :
    ComputableInPolyTime checkFormulaTree (encList encFormulaNode) encBool := by
  unfold checkFormulaTree
  have hr : ComputableInPolyTime (fun nodes : List FormulaNode => List.range nodes.length)
      (encList encFormulaNode) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encFormulaNode)
  have hcTopo : ComputableInPolyTime
      (fun nodes : List FormulaNode =>
        (List.range nodes.length).all fun i =>
          (nodes.getD i (0, [])).2.all fun c => decide (c < i))
      (encList encFormulaNode) encBool := by
    refine computableInPolyTime_allWithInput hr ?_
    have hcs : ComputableInPolyTime
        (fun p : List FormulaNode × ℕ => (p.1.getD p.2 (0, [])).2)
        (encPair (encList encFormulaNode) encUnary) (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
          (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    refine computableInPolyTime_allWithInput hcs ?_
    exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hcFan : ComputableInPolyTime
      (fun nodes : List FormulaNode =>
        (List.range nodes.length).all fun c =>
          decide ((nodes.filter fun nd => nd.2.any (· == c)).length ≤ 1))
      (encList encFormulaNode) encBool := by
    refine computableInPolyTime_allWithInput hr ?_
    have hfilt : ComputableInPolyTime
        (fun p : List FormulaNode × ℕ => p.1.filter fun nd => nd.2.any (· == p.2))
        (encPair (encList encFormulaNode) encUnary) (encList encFormulaNode) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ _) ?_
      have hcs : ComputableInPolyTime
          (fun x : (List FormulaNode × ℕ) × FormulaNode => x.2.2)
          (encPair (encPair (encList encFormulaNode) encUnary) encFormulaNode) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      refine ComputableInPolyTime.anyWithInput hcs ?_
      exact poly_binary_beq (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    have hlen := (ComputableInPolyTime.length_list encFormulaNode).comp hfilt
    exact poly_binary_le (ComputableInPolyTime.unary_to_binary.comp hlen)
      (ComputableInPolyTime.const (encOut := encNat) 1)
  have hcNodup : ComputableInPolyTime
      (fun nodes : List FormulaNode =>
        nodes.all fun nd => nd.2.all fun x => decide ((nd.2.filter (· == x)).length ≤ 1))
      (encList encFormulaNode) encBool := by
    refine computableInPolyTime_allWithInput .id' ?_
    have hcs : ComputableInPolyTime (fun p : List FormulaNode × FormulaNode => p.2.2)
        (encPair (encList encFormulaNode) encFormulaNode) (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    refine computableInPolyTime_allWithInput hcs ?_
    have hfilt : ComputableInPolyTime
        (fun q : (List FormulaNode × FormulaNode) × ℕ => q.1.2.2.filter (· == q.2))
        (encPair (encPair (encList encFormulaNode) encFormulaNode) encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hcs.comp (ComputableInPolyTime.fst _ _)) ?_
      exact poly_binary_beq (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hlen := (ComputableInPolyTime.length_list encNat).comp hfilt
    exact poly_binary_le (ComputableInPolyTime.unary_to_binary.comp hlen)
      (ComputableInPolyTime.const (encOut := encNat) 1)
  have hAnd : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  exact hAnd.comp ((hAnd.comp (hcTopo.prod hcFan)).prod hcNodup)

theorem computableInPolyTime_toNNF :
    ComputableInPolyTime toNNF (encList encFormulaNode) (encList encFormulaNode) := by
  have hr0 : ComputableInPolyTime rootZeroLeaf (encList encFormulaNode)
      (encPair encFormulaNode encFormulaNode) := by
    unfold rootZeroLeaf
    have hemp := ComputableInPolyTime.listIsEmpty' encFormulaNode
    have hhd := ComputableInPolyTime.headD (encA := encFormulaNode)
      (encL := encList encFormulaNode) (0, [])
    have h1 : ComputableInPolyTime (fun nodes : List FormulaNode => (nodes.headD (0, [])).1)
        (encList encFormulaNode) encNat := (ComputableInPolyTime.fst _ _).comp hhd
    have hsub := ComputableInPolyTime.binary_sub' h1
      (ComputableInPolyTime.const (encOut := encNat) 3)
    have hv := ComputableInPolyTime.binary_div' hsub
      (ComputableInPolyTime.const (encOut := encNat) 2)
    have hpar := (poly_binary_beq
      (ComputableInPolyTime.binary_and' hsub (ComputableInPolyTime.const (encOut := encNat) 1))
      (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun _ => congrArg encBool <| by
        rw [Nat.and_one_is_mod]
    have h2v := poly_binary_mul (ComputableInPolyTime.const (encOut := encNat) 2) hv
    have hneg := (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.const (encOut := encNat) 3) h2v).prod
      (ComputableInPolyTime.const (encOut := encList encNat) [])
    have hpos := (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.const (encOut := encNat) 4) h2v).prod
      (ComputableInPolyTime.const (encOut := encList encNat) [])
    have heq0 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 0)
    have heq1 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 1)
    have heq2 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 2)
    exact (ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.const (encOut := encPair encFormulaNode encFormulaNode)
        ((1, []), (0, [])))
      (ComputableInPolyTime.ite' heq0 (ComputableInPolyTime.const ((1, []), (0, [])))
        (ComputableInPolyTime.ite' heq1 (ComputableInPolyTime.const ((0, []), (1, [])))
          (ComputableInPolyTime.ite' heq2 (ComputableInPolyTime.const ((1, []), (0, [])))
            (ComputableInPolyTime.ite' hpar (hpos.prod hneg) (hneg.prod hpos)))))).of_enc_eq
      fun nodes => congrArg (encPair encFormulaNode encFormulaNode) <| by
        cases nodes <;> rfl
  unfold toNNF
  have hr : ComputableInPolyTime (fun nodes : List FormulaNode => List.range nodes.length)
      (encList encFormulaNode) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encFormulaNode)
  refine ComputableInPolyTime.flatMapWithInput hr ?_
  let encIn := encPair (encList encFormulaNode) encUnary
  have hnd : ComputableInPolyTime (fun p : List FormulaNode × ℕ => p.1.getD p.2 (0, []))
      encIn encFormulaNode :=
    ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have h1 : ComputableInPolyTime (fun p : List FormulaNode × ℕ => (p.1.getD p.2 (0, [])).1)
      encIn encNat := (ComputableInPolyTime.fst _ _).comp hnd
  have h2 : ComputableInPolyTime (fun p : List FormulaNode × ℕ => (p.1.getD p.2 (0, [])).2)
      encIn (encList encNat) := (ComputableInPolyTime.snd _ _).comp hnd
  have hr0' : ComputableInPolyTime (fun p : List FormulaNode × ℕ => rootZeroLeaf p.1)
      encIn (encPair encFormulaNode encFormulaNode) :=
    hr0.comp (ComputableInPolyTime.fst _ _)
  have heq0 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 0)
  have heq1 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 1)
  have heq2 := poly_binary_beq h1 (ComputableInPolyTime.const (encOut := encNat) 2)
  have hi0 : ComputableInPolyTime (fun p : List FormulaNode × ℕ => p.2 == 0) encIn encBool :=
    ComputableInPolyTime.unary_beq' (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hemp := (ComputableInPolyTime.listIsEmpty' encNat).comp h2
  have hhd := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp h2
  have hsub := ComputableInPolyTime.binary_sub' h1 (ComputableInPolyTime.const (encOut := encNat) 3)
  have hv := ComputableInPolyTime.binary_div' hsub (ComputableInPolyTime.const (encOut := encNat) 2)
  have hpar := (poly_binary_beq
    (ComputableInPolyTime.binary_and' hsub (ComputableInPolyTime.const (encOut := encNat) 1))
    (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun _ => congrArg encBool <| by
      rw [Nat.and_one_is_mod]
  have h2v := poly_binary_mul (ComputableInPolyTime.const (encOut := encNat) 2) hv
  have hnegLit := (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.const (encOut := encNat) 3) h2v).prod
    (ComputableInPolyTime.const (encOut := encList encNat) [])
  have hposLit := (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.const (encOut := encNat) 4) h2v).prod
    (ComputableInPolyTime.const (encOut := encList encNat) [])
  have hmapEven : ComputableInPolyTime
      (fun p : List FormulaNode × ℕ => (p.1.getD p.2 (0, [])).2.map (2 * ·))
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput h2
      (poly_binary_mul (ComputableInPolyTime.const (encOut := encNat) 2)
        (ComputableInPolyTime.snd _ _))
  have hmapOdd : ComputableInPolyTime
      (fun p : List FormulaNode × ℕ => (p.1.getD p.2 (0, [])).2.map fun c => 2 * c + 1)
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput h2
      (ComputableInPolyTime.binary_add'
        (poly_binary_mul (ComputableInPolyTime.const (encOut := encNat) 2)
          (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const (encOut := encNat) 1))
  have hhd2 := poly_binary_mul (ComputableInPolyTime.const (encOut := encNat) 2) hhd
  have hnegNd : ComputableInPolyTime
      (fun p : List FormulaNode × ℕ =>
        let nd := p.1.getD p.2 (0, [])
        if nd.1 == 0 then (1, nd.2.map (2 * ·))
        else if nd.1 == 1 then (0, nd.2.map (2 * ·))
        else if nd.1 == 2 then
          if nd.2.isEmpty then (if p.2 == 0 then (1, []) else (rootZeroLeaf p.1).2)
          else (0, [2 * nd.2.headD 0 + 1])
        else if (nd.1 - 3) % 2 == 0 then (4 + 2 * ((nd.1 - 3) / 2), [])
        else (3 + 2 * ((nd.1 - 3) / 2), []))
      encIn encFormulaNode :=
    ComputableInPolyTime.ite' heq0
      ((ComputableInPolyTime.const (encOut := encNat) 1).prod hmapEven)
      (ComputableInPolyTime.ite' heq1
        ((ComputableInPolyTime.const (encOut := encNat) 0).prod hmapEven)
        (ComputableInPolyTime.ite' heq2
          (ComputableInPolyTime.ite' hemp
            (ComputableInPolyTime.ite' hi0
              (ComputableInPolyTime.const (encOut := encFormulaNode) (1, []))
              ((ComputableInPolyTime.snd _ _).comp hr0'))
            ((ComputableInPolyTime.const (encOut := encNat) 0).prod
              (ComputableInPolyTime.cons'
                (ComputableInPolyTime.binary_add' hhd2
                  (ComputableInPolyTime.const (encOut := encNat) 1))
                (ComputableInPolyTime.const (encOut := encList encNat) []))))
          (ComputableInPolyTime.ite' hpar hposLit hnegLit)))
  have hposNd : ComputableInPolyTime
      (fun p : List FormulaNode × ℕ =>
        let nd := p.1.getD p.2 (0, [])
        if nd.1 == 0 then (0, nd.2.map (fun c => 2 * c + 1))
        else if nd.1 == 1 then (1, nd.2.map (fun c => 2 * c + 1))
        else if nd.1 == 2 then
          if nd.2.isEmpty then (if p.2 == 0 then (0, []) else (rootZeroLeaf p.1).1)
          else (0, [2 * nd.2.headD 0])
        else if (nd.1 - 3) % 2 == 0 then (3 + 2 * ((nd.1 - 3) / 2), [])
        else (4 + 2 * ((nd.1 - 3) / 2), []))
      encIn encFormulaNode :=
    ComputableInPolyTime.ite' heq0
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod hmapOdd)
      (ComputableInPolyTime.ite' heq1
        ((ComputableInPolyTime.const (encOut := encNat) 1).prod hmapOdd)
        (ComputableInPolyTime.ite' heq2
          (ComputableInPolyTime.ite' hemp
            (ComputableInPolyTime.ite' hi0
              (ComputableInPolyTime.const (encOut := encFormulaNode) (0, []))
              ((ComputableInPolyTime.fst _ _).comp hr0'))
            ((ComputableInPolyTime.const (encOut := encNat) 0).prod
              (ComputableInPolyTime.cons' hhd2
                (ComputableInPolyTime.const (encOut := encList encNat) []))))
          (ComputableInPolyTime.ite' hpar hnegLit hposLit)))
  exact ComputableInPolyTime.cons' hnegNd
    (ComputableInPolyTime.cons' hposNd
      (ComputableInPolyTime.const (encOut := encList encFormulaNode) []))

end

end Papers.arxiv_2208_12543
