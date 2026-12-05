module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.CubicHamPath.Regularity
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Forward Soundness of the Cubic Hamiltonian Path Reduction

This module proves that every exact-one satisfying assignment of a nonempty well-formed
`PositiveOneInExactThreeSAT` formula `φ` induces a Hamiltonian path in the 3-regular graph
`validCubicGraph φ`.

## Main results

- `validCubicGraph_mem_CubicHamPath_of_oneSatisfiable`: if `φ` is nonempty, well-formed, and
  `φ.OneSatisfiable`, then `validCubicGraph φ ∈ CubicHamPath`.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Complexity Cslib.Logic.PL

/-! ### List chain concatenation helpers -/

private theorem isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R) (hne1 : l1 ≠ []) (hne2 : l2 ≠ [])
    (hbridge : R (l1.getLast hne1) (l2.head hne2)) :
    (l1 ++ l2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_eq_some_getLast hne1] at hx
  rw [List.head?_eq_some_head hne2] at hy
  obtain rfl := Option.some.inj hx
  obtain rfl := Option.some.inj hy
  exact hbridge

private theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List α} (h : l.IsChain R) :
    l.reverse.IsChain R := by
  rw [List.isChain_reverse]
  exact h.imp fun _ _ hab ↦ hsym _ _ hab

private theorem flatMap_range_ne_nil {α : Type*} {n : ℕ} (hn : 0 < n) (f : ℕ → List α)
    (hne : ∀ i < n, f i ≠ []) :
    ((List.range n).flatMap f) ≠ [] := by
  intro h
  have h0 : 0 ∈ List.range n := List.mem_range.2 hn
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (f 0) (hne 0 hn)
  have : a ∈ (List.range n).flatMap f := List.mem_flatMap.2 ⟨0, h0, ha⟩
  rw [h] at this
  exact List.not_mem_nil this

private theorem flatMap_range_head_last_chain {α : Type*} {R : α → α → Prop}
    (f : ℕ → List α) :
    ∀ n (hn : 0 < n) (hne : ∀ i < n, f i ≠ []),
      (∀ i < n, (f i).IsChain R) →
      (∀ i (hi : i + 1 < n),
        R ((f i).getLast (hne i (by omega))) ((f (i + 1)).head (hne (i + 1) hi))) →
      ((List.range n).flatMap f).head (flatMap_range_ne_nil hn f hne) =
        (f 0).head (hne 0 hn) ∧
      ((List.range n).flatMap f).getLast (flatMap_range_ne_nil hn f hne) =
        (f (n - 1)).getLast (hne (n - 1) (by omega)) ∧
      ((List.range n).flatMap f).IsChain R := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ hne hch hbr
    cases k with
    | zero =>
      have h1 : (List.range 1).flatMap f = f 0 := by simp
      refine ⟨?_, ?_, ?_⟩
      · simp only [Nat.zero_add, h1]
      · simp only [Nat.zero_add, Nat.sub_self, h1]
      · simp only [Nat.zero_add, h1]; exact hch 0 (by omega)
    | succ m =>
      have hkpos : 0 < m + 1 := by omega
      have hne_prev : ∀ i < m + 1, f i ≠ [] := fun i hi ↦ hne i (by omega)
      have hch_prev : ∀ i < m + 1, (f i).IsChain R := fun i hi ↦ hch i (by omega)
      have hbr_prev : ∀ i (hi : i + 1 < m + 1),
          R ((f i).getLast (hne_prev i (by omega))) ((f (i + 1)).head (hne_prev (i + 1) hi)) :=
        fun i hi ↦ hbr i (by omega)
      obtain ⟨hh, hl, hc⟩ := ih hkpos hne_prev hch_prev hbr_prev
      have hsplit : (List.range (m + 2)).flatMap f =
          (List.range (m + 1)).flatMap f ++ f (m + 1) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      have hpne := flatMap_range_ne_nil hkpos f hne_prev
      have hfne := hne (m + 1) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [hsplit]
        rw [List.head_append_of_ne_nil hpne]
        exact hh
      · simp only [hsplit, Nat.add_sub_cancel]
        exact List.getLast_append_of_ne_nil _ hfne
      · rw [hsplit]
        refine isChain_append_of_adj hc (hch (m + 1) (by omega)) hpne hfne ?_
        rw [hl]
        simpa using hbr m (by omega)

/-! ### Explicit XOR, cap, pearl, and clause traversals -/

private def xorSide1Local : List ℕ :=
  [0, 6, 8, 9, 7, 1, 2, 10, 12, 13, 11, 3, 4, 14, 16, 17, 15, 5]

private def xorSide2Local : List ℕ :=
  [4, 14, 16, 17, 15, 5, 2, 10, 12, 13, 11, 3, 0, 6, 8, 9, 7, 1]

private def xorSide1 (xid : ℕ) : List ℕ := xorSide1Local.map (vXOR xid)
private def xorSide2 (xid : ℕ) : List ℕ := xorSide2Local.map (vXOR xid)

private theorem xorSide1_props (xid : ℕ) :
    (xorSide1 xid).Nodup ∧ (xorSide1 xid) ≠ [] ∧
    (xorSide1 xid).head (by simp [xorSide1, xorSide1Local]) = vXOR xid 0 ∧
    (xorSide1 xid).getLast (by simp [xorSide1, xorSide1Local]) = vXOR xid 5 ∧
    (∀ u, u ∈ xorSide1 xid ↔ ∃ loc < 18, u = vXOR xid loc) := by
  refine ⟨?_, by simp [xorSide1, xorSide1Local], rfl, rfl, ?_⟩
  · have hnd : xorSide1Local.Nodup := by decide
    have hlt : ∀ a ∈ xorSide1Local, a < 18 := by decide
    exact hnd.map_on fun a ha b hb h ↦ (vXOR_inj (hlt a ha) (hlt b hb) h).2
  · intro u
    simp only [xorSide1, List.mem_map]
    constructor
    · rintro ⟨loc, hloc, rfl⟩
      have hlt : ∀ a ∈ xorSide1Local, a < 18 := by decide
      exact ⟨loc, hlt loc hloc, rfl⟩
    · rintro ⟨loc, hloc, rfl⟩
      have hcov : ∀ a ∈ List.range 18, a ∈ xorSide1Local := by decide
      exact ⟨loc, hcov loc (List.mem_range.2 hloc), rfl⟩

private theorem xorSide2_props (xid : ℕ) :
    (xorSide2 xid).Nodup ∧ (xorSide2 xid) ≠ [] ∧
    (xorSide2 xid).head (by simp [xorSide2, xorSide2Local]) = vXOR xid 4 ∧
    (xorSide2 xid).getLast (by simp [xorSide2, xorSide2Local]) = vXOR xid 1 ∧
    (∀ u, u ∈ xorSide2 xid ↔ ∃ loc < 18, u = vXOR xid loc) := by
  refine ⟨?_, by simp [xorSide2, xorSide2Local], rfl, rfl, ?_⟩
  · have hnd : xorSide2Local.Nodup := by decide
    have hlt : ∀ a ∈ xorSide2Local, a < 18 := by decide
    exact hnd.map_on fun a ha b hb h ↦ (vXOR_inj (hlt a ha) (hlt b hb) h).2
  · intro u
    simp only [xorSide2, List.mem_map]
    constructor
    · rintro ⟨loc, hloc, rfl⟩
      have hlt : ∀ a ∈ xorSide2Local, a < 18 := by decide
      exact ⟨loc, hlt loc hloc, rfl⟩
    · rintro ⟨loc, hloc, rfl⟩
      have hcov : ∀ a ∈ List.range 18, a ∈ xorSide2Local := by decide
      exact ⟨loc, hcov loc (List.mem_range.2 hloc), rfl⟩

private theorem xorSide1_isChain_of_int {R : ℕ → ℕ → Prop} {xid : ℕ}
    (hint : ∀ a < 18, ∀ b ∈ xorIntNeighbors a, R (vXOR xid a) (vXOR xid b)) :
    (xorSide1 xid).IsChain R := by
  have hloc : xorSide1Local.IsChain fun a b ↦ a < 18 ∧ b ∈ xorIntNeighbors a := by decide
  rw [xorSide1, List.isChain_map]
  exact hloc.imp fun a b ⟨ha, hb⟩ ↦ hint a ha b hb

private theorem xorSide2_isChain_of_int {R : ℕ → ℕ → Prop} {xid : ℕ}
    (hint : ∀ a < 18, ∀ b ∈ xorIntNeighbors a, R (vXOR xid a) (vXOR xid b)) :
    (xorSide2 xid).IsChain R := by
  have hloc : xorSide2Local.IsChain fun a b ↦ a < 18 ∧ b ∈ xorIntNeighbors a := by decide
  rw [xorSide2, List.isChain_map]
  exact hloc.imp fun a b ⟨ha, hb⟩ ↦ hint a ha b hb

private def capSPath : List ℕ := [vCapS 1, vCapS 2, vCapS 3, vCapS 0, vS]
private def capTPath : List ℕ := [vT, vCapT 0, vCapT 3, vCapT 2, vCapT 1]

private def pearlPath (φ : CNF ℕ) (τ : ℕ → Bool) (p : ℕ) : List ℕ :=
  let q := (pearlList φ).getD p ((0, 0), (false, false))
  let ci := q.1.1
  let si := q.1.2
  if τ (occVar φ ci si) then
    if q.2.1 then
      [vJO p] ++ xorSide1 (consXorId (p - 1)) ++ xorSide1 (clauseXorId ci si) ++ [vJI p]
    else
      [vJO p] ++ xorSide1 (clauseXorId ci si) ++ [vJI p]
  else
    if q.2.2 then
      [vJO p] ++ xorSide2 (consXorId p) ++ [vJI p]
    else
      [vJO p, vJI p]

private def clausePath (φ : CNF ℕ) (τ : ℕ → Bool) (ci : ℕ) : List ℕ :=
  if τ (occVar φ ci 0) then
    [vCL ci 0, vCL ci 1, vCL ci 2] ++ xorSide2 (clauseXorId ci 1) ++ [vCL ci 4] ++
      (xorSide2 (clauseXorId ci 2)).reverse ++ [vCL ci 3, vCL ci 5]
  else if τ (occVar φ ci 1) then
    [vCL ci 0] ++ xorSide2 (clauseXorId ci 0) ++ [vCL ci 4] ++
      (xorSide2 (clauseXorId ci 2)).reverse ++ [vCL ci 3, vCL ci 1, vCL ci 2, vCL ci 5]
  else
    [vCL ci 0] ++ xorSide2 (clauseXorId ci 0) ++ [vCL ci 4] ++
      (xorSide2 (clauseXorId ci 1)).reverse ++ [vCL ci 2, vCL ci 1, vCL ci 3, vCL ci 5]

private theorem clause_evalOne_three {φ : CNF ℕ} (hWF : WellFormedPos3 φ) {τ : ℕ → Bool}
    (hτ : φ.evalOne τ = true) {ci : ℕ} (hci : ci < φ.length) :
    (τ (occVar φ ci 0) = true ∧ τ (occVar φ ci 1) = false ∧ τ (occVar φ ci 2) = false) ∨
    (τ (occVar φ ci 0) = false ∧ τ (occVar φ ci 1) = true ∧ τ (occVar φ ci 2) = false) ∨
    (τ (occVar φ ci 0) = false ∧ τ (occVar φ ci 1) = false ∧ τ (occVar φ ci 2) = true) := by
  have hcl : φ[ci].evalOne τ = true :=
    (CNF.evalOne_eq_true_iff τ φ).1 hτ φ[ci] (List.getElem_mem hci)
  have hcnt : φ[ci].countP (Literal.eval τ) = 1 := (Clause.evalOne_eq_true_iff τ φ[ci]).1 hcl
  have hlen : φ[ci].length = 3 := hWF.clause_length hci
  rcases hlist : φ[ci] with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · have hv : ∀ si (hsi : si < 3), occVar φ ci si = (φ[ci][si]'(by rw [hlen]; exact hsi)).1 :=
      fun si hsi ↦ occVar_eq_getElem hWF hci hsi
    have hp0 : l0.2 = true := by simpa [hlist] using hWF.lit_pos hci (si := 0) (by omega)
    have hp1 : l1.2 = true := by simpa [hlist] using hWF.lit_pos hci (si := 1) (by omega)
    have hp2 : l2.2 = true := by simpa [hlist] using hWF.lit_pos hci (si := 2) (by omega)
    have h0 : occVar φ ci 0 = l0.1 := by simpa [hlist] using hv 0 (by omega)
    have h1 : occVar φ ci 1 = l1.1 := by simpa [hlist] using hv 1 (by omega)
    have h2 : occVar φ ci 2 = l2.1 := by simpa [hlist] using hv 2 (by omega)
    rw [h0, h1, h2]
    rw [hlist] at hcnt
    simp only [List.countP_cons, List.countP_nil, Literal.eval, hp0, hp1, hp2,
      beq_true] at hcnt
    cases hb0 : τ l0.1 <;> cases hb1 : τ l1.1 <;> cases hb2 : τ l2.1 <;>
      simp [hb0, hb1, hb2] at hcnt ⊢
  · simp [hlist] at hlen

private theorem pearlPath_specs {φ : CNF ℕ} (hWF : WellFormedPos3 φ) (τ : ℕ → Bool)
    {p : ℕ} (hp : p < (pearlList φ).length) :
    ∃ hne : pearlPath φ τ p ≠ [],
      (pearlPath φ τ p).head hne = vJO p ∧
      (pearlPath φ τ p).getLast hne = vJI p ∧
      (pearlPath φ τ p).Nodup ∧
      (pearlPath φ τ p).IsChain (validCubicGraph φ).toSimpleGraph.Adj ∧
      (∀ u, u ∈ pearlPath φ τ p ↔
        u = vJO p ∨ u = vJI p ∨
        (τ (occVar φ ((pearlList φ)[p]'hp).1.1 ((pearlList φ)[p]'hp).1.2) = true ∧
          ((∃ loc < 18,
              u = vXOR (clauseXorId ((pearlList φ)[p]'hp).1.1 ((pearlList φ)[p]'hp).1.2) loc) ∨
           (((pearlList φ)[p]'hp).2.1 = true ∧
              ∃ loc < 18, u = vXOR (consXorId (p - 1)) loc))) ∨
        (τ (occVar φ ((pearlList φ)[p]'hp).1.1 ((pearlList φ)[p]'hp).1.2) = false ∧
          ((pearlList φ)[p]'hp).2.2 = true ∧
          ∃ loc < 18, u = vXOR (consXorId p) loc)) := by
  have hP := pearlList_length_pos hWF
  have hqb := pearlList_slot_lt hp
  let q := (pearlList φ)[p]'hp
  have hgetD : (pearlList φ).getD p ((0, 0), (false, false)) = q :=
    List.getD_eq_getElem _ _ hp
  have hCX_chain : (xorSide1 (clauseXorId q.1.1 q.1.2)).IsChain
      (validCubicGraph φ).toSimpleGraph.Adj :=
    xorSide1_isChain_of_int fun a ha b hb ↦
      (validCubicGraph_adj_vXOR_clause hqb.1 hqb.2 hp rfl ha _).2 (Or.inl ⟨b, hb, rfl⟩)
  have hCX_p := xorSide1_props (clauseXorId q.1.1 q.1.2)
  have hadj_CX5_JI : (validCubicGraph φ).toSimpleGraph.Adj
      (vXOR (clauseXorId q.1.1 q.1.2) 5) (vJI p) :=
    (validCubicGraph_adj_vXOR_clause hqb.1 hqb.2 hp rfl (by omega) _).2 (Or.inr rfl)
  have hdef : pearlPath φ τ p =
      if τ (occVar φ q.1.1 q.1.2) then
        if q.2.1 then
          [vJO p] ++ xorSide1 (consXorId (p - 1)) ++ xorSide1 (clauseXorId q.1.1 q.1.2) ++ [vJI p]
        else
          [vJO p] ++ xorSide1 (clauseXorId q.1.1 q.1.2) ++ [vJI p]
      else
        if q.2.2 then
          [vJO p] ++ xorSide2 (consXorId p) ++ [vJI p]
        else
          [vJO p, vJI p] := by
    unfold pearlPath; rw [hgetD]
  rw [hdef]
  change ∃ hne : _ ≠ [], _ ∧ _ ∧ _ ∧ _ ∧
    (∀ u, u ∈ _ ↔ u = vJO p ∨ u = vJI p ∨
      (τ (occVar φ q.1.1 q.1.2) = true ∧
        ((∃ loc < 18, u = vXOR (clauseXorId q.1.1 q.1.2) loc) ∨
         (q.2.1 = true ∧ ∃ loc < 18, u = vXOR (consXorId (p - 1)) loc))) ∨
      (τ (occVar φ q.1.1 q.1.2) = false ∧ q.2.2 = true ∧
        ∃ loc < 18, u = vXOR (consXorId p) loc))
  cases hval : τ (occVar φ q.1.1 q.1.2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hnext : q.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, rfl, rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true, not_false_eq_true, vJO_ne_vJI], ?_, ?_⟩
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact (validCubicGraph_adj_vJO hp _).2 (Or.inr (Or.inr (by simp [q, hnext])))
      · intro u; simp
    · simp only [↓reduceIte]
      have hVX_p := xorSide2_props (consXorId p)
      have hVX_chain : (xorSide2 (consXorId p)).IsChain (validCubicGraph φ).toSimpleGraph.Adj :=
        xorSide2_isChain_of_int fun a ha b hb ↦
          (validCubicGraph_adj_vXOR_cons hp hnext ha _).2 (Or.inl ⟨b, hb, rfl⟩)
      have hadj_JO_4 : (validCubicGraph φ).toSimpleGraph.Adj (vJO p) (vXOR (consXorId p) 4) :=
        (validCubicGraph_adj_vJO hp _).2 (Or.inr (Or.inr (by simp [q, hnext])))
      have hadj_1_JI : (validCubicGraph φ).toSimpleGraph.Adj (vXOR (consXorId p) 1) (vJI p) :=
        ((validCubicGraph_adj_vJI hp _).2 (Or.inr (Or.inr (by simp [q, hnext])))).symm
      refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨List.nodup_singleton _, hVX_p.1, fun a ha b hb hab ↦ ?_⟩, List.nodup_singleton _,
          fun a ha b hb hab ↦ ?_⟩
        · simp only [List.mem_singleton] at ha; subst ha; subst hab
          obtain ⟨_, _, h⟩ := (hVX_p.2.2.2.2 _).1 hb; exact absurd h (vJO_ne_vXOR _ _ _)
        · simp only [List.mem_singleton] at hb; subst hb; subst hab
          rcases List.mem_append.1 ha with h1 | h2
          · simp only [List.mem_singleton] at h1; exact absurd h1.symm (vJO_ne_vJI _ _)
          · obtain ⟨_, _, h⟩ := (hVX_p.2.2.2.2 _).1 h2; exact absurd h (vJI_ne_vXOR _ _ _)
      · refine isChain_append_of_adj (isChain_append_of_adj (List.isChain_singleton _)
          hVX_chain (by simp) hVX_p.2.1 (by simpa [hVX_p.2.2.1] using hadj_JO_4))
          (List.isChain_singleton _) (by simp) (by simp) ?_
        rw [List.getLast_append_of_ne_nil _ hVX_p.2.1, hVX_p.2.2.2.1]
        exact hadj_1_JI
      · intro u
        simp only [List.mem_append, List.mem_singleton, hVX_p.2.2.2.2,
          false_and, true_and, false_or]
        constructor
        · rintro ((rfl | h) | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr h)
  · simp only [↓reduceIte]
    cases hprev : q.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hadj_JO_0 : (validCubicGraph φ).toSimpleGraph.Adj
          (vJO p) (vXOR (clauseXorId q.1.1 q.1.2) 0) :=
        (validCubicGraph_adj_vJO hp _).2 (Or.inr (Or.inl (by simp [q, hprev])))
      refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨List.nodup_singleton _, hCX_p.1, fun a ha b hb hab ↦ ?_⟩, List.nodup_singleton _,
          fun a ha b hb hab ↦ ?_⟩
        · simp only [List.mem_singleton] at ha; subst ha; subst hab
          obtain ⟨_, _, h⟩ := (hCX_p.2.2.2.2 _).1 hb; exact absurd h (vJO_ne_vXOR _ _ _)
        · simp only [List.mem_singleton] at hb; subst hb; subst hab
          rcases List.mem_append.1 ha with h1 | h2
          · simp only [List.mem_singleton] at h1; exact absurd h1.symm (vJO_ne_vJI _ _)
          · obtain ⟨_, _, h⟩ := (hCX_p.2.2.2.2 _).1 h2; exact absurd h (vJI_ne_vXOR _ _ _)
      · refine isChain_append_of_adj (isChain_append_of_adj (List.isChain_singleton _)
          hCX_chain (by simp) hCX_p.2.1 (by simpa [hCX_p.2.2.1] using hadj_JO_0))
          (List.isChain_singleton _) (by simp) (by simp) ?_
        rw [List.getLast_append_of_ne_nil _ hCX_p.2.1, hCX_p.2.2.2.1]
        exact hadj_CX5_JI
      · intro u
        simp only [List.mem_append, List.mem_singleton, hCX_p.2.2.2.2,
          Bool.true_eq_false, false_and, true_and, or_false]
        constructor
        · rintro ((rfl | h) | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr h)
    · simp only [↓reduceIte]
      have hp_pos : 0 < p := by
        by_contra h0; have hp0 : p = 0 := by omega
        have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, q, hprev] at this
      have hidx : p - 1 + 1 = p := by omega
      have hstep := (pearlList_step_properties (φ := φ) (p := p - 1) (by omega)).1
      have hn_prev : ((pearlList φ)[p - 1]'(by omega)).2.2 = true := by
        simpa [hidx, q, hprev] using hstep.symm
      have hVX_p := xorSide1_props (consXorId (p - 1))
      have hVX_chain : (xorSide1 (consXorId (p - 1))).IsChain
          (validCubicGraph φ).toSimpleGraph.Adj :=
        xorSide1_isChain_of_int fun a ha b hb ↦
          (validCubicGraph_adj_vXOR_cons (p := p - 1) (by omega) hn_prev ha _).2
            (Or.inl ⟨b, hb, rfl⟩)
      have hadj_JO_0 : (validCubicGraph φ).toSimpleGraph.Adj
          (vJO p) (vXOR (consXorId (p - 1)) 0) :=
        (validCubicGraph_adj_vJO hp _).2 (Or.inr (Or.inl (by simp [q, hprev])))
      have hadj_VX5_CX0 : (validCubicGraph φ).toSimpleGraph.Adj
          (vXOR (consXorId (p - 1)) 5) (vXOR (clauseXorId q.1.1 q.1.2) 0) :=
        ((validCubicGraph_adj_vXOR_clause hqb.1 hqb.2 hp rfl (by omega) _).2
          (Or.inr (by simp [clauseXorPortExt_0, q, hprev]))).symm
      refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [List.nodup_append, List.nodup_append, List.nodup_append]
        refine ⟨⟨⟨List.nodup_singleton _, hVX_p.1, fun a ha b hb hab ↦ ?_⟩, hCX_p.1,
          fun a ha b hb hab ↦ ?_⟩, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
        · simp only [List.mem_singleton] at ha; subst ha; subst hab
          obtain ⟨_, _, h⟩ := (hVX_p.2.2.2.2 _).1 hb; exact absurd h (vJO_ne_vXOR _ _ _)
        · subst hab
          obtain ⟨l2, hl2, h2⟩ := (hCX_p.2.2.2.2 _).1 hb
          rcases List.mem_append.1 ha with h1 | h1
          · simp only [List.mem_singleton] at h1; rw [h1] at h2
            exact absurd h2 (vJO_ne_vXOR _ _ _)
          · obtain ⟨l1, hl1, h1⟩ := (hVX_p.2.2.2.2 _).1 h1
            exact clauseXorId_ne_consXorId q.1.1 q.1.2 (p - 1)
              (vXOR_inj hl2 hl1 (h2.symm.trans h1)).1
        · simp only [List.mem_singleton] at hb; subst hb; subst hab
          rcases List.mem_append.1 ha with h1 | h2
          · rcases List.mem_append.1 h1 with h1a | h1b
            · simp only [List.mem_singleton] at h1a; exact absurd h1a.symm (vJO_ne_vJI _ _)
            · obtain ⟨_, _, h⟩ := (hVX_p.2.2.2.2 _).1 h1b; exact absurd h (vJI_ne_vXOR _ _ _)
          · obtain ⟨_, _, h⟩ := (hCX_p.2.2.2.2 _).1 h2; exact absurd h (vJI_ne_vXOR _ _ _)
      · have h12 : ([vJO p] ++ xorSide1 (consXorId (p - 1))).IsChain
            (validCubicGraph φ).toSimpleGraph.Adj :=
          isChain_append_of_adj (List.isChain_singleton _) hVX_chain (by simp) hVX_p.2.1
            (by simpa [hVX_p.2.2.1] using hadj_JO_0)
        have h123 : ([vJO p] ++ xorSide1 (consXorId (p - 1)) ++
            xorSide1 (clauseXorId q.1.1 q.1.2)).IsChain (validCubicGraph φ).toSimpleGraph.Adj := by
          refine isChain_append_of_adj h12 hCX_chain (by simp) hCX_p.2.1 ?_
          rw [List.getLast_append_of_ne_nil _ hVX_p.2.1, hVX_p.2.2.2.1, hCX_p.2.2.1]
          exact hadj_VX5_CX0
        refine isChain_append_of_adj h123 (List.isChain_singleton _) (by simp) (by simp) ?_
        rw [List.getLast_append_of_ne_nil _ hCX_p.2.1, hCX_p.2.2.2.1]
        exact hadj_CX5_JI
      · intro u
        simp only [List.mem_append, List.mem_singleton, hVX_p.2.2.2.2, hCX_p.2.2.2.2,
          Bool.true_eq_false, false_and, true_and, or_false]
        constructor
        · rintro (((rfl | h1) | h2) | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr h1))
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | (h2 | h1))
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inr rfl
          · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl (Or.inr h1))

private theorem perm_five_reorder {α : Type*} (A X c Y B : List α) :
    (A ++ X ++ c ++ Y ++ B).Perm ((A ++ c ++ B) ++ (X ++ Y)) := by
  have h1 : (X ++ (c ++ (Y ++ B))).Perm ((c ++ (Y ++ B)) ++ X) := List.perm_append_comm
  have h2 : (Y ++ B).Perm (B ++ Y) := List.perm_append_comm
  have h3 : ((c ++ (Y ++ B)) ++ X).Perm ((c ++ (B ++ Y)) ++ X) :=
    (h2.append_left c).append_right X
  have h4 : (Y ++ X).Perm (X ++ Y) := List.perm_append_comm
  have h5 : (c ++ B ++ (Y ++ X)).Perm (c ++ B ++ (X ++ Y)) := h4.append_left (c ++ B)
  have hmid : (X ++ c ++ Y ++ B).Perm (c ++ B ++ (X ++ Y)) := by
    have ha : X ++ c ++ Y ++ B = X ++ (c ++ (Y ++ B)) := by simp [List.append_assoc]
    have hb : (c ++ (B ++ Y)) ++ X = c ++ B ++ (Y ++ X) := by simp [List.append_assoc]
    rw [ha]
    exact h1.trans (h3.trans (by rw [hb]; exact h5))
  have hL : A ++ X ++ c ++ Y ++ B = A ++ (X ++ c ++ Y ++ B) := by simp [List.append_assoc]
  have hR : (A ++ c ++ B) ++ (X ++ Y) = A ++ (c ++ B ++ (X ++ Y)) := by simp [List.append_assoc]
  rw [hL, hR]
  exact hmid.append_left A

private theorem clausePath_specs {φ : CNF ℕ} (hWF : WellFormedPos3 φ) {τ : ℕ → Bool}
    (hτ : φ.evalOne τ = true) {ci : ℕ} (hci : ci < φ.length) :
    ∃ hne : clausePath φ τ ci ≠ [],
      (clausePath φ τ ci).head hne = vCL ci 0 ∧
      (clausePath φ τ ci).getLast hne = vCL ci 5 ∧
      (clausePath φ τ ci).Nodup ∧
      (clausePath φ τ ci).IsChain (validCubicGraph φ).toSimpleGraph.Adj ∧
      (∀ u, u ∈ clausePath φ τ ci ↔
        (∃ r < 6, u = vCL ci r) ∨
        (∃ si < 3, τ (occVar φ ci si) = false ∧
          ∃ loc < 18, u = vXOR (clauseXorId ci si) loc)) := by
  have hsym : ∀ a b, (validCubicGraph φ).toSimpleGraph.Adj a b →
      (validCubicGraph φ).toSimpleGraph.Adj b a := fun _ _ h ↦ h.symm
  have hCX_chain : ∀ si < 3,
      (xorSide2 (clauseXorId ci si)).IsChain (validCubicGraph φ).toSimpleGraph.Adj := by
    intro si hsi
    obtain ⟨p, ⟨hp, hpeq⟩, _⟩ := pearlList_occ_bijection hWF hci hsi
    exact xorSide2_isChain_of_int fun a ha b hb ↦
      (validCubicGraph_adj_vXOR_clause hci hsi hp hpeq ha _).2 (Or.inl ⟨b, hb, rfl⟩)
  have hport_adj : ∀ si < 3, (validCubicGraph φ).toSimpleGraph.Adj (clausePortVert ci si)
      (vXOR (clauseXorId ci si) 4) := by
    intro si hsi
    obtain ⟨p, ⟨hp, hpeq⟩, _⟩ := pearlList_occ_bijection hWF hci hsi
    exact ((validCubicGraph_adj_vXOR_clause hci hsi hp hpeq (by omega) _).2 (Or.inr rfl)).symm
  have h4_adj : ∀ si < 3, (validCubicGraph φ).toSimpleGraph.Adj
      (vXOR (clauseXorId ci si) 1) (vCL ci 4) := by
    intro si hsi
    obtain ⟨p, ⟨hp, hpeq⟩, _⟩ := pearlList_occ_bijection hWF hci hsi
    exact (validCubicGraph_adj_vXOR_clause hci hsi hp hpeq (by omega) _).2 (Or.inr rfl)
  have h01 : (validCubicGraph φ).toSimpleGraph.Adj (vCL ci 0) (vCL ci 1) :=
    (validCubicGraph_adj_vCL hWF hci (r := 0) (by omega) _).2 (by simp)
  have h12 : (validCubicGraph φ).toSimpleGraph.Adj (vCL ci 1) (vCL ci 2) :=
    (validCubicGraph_adj_vCL hWF hci (r := 1) (by omega) _).2 (by simp)
  have h13 : (validCubicGraph φ).toSimpleGraph.Adj (vCL ci 1) (vCL ci 3) :=
    (validCubicGraph_adj_vCL hWF hci (r := 1) (by omega) _).2 (by simp)
  have h25 : (validCubicGraph φ).toSimpleGraph.Adj (vCL ci 2) (vCL ci 5) :=
    (validCubicGraph_adj_vCL hWF hci (r := 2) (by omega) _).2 (by simp)
  have h35 : (validCubicGraph φ).toSimpleGraph.Adj (vCL ci 3) (vCL ci 5) :=
    (validCubicGraph_adj_vCL hWF hci (r := 3) (by omega) _).2 (by simp)
  have hbuild : ∀ (sA sB : ℕ) (hsA : sA < 3) (hsB : sB < 3) (hsAB : sA ≠ sB)
      (A B : List ℕ) (hAne : A ≠ []) (hBne : B ≠ [])
      (hA0 : A.head hAne = vCL ci 0) (hAlast : A.getLast hAne = clausePortVert ci sA)
      (hBhead : B.head hBne = clausePortVert ci sB) (hB5 : B.getLast hBne = vCL ci 5)
      (hAch : A.IsChain (validCubicGraph φ).toSimpleGraph.Adj)
      (hBch : B.IsChain (validCubicGraph φ).toSimpleGraph.Adj)
      (hABnd : (A ++ [vCL ci 4] ++ B).Nodup)
      (hABcov : ∀ u, u ∈ A ∨ u = vCL ci 4 ∨ u ∈ B ↔ ∃ r < 6, u = vCL ci r)
      (htrue : ∀ si < 3, τ (occVar φ ci si) = false ↔ si = sA ∨ si = sB),
      let M := A ++ xorSide2 (clauseXorId ci sA) ++ [vCL ci 4] ++
        (xorSide2 (clauseXorId ci sB)).reverse ++ B
      ∃ hne : M ≠ [],
        M.head hne = vCL ci 0 ∧ M.getLast hne = vCL ci 5 ∧ M.Nodup ∧
        M.IsChain (validCubicGraph φ).toSimpleGraph.Adj ∧
        (∀ u, u ∈ M ↔
          (∃ r < 6, u = vCL ci r) ∨
          (∃ si < 3, τ (occVar φ ci si) = false ∧
            ∃ loc < 18, u = vXOR (clauseXorId ci si) loc)) := by
    intro sA sB hsA hsB hsAB A B hAne hBne hA0 hAlast hBhead hB5 hAch hBch hABnd hABcov htrue M
    have hXA := xorSide2_props (clauseXorId ci sA)
    have hXB := xorSide2_props (clauseXorId ci sB)
    have hXB_rev_ne : (xorSide2 (clauseXorId ci sB)).reverse ≠ [] := by simp [hXB.2.1]
    have hXB_rev_head : (xorSide2 (clauseXorId ci sB)).reverse.head hXB_rev_ne =
        vXOR (clauseXorId ci sB) 1 := by
      rw [List.head_reverse]; exact hXB.2.2.2.1
    have hXB_rev_last : (xorSide2 (clauseXorId ci sB)).reverse.getLast hXB_rev_ne =
        vXOR (clauseXorId ci sB) 4 := by
      rw [List.getLast_reverse]; exact hXB.2.2.1
    have hMne : M ≠ [] := by simp [M]
    refine ⟨hMne, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [M, List.append_assoc]
      rw [List.head_append_of_ne_nil hAne]; exact hA0
    · simp only [M]
      exact (List.getLast_append_of_ne_nil _ hBne).trans hB5
    · have hV_ne_X : ∀ u xid, (∃ r < 6, u = vCL ci r) → (∃ loc < 18, u = vXOR xid loc) → False := by
        rintro _ _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact absurd h (vCL_ne_vXOR _ _ _ _)
      have hXA_XB : ∀ u, u ∈ xorSide2 (clauseXorId ci sA) → u ∈ xorSide2 (clauseXorId ci sB) →
          False := by
        intro u h1 h2
        obtain ⟨l1, hl1, rfl⟩ := (hXA.2.2.2.2 u).1 h1
        obtain ⟨l2, hl2, h⟩ := (hXB.2.2.2.2 _).1 h2
        exact hsAB (clauseXorId_inj hsA hsB (vXOR_inj hl1 hl2 h).1).2
      have hperm := perm_five_reorder A (xorSide2 (clauseXorId ci sA)) [vCL ci 4]
        (xorSide2 (clauseXorId ci sB)).reverse B
      rw [hperm.nodup_iff, List.nodup_append]
      refine ⟨hABnd, ?_, fun u hu1 v hv2 huv ↦ ?_⟩
      · rw [List.nodup_append]
        refine ⟨hXA.1, List.nodup_reverse.2 hXB.1, fun u h1 v h2 huv ↦ by
          subst huv; exact hXA_XB u h1 (List.mem_reverse.1 h2)⟩
      · subst huv
        have hCL : ∃ r < 6, u = vCL ci r := (hABcov u).1 (by
          simp only [List.mem_append, List.mem_singleton] at hu1
          rcases hu1 with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3))
        rcases List.mem_append.1 hv2 with h1 | h2
        · exact hV_ne_X u _ hCL ((hXA.2.2.2.2 u).1 h1)
        · exact hV_ne_X u _ hCL ((hXB.2.2.2.2 u).1 (List.mem_reverse.1 h2))
    · have hc1 : (A ++ xorSide2 (clauseXorId ci sA)).IsChain
          (validCubicGraph φ).toSimpleGraph.Adj :=
        isChain_append_of_adj hAch (hCX_chain sA hsA) hAne hXA.2.1
          (by rw [hAlast, hXA.2.2.1]; exact hport_adj sA hsA)
      have hc1_ne : A ++ xorSide2 (clauseXorId ci sA) ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hXA.2.1
      have hc2 : (A ++ xorSide2 (clauseXorId ci sA) ++ [vCL ci 4]).IsChain
          (validCubicGraph φ).toSimpleGraph.Adj := by
        refine isChain_append_of_adj hc1 (List.isChain_singleton _) hc1_ne (by simp) ?_
        rw [List.getLast_append_of_ne_nil _ hXA.2.1, hXA.2.2.2.1]
        exact h4_adj sA hsA
      have hc2_ne : A ++ xorSide2 (clauseXorId ci sA) ++ [vCL ci 4] ≠ [] := by simp
      have hc3 : (A ++ xorSide2 (clauseXorId ci sA) ++ [vCL ci 4] ++
          (xorSide2 (clauseXorId ci sB)).reverse).IsChain
          (validCubicGraph φ).toSimpleGraph.Adj := by
        refine isChain_append_of_adj hc2 (isChain_reverse_of_symm hsym (hCX_chain sB hsB))
          hc2_ne hXB_rev_ne ?_
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          hXB_rev_head]
        exact (h4_adj sB hsB).symm
      have hc3_ne : A ++ xorSide2 (clauseXorId ci sA) ++ [vCL ci 4] ++
          (xorSide2 (clauseXorId ci sB)).reverse ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hXB_rev_ne
      refine isChain_append_of_adj hc3 hBch hc3_ne hBne ?_
      rw [List.getLast_append_of_ne_nil _ hXB_rev_ne, hXB_rev_last, hBhead]
      exact (hport_adj sB hsB).symm
    · intro u
      simp only [M, List.mem_append, List.mem_singleton, List.mem_reverse,
        hXA.2.2.2.2, hXB.2.2.2.2]
      constructor
      · intro hu
        rcases hu with (((h1 | h2) | h3) | h4) | h5
        · exact Or.inl ((hABcov u).1 (Or.inl h1))
        · exact Or.inr ⟨sA, hsA, (htrue sA hsA).2 (Or.inl rfl), h2⟩
        · exact Or.inl ((hABcov u).1 (Or.inr (Or.inl h3)))
        · exact Or.inr ⟨sB, hsB, (htrue sB hsB).2 (Or.inr rfl), h4⟩
        · exact Or.inl ((hABcov u).1 (Or.inr (Or.inr h5)))
      · rintro (hCL | ⟨si, hsi, hf, hloc⟩)
        · rcases (hABcov u).2 hCL with h1 | h3 | h5
          · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inl (Or.inr h3))
          · exact Or.inr h5
        · rcases (htrue si hsi).1 hf with rfl | rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inr hloc)))
          · exact Or.inl (Or.inr hloc)
  unfold clausePath
  rcases clause_evalOne_three hWF hτ hci with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · simp only [h0, ↓reduceIte]
    refine hbuild 1 2 (by omega) (by omega) (by omega)
      [vCL ci 0, vCL ci 1, vCL ci 2] [vCL ci 3, vCL ci 5] (by simp) (by simp) rfl rfl rfl rfl
      (by simp [h01, h12]) (by simp [h35]) ?_ ?_ ?_
    · change ([0, 1, 2, 4, 3, 5].map (vCL ci)).Nodup
      have hlt : ∀ x ∈ ([0, 1, 2, 4, 3, 5] : List ℕ), x < 6 := by decide
      exact (by decide : ([0, 1, 2, 4, 3, 5] : List ℕ).Nodup).map_on
        fun a ha b hb h ↦ (vCL_inj (hlt a ha) (hlt b hb) h).2
    · intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((rfl | rfl | rfl) | rfl | (rfl | rfl)) <;> exact ⟨_, by omega, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro si hsi
      have : si = 0 ∨ si = 1 ∨ si = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [h0, h1, h2]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, h1]
    refine hbuild 0 2 (by omega) (by omega) (by omega)
      [vCL ci 0] [vCL ci 3, vCL ci 1, vCL ci 2, vCL ci 5] (by simp) (by simp) rfl rfl rfl rfl
      (List.isChain_singleton _) (by simp [h13.symm, h12, h25]) ?_ ?_ ?_
    · change ([0, 4, 3, 1, 2, 5].map (vCL ci)).Nodup
      have hlt : ∀ x ∈ ([0, 4, 3, 1, 2, 5] : List ℕ), x < 6 := by decide
      exact (by decide : ([0, 4, 3, 1, 2, 5] : List ℕ).Nodup).map_on
        fun a ha b hb h ↦ (vCL_inj (hlt a ha) (hlt b hb) h).2
    · intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | (rfl | rfl | rfl | rfl)) <;> exact ⟨_, by omega, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro si hsi
      have : si = 0 ∨ si = 1 ∨ si = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [h0, h1, h2]
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
    refine hbuild 0 1 (by omega) (by omega) (by omega)
      [vCL ci 0] [vCL ci 2, vCL ci 1, vCL ci 3, vCL ci 5] (by simp) (by simp) rfl rfl rfl rfl
      (List.isChain_singleton _) (by simp [h12.symm, h13, h35]) ?_ ?_ ?_
    · change ([0, 4, 2, 1, 3, 5].map (vCL ci)).Nodup
      have hlt : ∀ x ∈ ([0, 4, 2, 1, 3, 5] : List ℕ), x < 6 := by decide
      exact (by decide : ([0, 4, 2, 1, 3, 5] : List ℕ).Nodup).map_on
        fun a ha b hb h ↦ (vCL_inj (hlt a ha) (hlt b hb) h).2
    · intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | (rfl | rfl | rfl | rfl)) <;> exact ⟨_, by omega, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro si hsi
      have : si = 0 ∨ si = 1 ∨ si = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [h0, h1, h2]

/-- Forward soundness: every exact-one satisfying assignment of a nonempty well-formed positive
exact-3-CNF formula `φ` yields a Hamiltonian path in `validCubicGraph φ`. -/
theorem validCubicGraph_mem_CubicHamPath_of_oneSatisfiable {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    (hsat : φ.OneSatisfiable) : validCubicGraph φ ∈ CubicHamPath := by
  rw [mem_CubicHamPath_iff]
  refine ⟨validCubicGraph_isRegular hWF, ?_⟩
  obtain ⟨τ, hτ⟩ := hsat
  have hM := hWF.length_pos
  have hP := pearlList_length_pos hWF
  let P_pearls := (List.range (pearlList φ).length).flatMap (pearlPath φ τ)
  let P_clauses := (List.range φ.length).flatMap (clausePath φ τ)
  let P := capSPath ++ P_pearls ++ P_clauses ++ capTPath
  have hPP_spec := fun p (hp : p < (pearlList φ).length) ↦ pearlPath_specs hWF τ hp
  have hCP_spec := fun ci (hci : ci < φ.length) ↦ clausePath_specs hWF hτ hci
  have hP_pearls_ne : P_pearls ≠ [] :=
    flatMap_range_ne_nil hP (pearlPath φ τ) fun p hp ↦ (hPP_spec p hp).choose
  have hP_clauses_ne : P_clauses ≠ [] :=
    flatMap_range_ne_nil hM (clausePath φ τ) fun ci hci ↦ (hCP_spec ci hci).choose
  obtain ⟨hP_pearls_head, hP_pearls_last, hP_pearls_chain⟩ :=
    flatMap_range_head_last_chain (pearlPath φ τ) (pearlList φ).length hP
      (fun p hp ↦ (hPP_spec p hp).choose)
      (fun p hp ↦ (hPP_spec p hp).choose_spec.2.2.2.1)
      (fun p hp1 ↦ by
        rw [(hPP_spec p (by omega)).choose_spec.2.1, (hPP_spec (p + 1) hp1).choose_spec.1]
        exact (validCubicGraph_adj_vJI (p := p) (by omega) _).2 (Or.inl (by simp [hp1])))
  obtain ⟨hP_clauses_head, hP_clauses_last, hP_clauses_chain⟩ :=
    flatMap_range_head_last_chain (clausePath φ τ) φ.length hM
      (fun ci hci ↦ (hCP_spec ci hci).choose)
      (fun ci hci ↦ (hCP_spec ci hci).choose_spec.2.2.2.1)
      (fun ci hci1 ↦ by
        rw [(hCP_spec ci (by omega)).choose_spec.2.1, (hCP_spec (ci + 1) hci1).choose_spec.1]
        exact (validCubicGraph_adj_vCL hWF (ci := ci) (by omega) (r := 5) (by omega) _).2
          (by simp [hci1]))
  have hcapS_chain : capSPath.IsChain (validCubicGraph φ).toSimpleGraph.Adj := by
    simp only [capSPath, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (validCubicGraph_adj_vCapS (φ := φ) (r := 1) (by omega) _).2 (by simp)
    · exact (validCubicGraph_adj_vCapS (φ := φ) (r := 2) (by omega) _).2 (by simp)
    · exact (validCubicGraph_adj_vCapS (φ := φ) (r := 3) (by omega) _).2 (by simp)
    · exact (validCubicGraph_adj_vCapS (φ := φ) (r := 0) (by omega) _).2 (by simp)
  have hcapT_chain : capTPath.IsChain (validCubicGraph φ).toSimpleGraph.Adj := by
    simp only [capTPath, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (validCubicGraph_adj_vT _).2 (by simp)
    · exact (validCubicGraph_adj_vCapT (φ := φ) (r := 0) (by omega) _).2 (by simp)
    · exact (validCubicGraph_adj_vCapT (φ := φ) (r := 3) (by omega) _).2 (by simp)
    · exact (validCubicGraph_adj_vCapT (φ := φ) (r := 2) (by omega) _).2 (by simp)
  have hcapS_mem : ∀ u, u ∈ capSPath ↔ u < 5 := by
    intro u; simp only [capSPath, lt_five_iff_capS, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hcapT_mem : ∀ u, u ∈ capTPath ↔ 5 ≤ u ∧ u < 10 := by
    intro u
    simp only [capTPath, mem_five_ten_iff_capT, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hpearls_ge10 : ∀ u ∈ P_pearls, 10 ≤ u := by
    intro u hu
    obtain ⟨p, hp, hup⟩ := List.mem_flatMap.1 hu
    have hp' := List.mem_range.1 hp
    rcases ((hPP_spec p hp').choose_spec.2.2.2.2 u).1 hup with
      rfl | rfl | ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
    · exact vJO_ge_ten _
    · exact vJI_ge_ten _
    · exact vXOR_ge_ten _ _
    · exact vXOR_ge_ten _ _
    · exact vXOR_ge_ten _ _
  have hclauses_ge10 : ∀ u ∈ P_clauses, 10 ≤ u := by
    intro u hu
    obtain ⟨ci, hci, huci⟩ := List.mem_flatMap.1 hu
    have hci' := List.mem_range.1 hci
    rcases ((hCP_spec ci hci').choose_spec.2.2.2.2 u).1 huci with
      ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · exact vCL_ge_ten _ _
    · exact vXOR_ge_ten _ _
  have hP_pearls_nd : P_pearls.Nodup := by
    refine List.nodup_flatMap.2
      ⟨fun p hp ↦ (hPP_spec p (List.mem_range.1 hp)).choose_spec.2.2.1, ?_⟩
    refine List.nodup_range.imp_of_mem ?_
    intro p1 p2 hp1 hp2 hne u hu1 hu2
    have hp1' := List.mem_range.1 hp1
    have hp2' := List.mem_range.1 hp2
    have h1 := ((hPP_spec p1 hp1').choose_spec.2.2.2.2 u).1 hu1
    have h2 := ((hPP_spec p2 hp2').choose_spec.2.2.2.2 u).1 hu2
    rcases h1 with rfl | rfl | ⟨ht1, ⟨l1, hl1, rfl⟩ | ⟨hpr1, l1, hl1, rfl⟩⟩ |
      ⟨hf1, hnx1, l1, hl1, rfl⟩
    · rcases h2 with h | h | ⟨_, ⟨_, _, h⟩ | ⟨_, _, _, h⟩⟩ | ⟨_, _, _, _, h⟩
      · exact hne (vJO_inj h)
      · exact absurd h (vJO_ne_vJI _ _)
      all_goals exact absurd h (vJO_ne_vXOR _ _ _)
    · rcases h2 with h | h | ⟨_, ⟨_, _, h⟩ | ⟨_, _, _, h⟩⟩ | ⟨_, _, _, _, h⟩
      · exact absurd h.symm (vJO_ne_vJI _ _)
      · exact hne (vJI_inj h)
      all_goals exact absurd h (vJI_ne_vXOR _ _ _)
    · rcases h2 with h | h | ⟨_, ⟨l2, hl2, h⟩ | ⟨_, l2, hl2, h⟩⟩ | ⟨_, _, l2, hl2, h⟩
      · exact absurd h.symm (vJO_ne_vXOR _ _ _)
      · exact absurd h.symm (vJI_ne_vXOR _ _ _)
      · obtain ⟨hc, hs⟩ := clauseXorId_inj (pearlList_slot_lt hp1').2 (pearlList_slot_lt hp2').2
          (vXOR_inj hl1 hl2 h).1
        exact hne (pearlList_fst_inj hp1' hp2' (Prod.ext hc hs))
      · exact clauseXorId_ne_consXorId _ _ _ (vXOR_inj hl1 hl2 h).1
      · exact clauseXorId_ne_consXorId _ _ _ (vXOR_inj hl1 hl2 h).1
    · rcases h2 with h | h | ⟨_, ⟨l2, hl2, h⟩ | ⟨hpr2, l2, hl2, h⟩⟩ | ⟨hf2, hnx2, l2, hl2, h⟩
      · exact absurd h.symm (vJO_ne_vXOR _ _ _)
      · exact absurd h.symm (vJI_ne_vXOR _ _ _)
      · exact clauseXorId_ne_consXorId _ _ _ (vXOR_inj hl1 hl2 h).1.symm
      · have hp1_pos : 0 < p1 := by
          by_contra h0; have hp0 : p1 = 0 := by omega
          have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hpr1] at this
        have hp2_pos : 0 < p2 := by
          by_contra h0; have hp0 : p2 = 0 := by omega
          have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hpr2] at this
        have heq := consXorId_inj (vXOR_inj hl1 hl2 h).1
        exact hne (by omega)
      · have hp1_pos : 0 < p1 := by
          by_contra h0; have hp0 : p1 = 0 := by omega
          have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hpr1] at this
        have heq : p1 - 1 = p2 := consXorId_inj (vXOR_inj hl1 hl2 h).1
        have hp1_eq : p1 = p2 + 1 := by omega
        have hsame := (pearlList_step_properties (φ := φ) (p := p2) (by omega)).2 hnx2
        subst hp1_eq
        rw [← hsame, hf2] at ht1
        exact Bool.false_ne_true ht1
    · rcases h2 with h | h | ⟨ht2, ⟨l2, hl2, h⟩ | ⟨hpr2, l2, hl2, h⟩⟩ | ⟨_, _, l2, hl2, h⟩
      · exact absurd h.symm (vJO_ne_vXOR _ _ _)
      · exact absurd h.symm (vJI_ne_vXOR _ _ _)
      · exact clauseXorId_ne_consXorId _ _ _ (vXOR_inj hl1 hl2 h).1.symm
      · have hp2_pos : 0 < p2 := by
          by_contra h0; have hp0 : p2 = 0 := by omega
          have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hpr2] at this
        have heq : p1 = p2 - 1 := consXorId_inj (vXOR_inj hl1 hl2 h).1
        have hp2_eq : p2 = p1 + 1 := by omega
        have hsame := (pearlList_step_properties (φ := φ) (p := p1) (by omega)).2 hnx1
        subst hp2_eq
        rw [← hsame, hf1] at ht2
        exact Bool.false_ne_true ht2
      · exact hne (consXorId_inj (vXOR_inj hl1 hl2 h).1)
  have hP_clauses_nd : P_clauses.Nodup := by
    refine List.nodup_flatMap.2
      ⟨fun ci hci ↦ (hCP_spec ci (List.mem_range.1 hci)).choose_spec.2.2.1, ?_⟩
    refine List.nodup_range.imp_of_mem ?_
    intro c1 c2 hc1 hc2 hne u hu1 hu2
    have h1 := ((hCP_spec c1 (List.mem_range.1 hc1)).choose_spec.2.2.2.2 u).1 hu1
    have h2 := ((hCP_spec c2 (List.mem_range.1 hc2)).choose_spec.2.2.2.2 u).1 hu2
    rcases h1 with ⟨r1, hr1, rfl⟩ | ⟨s1, hs1, _, l1, hl1, rfl⟩
    · rcases h2 with ⟨r2, hr2, h⟩ | ⟨_, _, _, _, _, h⟩
      · exact hne (vCL_inj hr1 hr2 h).1
      · exact absurd h (vCL_ne_vXOR _ _ _ _)
    · rcases h2 with ⟨_, _, h⟩ | ⟨s2, hs2, _, l2, hl2, h⟩
      · exact absurd h.symm (vCL_ne_vXOR _ _ _ _)
      · exact hne (clauseXorId_inj hs1 hs2 (vXOR_inj hl1 hl2 h).1).1
  have hdisj_PC : ∀ u ∈ P_pearls, u ∉ P_clauses := by
    intro u hup huc
    obtain ⟨p, hp, hup'⟩ := List.mem_flatMap.1 hup
    obtain ⟨ci, hci, huc'⟩ := List.mem_flatMap.1 huc
    have hp' := List.mem_range.1 hp
    have hci' := List.mem_range.1 hci
    have h1 := ((hPP_spec p hp').choose_spec.2.2.2.2 u).1 hup'
    have h2 := ((hCP_spec ci hci').choose_spec.2.2.2.2 u).1 huc'
    rcases h2 with ⟨_, _, rfl⟩ | ⟨si, hsi, hfalse, l2, hl2, rfl⟩
    · rcases h1 with h | h | ⟨_, ⟨_, _, h⟩ | ⟨_, _, _, h⟩⟩ | ⟨_, _, _, _, h⟩
      · exact absurd h.symm (vJO_ne_vCL _ _ _)
      · exact absurd h.symm (vJI_ne_vCL _ _ _)
      all_goals exact absurd h (vCL_ne_vXOR _ _ _ _)
    · rcases h1 with h | h | ⟨htrue, ⟨l1, hl1, h⟩ | ⟨_, l1, hl1, h⟩⟩ | ⟨_, _, l1, hl1, h⟩
      · exact absurd h.symm (vJO_ne_vXOR _ _ _)
      · exact absurd h.symm (vJI_ne_vXOR _ _ _)
      · obtain ⟨hc, hs⟩ := clauseXorId_inj hsi (pearlList_slot_lt hp').2 (vXOR_inj hl2 hl1 h).1
        rw [← hc, ← hs, hfalse] at htrue
        exact Bool.false_ne_true htrue
      · exact clauseXorId_ne_consXorId ci si _ (vXOR_inj hl2 hl1 h).1
      · exact clauseXorId_ne_consXorId ci si _ (vXOR_inj hl2 hl1 h).1
  refine ⟨P, ?_, ?_, by simp [P, capSPath], ?_⟩
  · rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨by decide, hP_pearls_nd, fun a ha b hb hab ↦ ?_⟩, hP_clauses_nd,
      fun a ha b hb hab ↦ ?_⟩, by decide, fun a ha b hb hab ↦ ?_⟩
    · subst hab; have := (hcapS_mem a).1 ha; have := hpearls_ge10 a hb; omega
    · subst hab
      rcases List.mem_append.1 ha with h1 | h2
      · have := (hcapS_mem a).1 h1; have := hclauses_ge10 a hb; omega
      · exact hdisj_PC a h2 hb
    · subst hab
      have hT := (hcapT_mem a).1 hb
      rcases List.mem_append.1 ha with h1 | h2
      · rcases List.mem_append.1 h1 with h1a | h1b
        · have := (hcapS_mem a).1 h1a; omega
        · have := hpearls_ge10 a h1b; omega
      · have := hclauses_ge10 a h2; omega
  · intro u
    change u ∈ P ↔ u ∈ validCubicVertices φ
    rw [mem_validCubicVertices_iff]
    simp only [P, List.mem_append, hcapS_mem, hcapT_mem, P_pearls, P_clauses, List.mem_flatMap,
      List.mem_range]
    constructor
    · rintro (((h1 | ⟨p, hp, hup⟩) | ⟨ci, hci, huci⟩) | h4)
      · exact Or.inl (by omega)
      · rcases ((hPP_spec p hp).choose_spec.2.2.2.2 u).1 hup with
          rfl | rfl | ⟨_, ⟨loc, hloc, rfl⟩ | ⟨hprev, loc, hloc, rfl⟩⟩ |
          ⟨_, hnext, loc, hloc, rfl⟩
        · exact Or.inr (Or.inl ⟨p, hp, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨p, hp, Or.inr rfl⟩)
        · have hb := pearlList_slot_lt hp
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hb.1, _, hb.2, loc, hloc, rfl⟩)))
        · have hp_pos : 0 < p := by
            by_contra h0; have hp0 : p = 0 := by omega
            have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hprev] at this
          have hstep := (pearlList_step_properties (φ := φ) (p := p - 1) (by omega)).1
          have hidx : p - 1 + 1 = p := by omega
          have hn_prev : ((pearlList φ)[p - 1]'(by omega)).2.2 = true := by
            simpa [hidx, hprev] using hstep.symm
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p - 1, by omega, hn_prev, loc, hloc, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hnext, loc, hloc, rfl⟩)))
      · rcases ((hCP_spec ci hci).choose_spec.2.2.2.2 u).1 huci with
          ⟨r, hr, rfl⟩ | ⟨si, hsi, _, loc, hloc, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨ci, hci, r, hr, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ci, hci, si, hsi, loc, hloc, rfl⟩)))
      · exact Or.inl h4.2
    · rintro (h10 | ⟨p, hp, rfl | rfl⟩ | ⟨ci, hci, r, hr, rfl⟩ |
        ⟨ci, hci, si, hsi, loc, hloc, rfl⟩ | ⟨p, hp, hnext, loc, hloc, rfl⟩)
      · by_cases h5 : u < 5
        · exact Or.inl (Or.inl (Or.inl h5))
        · exact Or.inr ⟨by omega, h10⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp,
          ((hPP_spec p hp).choose_spec.2.2.2.2 _).2 (Or.inl rfl)⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp,
          ((hPP_spec p hp).choose_spec.2.2.2.2 _).2 (Or.inr (Or.inl rfl))⟩))
      · exact Or.inl (Or.inr ⟨ci, hci,
          ((hCP_spec ci hci).choose_spec.2.2.2.2 _).2 (Or.inl ⟨r, hr, rfl⟩)⟩)
      · cases hval : τ (occVar φ ci si)
        · exact Or.inl (Or.inr ⟨ci, hci,
            ((hCP_spec ci hci).choose_spec.2.2.2.2 _).2
              (Or.inr ⟨si, hsi, hval, loc, hloc, rfl⟩)⟩)
        · obtain ⟨p, ⟨hp, hpeq⟩, _⟩ := pearlList_occ_bijection hWF hci hsi
          refine Or.inl (Or.inl (Or.inr ⟨p, hp, ((hPP_spec p hp).choose_spec.2.2.2.2 _).2 ?_⟩))
          exact Or.inr (Or.inr (Or.inl ⟨by simpa [hpeq] using hval,
            Or.inl ⟨loc, hloc, by simp [hpeq]⟩⟩))
      · have hp1 : p + 1 < (pearlList φ).length := by
          by_contra hge
          have hlast : p = (pearlList φ).length - 1 := by omega
          have hfalse := pearlList_hasNext_last (φ := φ) hP
          simp [← hlast, hnext] at hfalse
        have hstep := pearlList_step_properties (φ := φ) hp1
        cases hval : τ (occVar φ ((pearlList φ)[p]'hp).1.1 ((pearlList φ)[p]'hp).1.2)
        · exact Or.inl (Or.inl (Or.inr ⟨p, hp,
            ((hPP_spec p hp).choose_spec.2.2.2.2 _).2
              (Or.inr (Or.inr (Or.inr ⟨hval, hnext, loc, hloc, rfl⟩)))⟩))
        · refine Or.inl (Or.inl (Or.inr ⟨p + 1, hp1,
            ((hPP_spec (p + 1) hp1).choose_spec.2.2.2.2 _).2 ?_⟩))
          have hval1 : τ (occVar φ ((pearlList φ)[p + 1]'hp1).1.1
              ((pearlList φ)[p + 1]'hp1).1.2) = true := by rw [← hstep.2 hnext]; exact hval
          have hprev1 : ((pearlList φ)[p + 1]'hp1).2.1 = true := by rw [hstep.1, hnext]
          exact Or.inr (Or.inr (Or.inl ⟨hval1, Or.inr ⟨hprev1, loc, hloc, by simp⟩⟩))
  · have hcapS_ne : capSPath ≠ [] := by decide
    have hcapT_ne : capTPath ≠ [] := by decide
    have h12 : (capSPath ++ P_pearls).IsChain (validCubicGraph φ).toSimpleGraph.Adj := by
      refine isChain_append_of_adj hcapS_chain hP_pearls_chain hcapS_ne hP_pearls_ne ?_
      rw [hP_pearls_head, (hPP_spec 0 hP).choose_spec.1]
      exact (validCubicGraph_adj_vS hWF _).2 (Or.inr (Or.inr rfl))
    have h12_ne : capSPath ++ P_pearls ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP_pearls_ne
    have h123 : (capSPath ++ P_pearls ++ P_clauses).IsChain
        (validCubicGraph φ).toSimpleGraph.Adj := by
      refine isChain_append_of_adj h12 hP_clauses_chain h12_ne hP_clauses_ne ?_
      rw [List.getLast_append_of_ne_nil _ hP_pearls_ne, hP_pearls_last,
          (hPP_spec ((pearlList φ).length - 1) (by omega)).choose_spec.2.1,
          hP_clauses_head, (hCP_spec 0 hM).choose_spec.1]
      exact (validCubicGraph_adj_vJI (p := (pearlList φ).length - 1) (by omega) _).2
        (Or.inl (by simp [show ¬((pearlList φ).length - 1 + 1 < (pearlList φ).length) by omega]))
    have h123_ne : capSPath ++ P_pearls ++ P_clauses ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hP_clauses_ne
    refine isChain_append_of_adj h123 hcapT_chain h123_ne hcapT_ne ?_
    rw [List.getLast_append_of_ne_nil _ hP_clauses_ne, hP_clauses_last,
        (hCP_spec (φ.length - 1) (by omega)).choose_spec.2.1]
    exact (validCubicGraph_adj_vCL hWF (ci := φ.length - 1) (by omega) (r := 5) (by omega) _).2
      (by simp [capTPath, show ¬(φ.length - 1 + 1 < φ.length) by omega])

end Papers.arxiv_2206_08631
