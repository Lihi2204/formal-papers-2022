module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_09361.HornSROIQUpperParse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith


/-!
# Edge Bounds and Guarded Role-NFA Table Construction

Size/label bounds for `buildRoleNFAsUpTo` and guarded bottom-up table `buildRoleNFATableP`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Edge Bounds and Guarded Poly-Time Role-NFA Table Construction -/

private theorem glue_edges_bound {acc sub : RoleNFA} {src dst : ℕ}
    (h1 : acc.edges.length + 4 ≤ 3 * acc.numStates)
    (h2 : sub.edges.length + 3 ≤ 3 * sub.numStates) :
    (acc.glue sub src dst).edges.length + 4 ≤ 3 * (acc.glue sub src dst).numStates := by
  simp only [RoleNFA.glue_def, List.length_append, List.length_cons, List.length_nil,
    shiftEdges_def, List.length_map]
  omega

private theorem glueSeq_edges_bound {acc sub₁ sub₂ : RoleNFA} {src dst : ℕ}
    (h1 : acc.edges.length + 4 ≤ 3 * acc.numStates)
    (h2 : sub₁.edges.length + 3 ≤ 3 * sub₁.numStates)
    (h3 : sub₂.edges.length + 3 ≤ 3 * sub₂.numStates) :
    (acc.glueSeq sub₁ sub₂ src dst).edges.length + 4 ≤
      3 * (acc.glueSeq sub₁ sub₂ src dst).numStates := by
  simp only [RoleNFA.glueSeq_def, List.length_append, List.length_cons, List.length_nil,
    shiftEdges_def, List.length_map]
  omega

private def selfLoopChains (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (k : ℕ) (prev : ℕ → RoleNFA) (e : ℕ) (acc : RoleNFA) : RoleNFA :=
  if dir e then
    T.roleChains.foldl (fun acc c =>
      if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then acc.glue (prev c.2.1) 1 1
      else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
        acc.glue (revNFA (prev c.1)) 1 1
      else acc) acc
  else
    T.roleChains.foldl (fun acc c =>
      if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then acc.glue (prev c.1) 0 0
      else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
        acc.glue (revNFA (prev c.2.1)) 0 0
      else acc) acc

/-- Every constructed role NFA satisfies `edges.length + 3 ≤ 3 * numStates`. -/
theorem buildRoleNFAsUpTo_edges_le (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (k r : ℕ) :
    (buildRoleNFAsUpTo T rank dir k r).edges.length + 3 ≤
      3 * (buildRoleNFAsUpTo T rank dir k r).numStates := by
  induction k generalizing r with
  | zero => simp [buildRoleNFAsUpTo_eq1, singleRoleNFA_def]
  | succ k ih =>
    have hrev : ∀ A : RoleNFA, A.edges.length + 3 ≤ 3 * A.numStates →
        (revNFA A).edges.length + 3 ≤ 3 * (revNFA A).numStates := fun A h => by
      simpa [revNFA_def] using h
    have hfold : ∀ {α : Type} (l : List α) (f : RoleNFA → α → RoleNFA),
        (∀ acc x, acc.edges.length + 4 ≤ 3 * acc.numStates →
          (f acc x).edges.length + 4 ≤ 3 * (f acc x).numStates) →
        ∀ acc, acc.edges.length + 4 ≤ 3 * acc.numStates →
          (l.foldl f acc).edges.length + 4 ≤ 3 * (l.foldl f acc).numStates := by
      intro α l f hstep
      induction l with
      | nil => intro acc h; exact h
      | cons a tl ihL => intro acc h; exact ihL (f acc a) (hstep acc a h)
    have heven : ∀ e,
        (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).edges.length + 3 ≤
          3 * (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).numStates := by
      intro e
      have hbase : (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).edges.length + 4 ≤
          3 * (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).numStates := by
        dsimp only [buildBaseEvenNFA_def]
        refine hfold T.roleChains _ (fun acc c hacc => by
          split_ifs
          · exact glueSeq_edges_bound hacc (ih c.1) (ih c.2.1)
          · exact glueSeq_edges_bound hacc (hrev _ (ih c.2.1)) (hrev _ (ih c.1))
          · exact hacc) _ (hfold T.base.axioms _ (fun acc ax hacc => by
          cases ax with
          | roleSub s t =>
            dsimp only; split_ifs
            · exact glue_edges_bound hacc (ih s)
            · exact glue_edges_bound hacc (hrev _ (ih s))
            · exact hacc
          | _ => exact hacc) (singleRoleNFA e) (by simp [singleRoleNFA_def]))
      dsimp only [buildEvenNFA_def]
      have ha1 : (if (T.base.axioms.contains (.roleSub (invRole e) e) ||
            T.base.axioms.contains (.roleSub e (invRole e))) = true then
          (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).glue
            (revNFA (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e)) 0 1
          else buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).edges.length + 4 ≤
          3 * (if (T.base.axioms.contains (.roleSub (invRole e) e) ||
            T.base.axioms.contains (.roleSub e (invRole e))) = true then
          (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).glue
            (revNFA (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e)) 0 1
          else buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).numStates := by
        split_ifs
        · exact glue_edges_bound hbase (hrev _ (by omega))
        · exact hbase
      have ha2 : ∀ acc : RoleNFA, acc.edges.length + 4 ≤ 3 * acc.numStates →
          (selfLoopChains T rank dir k (buildRoleNFAsUpTo T rank dir k) e acc).edges.length + 4 ≤
          3 * (selfLoopChains T rank dir k (buildRoleNFAsUpTo T rank dir k) e acc).numStates := by
        intro acc hacc
        unfold selfLoopChains
        cases dir e <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hfold T.roleChains _ (fun a c ha => by
            split_ifs
            · exact glue_edges_bound ha (ih c.1)
            · exact glue_edges_bound ha (hrev _ (ih c.2.1))
            · exact ha) acc hacc
        · exact hfold T.roleChains _ (fun a c ha => by
            split_ifs
            · exact glue_edges_bound ha (ih c.2.1)
            · exact glue_edges_bound ha (hrev _ (ih c.1))
            · exact ha) acc hacc
      have hpre :
          let a1 := if (T.base.axioms.contains (.roleSub (invRole e) e) ||
              T.base.axioms.contains (.roleSub e (invRole e))) = true then
            (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).glue
              (revNFA (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e)) 0 1
            else buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e
          let a2 := if (T.base.axioms.contains (.roleSub (invRole e) e) ||
              T.base.axioms.contains (.roleSub e (invRole e))) = true then a1
            else selfLoopChains T rank dir k (buildRoleNFAsUpTo T rank dir k) e a1
          a2.edges.length + 4 ≤ 3 * a2.numStates := by
        dsimp only
        cases hs : (T.base.axioms.contains (.roleSub (invRole e) e) ||
            T.base.axioms.contains (.roleSub e (invRole e))) with
        | true =>
          simp only [↓reduceIte]
          simpa only [hs, ↓reduceIte] using ha1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ha2 _ (by simpa only [hs, Bool.false_eq_true, ↓reduceIte] using ha1)
      dsimp only [selfLoopChains] at hpre
      by_cases htr : T.roleChains.contains (e, e, e) ||
          T.roleChains.contains (invRole e, invRole e, invRole e)
      · simp only [htr, ↓reduceIte, List.length_cons] at hpre ⊢; omega
      · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hpre ⊢; omega
    dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]
    split_ifs
    · exact ih r
    · exact heven r
    · exact hrev _ (heven (invRole r))
    · simp [singleRoleNFA_def]
    · simp [singleRoleNFA_def]

/-- Every role label appearing on an edge of `buildRoleNFAsUpTo` lies in `T.base.roles`. -/
theorem buildRoleNFAsUpTo_labels_mem {T : HornSROIQTBox} (hwf : T.WellFormed)
    (rank : ℕ → ℕ) (dir : ℕ → Bool) (k r : ℕ) (hr : r ∈ T.base.roles) :
    ∀ e ∈ (buildRoleNFAsUpTo T rank dir k r).edges,
      match e.2.1 with | none => True | some s => s ∈ T.base.roles := by
  have hgen : ∀ k r, r ∈ T.base.roles →
      ∀ e ∈ (buildRoleNFAsUpTo T rank dir k r).edges,
        match e.2.1 with | none => True | some s => s ∈ T.base.roles := by
    intro k
    induction k with
    | zero =>
      intro r hr e he
      simp only [buildRoleNFAsUpTo_eq1, singleRoleNFA_def, List.mem_singleton] at he
      subst he; exact hr
    | succ k ih =>
      have hrev : ∀ A : RoleNFA,
          (∀ e ∈ A.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
          ∀ e ∈ (revNFA A).edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles := by
        intro A hA e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        have := hA e' he'
        cases hl : e'.2.1 with
        | none => trivial
        | some s => rw [hl] at this; exact hwf.1.2.2.1 s this
      have hglue : ∀ (acc sub : RoleNFA) (src dst : ℕ),
          (∀ e ∈ acc.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
          (∀ e ∈ sub.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
          ∀ e ∈ (acc.glue sub src dst).edges,
            match e.2.1 with | none => True | some s => s ∈ T.base.roles := by
        intro acc sub src dst h1 h2 e he
        simp only [RoleNFA.glue_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          shiftEdges_def, List.mem_map] at he
        rcases he with (h | (heq | heq)) | ⟨e', he', rfl⟩
        · exact h1 e h
        · rw [heq]; trivial
        · rw [heq]; trivial
        · exact h2 e' he'
      have hglueSeq : ∀ (acc s1 s2 : RoleNFA) (src dst : ℕ),
          (∀ e ∈ acc.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
          (∀ e ∈ s1.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
          (∀ e ∈ s2.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
          ∀ e ∈ (acc.glueSeq s1 s2 src dst).edges,
            match e.2.1 with | none => True | some s => s ∈ T.base.roles := by
        intro acc s1 s2 src dst h1 h2 h3 e he
        simp only [RoleNFA.glueSeq_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          shiftEdges_def, List.mem_map] at he
        rcases he with ((h | (heq | heq | heq)) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
        · exact h1 e h
        · rw [heq]; trivial
        · rw [heq]; trivial
        · rw [heq]; trivial
        · exact h2 e' he'
        · exact h3 e' he'
      have hfold : ∀ {α : Type} (l : List α) (f : RoleNFA → α → RoleNFA),
          (∀ acc x, x ∈ l →
            (∀ e ∈ acc.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
            ∀ e ∈ (f acc x).edges,
              match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
          ∀ acc, (∀ e ∈ acc.edges, match e.2.1 with | none => True | some s => s ∈ T.base.roles) →
            ∀ e ∈ (l.foldl f acc).edges,
              match e.2.1 with | none => True | some s => s ∈ T.base.roles := by
        intro α l f hstep
        induction l with
        | nil => intro acc h; exact h
        | cons a tl ihL =>
          intro acc h
          exact ihL (fun acc' x hx => hstep acc' x (List.mem_cons_of_mem _ hx))
            (f acc a) (hstep acc a List.mem_cons_self h)
      have heven : ∀ e, e ∈ T.base.roles →
          ∀ ed ∈ (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).edges,
            match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
        intro e heR
        have hbase : ∀ ed ∈ (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).edges,
            match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
          dsimp only [buildBaseEvenNFA_def]
          refine hfold T.roleChains _ (fun acc c hc hacc => by
            have ⟨hc1, hc2, _⟩ := hwf.2.1 c hc
            split_ifs
            · exact hglueSeq _ _ _ _ _ hacc (ih c.1 hc1) (ih c.2.1 hc2)
            · exact hglueSeq _ _ _ _ _ hacc (hrev _ (ih c.2.1 hc2)) (hrev _ (ih c.1 hc1))
            · exact hacc) _ (hfold T.base.axioms _ (fun acc ax hax hacc => by
            have hwfAx := hwf.1.2.2.2 ax hax
            cases ax with
            | roleSub s t =>
              dsimp only; split_ifs
              · exact hglue _ _ _ _ hacc (ih s hwfAx.1)
              · exact hglue _ _ _ _ hacc (hrev _ (ih s hwfAx.1))
              · exact hacc
            | _ => exact hacc) (singleRoleNFA e) (fun ed hed => by
              simp only [singleRoleNFA_def, List.mem_singleton] at hed; subst hed; exact heR))
        dsimp only [buildEvenNFA_def]
        have ha1 : ∀ ed ∈ (if (T.base.axioms.contains (.roleSub (invRole e) e) ||
              T.base.axioms.contains (.roleSub e (invRole e))) = true then
            (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).glue
              (revNFA (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e)) 0 1
            else buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).edges,
            match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
          split_ifs
          · exact hglue _ _ _ _ hbase (hrev _ hbase)
          · exact hbase
        have ha2 : ∀ acc : RoleNFA,
            (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
            ∀ ed ∈ (selfLoopChains T rank dir k (buildRoleNFAsUpTo T rank dir k) e acc).edges,
              match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
          intro acc hacc
          unfold selfLoopChains
          cases dir e <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hfold T.roleChains _ (fun a c hc ha => by
              have ⟨hc1, hc2, _⟩ := hwf.2.1 c hc
              split_ifs
              · exact hglue _ _ _ _ ha (ih c.1 hc1)
              · exact hglue _ _ _ _ ha (hrev _ (ih c.2.1 hc2))
              · exact ha) acc hacc
          · exact hfold T.roleChains _ (fun a c hc ha => by
              have ⟨hc1, hc2, _⟩ := hwf.2.1 c hc
              split_ifs
              · exact hglue _ _ _ _ ha (ih c.2.1 hc2)
              · exact hglue _ _ _ _ ha (hrev _ (ih c.1 hc1))
              · exact ha) acc hacc
        have hpre :
            let a1 : RoleNFA :=
              if (T.base.axioms.contains (.roleSub (invRole e) e) ||
                  T.base.axioms.contains (.roleSub e (invRole e))) = true then
                (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).glue
                  (revNFA (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e)) 0 1
              else buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e
            let a2 : RoleNFA :=
              if (T.base.axioms.contains (.roleSub (invRole e) e) ||
                  T.base.axioms.contains (.roleSub e (invRole e))) = true then a1
              else if dir e then
                T.roleChains.foldl (fun acc c =>
                  if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
                    acc.glue (buildRoleNFAsUpTo T rank dir k c.2.1) 1 1
                  else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
                    acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1
                  else acc) a1
              else
                T.roleChains.foldl (fun acc c =>
                  if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
                    acc.glue (buildRoleNFAsUpTo T rank dir k c.1) 0 0
                  else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
                    acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0
                  else acc) a1
            ∀ ed ∈ a2.edges,
              match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
          dsimp only
          cases hs : (T.base.axioms.contains (.roleSub (invRole e) e) ||
              T.base.axioms.contains (.roleSub e (invRole e))) with
          | true =>
            simp only [↓reduceIte]
            simpa only [hs, ↓reduceIte] using ha1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ha2 _ (by simpa only [hs, Bool.false_eq_true, ↓reduceIte] using ha1)
        dsimp only at hpre
        intro ed hed
        by_cases htr : (T.roleChains.contains (e, e, e) ||
            T.roleChains.contains (invRole e, invRole e, invRole e)) = true
        · simp only [htr, ↓reduceIte] at hed
          rcases List.mem_cons.mp hed with rfl | htl
          · trivial
          · exact hpre ed htl
        · simp only [htr] at hed
          exact hpre ed hed
      intro r hr
      dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]
      split_ifs
      · exact ih r hr
      · exact heven r hr
      · exact hrev _ (heven (invRole r) (hwf.1.2.2.1 r hr))
      · intro ed hed; simp only [singleRoleNFA_def, List.mem_singleton] at hed; subst hed; exact hr
  exact hgen k r hr

/-- Size-guarded NFA cap ensuring every intermediate NFA stays bounded by `P` and uses only
role labels in `roles`. -/
@[expose]
def capNFA (roles : List ℕ) (P : ℕ) (A : RoleNFA) : RoleNFA :=
  if decide (A.numStates ≤ P) && decide (A.edges.length ≤ P) &&
     A.edges.all (fun e => decide (e.1 ≤ P) && decide (e.2.2 ≤ P) &&
       match e.2.1 with | none => true | some r => roles.contains r) then A
  else ⟨2, []⟩

/-- Lookup an NFA for role `r` in a table aligned with `roles`. -/
@[expose]
def lookupNFA (roles : List ℕ) (tbl : List RoleNFA) (r : ℕ) : RoleNFA :=
  match roles.idxOf? r with
  | some i => tbl.getD i (singleRoleNFA r)
  | none => singleRoleNFA r

/-- Guarded `buildBaseEvenNFA` reading from table `tbl`. -/
@[expose]
def buildBaseEvenNFAP (T : HornSROIQTBox) (vals : List ℕ) (P k : ℕ)
    (tbl : List RoleNFA) (e : ℕ) : RoleNFA :=
  let roles := T.base.roles
  let rank := rankFromVals T.evenRoles vals
  let prev := lookupNFA roles tbl
  let a0 := capNFA roles P (singleRoleNFA e)
  let a1 := T.base.axioms.foldl (fun acc ax =>
    match ax with
    | .roleSub s t =>
        if t == e && decide (rank s < k) then capNFA roles P (acc.glue (prev s) 0 1)
        else if t == invRole e && decide (rank s < k) then
          capNFA roles P (acc.glue (revNFA (prev s)) 0 1)
        else acc
    | _ => acc) a0
  T.roleChains.foldl (fun acc c =>
    let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
    if t == e && decide (rank r₁ < k) && decide (rank r₂ < k) then
      capNFA roles P (acc.glueSeq (prev r₁) (prev r₂) 0 1)
    else if t == invRole e && decide (rank r₁ < k) && decide (rank r₂ < k) then
      capNFA roles P (acc.glueSeq (revNFA (prev r₂)) (revNFA (prev r₁)) 0 1)
    else acc) a1

/-- Guarded `buildEvenNFA` reading from table `tbl`. -/
@[expose]
def buildEvenNFAP (T : HornSROIQTBox) (vals : List ℕ) (P k : ℕ)
    (tbl : List RoleNFA) (e : ℕ) : RoleNFA :=
  let roles := T.base.roles
  let rank := rankFromVals T.evenRoles vals
  let dir := dirFromVals T.evenRoles vals
  let prev := lookupNFA roles tbl
  let base := buildBaseEvenNFAP T vals P k tbl e
  let isSym := T.base.axioms.contains (.roleSub (invRole e) e) ||
               T.base.axioms.contains (.roleSub e (invRole e))
  let isTrans := T.roleChains.contains (e, e, e) ||
                 T.roleChains.contains (invRole e, invRole e, invRole e)
  let a1 := if isSym then capNFA roles P (base.glue (revNFA base) 0 1) else base
  let a2 := if isSym then a1
    else if dir e then
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₁ == e && decide (rank r₂ < k) then
          capNFA roles P (acc.glue (prev r₂) 1 1)
        else if t == invRole e && r₂ == invRole e && decide (rank r₁ < k) then
          capNFA roles P (acc.glue (revNFA (prev r₁)) 1 1)
        else acc) a1
    else
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₂ == e && decide (rank r₁ < k) then
          capNFA roles P (acc.glue (prev r₁) 0 0)
        else if t == invRole e && r₁ == invRole e && decide (rank r₂ < k) then
          capNFA roles P (acc.glue (revNFA (prev r₂)) 0 0)
        else acc) a1
  if isTrans then capNFA roles P ⟨a2.numStates, (1, none, 0) :: a2.edges⟩ else a2

/-- One rank step updating the role-NFA table for rank `k`. -/
@[expose]
def buildRoleNFATableStepP (T : HornSROIQTBox) (vals : List ℕ) (P : ℕ)
    (tbl : List RoleNFA) (k : ℕ) : List RoleNFA :=
  let rank := rankFromVals T.evenRoles vals
  T.base.roles.map fun r =>
    if rank r < k then capNFA T.base.roles P (lookupNFA T.base.roles tbl r)
    else if rank r = k then
      if r % 2 = 0 then buildEvenNFAP T vals P k tbl r
      else capNFA T.base.roles P (revNFA (buildEvenNFAP T vals P k tbl (invRole r)))
    else capNFA T.base.roles P (singleRoleNFA r)

/-- Bottom-up size-guarded role-NFA table for all roles in `T.base.roles` up to rank `B`. -/
@[expose]
def buildRoleNFATableP (T : HornSROIQTBox) (vals : List ℕ) (B P : ℕ) : List RoleNFA :=
  (List.range B).foldl (buildRoleNFATableStepP T vals P)
    (T.base.roles.map fun r => capNFA T.base.roles P (singleRoleNFA r))

private theorem capNFA_eq_self {roles : List ℕ} {P : ℕ} {A : RoleNFA}
    (hwf : A.WellFormed) (hn : A.numStates ≤ P) (he : A.edges.length ≤ P)
    (hlbl : ∀ e ∈ A.edges, match e.2.1 with | none => True | some r => r ∈ roles) :
    capNFA roles P A = A := by
  unfold capNFA
  have h1 : decide (A.numStates ≤ P) = true := decide_eq_true hn
  have h2 : decide (A.edges.length ≤ P) = true := decide_eq_true he
  have h3 : A.edges.all (fun e => decide (e.1 ≤ P) && decide (e.2.2 ≤ P) &&
      match e.2.1 with | none => true | some r => roles.contains r) = true := by
    rw [List.all_eq_true]
    intro e hed
    have ⟨hsrc, hdst⟩ := hwf.2 e hed
    have hl := hlbl e hed
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    cases h : e.2.1 with
    | none => rfl
    | some r => rw [h] at hl; simpa [List.contains_iff_mem] using hl
  simp only [h1, h2, h3, Bool.and_true, ↓reduceIte]

private theorem capNFA_eq_self_of_pow_le (roles : List ℕ) {P K : ℕ} (hKP : 3 * K ≤ P)
    (A : RoleNFA) (hA : A.WellFormed) (hn : A.numStates ≤ K)
    (he : A.edges.length + 3 ≤ 3 * A.numStates)
    (hlbl : ∀ e ∈ A.edges, match e.2.1 with | none => True | some s => s ∈ roles) :
    capNFA roles P A = A :=
  capNFA_eq_self hA (by omega) (by omega) hlbl

private theorem buildBaseEvenNFAP_eq {T : HornSROIQTBox} (hwf : T.WellFormed)
    (vals : List ℕ) (P k : ℕ) (prevTbl : List RoleNFA)
    (hMk2 : 3 * (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (k + 2) ≤ P)
    (hlookup : ∀ r ∈ T.base.roles,
      lookupNFA T.base.roles prevTbl r =
        buildRoleNFAsUpTo T (rankFromVals T.evenRoles vals) (dirFromVals T.evenRoles vals) k r) :
    ∀ e ∈ T.base.roles,
      buildBaseEvenNFAP T vals P k prevTbl e =
        buildBaseEvenNFA T (rankFromVals T.evenRoles vals) k
          (buildRoleNFAsUpTo T (rankFromVals T.evenRoles vals)
            (dirFromVals T.evenRoles vals) k) e := by
  let rank := rankFromVals T.evenRoles vals
  let dir := dirFromVals T.evenRoles vals
  let M := 4 * T.base.axioms.length + 6 * T.roleChains.length + 4
  have hM4 : 4 ≤ M := by omega
  have hP2 : 2 ≤ P := by
    have hpow : 4 ≤ M ^ (k + 2) := hM4.trans (Nat.le_self_pow (by omega) M)
    dsimp only [M] at hpow; omega
  have hBk : ∀ r, (buildRoleNFAsUpTo T rank dir k r).numStates ≤ M ^ (k + 1) :=
    buildRoleNFAsUpTo_numStates_le T rank dir k
  have hE_le := buildRoleNFAsUpTo_edges_le T rank dir k
  have hcap_wf := capNFA_eq_self_of_pow_le T.base.roles hMk2
  intro e heR
  have hwfSub : ∀ r, (buildRoleNFAsUpTo T rank dir k r).WellFormed :=
    fun r => (buildRoleNFAsUpTo_wellFormed hwf rank dir k r).1
  have hlblSub : ∀ r ∈ T.base.roles, ∀ ed ∈ (buildRoleNFAsUpTo T rank dir k r).edges,
      match ed.2.1 with | none => True | some s => s ∈ T.base.roles :=
    fun r hr => buildRoleNFAsUpTo_labels_mem hwf rank dir k r hr
  have hrevLbl : ∀ A : RoleNFA,
      (∀ ed ∈ A.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      ∀ ed ∈ (revNFA A).edges,
        match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
    intro A hA ed hed
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hed
    have := hA e' he'
    cases h : e'.2.1 with
    | none => trivial
    | some s => rw [h] at this; exact hwf.1.2.2.1 s this
  have hglueLbl : ∀ (acc sub : RoleNFA) (src dst : ℕ),
      (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      (∀ ed ∈ sub.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      ∀ ed ∈ (acc.glue sub src dst).edges,
        match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
    intro acc sub src dst h1 h2 ed hed
    simp only [RoleNFA.glue_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      shiftEdges_def, List.mem_map] at hed
    rcases hed with (h | (rfl | rfl)) | ⟨e', he', rfl⟩
    · exact h1 ed h
    · trivial
    · trivial
    · exact h2 e' he'
  have hglueSeqLbl : ∀ (acc s1 s2 : RoleNFA) (src dst : ℕ),
      (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      (∀ ed ∈ s1.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      (∀ ed ∈ s2.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      ∀ ed ∈ (acc.glueSeq s1 s2 src dst).edges,
        match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
    intro acc s1 s2 src dst h1 h2 h3 ed hed
    simp only [RoleNFA.glueSeq_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      shiftEdges_def, List.mem_map] at hed
    rcases hed with ((h | (rfl | rfl | rfl)) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
    · exact h1 ed h
    · trivial
    · trivial
    · trivial
    · exact h2 e' he'
    · exact h3 e' he'
  -- Prove foldl agreement with invariant `(wf, numStates ≤ bound, edges + 4 ≤ 3*states, lbl)`
  have hfold_eq : ∀ {α : Type} (l : List α) (fP f : RoleNFA → α → RoleNFA)
      (stepB : ℕ) (B0 : ℕ) (acc : RoleNFA),
      B0 + l.length * stepB ≤ M ^ (k + 2) →
      acc.WellFormed → acc.numStates ≤ B0 → acc.edges.length + 4 ≤ 3 * acc.numStates →
      (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      (∀ a x, x ∈ l → a.WellFormed → a.numStates + stepB ≤ M ^ (k + 2) →
        a.edges.length + 4 ≤ 3 * a.numStates →
        (∀ ed ∈ a.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
        fP a x = f a x ∧ (f a x).WellFormed ∧ (f a x).numStates ≤ a.numStates + stepB ∧
        (f a x).edges.length + 4 ≤ 3 * (f a x).numStates ∧
        (∀ ed ∈ (f a x).edges,
          match ed.2.1 with | none => True | some s => s ∈ T.base.roles)) →
      l.foldl fP acc = l.foldl f acc ∧
      (l.foldl f acc).WellFormed ∧
      (l.foldl f acc).numStates ≤ B0 + l.length * stepB ∧
      (l.foldl f acc).edges.length + 4 ≤ 3 * (l.foldl f acc).numStates ∧
      (∀ ed ∈ (l.foldl f acc).edges,
        match ed.2.1 with | none => True | some s => s ∈ T.base.roles) := by
    intro α l fP f stepB
    induction l with
    | nil => intro B0 acc _ h1 h2 h3 h4 _; exact ⟨rfl, h1, by simpa using h2, h3, h4⟩
    | cons x tl ihL =>
      intro B0 acc hB h1 h2 h3 h4 hstep
      simp only [List.length_cons] at hB
      have hx := hstep acc x List.mem_cons_self h1 (by nlinarith) h3 h4
      obtain ⟨heq, hwfx, hnx, hex, hlx⟩ := hx
      simp only [List.foldl_cons, heq]
      have hrec := ihL (B0 + stepB) (f acc x) (by nlinarith) hwfx (by omega) hex hlx
        (fun a y hy => hstep a y (List.mem_cons_of_mem _ hy))
      exact ⟨hrec.1, hrec.2.1, by simp only [List.length_cons]; nlinarith [hrec.2.2.1],
        hrec.2.2.2.1, hrec.2.2.2.2⟩
  dsimp only [buildBaseEvenNFAP, buildBaseEvenNFA_def]
  have ha0 : capNFA T.base.roles P (singleRoleNFA e) = singleRoleNFA e :=
    capNFA_eq_self (singleRoleNFA_wellFormed e) hP2 (by simp [singleRoleNFA_def]; omega)
      (fun ed hed => by
        simp only [singleRoleNFA_def, List.mem_singleton] at hed; subst hed; exact heR)
  rw [ha0]
  have hM1 : 1 ≤ M ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hB_tot : 2 + T.base.axioms.length * M ^ (k + 1) +
      T.roleChains.length * (2 * M ^ (k + 1)) ≤ M ^ (k + 2) := by
    have : M ^ (k + 2) = (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) *
        M ^ (k + 1) := by rw [pow_succ']
    nlinarith
  have hf1 := hfold_eq T.base.axioms
    (fun acc ax => match ax with
      | .roleSub s t =>
        if t == e && decide (rankFromVals T.evenRoles vals s < k) then
          capNFA T.base.roles P (acc.glue (lookupNFA T.base.roles prevTbl s) 0 1)
        else if t == invRole e && decide (rankFromVals T.evenRoles vals s < k) then
          capNFA T.base.roles P (acc.glue (revNFA (lookupNFA T.base.roles prevTbl s)) 0 1)
        else acc
      | _ => acc)
    (fun acc ax => match ax with
      | .roleSub s t =>
        if t == e && decide (rank s < k) then
          acc.glue (buildRoleNFAsUpTo T rank dir k s) 0 1
        else if t == invRole e && decide (rank s < k) then
          acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k s)) 0 1
        else acc
      | _ => acc)
    (M ^ (k + 1)) 2 (singleRoleNFA e) (by omega)
    (singleRoleNFA_wellFormed e) (by simp [singleRoleNFA_def]) (by simp [singleRoleNFA_def])
    (fun ed hed => by
      simp only [singleRoleNFA_def, List.mem_singleton] at hed; subst hed; exact heR)
    (fun a ax hax hwa hna hea hla => by
      cases ax with
      | roleSub s t =>
        have hsR := (hwf.1.2.2.2 _ hax).1
        dsimp only [rank]; split_ifs
        · rw [hlookup s hsR]
          have hw' := RoleNFA.glue_wellFormed (src := 0) (dst := 1) hwa (hwfSub s)
            (by have := hwa.1; omega) (by have := hwa.1; omega)
          have hn' : (a.glue (buildRoleNFAsUpTo T rank dir k s) 0 1).numStates ≤
              a.numStates + M ^ (k + 1) := by
            simp only [RoleNFA.glue_def]; have := hBk s; omega
          have he' := glue_edges_bound (src := 0) (dst := 1) hea (hE_le s)
          have hl' := hglueLbl _ _ 0 1 hla (hlblSub s hsR)
          exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
        · rw [hlookup s hsR]
          have hw' := RoleNFA.glue_wellFormed (src := 0) (dst := 1) hwa
            (revNFA_wellFormed (hwfSub s))
            (by have := hwa.1; omega) (by have := hwa.1; omega)
          have hn' : (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k s)) 0 1).numStates ≤
              a.numStates + M ^ (k + 1) := by
            simp only [RoleNFA.glue_def, revNFA_def]; have := hBk s; omega
          have he' : (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k s)) 0 1).edges.length + 4 ≤
              3 * (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k s)) 0 1).numStates :=
            glue_edges_bound (src := 0) (dst := 1) hea
              (by simpa [revNFA_def] using hE_le s)
          have hl' := hglueLbl _ _ 0 1 hla (hrevLbl _ (hlblSub s hsR))
          exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
        · exact ⟨rfl, hwa, Nat.le_add_right _ _, hea, hla⟩
      | _ => exact ⟨rfl, hwa, Nat.le_add_right _ _, hea, hla⟩)
  have hf2 := hfold_eq T.roleChains
    (fun acc c =>
      if c.2.2 == e && decide (rankFromVals T.evenRoles vals c.1 < k) &&
          decide (rankFromVals T.evenRoles vals c.2.1 < k) then
        capNFA T.base.roles P (acc.glueSeq (lookupNFA T.base.roles prevTbl c.1)
          (lookupNFA T.base.roles prevTbl c.2.1) 0 1)
      else if c.2.2 == invRole e && decide (rankFromVals T.evenRoles vals c.1 < k) &&
          decide (rankFromVals T.evenRoles vals c.2.1 < k) then
        capNFA T.base.roles P (acc.glueSeq (revNFA (lookupNFA T.base.roles prevTbl c.2.1))
          (revNFA (lookupNFA T.base.roles prevTbl c.1)) 0 1)
      else acc)
    (fun acc c =>
      if c.2.2 == e && decide (rank c.1 < k) && decide (rank c.2.1 < k) then
        acc.glueSeq (buildRoleNFAsUpTo T rank dir k c.1)
          (buildRoleNFAsUpTo T rank dir k c.2.1) 0 1
      else if c.2.2 == invRole e && decide (rank c.1 < k) && decide (rank c.2.1 < k) then
        acc.glueSeq (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1))
          (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 0 1
      else acc)
    (2 * M ^ (k + 1)) (2 + T.base.axioms.length * M ^ (k + 1)) _ (by omega)
    hf1.2.1 hf1.2.2.1 hf1.2.2.2.1 hf1.2.2.2.2
    (fun a c hc hwa hna hea hla => by
      have ⟨hc1, hc2, _⟩ := hwf.2.1 c hc
      dsimp only [rank]; split_ifs
      · rw [hlookup c.1 hc1, hlookup c.2.1 hc2]
        have hw' := RoleNFA.glueSeq_wellFormed (src := 0) (dst := 1) hwa
          (hwfSub c.1) (hwfSub c.2.1)
          (by have := hwa.1; omega) (by have := hwa.1; omega)
        have hn' : (a.glueSeq (buildRoleNFAsUpTo T rank dir k c.1)
            (buildRoleNFAsUpTo T rank dir k c.2.1) 0 1).numStates ≤
            a.numStates + 2 * M ^ (k + 1) := by
          simp only [RoleNFA.glueSeq_def]; have := hBk c.1; have := hBk c.2.1; omega
        have he' := glueSeq_edges_bound (src := 0) (dst := 1) hea (hE_le c.1) (hE_le c.2.1)
        have hl' := hglueSeqLbl _ _ _ 0 1 hla (hlblSub c.1 hc1) (hlblSub c.2.1 hc2)
        exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
      · rw [hlookup c.1 hc1, hlookup c.2.1 hc2]
        have hw' := RoleNFA.glueSeq_wellFormed (src := 0) (dst := 1) hwa
          (revNFA_wellFormed (hwfSub c.2.1)) (revNFA_wellFormed (hwfSub c.1))
          (by have := hwa.1; omega) (by have := hwa.1; omega)
        have hn' : (a.glueSeq (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1))
            (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 0 1).numStates ≤
            a.numStates + 2 * M ^ (k + 1) := by
          simp only [RoleNFA.glueSeq_def, revNFA_def]; have := hBk c.1; have := hBk c.2.1; omega
        have he' : (a.glueSeq (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1))
            (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 0 1).edges.length + 4 ≤
            3 * (a.glueSeq (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1))
              (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 0 1).numStates :=
          glueSeq_edges_bound (src := 0) (dst := 1) hea
            (by simpa [revNFA_def] using hE_le c.2.1) (by simpa [revNFA_def] using hE_le c.1)
        have hl' := hglueSeqLbl _ _ _ 0 1 hla (hrevLbl _ (hlblSub c.2.1 hc2))
          (hrevLbl _ (hlblSub c.1 hc1))
        exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
      · exact ⟨rfl, hwa, Nat.le_add_right _ _, hea, hla⟩)
  exact (congrArg (fun a1 => T.roleChains.foldl (fun acc c =>
    if c.2.2 == e && decide (rankFromVals T.evenRoles vals c.1 < k) &&
        decide (rankFromVals T.evenRoles vals c.2.1 < k) then
      capNFA T.base.roles P (acc.glueSeq (lookupNFA T.base.roles prevTbl c.1)
        (lookupNFA T.base.roles prevTbl c.2.1) 0 1)
    else if c.2.2 == invRole e && decide (rankFromVals T.evenRoles vals c.1 < k) &&
        decide (rankFromVals T.evenRoles vals c.2.1 < k) then
      capNFA T.base.roles P (acc.glueSeq (revNFA (lookupNFA T.base.roles prevTbl c.2.1))
        (revNFA (lookupNFA T.base.roles prevTbl c.1)) 0 1)
    else acc) a1) hf1.1).trans hf2.1

private theorem buildEvenNFAP_eq {T : HornSROIQTBox} (hwf : T.WellFormed)
    (vals : List ℕ) (P k : ℕ) (prevTbl : List RoleNFA)
    (hMk2 : 3 * (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (k + 2) ≤ P)
    (hlookup : ∀ r ∈ T.base.roles,
      lookupNFA T.base.roles prevTbl r =
        buildRoleNFAsUpTo T (rankFromVals T.evenRoles vals) (dirFromVals T.evenRoles vals) k r) :
    ∀ e ∈ T.base.roles,
      buildEvenNFAP T vals P k prevTbl e =
        buildEvenNFA T (rankFromVals T.evenRoles vals) (dirFromVals T.evenRoles vals) k
          (buildRoleNFAsUpTo T (rankFromVals T.evenRoles vals)
            (dirFromVals T.evenRoles vals) k) e := by
  let rank := rankFromVals T.evenRoles vals
  let dir := dirFromVals T.evenRoles vals
  let M := 4 * T.base.axioms.length + 6 * T.roleChains.length + 4
  have hM4 : 4 ≤ M := by omega
  have hBk : ∀ r, (buildRoleNFAsUpTo T rank dir k r).numStates ≤ M ^ (k + 1) :=
    buildRoleNFAsUpTo_numStates_le T rank dir k
  have hE_le := buildRoleNFAsUpTo_edges_le T rank dir k
  have hcap_wf := capNFA_eq_self_of_pow_le T.base.roles hMk2
  have hbase_eq := buildBaseEvenNFAP_eq hwf vals P k prevTbl hMk2 hlookup
  intro e heR
  have hwfSub : ∀ r, (buildRoleNFAsUpTo T rank dir k r).WellFormed :=
    fun r => (buildRoleNFAsUpTo_wellFormed hwf rank dir k r).1
  have hlblSub : ∀ r ∈ T.base.roles, ∀ ed ∈ (buildRoleNFAsUpTo T rank dir k r).edges,
      match ed.2.1 with | none => True | some s => s ∈ T.base.roles :=
    fun r hr => buildRoleNFAsUpTo_labels_mem hwf rank dir k r hr
  have hrevLbl : ∀ A : RoleNFA,
      (∀ ed ∈ A.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      ∀ ed ∈ (revNFA A).edges,
        match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
    intro A hA ed hed
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hed
    have := hA e' he'
    cases h : e'.2.1 with
    | none => trivial
    | some s => rw [h] at this; exact hwf.1.2.2.1 s this
  have hglueLbl : ∀ (acc sub : RoleNFA) (src dst : ℕ),
      (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      (∀ ed ∈ sub.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      ∀ ed ∈ (acc.glue sub src dst).edges,
        match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
    intro acc sub src dst h1 h2 ed hed
    simp only [RoleNFA.glue_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      shiftEdges_def, List.mem_map] at hed
    rcases hed with (h | (rfl | rfl)) | ⟨e', he', rfl⟩
    · exact h1 ed h
    · trivial
    · trivial
    · exact h2 e' he'
  have hbase_wf : (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).WellFormed :=
    (buildBaseEvenNFA_spec T rank k (buildRoleNFAsUpTo T rank dir k) hwfSub e).1.1
  have hbase_n : (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).numStates ≤
      2 + T.base.axioms.length * M ^ (k + 1) + T.roleChains.length * (2 * M ^ (k + 1)) := by
    have hfold_n : ∀ {α : Type} (l : List α) (f : RoleNFA → α → RoleNFA) (step : ℕ),
        (∀ acc x, (f acc x).numStates ≤ acc.numStates + step) →
        ∀ acc, (l.foldl f acc).numStates ≤ acc.numStates + l.length * step := by
      intro α l f step hstep
      induction l with
      | nil => intro acc; simp
      | cons a tl ihL =>
        intro acc; simp only [List.foldl_cons, List.length_cons]
        have := ihL (f acc a); have := hstep acc a; nlinarith
    dsimp only [buildBaseEvenNFA_def]
    refine (hfold_n T.roleChains _ (2 * M ^ (k + 1)) (fun a c => by
      split_ifs
      · simp only [RoleNFA.glueSeq_def]; have := hBk c.1; have := hBk c.2.1; omega
      · simp only [RoleNFA.glueSeq_def, revNFA_def]; have := hBk c.1; have := hBk c.2.1; omega
      · exact Nat.le_add_right _ _) _).trans (Nat.add_le_add_right ?_ _)
    exact (hfold_n T.base.axioms _ (M ^ (k + 1)) (fun a ax => by
      cases ax with
      | roleSub s t =>
        dsimp only; split_ifs
        · simp only [RoleNFA.glue_def]; have := hBk s; omega
        · simp only [RoleNFA.glue_def, revNFA_def]; have := hBk s; omega
        · exact Nat.le_add_right _ _
      | _ => exact Nat.le_add_right _ _) (singleRoleNFA e))
  have hbase_e :
      (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).edges.length + 4 ≤
      3 * (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).numStates := by
    have hfold_e : ∀ {α : Type} (l : List α) (f : RoleNFA → α → RoleNFA),
        (∀ acc x, acc.edges.length + 4 ≤ 3 * acc.numStates →
          (f acc x).edges.length + 4 ≤ 3 * (f acc x).numStates) →
        ∀ acc, acc.edges.length + 4 ≤ 3 * acc.numStates →
          (l.foldl f acc).edges.length + 4 ≤ 3 * (l.foldl f acc).numStates := by
      intro α l f hstep
      induction l with
      | nil => intro acc h; exact h
      | cons a tl ihL => intro acc h; exact ihL (f acc a) (hstep acc a h)
    dsimp only [buildBaseEvenNFA_def]
    refine hfold_e T.roleChains _ (fun a c ha => by
      split_ifs
      · exact glueSeq_edges_bound ha (hE_le c.1) (hE_le c.2.1)
      · exact glueSeq_edges_bound ha (by simpa [revNFA_def] using hE_le c.2.1)
          (by simpa [revNFA_def] using hE_le c.1)
      · exact ha) _ (hfold_e T.base.axioms _ (fun a ax ha => by
      cases ax with
      | roleSub s t =>
        dsimp only; split_ifs
        · exact glue_edges_bound ha (hE_le s)
        · exact glue_edges_bound ha (by simpa [revNFA_def] using hE_le s)
        · exact ha
      | _ => exact ha) (singleRoleNFA e) (by simp [singleRoleNFA_def]))
  have hbase_l : ∀ ed ∈ (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).edges,
      match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
    have hfold_l : ∀ {α : Type} (l : List α) (f : RoleNFA → α → RoleNFA),
        (∀ acc x, x ∈ l →
          (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
          ∀ ed ∈ (f acc x).edges,
            match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
        ∀ acc,
          (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
          ∀ ed ∈ (l.foldl f acc).edges,
            match ed.2.1 with | none => True | some s => s ∈ T.base.roles := by
      intro α l f hstep
      induction l with
      | nil => intro acc h; exact h
      | cons a tl ihL =>
        intro acc h
        exact ihL (fun a' x hx => hstep a' x (List.mem_cons_of_mem _ hx))
          (f acc a) (hstep acc a List.mem_cons_self h)
    dsimp only [buildBaseEvenNFA_def]
    refine hfold_l T.roleChains _ (fun a c hc ha => by
      have ⟨hc1, hc2, _⟩ := hwf.2.1 c hc
      split_ifs
      · intro ed hed
        simp only [RoleNFA.glueSeq_def, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, shiftEdges_def, List.mem_map] at hed
        rcases hed with ((h | (rfl | rfl | rfl)) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
        · exact ha ed h
        · trivial
        · trivial
        · trivial
        · exact hlblSub c.1 hc1 e' he'
        · exact hlblSub c.2.1 hc2 e' he'
      · intro ed hed
        simp only [RoleNFA.glueSeq_def, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, shiftEdges_def, List.mem_map] at hed
        rcases hed with ((h | (rfl | rfl | rfl)) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
        · exact ha ed h
        · trivial
        · trivial
        · trivial
        · exact hrevLbl _ (hlblSub c.2.1 hc2) e' he'
        · exact hrevLbl _ (hlblSub c.1 hc1) e' he'
      · exact ha) _ (hfold_l T.base.axioms _ (fun a ax hax ha => by
      cases ax with
      | roleSub s t =>
        have hsR := (hwf.1.2.2.2 _ hax).1
        dsimp only; split_ifs
        · exact hglueLbl _ _ _ _ ha (hlblSub s hsR)
        · exact hglueLbl _ _ _ _ ha (hrevLbl _ (hlblSub s hsR))
        · exact ha
      | _ => exact ha) (singleRoleNFA e) (fun ed hed => by
        simp only [singleRoleNFA_def, List.mem_singleton] at hed; subst hed; exact heR))
  have hM1 : 1 ≤ M ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hMexp : M ^ (k + 2) =
      (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) * M ^ (k + 1) := by
    rw [pow_succ']
  have h2base : 2 * (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).numStates ≤
      M ^ (k + 2) := by nlinarith
  have hfold_loop : ∀ (l : List (ℕ × ℕ × ℕ)) (fP f : RoleNFA → ℕ × ℕ × ℕ → RoleNFA)
      (B0 : ℕ) (acc : RoleNFA),
      B0 + l.length * M ^ (k + 1) ≤ M ^ (k + 2) →
      acc.WellFormed → acc.numStates ≤ B0 → acc.edges.length + 4 ≤ 3 * acc.numStates →
      (∀ ed ∈ acc.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
      (∀ a c, c ∈ l → a.WellFormed → a.numStates + M ^ (k + 1) ≤ M ^ (k + 2) →
        a.edges.length + 4 ≤ 3 * a.numStates →
        (∀ ed ∈ a.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) →
        fP a c = f a c ∧ (f a c).WellFormed ∧ (f a c).numStates ≤ a.numStates + M ^ (k + 1) ∧
        (f a c).edges.length + 4 ≤ 3 * (f a c).numStates ∧
        (∀ ed ∈ (f a c).edges,
          match ed.2.1 with | none => True | some s => s ∈ T.base.roles)) →
      l.foldl fP acc = l.foldl f acc ∧
      (l.foldl f acc).WellFormed ∧
      (l.foldl f acc).numStates ≤ B0 + l.length * M ^ (k + 1) ∧
      (l.foldl f acc).edges.length + 4 ≤ 3 * (l.foldl f acc).numStates ∧
      (∀ ed ∈ (l.foldl f acc).edges,
        match ed.2.1 with | none => True | some s => s ∈ T.base.roles) := by
    intro l fP f
    induction l with
    | nil => intro B0 acc _ h1 h2 h3 h4 _; exact ⟨rfl, h1, by simpa using h2, h3, h4⟩
    | cons x tl ihL =>
      intro B0 acc hB h1 h2 h3 h4 hstep
      simp only [List.length_cons] at hB
      have hx := hstep acc x List.mem_cons_self h1 (by nlinarith) h3 h4
      obtain ⟨heq, hwfx, hnx, hex, hlx⟩ := hx
      simp only [List.foldl_cons, heq]
      have hrec := ihL (B0 + M ^ (k + 1)) (f acc x) (by nlinarith) hwfx (by omega) hex hlx
        (fun a y hy => hstep a y (List.mem_cons_of_mem _ hy))
      exact ⟨hrec.1, hrec.2.1, by simp only [List.length_cons]; nlinarith [hrec.2.2.1],
        hrec.2.2.2.1, hrec.2.2.2.2⟩
  dsimp only [buildEvenNFAP, buildEvenNFA_def]
  rw [hbase_eq e heR]
  set base := buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e
  have ha2_eq : ∀ (isSym : Bool),
      let a1P := if isSym then capNFA T.base.roles P (base.glue (revNFA base) 0 1) else base
      let a1 := if isSym then base.glue (revNFA base) 0 1 else base
      let a2P := if isSym then a1P else if dir e then
        T.roleChains.foldl (fun acc c =>
          if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
            capNFA T.base.roles P (acc.glue (lookupNFA T.base.roles prevTbl c.2.1) 1 1)
          else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
            capNFA T.base.roles P (acc.glue (revNFA (lookupNFA T.base.roles prevTbl c.1)) 1 1)
          else acc) a1P
        else
        T.roleChains.foldl (fun acc c =>
          if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
            capNFA T.base.roles P (acc.glue (lookupNFA T.base.roles prevTbl c.1) 0 0)
          else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
            capNFA T.base.roles P
              (acc.glue (revNFA (lookupNFA T.base.roles prevTbl c.2.1)) 0 0)
          else acc) a1P
      let a2 := if isSym then a1 else if dir e then
        T.roleChains.foldl (fun acc c =>
          if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
            acc.glue (buildRoleNFAsUpTo T rank dir k c.2.1) 1 1
          else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
            acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1
          else acc) a1
        else
        T.roleChains.foldl (fun acc c =>
          if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
            acc.glue (buildRoleNFAsUpTo T rank dir k c.1) 0 0
          else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
            acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0
          else acc) a1
      a2P = a2 ∧ a2.WellFormed ∧ a2.numStates ≤ M ^ (k + 2) ∧
      a2.edges.length + 4 ≤ 3 * a2.numStates ∧
      (∀ ed ∈ a2.edges, match ed.2.1 with | none => True | some s => s ∈ T.base.roles) := by
    intro isSym
    cases isSym with
    | true =>
      simp only [↓reduceIte]
      have hbase2 : 2 ≤ base.numStates := hbase_wf.1
      have hw1 := RoleNFA.glue_wellFormed (src := 0) (dst := 1) hbase_wf
        (revNFA_wellFormed hbase_wf) (by omega) (by omega)
      have hn1 : (base.glue (revNFA base) 0 1).numStates ≤ M ^ (k + 2) := by
        simp only [RoleNFA.glue_def, revNFA_def]; omega
      have he1 : (base.glue (revNFA base) 0 1).edges.length + 4 ≤
          3 * (base.glue (revNFA base) 0 1).numStates :=
        glue_edges_bound (src := 0) (dst := 1) hbase_e
          (by simp only [revNFA_def, List.length_map]; omega)
      have hl1 := hglueLbl _ _ 0 1 hbase_l (hrevLbl _ hbase_l)
      exact ⟨hcap_wf _ hw1 hn1 (Nat.le_of_succ_le he1) hl1, hw1, hn1, he1, hl1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hde : dir e with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hfold_loop T.roleChains
          (fun acc c =>
            if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
              capNFA T.base.roles P (acc.glue (lookupNFA T.base.roles prevTbl c.2.1) 1 1)
            else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
              capNFA T.base.roles P
                (acc.glue (revNFA (lookupNFA T.base.roles prevTbl c.1)) 1 1)
            else acc)
          (fun acc c =>
            if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
              acc.glue (buildRoleNFAsUpTo T rank dir k c.2.1) 1 1
            else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
              acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1
            else acc)
          (2 + T.base.axioms.length * M ^ (k + 1) + T.roleChains.length * (2 * M ^ (k + 1)))
          base (by nlinarith) hbase_wf hbase_n hbase_e hbase_l
          (fun a c hc hwa hna hea hla => by
            have ⟨hc1, hc2, _⟩ := hwf.2.1 c hc
            split_ifs
            · rw [hlookup c.2.1 hc2]
              have hwa2 : 2 ≤ a.numStates := hwa.1
              have hw' := RoleNFA.glue_wellFormed (src := 1) (dst := 1) hwa
                (hwfSub c.2.1) (by omega) (by omega)
              have hn' : (a.glue (buildRoleNFAsUpTo T rank dir k c.2.1) 1 1).numStates ≤
                  a.numStates + M ^ (k + 1) := by
                simp only [RoleNFA.glue_def]; have := hBk c.2.1; omega
              have he' := glue_edges_bound (src := 1) (dst := 1) hea (hE_le c.2.1)
              have hl' := hglueLbl _ _ 1 1 hla (hlblSub c.2.1 hc2)
              exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
            · rw [hlookup c.1 hc1]
              have hwa2 : 2 ≤ a.numStates := hwa.1
              have hw' := RoleNFA.glue_wellFormed (src := 1) (dst := 1) hwa
                (revNFA_wellFormed (hwfSub c.1)) (by omega) (by omega)
              have hn' :
                  (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1).numStates ≤
                  a.numStates + M ^ (k + 1) := by
                simp only [RoleNFA.glue_def, revNFA_def]; have := hBk c.1; omega
              have he' : (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1).edges.length +
                4 ≤
                3 * (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1).numStates :=
                glue_edges_bound (src := 1) (dst := 1) hea (by simpa [revNFA_def] using hE_le c.1)
              have hl' := hglueLbl _ _ 1 1 hla (hrevLbl _ (hlblSub c.1 hc1))
              exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
            · exact ⟨rfl, hwa, Nat.le_add_right _ _, hea, hla⟩)
        exact ⟨hf1, hf2, by nlinarith [hf3], hf4, hf5⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hfold_loop T.roleChains
          (fun acc c =>
            if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
              capNFA T.base.roles P (acc.glue (lookupNFA T.base.roles prevTbl c.1) 0 0)
            else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
              capNFA T.base.roles P
                (acc.glue (revNFA (lookupNFA T.base.roles prevTbl c.2.1)) 0 0)
            else acc)
          (fun acc c =>
            if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
              acc.glue (buildRoleNFAsUpTo T rank dir k c.1) 0 0
            else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
              acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0
            else acc)
          (2 + T.base.axioms.length * M ^ (k + 1) + T.roleChains.length * (2 * M ^ (k + 1)))
          base (by nlinarith) hbase_wf hbase_n hbase_e hbase_l
          (fun a c hc hwa hna hea hla => by
            have ⟨hc1, hc2, _⟩ := hwf.2.1 c hc
            split_ifs
            · rw [hlookup c.1 hc1]
              have hwa2 : 2 ≤ a.numStates := hwa.1
              have hw' := RoleNFA.glue_wellFormed (src := 0) (dst := 0) hwa
                (hwfSub c.1) (by omega) (by omega)
              have hn' : (a.glue (buildRoleNFAsUpTo T rank dir k c.1) 0 0).numStates ≤
                  a.numStates + M ^ (k + 1) := by
                simp only [RoleNFA.glue_def]; have := hBk c.1; omega
              have he' := glue_edges_bound (src := 0) (dst := 0) hea (hE_le c.1)
              have hl' := hglueLbl _ _ 0 0 hla (hlblSub c.1 hc1)
              exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
            · rw [hlookup c.2.1 hc2]
              have hwa2 : 2 ≤ a.numStates := hwa.1
              have hw' := RoleNFA.glue_wellFormed (src := 0) (dst := 0) hwa
                (revNFA_wellFormed (hwfSub c.2.1)) (by omega) (by omega)
              have hn' :
                  (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0).numStates ≤
                  a.numStates + M ^ (k + 1) := by
                simp only [RoleNFA.glue_def, revNFA_def]; have := hBk c.2.1; omega
              have he' : (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0).edges.length +
                4 ≤
                3 * (a.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0).numStates :=
                glue_edges_bound (src := 0) (dst := 0) hea (by simpa [revNFA_def] using hE_le c.2.1)
              have hl' := hglueLbl _ _ 0 0 hla (hrevLbl _ (hlblSub c.2.1 hc2))
              exact ⟨hcap_wf _ hw' (hn'.trans hna) (Nat.le_of_succ_le he') hl', hw', hn', he', hl'⟩
            · exact ⟨rfl, hwa, Nat.le_add_right _ _, hea, hla⟩)
        exact ⟨hf1, hf2, by nlinarith [hf3], hf4, hf5⟩
  obtain ⟨ha2_e, ha2_wf, ha2_n, ha2_ed, ha2_l⟩ :=
    ha2_eq (T.base.axioms.contains (.roleSub (invRole e) e) ||
      T.base.axioms.contains (.roleSub e (invRole e)))
  rw [ha2_e]
  by_cases htr : (T.roleChains.contains (e, e, e) ||
      T.roleChains.contains (invRole e, invRole e, invRole e)) = true
  · simp only [htr, ↓reduceIte]
    have h2le : 2 ≤ _ := ha2_wf.1
    refine hcap_wf _ ⟨ha2_wf.1, fun ed hed => ?_⟩ ha2_n
      (by simp only [List.length_cons]; omega) (fun ed hed => ?_)
    · rcases List.mem_cons.mp hed with rfl | htl
      · dsimp only; exact ⟨by omega, by omega⟩
      · exact ha2_wf.2 ed htl
    · rcases List.mem_cons.mp hed with rfl | htl
      · trivial
      · exact ha2_l ed htl
  · simp only [htr]
    rfl

/-- Exact agreement of `buildRoleNFATableP` with `buildRoleNFAs` when `P` dominates the
single-exponential NFA state/edge bound. -/
theorem buildRoleNFATableP_eq {T : HornSROIQTBox} (hwf : T.WellFormed)
    (vals : List ℕ) (B P : ℕ)
    (hP : 3 * (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (B + 1) ≤ P) :
    ∀ r ∈ T.base.roles,
      lookupNFA T.base.roles (buildRoleNFATableP T vals B P) r =
        buildRoleNFAs T (rankFromVals T.evenRoles vals) (dirFromVals T.evenRoles vals) B r := by
  let rank := rankFromVals T.evenRoles vals
  let dir := dirFromVals T.evenRoles vals
  let M := 4 * T.base.axioms.length + 6 * T.roleChains.length + 4
  have hM4 : 4 ≤ M := by omega
  have hP2 : 2 ≤ P := by
    have hpow : 4 ≤ M ^ (B + 1) := hM4.trans (Nat.le_self_pow (by omega) M)
    dsimp only [M] at hpow
    omega
  have htbl_eq : ∀ k ≤ B,
      (List.range k).foldl (buildRoleNFATableStepP T vals P)
          (T.base.roles.map fun r => capNFA T.base.roles P (singleRoleNFA r)) =
        T.base.roles.map fun r => buildRoleNFAsUpTo T rank dir k r := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine List.map_congr_left fun r hr => ?_
      exact capNFA_eq_self (singleRoleNFA_wellFormed r) hP2 (by simp [singleRoleNFA_def]; omega)
        (fun e he => by simp only [singleRoleNFA_def, List.mem_singleton] at he; subst he; exact hr)
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk)]
      set prevTbl := T.base.roles.map fun r => buildRoleNFAsUpTo T rank dir k r
      have hlookup : ∀ r ∈ T.base.roles,
          lookupNFA T.base.roles prevTbl r = buildRoleNFAsUpTo T rank dir k r := by
        intro r hr
        obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
        have hidx : T.base.roles.idxOf? r = some i := by
          rw [List.idxOf?_eq_some_iff]
          refine ⟨hi, hri, fun j hj heq => ?_⟩
          have := hwf.1.2.1.getElem_inj_iff.mp (heq.trans hri.symm); omega
        simp only [lookupNFA, hidx, prevTbl, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, hri]
      have hBk : ∀ r, (buildRoleNFAsUpTo T rank dir k r).numStates ≤ M ^ (k + 1) :=
        buildRoleNFAsUpTo_numStates_le T rank dir k
      have hE_le := buildRoleNFAsUpTo_edges_le T rank dir k
      have hMk2 : 3 * M ^ (k + 2) ≤ P :=
        le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by omega))) hP
      have hcap_wf := capNFA_eq_self_of_pow_le T.base.roles hMk2
      have heven_eq := buildEvenNFAP_eq hwf vals P k prevTbl hMk2 hlookup
      unfold buildRoleNFATableStepP
      refine List.map_congr_left fun r hr => ?_
      dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]
      simp only [hr, ↓reduceIte]
      split_ifs with hlt heq heven
      · rw [hlookup r hr]
        exact hcap_wf _ (buildRoleNFAsUpTo_wellFormed hwf rank dir k r).1
          ((hBk r).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
          (hE_le r) (buildRoleNFAsUpTo_labels_mem hwf rank dir k r hr)
      · exact heven_eq r hr
      · rw [heven_eq (invRole r) (hwf.1.2.2.1 r hr)]
        set R := revNFA (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) (invRole r))
        have hEqR : buildRoleNFAsUpTo T rank dir (k + 1) r = R := by
          dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]
          simp only [rank, dir] at heq ⊢
          simp only [hr, heq, heven, lt_self_iff_false, ↓reduceIte]
          rfl
        have hwfR : R.WellFormed := hEqR ▸ (buildRoleNFAsUpTo_wellFormed hwf rank dir (k + 1) r).1
        have hnR : R.numStates ≤ M ^ (k + 2) :=
          hEqR ▸ buildRoleNFAsUpTo_numStates_le T rank dir (k + 1) r
        have heR : R.edges.length + 3 ≤ 3 * R.numStates :=
          hEqR ▸ buildRoleNFAsUpTo_edges_le T rank dir (k + 1) r
        have hlR : ∀ ed ∈ R.edges,
            match ed.2.1 with | none => True | some s => s ∈ T.base.roles :=
          hEqR ▸ buildRoleNFAsUpTo_labels_mem hwf rank dir (k + 1) r hr
        exact hcap_wf _ hwfR hnR heR hlR
      · exact capNFA_eq_self (singleRoleNFA_wellFormed r) hP2 (by simp [singleRoleNFA_def]; omega)
          (fun e he => by
            simp only [singleRoleNFA_def, List.mem_singleton] at he; subst he; exact hr)
  intro r hr
  dsimp only [buildRoleNFATableP, buildRoleNFAs_def]
  rw [htbl_eq B le_rfl]
  obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
  have hidx : T.base.roles.idxOf? r = some i := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hi, hri, fun j hj heq => ?_⟩
    have := hwf.1.2.1.getElem_inj_iff.mp (heq.trans hri.symm); omega
  simp only [lookupNFA, hidx, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, hri]
  rfl

theorem buildEvenNFAP_def (T : HornSROIQTBox) (vals : List ℕ) (P k : ℕ) (tbl : List RoleNFA)
    (e : ℕ) :
    buildEvenNFAP T vals P k tbl e = (
  let roles := T.base.roles
  let rank := rankFromVals T.evenRoles vals
  let dir := dirFromVals T.evenRoles vals
  let prev := lookupNFA roles tbl
  let base := buildBaseEvenNFAP T vals P k tbl e
  let isSym := T.base.axioms.contains (.roleSub (invRole e) e) ||
               T.base.axioms.contains (.roleSub e (invRole e))
  let isTrans := T.roleChains.contains (e, e, e) ||
                 T.roleChains.contains (invRole e, invRole e, invRole e)
  let a1 := if isSym then capNFA roles P (base.glue (revNFA base) 0 1) else base
  let a2 := if isSym then a1
    else if dir e then
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₁ == e && decide (rank r₂ < k) then
          capNFA roles P (acc.glue (prev r₂) 1 1)
        else if t == invRole e && r₂ == invRole e && decide (rank r₁ < k) then
          capNFA roles P (acc.glue (revNFA (prev r₁)) 1 1)
        else acc) a1
    else
      T.roleChains.foldl (fun acc c =>
        let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
        if t == e && r₂ == e && decide (rank r₁ < k) then
          capNFA roles P (acc.glue (prev r₁) 0 0)
        else if t == invRole e && r₁ == invRole e && decide (rank r₂ < k) then
          capNFA roles P (acc.glue (revNFA (prev r₂)) 0 0)
        else acc) a1
  if isTrans then capNFA roles P ⟨a2.numStates, (1, none, 0) :: a2.edges⟩ else a2
) := rfl

theorem buildRoleNFATableP_def (T : HornSROIQTBox) (vals : List ℕ) (B P : ℕ) :
    buildRoleNFATableP T vals B P = (
  (List.range B).foldl (buildRoleNFATableStepP T vals P)
    (T.base.roles.map fun r => capNFA T.base.roles P (singleRoleNFA r))
  ) := rfl

theorem capNFA_def (roles : List ℕ) (P : ℕ) (A : RoleNFA) :
    capNFA roles P A = (
  if decide (A.numStates ≤ P) && decide (A.edges.length ≤ P) &&
     A.edges.all (fun e => decide (e.1 ≤ P) && decide (e.2.2 ≤ P) &&
       match e.2.1 with | none => true | some r => roles.contains r) then A
  else ⟨2, []⟩
  ) := rfl

theorem lookupNFA_def (roles : List ℕ) (tbl : List RoleNFA) (r : ℕ) :
    lookupNFA roles tbl r = (
  match roles.idxOf? r with
  | some i => tbl.getD i (singleRoleNFA r)
  | none => singleRoleNFA r
) := rfl

end Papers.arxiv_2203_09361
