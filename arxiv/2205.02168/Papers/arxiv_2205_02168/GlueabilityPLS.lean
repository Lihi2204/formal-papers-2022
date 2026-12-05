module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2205_02168.GlueabilityPPP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02168.Intersection

/-!
# Glueability of `SoD` and `PLS^{dt} ⊈ PPP^{dt}` (Section 7.2, Theorem 4)

Formalizes Lemma `lem:sod_glueable` and Theorem 4 of Göös et al. (`arXiv:2205.02168`,
`main.tex:460-462, 1709-1720`):
- **Lemma `lem:sod_glueable` (`lemma_sod_glueable`)**: `sodAltSeq` is glueable.
- **Theorem 4 (`theorem_pls_not_subset_ppp`)**: `PLS^{dt} ⊈ PPP^{dt}`.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Lemma `lem:sod_glueable` (`main.tex:1709-1719`) -/

private def dtReadBits {ι : Type*} :
    ∀ {m : ℕ}, (Fin m → ι) → DecisionTree ι (Fin m → Bool)
  | 0, _ => DecisionTree.leaf Fin.elim0
  | _ + 1, vars =>
    (DecisionTree.node (vars 0) (DecisionTree.leaf false) (DecisionTree.leaf true)).bind
      fun b0 => (dtReadBits (fun t => vars t.succ)).map (Fin.cons b0)

private theorem depth_dtReadBits_le {ι : Type*} :
    ∀ {m : ℕ} (vars : Fin m → ι), (dtReadBits vars).depth ≤ m
  | 0, _ => by simp [dtReadBits, DecisionTree.depth_leaf]
  | m + 1, vars => by
    unfold dtReadBits
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := m) fun _ => ?_) ?_
    · rw [DecisionTree.depth_map]; exact depth_dtReadBits_le (fun t => vars t.succ)
    · simp only [DecisionTree.depth_node, DecisionTree.depth_leaf]; omega

private def dtReadSuccUnit {n : ℕ} [NeZero n] (u : Fin n × Fin n)
    (cont : Fin n → DecisionTree (SoDAltVar n) Unit) : DecisionTree (SoDAltVar n) Unit :=
  (dtReadBits fun t : Fin (finBits n) => (Sum.inr (u, t) : SoDAltVar n)).bind
    fun bs => cont (decodeFin n bs)

private theorem depth_dtReadSuccUnit_le {n : ℕ} [NeZero n] (u : Fin n × Fin n)
    (cont : Fin n → DecisionTree (SoDAltVar n) Unit) (d : ℕ)
    (hcont : ∀ c, (cont c).depth ≤ d) :
    (dtReadSuccUnit u cont).depth ≤ finBits n + d := by
  unfold dtReadSuccUnit
  refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun _ => hcont _) ?_
  have h1 := depth_dtReadBits_le (fun t : Fin (finBits n) => (Sum.inr (u, t) : SoDAltVar n))
  omega

/-- Helper: every leaf of `dtReadBits` querying `(u, t)` assigns all `finBits n` bits of `s_u`,
and leaves `(q, ())` with `q` decoding to `bs`. -/
private theorem dtPartialLeavesAux_readSuccUnit {n : ℕ} [NeZero n] (u : Fin n × Fin n)
    (cont : Fin n → DecisionTree (SoDAltVar n) Unit) (acc q : PartialAssign (SoDAltVar n)) :
    (q, ()) ∈ dtPartialLeavesAux acc (dtReadSuccUnit u cont) →
    ∃ c : Fin n,
      (∀ t : Fin (finBits n), (q (Sum.inr (u, t))).isSome) ∧
      (∀ x : SoDAltVar n → Bool, q.Extends x → sodAltSucc x u = c) ∧
      ∃ acc₁ : PartialAssign (SoDAltVar n),
        (∀ v b, acc v = some b → acc₁ v = some b) ∧
        (∀ v b, acc₁ v = some b → acc v = some b ∨ ∃ t, v = Sum.inr (u, t)) ∧
        (q, ()) ∈ dtPartialLeavesAux acc₁ (cont c) := by
  have hbind : ∀ {β γ : Type} (T₁ : DecisionTree (SoDAltVar n) β)
      (f : β → DecisionTree (SoDAltVar n) γ) (a₀ q : PartialAssign (SoDAltVar n)) (c : γ),
      (q, c) ∈ dtPartialLeavesAux a₀ (T₁.bind f) →
      ∃ a₁ b, (a₁, b) ∈ dtPartialLeavesAux a₀ T₁ ∧ (q, c) ∈ dtPartialLeavesAux a₁ (f b) := by
    intro β γ T₁ f
    induction T₁ with
    | leaf b =>
      intro a₀ q c hq
      exact ⟨a₀, b, by simp [dtPartialLeavesAux_leaf],
        by simpa [DecisionTree.bind] using hq⟩
    | node i l r ihl ihr =>
      intro a₀ q c hq
      simp only [DecisionTree.bind, dtPartialLeavesAux_node] at hq ⊢
      cases ha : a₀ i with
      | some d =>
        rw [ha] at hq
        cases d with
        | false => exact ihl a₀ q c hq
        | true => exact ihr a₀ q c hq
      | none =>
        rw [ha, List.mem_append] at hq
        rcases hq with hl | hr
        · obtain ⟨a₁, b, h1, h2⟩ := ihl _ q c hl
          exact ⟨a₁, b, List.mem_append.mpr (Or.inl h1), h2⟩
        · obtain ⟨a₁, b, h1, h2⟩ := ihr _ q c hr
          exact ⟨a₁, b, List.mem_append.mpr (Or.inr h1), h2⟩
  intro hq
  unfold dtReadSuccUnit at hq
  obtain ⟨a₁, bs, ha₁, hq_cont⟩ := hbind _ _ acc q () hq
  have hcomb : ∀ {m : ℕ} (vars : Fin m → SoDAltVar n) (a₀ a₁ : PartialAssign (SoDAltVar n))
      (bs : Fin m → Bool),
      (a₁, bs) ∈ dtPartialLeavesAux a₀ (dtReadBits vars) →
      (∀ v b, a₀ v = some b → a₁ v = some b) ∧
      (∀ v b, a₁ v = some b → a₀ v = some b ∨ ∃ t, v = vars t) ∧
      (∀ t : Fin m, a₁ (vars t) = some (bs t)) := by
    intro m
    induction m with
    | zero =>
      intro vars a₀ a₁ bs h
      simp only [dtReadBits, dtPartialLeavesAux_leaf, List.mem_singleton,
        Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact ⟨fun _ _ h => h, fun _ _ h => Or.inl h, fun t => Fin.elim0 t⟩
    | succ m ih =>
      intro vars a₀ a₁ bs h
      unfold dtReadBits at h
      obtain ⟨a_mid, b0, h0, hrest⟩ := hbind _ _ a₀ a₁ bs h
      have hmap : ∀ {β γ : Type} (T : DecisionTree (SoDAltVar n) β) (g : β → γ)
          (a a' : PartialAssign (SoDAltVar n)) (c : γ),
          (a', c) ∈ dtPartialLeavesAux a (T.map g) →
          ∃ b, (a', b) ∈ dtPartialLeavesAux a T ∧ c = g b := by
        intro β γ T g
        induction T with
        | leaf b =>
          intro a a' c h
          simp only [DecisionTree.map, dtPartialLeavesAux_leaf,
            List.mem_singleton, Prod.mk.injEq] at h
          exact ⟨b, by simp [dtPartialLeavesAux_leaf, h.1], h.2⟩
        | node i l r ihl ihr =>
          intro a a' c h
          simp only [DecisionTree.map, dtPartialLeavesAux_node] at h ⊢
          cases ha : a i with
          | some d =>
            rw [ha] at h
            cases d with
            | false => exact ihl a a' c h
            | true => exact ihr a a' c h
          | none =>
            rw [ha, List.mem_append] at h
            rcases h with hl | hr
            · obtain ⟨b, h1, h2⟩ := ihl _ a' c hl
              exact ⟨b, List.mem_append.mpr (Or.inl h1), h2⟩
            · obtain ⟨b, h1, h2⟩ := ihr _ a' c hr
              exact ⟨b, List.mem_append.mpr (Or.inr h1), h2⟩
      obtain ⟨bs', hbs', hcons_eq⟩ := hmap _ _ a_mid a₁ bs hrest
      obtain ⟨hsub_r, htouch_r, hbits_r⟩ := ih (fun t => vars t.succ) a_mid a₁ bs' hbs'
      have h0_spec : (∀ v b, a₀ v = some b → a_mid v = some b) ∧
          (∀ v b, a_mid v = some b → a₀ v = some b ∨ v = vars 0) ∧
          a_mid (vars 0) = some b0 := by
        simp only [dtPartialLeavesAux_leaf, dtPartialLeavesAux_node] at h0
        cases ha : a₀ (vars 0) with
        | some d =>
          rw [ha] at h0
          cases d with
          | false =>
            simp only [List.mem_singleton, Prod.mk.injEq] at h0
            rcases h0 with ⟨rfl, rfl⟩
            exact ⟨fun _ _ h => h, fun _ _ h => Or.inl h, ha⟩
          | true =>
            simp only [List.mem_singleton, Prod.mk.injEq] at h0
            rcases h0 with ⟨rfl, rfl⟩
            exact ⟨fun _ _ h => h, fun _ _ h => Or.inl h, ha⟩
        | none =>
          rw [ha, List.mem_append] at h0
          simp only [List.mem_singleton, Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨fun v b hv => ?_, fun v b hv => ?_, by simp⟩
            · have hne : v ≠ vars 0 := fun h => by subst h; rw [ha] at hv; cases hv
              simp [Function.update, hne, hv]
            · by_cases hveq : v = vars 0
              · exact Or.inr hveq
              · exact Or.inl (by simpa [Function.update, hveq] using hv)
          · refine ⟨fun v b hv => ?_, fun v b hv => ?_, by simp⟩
            · have hne : v ≠ vars 0 := fun h => by subst h; rw [ha] at hv; cases hv
              simp [Function.update, hne, hv]
            · by_cases hveq : v = vars 0
              · exact Or.inr hveq
              · exact Or.inl (by simpa [Function.update, hveq] using hv)
      refine ⟨fun v b hv => hsub_r v b (h0_spec.1 v b hv), fun v b hv => ?_, fun t => ?_⟩
      · rcases htouch_r v b hv with hm | ⟨t, rfl⟩
        · rcases h0_spec.2.1 v b hm with h' | rfl
          · exact Or.inl h'
          · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨t.succ, rfl⟩
      · rw [hcons_eq]
        refine Fin.cases ?_ (fun t' => ?_) t
        · simp only [Fin.cons_zero]; exact hsub_r _ _ h0_spec.2.2
        · simp only [Fin.cons_succ]; exact hbits_r t'
  obtain ⟨hsub1, htouch1, hbits1⟩ := hcomb (fun t => Sum.inr (u, t)) acc a₁ bs ha₁
  have hsub_q := (dtPartialLeavesAux_eval (cont (decodeFin n bs)) a₁ hq_cont).1
  refine ⟨decodeFin n bs, fun t => by simp [hsub_q _ _ (hbits1 t)], fun x hx => ?_,
    a₁, hsub1, htouch1, hq_cont⟩
  simp only [sodAltSucc_eq_decodeFin]
  congr 1; funext t
  exact hx _ _ (hsub_q _ _ (hbits1 t))

/-- Stage 1+3 tree for a single node `u`: query `a_u`, query all bits of `s_u`, and if `a_u = true`
and `u.1 + 1 < N`, query `a_{(u.1 + 1, s_u)}`. -/
private def sodAltCheckNode {N : ℕ} [NeZero N] (u : Fin N × Fin N) :
    DecisionTree (SoDAltVar N) Unit :=
  DecisionTree.node (Sum.inl u)
    (dtReadSuccUnit u fun _ => DecisionTree.leaf ())
    (dtReadSuccUnit u fun c =>
      if h : u.1.val + 1 < N then
        DecisionTree.node (Sum.inl (⟨u.1.val + 1, h⟩, c))
          (DecisionTree.leaf ()) (DecisionTree.leaf ())
      else DecisionTree.leaf ())

private theorem depth_sodAltCheckNode_le {N : ℕ} [NeZero N] (u : Fin N × Fin N) :
    (sodAltCheckNode u).depth ≤ finBits N + 2 := by
  unfold sodAltCheckNode
  rw [DecisionTree.depth_node]
  have hl := depth_dtReadSuccUnit_le u (fun _ => DecisionTree.leaf ()) 0
    (fun _ => by simp [DecisionTree.depth_leaf])
  have hr := depth_dtReadSuccUnit_le u
    (fun c => if h : u.1.val + 1 < N then
      DecisionTree.node (Sum.inl (⟨u.1.val + 1, h⟩, c))
        (DecisionTree.leaf ()) (DecisionTree.leaf ())
    else DecisionTree.leaf ()) 1
    (fun _ => by split_ifs <;> simp [DecisionTree.depth_node, DecisionTree.depth_leaf])
  omega

/-- Stage 2 path-following tree from `u` with fuel `f`: while `a_cur = true` and `cur.1 + 1 < N`,
query `s_cur` and follow to `(cur.1 + 1, s_cur)`. -/
private def sodAltFollowPath {N : ℕ} [NeZero N] :
    ℕ → Fin N × Fin N → DecisionTree (SoDAltVar N) Unit
  | 0, _ => DecisionTree.leaf ()
  | fuel + 1, cur =>
    DecisionTree.node (Sum.inl cur)
      (DecisionTree.leaf ())
      (if h : cur.1.val + 1 < N then
        dtReadSuccUnit cur fun c => sodAltFollowPath fuel (⟨cur.1.val + 1, h⟩, c)
      else DecisionTree.leaf ())

private theorem depth_sodAltFollowPath_le {N : ℕ} [NeZero N] :
    ∀ (fuel : ℕ) (cur : Fin N × Fin N),
      (sodAltFollowPath fuel cur).depth ≤ fuel * (finBits N + 1)
  | 0, _ => by simp [sodAltFollowPath, DecisionTree.depth_leaf]
  | fuel + 1, cur => by
    unfold sodAltFollowPath
    rw [DecisionTree.depth_node, DecisionTree.depth_leaf]
    split_ifs with h
    · have h1 := depth_dtReadSuccUnit_le cur
        (fun c => sodAltFollowPath fuel (⟨cur.1.val + 1, h⟩, c)) (fuel * (finBits N + 1))
        (fun c => depth_sodAltFollowPath_le fuel (⟨cur.1.val + 1, h⟩, c))
      have hmul : (fuel + 1) * (finBits N + 1) = fuel * (finBits N + 1) + (finBits N + 1) :=
        Nat.succ_mul fuel (finBits N + 1)
      omega
    · simp only [DecisionTree.depth_leaf]
      have hmul : (fuel + 1) * (finBits N + 1) = fuel * (finBits N + 1) + (finBits N + 1) :=
        Nat.succ_mul fuel (finBits N + 1)
      omega

/-- Key Stage 2 lemma: if `N - cur.1.val ≤ fuel`, then EVERY leaf `q` of `sodAltFollowPath fuel cur`
with `q (Sum.inl cur) = some true` witnesses a solution of `sodAltProblem N`! -/
private theorem sodAltFollowPath_witnessing {N : ℕ} [NeZero N] :
    ∀ (fuel : ℕ) (cur : Fin N × Fin N) (acc q : PartialAssign (SoDAltVar N)),
      N - cur.1.val ≤ fuel →
      (q, ()) ∈ dtPartialLeavesAux acc (sodAltFollowPath fuel cur) →
      q (Sum.inl cur) = some true →
      q.Witnessing (sodAltProblem N)
  | 0, cur, _, _, hfuel, _, _ => by have := cur.1.isLt; omega
  | fuel + 1, cur, acc, q, hfuel, hq, htrue => by
    unfold sodAltFollowPath at hq
    have hbranch : (q, ()) ∈ dtPartialLeavesAux (if acc (Sum.inl cur) = none then
        Function.update acc (Sum.inl cur) (some true) else acc)
        (if h : cur.1.val + 1 < N then
          dtReadSuccUnit cur fun c => sodAltFollowPath fuel (⟨cur.1.val + 1, h⟩, c)
        else DecisionTree.leaf ()) := by
      simp only [dtPartialLeavesAux_leaf, dtPartialLeavesAux_node] at hq
      cases ha : acc (Sum.inl cur) with
      | some c =>
        rw [ha] at hq
        cases c with
        | false =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hq
          rw [hq.1] at htrue; rw [ha] at htrue; cases htrue
        | true => simpa [ha] using hq
      | none =>
        rw [ha, List.mem_append] at hq
        rcases hq with hl | hr
        · simp only [List.mem_singleton, Prod.mk.injEq] at hl
          rw [hl.1] at htrue; simp at htrue
        · simpa [ha] using hr
    by_cases hlt : cur.1.val + 1 < N
    · rw [dite_eq_left hlt] at hbranch
      obtain ⟨c, _, hsucc_c, acc₁, _, _, hq_next⟩ :=
        dtPartialLeavesAux_readSuccUnit cur _ _ q hbranch
      let nxt : Fin N × Fin N := (⟨cur.1.val + 1, hlt⟩, c)
      -- Case split on what `q` assigns to `a_nxt`! Since `fuel ≥ 1`, `sodAltFollowPath fuel nxt`
      -- queries `a_nxt`, so `(q (Sum.inl nxt)).isSome`!
      have hfuel' : N - nxt.1.val ≤ fuel := by dsimp [nxt]; omega
      have hfuel_pos : 0 < fuel := by have := nxt.1.isLt; omega
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0) with ⟨f', rfl⟩
      have hq_nxt_some : (q (Sum.inl nxt)).isSome := by
        cases ha : acc₁ (Sum.inl nxt) with
        | some b =>
          have hsub := (dtPartialLeavesAux_eval (sodAltFollowPath (f' + 1) nxt) acc₁ hq_next).1
            (Sum.inl nxt) b ha
          simp [hsub]
        | none =>
          unfold sodAltFollowPath at hq_next
          simp only [dtPartialLeavesAux_leaf, dtPartialLeavesAux_node] at hq_next
          rw [ha, List.mem_append] at hq_next
          rcases hq_next with hl | hr
          · simp only [List.mem_singleton, Prod.mk.injEq] at hl
            rw [hl.1]; simp [nxt]
          · have hsub := (dtPartialLeavesAux_eval _ _ hr).1 (Sum.inl nxt) true (by simp [nxt])
            simp [hsub]
      cases hqn : q (Sum.inl nxt) with
      | none => simp [hqn] at hq_nxt_some
      | some b =>
        cases b with
        | false =>
          -- Type-3 witness at `cur`: `a_cur = true`, `s_cur = c`, `a_nxt = false`!
          refine ⟨cur, fun x hx => Or.inr (Or.inr ⟨hlt, ?_, ?_⟩)⟩
          · exact hx (Sum.inl cur) true htrue
          · rw [hsucc_c x hx]; exact hx (Sum.inl nxt) false hqn
        | true =>
          exact sodAltFollowPath_witnessing (f' + 1) nxt acc₁ q hfuel' hq_next hqn
    · -- Bottom row `cur.1.val + 1 = N` with `a_cur = true` → Type-2 witness!
      have hlast : cur.1.val + 1 = N := by have := cur.1.isLt; omega
      exact ⟨cur, fun x hx => Or.inr (Or.inl ⟨hlast, hx (Sum.inl cur) true htrue⟩)⟩

/-- Variables touched by `sodAltCheckNode u` only belong to `u` or to `Sum.inl (u.1+1, c)`. -/
private theorem sodAltCheckNode_leaf_spec {N : ℕ} [NeZero N] (u : Fin N × Fin N)
    (acc q : PartialAssign (SoDAltVar N))
    (hq : (q, ()) ∈ dtPartialLeavesAux acc (sodAltCheckNode u)) :
    (∀ v b, acc v = some b → q v = some b) ∧
    (q (Sum.inl u)).isSome ∧
    (∀ t : Fin (finBits N), (q (Sum.inr (u, t))).isSome) ∧
    (∀ (h : u.1.val + 1 < N), q (Sum.inl u) = some true →
      ∃ c : Fin N,
        (∀ x, q.Extends x → sodAltSucc x u = c) ∧
        (q (Sum.inl (⟨u.1.val + 1, h⟩, c))).isSome) ∧
    (∀ v b, q v = some b → acc v = some b ∨
      v = Sum.inl u ∨ (∃ t, v = Sum.inr (u, t)) ∨
      (∃ (h : u.1.val + 1 < N) (c : Fin N),
        q (Sum.inl u) = some true ∧ v = Sum.inl (⟨u.1.val + 1, h⟩, c))) := by
  have hsub_all := (dtPartialLeavesAux_eval (sodAltCheckNode u) acc hq).1
  unfold sodAltCheckNode at hq
  simp only [dtPartialLeavesAux_node] at hq
  -- Extract the branch after querying `Sum.inl u`.
  have hstep : ∃ (b_u : Bool) (acc₀ : PartialAssign (SoDAltVar N)),
      (∀ v b, acc v = some b → acc₀ v = some b) ∧
      (∀ v b, acc₀ v = some b → acc v = some b ∨ v = Sum.inl u) ∧
      acc₀ (Sum.inl u) = some b_u ∧
      ((b_u = false ∧ (q, ()) ∈ dtPartialLeavesAux acc₀
          (dtReadSuccUnit u fun _ => DecisionTree.leaf ())) ∨
       (b_u = true ∧ (q, ()) ∈ dtPartialLeavesAux acc₀
          (dtReadSuccUnit u fun c =>
            if h : u.1.val + 1 < N then
              DecisionTree.node (Sum.inl (⟨u.1.val + 1, h⟩, c))
                (DecisionTree.leaf ()) (DecisionTree.leaf ())
            else DecisionTree.leaf ()))) := by
    cases ha : acc (Sum.inl u) with
    | some c =>
      rw [ha] at hq
      cases c with
      | false => exact ⟨false, acc, fun _ _ h => h, fun _ _ h => Or.inl h, ha, Or.inl ⟨rfl, hq⟩⟩
      | true => exact ⟨true, acc, fun _ _ h => h, fun _ _ h => Or.inl h, ha, Or.inr ⟨rfl, hq⟩⟩
    | none =>
      rw [ha, List.mem_append] at hq
      rcases hq with hl | hr
      · refine ⟨false, Function.update acc (Sum.inl u) (some false),
          fun v b hv => by
            have hne : v ≠ Sum.inl u := fun h => by subst h; rw [ha] at hv; cases hv
            simp [Function.update, hne, hv],
          fun v b hv => by
            by_cases hveq : v = Sum.inl u
            · exact Or.inr hveq
            · exact Or.inl (by simpa [Function.update, hveq] using hv),
          by simp, Or.inl ⟨rfl, hl⟩⟩
      · refine ⟨true, Function.update acc (Sum.inl u) (some true),
          fun v b hv => by
            have hne : v ≠ Sum.inl u := fun h => by subst h; rw [ha] at hv; cases hv
            simp [Function.update, hne, hv],
          fun v b hv => by
            by_cases hveq : v = Sum.inl u
            · exact Or.inr hveq
            · exact Or.inl (by simpa [Function.update, hveq] using hv),
          by simp, Or.inr ⟨rfl, hr⟩⟩
  rcases hstep with ⟨b_u, acc₀, hsub₀, htouch₀, ha₀, ⟨rfl, hbr⟩ | ⟨rfl, hbr⟩⟩
  · obtain ⟨c, hbits, _, acc₁, hsub₁, htouch₁, hleaf⟩ :=
      dtPartialLeavesAux_readSuccUnit u _ acc₀ q hbr
    simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
      Prod.mk.injEq] at hleaf
    rcases hleaf with ⟨rfl, _⟩
    have hq_u : q (Sum.inl u) = some false := hsub₁ _ _ ha₀
    refine ⟨hsub_all, by simp [hq_u], hbits, (fun _ ht => by rw [hq_u] at ht; cases ht),
      fun v b hv => ?_⟩
    rcases htouch₁ v b hv with h0 | ⟨t, rfl⟩
    · rcases htouch₀ v b h0 with h' | rfl
      · exact Or.inl h'
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
  · obtain ⟨c, hbits, hsucc_c, acc₁, hsub₁, htouch₁, hbr₂⟩ :=
      dtPartialLeavesAux_readSuccUnit u _ acc₀ q hbr
    have hsub₂ := (dtPartialLeavesAux_eval _ acc₁ hbr₂).1
    have hq_u : q (Sum.inl u) = some true := hsub₂ _ _ (hsub₁ _ _ ha₀)
    by_cases hlt : u.1.val + 1 < N
    · rw [dite_eq_left hlt] at hbr₂
      let nxt : Fin N × Fin N := (⟨u.1.val + 1, hlt⟩, c)
      have hnxt_spec : (q (Sum.inl nxt)).isSome ∧
          (∀ v b, q v = some b → acc₁ v = some b ∨ v = Sum.inl nxt) := by
        simp only [dtPartialLeavesAux_leaf, dtPartialLeavesAux_node] at hbr₂
        cases ha1 : acc₁ (Sum.inl nxt) with
        | some d =>
          rw [ha1] at hbr₂
          cases d <;> (
            simp only [List.mem_singleton, Prod.mk.injEq] at hbr₂
            rcases hbr₂ with ⟨rfl, _⟩
            exact ⟨by simp [ha1], fun _ _ h => Or.inl h⟩)
        | none =>
          rw [ha1, List.mem_append] at hbr₂
          simp only [List.mem_singleton, Prod.mk.injEq] at hbr₂
          rcases hbr₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · refine ⟨by simp [nxt], fun v b hv => ?_⟩
            by_cases hveq : v = Sum.inl nxt
            · exact Or.inr hveq
            · have hne : v ≠ Sum.inl (⟨u.1.val + 1, hlt⟩, c) := hveq
              exact Or.inl (by simpa [Function.update, hne] using hv)
          · refine ⟨by simp [nxt], fun v b hv => ?_⟩
            by_cases hveq : v = Sum.inl nxt
            · exact Or.inr hveq
            · have hne : v ≠ Sum.inl (⟨u.1.val + 1, hlt⟩, c) := hveq
              exact Or.inl (by simpa [Function.update, hne] using hv)
      refine ⟨hsub_all, by simp [hq_u], hbits, fun h _ => ⟨c, hsucc_c, hnxt_spec.1⟩,
        fun v b hv => ?_⟩
      rcases hnxt_spec.2 v b hv with h1 | rfl
      · rcases htouch₁ v b h1 with h0 | ⟨t, rfl⟩
        · rcases htouch₀ v b h0 with h' | rfl
          · exact Or.inl h'
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hlt, c, hq_u, rfl⟩))
    · rw [dite_eq_right hlt] at hbr₂
      simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
        Prod.mk.injEq] at hbr₂
      rcases hbr₂ with ⟨rfl, _⟩
      refine ⟨hsub_all, by simp [hq_u], hbits, fun h => (hlt h).elim, fun v b hv => ?_⟩
      rcases htouch₁ v b hv with h0 | ⟨t, rfl⟩
      · rcases htouch₀ v b h0 with h' | rfl
        · exact Or.inl h'
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))

/-- If `sodAltFollowPath` stops immediately on `acc (Sum.inl cur) = some false`, it leaves `acc`
completely unchanged! -/
private theorem sodAltFollowPath_of_false {N : ℕ} [NeZero N] (fuel : ℕ) (cur : Fin N × Fin N)
    (acc q : PartialAssign (SoDAltVar N)) (hf : acc (Sum.inl cur) = some false)
    (hq : (q, ()) ∈ dtPartialLeavesAux acc (sodAltFollowPath fuel cur)) : q = acc := by
  cases fuel with
  | zero =>
    simp only [sodAltFollowPath, dtPartialLeavesAux_leaf,
      List.mem_singleton, Prod.mk.injEq] at hq
    exact hq.1
  | succ f =>
    simp only [sodAltFollowPath, dtPartialLeavesAux_leaf, dtPartialLeavesAux_node, hf,
      List.mem_singleton, Prod.mk.injEq] at hq
    exact hq.1

/-- Set of grid nodes touched by a partial assignment `p : PartialAssign (SoDAltVar N)`. -/
private noncomputable def sodAltTouched {N : ℕ} (p : PartialAssign (SoDAltVar N)) :
    Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun u =>
    (p (Sum.inl u)).isSome ∨ ∃ t : Fin (finBits N), (p (Sum.inr (u, t))).isSome

private theorem card_sodAltTouched_le {N : ℕ} (p : PartialAssign (SoDAltVar N)) :
    (sodAltTouched p).card ≤ p.size := by
  classical
  let proj : SoDAltVar N → Fin N × Fin N := fun
    | Sum.inl u => u
    | Sum.inr (u, _) => u
  have hsub : sodAltTouched p ⊆ (Finset.univ.filter fun v => (p v).isSome).image proj := by
    intro u hu
    rw [sodAltTouched, Finset.mem_filter] at hu
    rcases hu.2 with ha | ⟨t, hs⟩
    · exact Finset.mem_image.mpr ⟨Sum.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨Sum.inr (u, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Local adversary invariant on `(sodAltProblem N ↾ r)` ensuring no depth-`≤ k` tree solves it. -/
private structure SodAltAdvState (N : ℕ) [NeZero N] (r : PartialAssign (SoDAltVar N))
    (rowCap : ℕ) : Prop where
  zeroActive : r (Sum.inl (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)) = some true
  activeRowLt : ∀ u : Fin N × Fin N, r (Sum.inl u) = some true → u.1.val < rowCap
  succComplete : ∀ (u : Fin N × Fin N) (t₀ : Fin (finBits N)),
    (r (Sum.inr (u, t₀))).isSome →
    (r (Sum.inl u)).isSome ∧
    (r (Sum.inl u) = some true →
      ∃ (h : u.1.val + 1 < N) (c : Fin N),
        (∀ t, (r (Sum.inr (u, t))).isSome) ∧
        (∀ x, r.Extends x → sodAltSucc x u = c) ∧
        r (Sum.inl (⟨u.1.val + 1, h⟩, c)) = some true)

/-- Adversary depth lower bound: any partial assignment `r` satisfying `SodAltAdvState N r rowCap`
with enough untouched nodes and `rowCap + d + 2 ≤ N` cannot be solved by any decision tree `T` of
depth `≤ d`! -/
private theorem sodAlt_adversary_lb {N : ℕ} [NeZero N] :
    ∀ (d : ℕ) (T : DecisionTree (SoDAltVar N) (Fin N × Fin N))
      (r : PartialAssign (SoDAltVar N)) (rowCap : ℕ),
      T.depth ≤ d →
      SodAltAdvState N r rowCap →
      (sodAltTouched r).card + 2 * d + 2 < N →
      rowCap + d + 2 ≤ N →
      ¬ dtSolvesRestricted (sodAltProblem N) r T
  | d, DecisionTree.leaf o, r, rowCap, _, hst, hcard, hcap => by
    classical
    intro hsolve
    by_cases hao : r (Sum.inl o) = some true
    · have ho_lt : o.1.val + 1 < N := by have := hst.activeRowLt o hao; omega
      by_cases hso : ∃ t₀, (r (Sum.inr (o, t₀))).isSome
      · rcases hso with ⟨t₀, ht₀⟩
        obtain ⟨_, hsc⟩ := hst.succComplete o t₀ ht₀
        obtain ⟨_, c, _, hsucc_c, hnxt⟩ := hsc hao
        let x : SoDAltVar N → Bool := fun v => (r v).getD false
        have hxr : r.Extends x := fun v b hv => by simp [x, hv]
        have hrel := hsolve x hxr
        simp only [sodAltProblem_rel, DecisionTree.eval_leaf] at hrel
        have hso_eq : sodAltSucc x o = c := hsucc_c x hxr
        rcases hrel with ⟨_, _, hfa⟩ | ⟨hlast, _⟩ | ⟨_, _, hna⟩
        · have := hxr (Sum.inl o) true hao; simp [sodAltActive_eq_apply, this] at hfa
        · omega
        · rw [hso_eq] at hna
          have := hxr (Sum.inl (⟨o.1.val + 1, ho_lt⟩, c)) true hnxt
          simp [sodAltActive_eq_apply, this] at hna
      · -- `s_o` has NO bit assigned in `r`: pick a fresh untouched column `c` on row `o.1 + 1`!
        push Not at hso
        have hex_c : ∃ c : Fin N, (⟨o.1.val + 1, ho_lt⟩, c) ∉ sodAltTouched r := by
          by_contra hall; push Not at hall
          let emb : Fin N → Fin N × Fin N := fun c => (⟨o.1.val + 1, ho_lt⟩, c)
          have hinj : Function.Injective emb := fun a b h => congrArg Prod.snd h
          have hsub : Finset.univ.image emb ⊆ sodAltTouched r := by
            intro u hu; rcases Finset.mem_image.mp hu with ⟨c, _, rfl⟩; exact hall c
          have hc : N ≤ (sodAltTouched r).card := by
            calc N = (Finset.univ : Finset (Fin N)).card := by simp
              _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
              _ ≤ (sodAltTouched r).card := Finset.card_le_card hsub
          omega
        rcases hex_c with ⟨c, hc_fresh⟩
        let nxt : Fin N × Fin N := (⟨o.1.val + 1, ho_lt⟩, c)
        let x : SoDAltVar N → Bool := fun v =>
          if v = Sum.inl nxt then true
          else match v with
            | Sum.inr (u, t) => if u = o then bitOfNat (finBits N) c.val t else (r v).getD false
            | Sum.inl _ => (r v).getD false
        have hxr : r.Extends x := fun v b hv => by
          dsimp only [x]
          split_ifs with h1
          · subst h1
            exfalso; apply hc_fresh
            rw [sodAltTouched, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Or.inl (by rw [hv]; rfl)⟩
          · cases v with
            | inl u => simp [hv]
            | inr ut =>
              rcases ut with ⟨u, t⟩
              dsimp only
              split_ifs with h2
              · subst h2
                have := hso t; simp [hv] at this
              · simp [hv]
        have hrel := hsolve x hxr
        simp only [sodAltProblem_rel, DecisionTree.eval_leaf] at hrel
        have hso_eq : sodAltSucc x o = c := by
          simp only [sodAltSucc_eq_decodeFin, decodeFin_eq_dite]
          have hbf : (fun t => x (Sum.inr (o, t))) = fun t => bitOfNat (finBits N) c.val t := by
            funext t; simp [x]
          rw [hbf]
          have hlt : c.val < 2 ^ finBits N := lt_of_lt_of_le c.isLt (le_two_pow_finBits N)
          simp [decodeNat_bitOfNat hlt, c.isLt]
        rcases hrel with ⟨_, _, hfa⟩ | ⟨hlast, _⟩ | ⟨_, _, hna⟩
        · have := hxr (Sum.inl o) true hao; simp [sodAltActive_eq_apply, this] at hfa
        · omega
        · rw [hso_eq] at hna
          have : x (Sum.inl nxt) = true := by simp [x]
          simp [sodAltActive_eq_apply, nxt, this] at hna
    · -- `r (Sum.inl o) ≠ some true`: default all unassigned bits to `false` so `a_o = false`!
      let x : SoDAltVar N → Bool := fun v => (r v).getD false
      have hxr : r.Extends x := fun v b hv => by simp [x, hv]
      have hxo_f : x (Sum.inl o) = false := by
        cases h : r (Sum.inl o) with
        | none => simp [x, h]
        | some b =>
          cases b with
          | false => simp [x, h]
          | true => exact (hao h).elim
      have hrel := hsolve x hxr
      rcases hrel with ⟨h1, h2, _⟩ | ⟨_, ha⟩ | ⟨_, ha, _⟩
      · have ho0 : o = (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
            ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [ho0] at hxo_f
        have := hxr _ true hst.zeroActive
        rw [this] at hxo_f; cases hxo_f
      · simp [sodAltActive_eq_apply, hxo_f] at ha
      · simp [sodAltActive_eq_apply, hxo_f] at ha
  | 0, DecisionTree.node _ _ _, _, _, hd, _, _, _ => by
    simp [DecisionTree.depth_node] at hd
  | d + 1, DecisionTree.node v l rtree, r, rowCap, hd, hst, hcard, hcap => by
    classical
    intro hsolve
    rw [DecisionTree.depth_node] at hd
    have hdl : l.depth ≤ d := by omega
    have hdr : rtree.depth ≤ d := by omega
    cases hrv : r v with
    | some b =>
      cases b with
      | false =>
        refine sodAlt_adversary_lb d l r rowCap hdl hst (by omega) (by omega) fun x hx => ?_
        have := hsolve x hx
        rw [DecisionTree.eval_node, hx v false hrv] at this
        exact this
      | true =>
        refine sodAlt_adversary_lb d rtree r rowCap hdr hst (by omega) (by omega) fun x hx => ?_
        have := hsolve x hx
        rw [DecisionTree.eval_node, hx v true hrv] at this
        exact this
    | none =>
      cases v with
      | inl u =>
        -- Unassigned active bit `a_u`: answer `false`!
        let r' : PartialAssign (SoDAltVar N) := Function.update r (Sum.inl u) (some false)
        have hu_ne0 : u ≠ (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
            ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) := by
          intro h; subst h; rw [hst.zeroActive] at hrv; cases hrv
        have hst' : SodAltAdvState N r' rowCap := {
          zeroActive := by
            dsimp only [r']
            rw [Function.update_of_ne (fun h => hu_ne0 (Sum.inl.inj h).symm)]
            exact hst.zeroActive
          activeRowLt := fun w hw => by
            by_cases hwu : w = u
            · subst hwu; simp [r'] at hw
            · exact hst.activeRowLt w (by simpa [r', hwu] using hw)
          succComplete := fun w t₀ ht₀ => by
            have ht₀' : (r (Sum.inr (w, t₀))).isSome := by simpa [r'] using ht₀
            obtain ⟨h1, h2⟩ := hst.succComplete w t₀ ht₀'
            refine ⟨?_, fun htrue => ?_⟩
            · by_cases hwu : w = u
              · subst hwu; simp [r']
              · simpa [r', hwu] using h1
            · have hwu : w ≠ u := by intro h; subst h; simp [r'] at htrue
              have htrue' : r (Sum.inl w) = some true := by simpa [r', hwu] using htrue
              obtain ⟨h, c, hbits, hsc, hnxt⟩ := h2 htrue'
              have hnxt_ne : (⟨w.1.val + 1, h⟩, c) ≠ u := by
                intro heq; subst heq; rw [hnxt] at hrv; cases hrv
              exact ⟨h, c, fun t => by simpa [r'] using hbits t,
                fun x hx => hsc x fun v b hv => hx v b (by
                  have hne : v ≠ Sum.inl u := fun h' => by subst h'; rw [hrv] at hv; cases hv
                  simp [r', hne, hv]),
                by simp [r', hnxt_ne, hnxt]⟩
        }
        have hcard' : (sodAltTouched r').card ≤ (sodAltTouched r).card + 1 := by
          have hsub : sodAltTouched r' ⊆ insert u (sodAltTouched r) := by
            intro w hw
            rw [sodAltTouched, Finset.mem_filter] at hw
            by_cases hwu : w = u
            · subst hwu; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              simpa [r', hwu] using hw.2
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
        refine sodAlt_adversary_lb d l r' rowCap hdl hst' (by omega) (by omega) fun x hx => ?_
        have hxr : r.Extends x := fun w b hw => hx w b (by
          have hne : w ≠ Sum.inl u := fun h => by subst h; rw [hrv] at hw; cases hw
          simp [r', hne, hw])
        have hxu : x (Sum.inl u) = false := hx (Sum.inl u) false (by simp [r'])
        have := hsolve x hxr
        rw [DecisionTree.eval_node, hxu] at this
        exact this
      | inr ut =>
        rcases ut with ⟨u, bit⟩
        cases hau : r (Sum.inl u) with
        | none =>
          -- Neither `a_u` nor any bit of `s_u` is assigned (`succComplete`): set `a_u = false`
          -- and all bits of `s_u = false`, answer `false`!
          have hno_s : ∀ t, r (Sum.inr (u, t)) = none := fun t => by
            by_contra hne
            have h1 := (hst.succComplete u t (Option.isSome_iff_ne_none.mpr hne)).1
            simp [hau] at h1
          let r' : PartialAssign (SoDAltVar N) := fun w =>
            match w with
            | Sum.inl v => if v = u then some false else r w
            | Sum.inr (v, _) => if v = u then some false else r w
          have hu_ne0 : u ≠ (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
              ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) := by
            intro h; subst h; rw [hst.zeroActive] at hau; cases hau
          have hst' : SodAltAdvState N r' rowCap := {
            zeroActive := by
              dsimp only [r']
              rw [ite_eq_right hu_ne0.symm]
              exact hst.zeroActive
            activeRowLt := fun w hw => by
              by_cases hwu : w = u
              · subst hwu; simp [r'] at hw
              · exact hst.activeRowLt w (by simpa [r', hwu] using hw)
            succComplete := fun w t₀ ht₀ => by
              by_cases hwu : w = u
              · subst hwu; refine ⟨by simp [r'], fun h => by simp [r'] at h⟩
              · have ht₀' : (r (Sum.inr (w, t₀))).isSome := by simpa [r', hwu] using ht₀
                obtain ⟨h1, h2⟩ := hst.succComplete w t₀ ht₀'
                refine ⟨by simpa [r', hwu] using h1, fun htrue => ?_⟩
                have htrue' : r (Sum.inl w) = some true := by simpa [r', hwu] using htrue
                obtain ⟨h, c, hbits, hsc, hnxt⟩ := h2 htrue'
                have hnxt_ne : (⟨w.1.val + 1, h⟩, c) ≠ u := by
                  intro heq; subst heq; rw [hnxt] at hau; cases hau
                exact ⟨h, c, fun t => by simpa [r', hwu] using hbits t,
                  fun x hx => hsc x fun v b hv => hx v b (by
                    cases v with
                    | inl z =>
                      by_cases hzu : z = u
                      · subst hzu; rw [hau] at hv; cases hv
                      · simp [r', hzu, hv]
                    | inr zt =>
                      rcases zt with ⟨z, t⟩
                      by_cases hzu : z = u
                      · subst hzu; rw [hno_s t] at hv; cases hv
                      · simp [r', hzu, hv]),
                  by simp [r', hnxt_ne, hnxt]⟩
          }
          have hcard' : (sodAltTouched r').card ≤ (sodAltTouched r).card + 1 := by
            have hsub : sodAltTouched r' ⊆ insert u (sodAltTouched r) := by
              intro w hw
              rw [sodAltTouched, Finset.mem_filter] at hw
              by_cases hwu : w = u
              · subst hwu; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                simpa [r', hwu] using hw.2
            exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
          refine sodAlt_adversary_lb d l r' rowCap hdl hst' (by omega) (by omega) fun x hx => ?_
          have hxr : r.Extends x := fun w b hw => hx w b (by
            cases w with
            | inl v =>
              by_cases hvu : v = u
              · subst hvu; rw [hau] at hw; cases hw
              · simp [r', hvu, hw]
            | inr vt =>
              rcases vt with ⟨v, t⟩
              by_cases hvu : v = u
              · subst hvu; rw [hno_s t] at hw; cases hw
              · simp [r', hvu, hw])
          have hxv : x (Sum.inr (u, bit)) = false := hx (Sum.inr (u, bit)) false (by simp [r'])
          have := hsolve x hxr
          rw [DecisionTree.eval_node, hxv] at this
          exact this
        | some b_a =>
          cases b_a with
          | false =>
            -- `a_u = some false`: simply assign `s_u[bit] = false` and answer `false`!
            let r' : PartialAssign (SoDAltVar N) :=
              Function.update r (Sum.inr (u, bit)) (some false)
            have hst' : SodAltAdvState N r' rowCap := {
              zeroActive := by
                dsimp only [r']
                rw [Function.update_of_ne (by intro h; cases h)]
                exact hst.zeroActive
              activeRowLt := fun w hw => hst.activeRowLt w (by simpa [r'] using hw)
              succComplete := fun w t₀ ht₀ => by
                by_cases hwu : w = u
                · subst hwu; refine ⟨by simp [r', hau], fun h => by simp [r', hau] at h⟩
                · have hne : (w, t₀) ≠ (u, bit) := fun h => hwu (congrArg Prod.fst h)
                  have ht₀' : (r (Sum.inr (w, t₀))).isSome := by simpa [r', hne] using ht₀
                  obtain ⟨h1, h2⟩ := hst.succComplete w t₀ ht₀'
                  refine ⟨by simpa [r'] using h1, fun htrue => ?_⟩
                  obtain ⟨h, c, hbits, hsc, hnxt⟩ := h2 (by simpa [r'] using htrue)
                  exact ⟨h, c, fun t => by
                    have hne' : (w, t) ≠ (u, bit) := fun h => hwu (congrArg Prod.fst h)
                    simpa [r', hne'] using hbits t,
                    fun x hx => hsc x fun v b hv => hx v b (by
                      have hne : v ≠ Sum.inr (u, bit) := fun h' => by
                        subst h'; rw [hrv] at hv; cases hv
                      simp [r', hne, hv]),
                    by simpa [r'] using hnxt⟩
            }
            have hcard' : (sodAltTouched r').card ≤ (sodAltTouched r).card + 1 := by
              have hsub : sodAltTouched r' ⊆ insert u (sodAltTouched r) := by
                intro w hw
                rw [sodAltTouched, Finset.mem_filter] at hw
                by_cases hwu : w = u
                · subst hwu; exact Finset.mem_insert_self _ _
                · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  rcases hw.2 with ha | ⟨t, hs⟩
                  · exact Or.inl (by simpa [r'] using ha)
                  · have hne : (w, t) ≠ (u, bit) := fun h => hwu (congrArg Prod.fst h)
                    exact Or.inr ⟨t, by simpa [r', hne] using hs⟩
              exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
            refine sodAlt_adversary_lb d l r' rowCap hdl hst' (by omega) (by omega) fun x hx => ?_
            have hxr : r.Extends x := fun w b hw => hx w b (by
              have hne : w ≠ Sum.inr (u, bit) := fun h => by subst h; rw [hrv] at hw; cases hw
              simp [r', hne, hw])
            have hxv : x (Sum.inr (u, bit)) = false := hx (Sum.inr (u, bit)) false (by simp [r'])
            have := hsolve x hxr
            rw [DecisionTree.eval_node, hxv] at this
            exact this
          | true =>
            -- `a_u = some true` and `s_u[bit] = none`: NO bit of `s_u` is assigned yet!
            have hno_s : ∀ t, r (Sum.inr (u, t)) = none := fun t => by
              by_contra hne
              obtain ⟨_, hsc⟩ := hst.succComplete u t (Option.isSome_iff_ne_none.mpr hne)
              obtain ⟨_, c, hbits, _, _⟩ := hsc hau
              have := hbits bit; rw [hrv] at this; simp at this
            have hu_lt : u.1.val < rowCap := hst.activeRowLt u hau
            have hu_ltN : u.1.val + 1 < N := by omega
            -- Pick a fresh untouched column `c` on row `u.1 + 1`!
            have hex_c : ∃ c : Fin N, (⟨u.1.val + 1, hu_ltN⟩, c) ∉ sodAltTouched r := by
              by_contra hall; push Not at hall
              let emb : Fin N → Fin N × Fin N := fun c => (⟨u.1.val + 1, hu_ltN⟩, c)
              have hinj : Function.Injective emb := fun a b h => congrArg Prod.snd h
              have hsub : Finset.univ.image emb ⊆ sodAltTouched r := by
                intro w hw; rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩; exact hall c
              have hc : N ≤ (sodAltTouched r).card := by
                calc N = (Finset.univ : Finset (Fin N)).card := by simp
                  _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
                  _ ≤ (sodAltTouched r).card := Finset.card_le_card hsub
              omega
            rcases hex_c with ⟨c, hc_fresh⟩
            let nxt : Fin N × Fin N := (⟨u.1.val + 1, hu_ltN⟩, c)
            have hnxt_ne_u : nxt ≠ u := fun h => by
              have := congrArg (fun p : Fin N × Fin N => p.1.val) h; dsimp [nxt] at this; omega
            have hnxt_none_a : r (Sum.inl nxt) = none := by
              by_contra hne
              apply hc_fresh
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Or.inl (Option.isSome_iff_ne_none.mpr hne)⟩
            have hnxt_none_s : ∀ t, r (Sum.inr (nxt, t)) = none := fun t => by
              by_contra hne
              apply hc_fresh
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Or.inr ⟨t, Option.isSome_iff_ne_none.mpr hne⟩⟩
            let r' : PartialAssign (SoDAltVar N) := fun w =>
              match w with
              | Sum.inl v => if v = nxt then some true else r w
              | Sum.inr (v, t) => if v = u then some (bitOfNat (finBits N) c.val t) else r w
            have hst' : SodAltAdvState N r' (rowCap + 1) := {
              zeroActive := by
                have hne : (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩,
                    ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) ≠ nxt := by
                  intro h; have := congrArg (fun p : Fin N × Fin N => p.1.val) h
                  dsimp [nxt] at this; omega
                dsimp only [r']
                rw [ite_eq_right hne]
                exact hst.zeroActive
              activeRowLt := fun w hw => by
                by_cases hwn : w = nxt
                · subst hwn; dsimp [nxt]; omega
                · have hw' : r (Sum.inl w) = some true := by simpa [r', hwn] using hw
                  have := hst.activeRowLt w hw'; omega
              succComplete := fun w t₀ ht₀ => by
                by_cases hwu : w = u
                · subst hwu
                  refine ⟨by simp [r', hnxt_ne_u.symm, hau], fun _ =>
                    ⟨hu_ltN, c, fun t => by simp [r'], fun x hx => by
                      simp only [sodAltSucc_eq_decodeFin, decodeFin_eq_dite]
                      have hbf : (fun t => x (Sum.inr (w, t))) =
                          fun t => bitOfNat (finBits N) c.val t := by
                        funext t; exact hx _ _ (by simp [r'])
                      rw [hbf]
                      have hlt : c.val < 2 ^ finBits N :=
                        lt_of_lt_of_le c.isLt (le_two_pow_finBits N)
                      simp [decodeNat_bitOfNat hlt, c.isLt],
                    by simp [r', nxt]⟩⟩
                · have ht₀' : (r (Sum.inr (w, t₀))).isSome := by simpa [r', hwu] using ht₀
                  have hwn : w ≠ nxt := by
                    intro h; subst h; rw [hnxt_none_s t₀] at ht₀'; cases ht₀'
                  obtain ⟨h1, h2⟩ := hst.succComplete w t₀ ht₀'
                  refine ⟨by simpa [r', hwn] using h1, fun htrue => ?_⟩
                  have htrue' : r (Sum.inl w) = some true := by simpa [r', hwn] using htrue
                  obtain ⟨h, c', hbits, hsc, hnxt'⟩ := h2 htrue'
                  exact ⟨h, c', fun t => by simpa [r', hwu] using hbits t,
                    fun x hx => hsc x fun v b hv => hx v b (by
                      cases v with
                      | inl z =>
                        by_cases hzn : z = nxt
                        · subst hzn; rw [hnxt_none_a] at hv; cases hv
                        · simp [r', hzn, hv]
                      | inr zt =>
                        rcases zt with ⟨z, t⟩
                        by_cases hzu : z = u
                        · subst hzu; rw [hno_s t] at hv; cases hv
                        · simp [r', hzu, hv]),
                    by dsimp only [r']; split_ifs <;> simp [hnxt']⟩
            }
            have hcard' : (sodAltTouched r').card ≤ (sodAltTouched r).card + 2 := by
              have hsub : sodAltTouched r' ⊆ insert nxt (insert u (sodAltTouched r)) := by
                intro w hw
                rw [sodAltTouched, Finset.mem_filter] at hw
                by_cases hwn : w = nxt
                · subst hwn; exact Finset.mem_insert_self _ _
                · by_cases hwu : w = u
                  · subst hwu; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
                    simpa [r', hwn, hwu] using hw.2
              exact le_trans (Finset.card_le_card hsub)
                (le_trans (Finset.card_insert_le _ _)
                  (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
            have hxr_of : ∀ x, r'.Extends x → r.Extends x := fun x hx w b hw => hx w b (by
              cases w with
              | inl v =>
                by_cases hvn : v = nxt
                · subst hvn; rw [hnxt_none_a] at hw; cases hw
                · simp [r', hvn, hw]
              | inr vt =>
                rcases vt with ⟨v, t⟩
                by_cases hvu : v = u
                · subst hvu; rw [hno_s t] at hw; cases hw
                · simp [r', hvu, hw])
            cases hbit : bitOfNat (finBits N) c.val bit with
            | false =>
              refine sodAlt_adversary_lb d l r' (rowCap + 1) hdl hst' (by omega) (by omega)
                fun x hx => ?_
              have hxv : x (Sum.inr (u, bit)) = false :=
                hx (Sum.inr (u, bit)) false (by simp [r', hbit])
              have := hsolve x (hxr_of x hx)
              rw [DecisionTree.eval_node, hxv] at this
              exact this
            | true =>
              refine sodAlt_adversary_lb d rtree r' (rowCap + 1) hdr hst' (by omega) (by omega)
                fun x hx => ?_
              have hxv : x (Sum.inr (u, bit)) = true :=
                hx (Sum.inr (u, bit)) true (by simp [r', hbit])
              have := hsolve x (hxr_of x hx)
              rw [DecisionTree.eval_node, hxv] at this
              exact this

/-- **Lemma `lem:sod_glueable` (`main.tex:1709-1719`)**: `sodAltSeq` (the active-bit encoding of
`SoD`, black-box equivalent to `sodSeq`) is glueable. -/
public theorem lemma_sod_glueable : IsGlueable sodAltSeq := by
  classical
  -- Depth of completion tree `C p` is `≤ 20 * k ^ 3`.
  refine ⟨20, 3, fun C_k e_k => ?_⟩
  let A_big : ℕ := 160 * (C_k + 1) ^ 3 * 4 ^ (3 * e_k) + 100 * (C_k + 1) * 4 ^ e_k + 100
  obtain ⟨N₀, hN₀⟩ := exists_pow_gt_poly_log A_big (3 * e_k + 1)
  refine ⟨max N₀ 20, fun n hn k hk_ge hk_le P hP => ?_⟩
  let N := n + 1
  have hN_ge : N₀ ≤ N := by omega
  have hN_gt : A_big * (Nat.clog 2 N + 1) ^ (3 * e_k + 1) < N := hN₀ N hN_ge
  have : NeZero N := ⟨by omega⟩
  let e : Fin (sodAltSeq.inputLen n) ≃ SoDAltVar N :=
    (Fintype.equivFin (SoDAltVar N)).symm
  -- Bound `Nat.clog 2 (sodAltSeq.inputLen n + 2) ≤ 4 * (Nat.clog 2 N + 1)` and `k` vs `N`.
  set B := Nat.clog 2 (sodAltSeq.inputLen n + 2)
  have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
  have hk1 : 1 ≤ k := le_trans hB1 hk_ge
  have hcard_a : sodAltSeq.inputLen n = N * N + N * N * finBits N := by
    simp [sodAltSeq_inputLen, N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hfb_le_B : finBits N ≤ B := by
    have hle : N ≤ sodAltSeq.inputLen n + 2 := by rw [hcard_a]; nlinarith [show 1 ≤ N by omega]
    exact Nat.clog_mono_right 2 hle
  have hfb_le_k : finBits N ≤ k := le_trans hfb_le_B hk_ge
  have hB_le_N : B ≤ 4 * (Nat.clog 2 N + 1) := by
    have hNle : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) N
    have hfble : finBits N ≤ 2 ^ Nat.clog 2 N := le_of_lt Nat.lt_two_pow_self
    have h1 : sodAltSeq.inputLen n + 2 ≤ 2 ^ (4 * (Nat.clog 2 N + 1)) := by
      rw [hcard_a]
      have hpos : 1 ≤ 2 ^ Nat.clog 2 N := Nat.two_pow_pos _
      have hsq : N * N ≤ 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N := Nat.mul_le_mul hNle hNle
      have hcu : N * N * finBits N ≤ 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N :=
        Nat.mul_le_mul hsq hfble
      have h3 : 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N =
          2 ^ (3 * Nat.clog 2 N) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h4 : 2 ^ (3 * Nat.clog 2 N) ≤ 2 ^ (4 * Nat.clog 2 N) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 2 ^ (4 * (Nat.clog 2 N + 1)) = 16 * 2 ^ (4 * Nat.clog 2 N) := by
        rw [mul_add, mul_one, pow_add]; ring
      nlinarith
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr h1
  have hroom : 80 * k ^ 3 + 10 * k + 10 < N := by
    set L := Nat.clog 2 N + 1
    have hL1 : 1 ≤ L := by omega
    have hk_L : k ≤ (C_k + 1) * 4 ^ e_k * L ^ e_k := by
      have h1 : B ^ e_k ≤ 4 ^ e_k * L ^ e_k := by
        calc B ^ e_k ≤ (4 * L) ^ e_k := Nat.pow_le_pow_left hB_le_N e_k
          _ = 4 ^ e_k * L ^ e_k := mul_pow 4 L e_k
      calc k ≤ C_k * B ^ e_k := hk_le
        _ ≤ (C_k + 1) * (4 ^ e_k * L ^ e_k) := Nat.mul_le_mul (by omega) h1
        _ = (C_k + 1) * 4 ^ e_k * L ^ e_k := by ring
    have hk3 : k ^ 3 ≤ (C_k + 1) ^ 3 * 4 ^ (3 * e_k) * L ^ (3 * e_k) := by
      calc k ^ 3 ≤ ((C_k + 1) * 4 ^ e_k * L ^ e_k) ^ 3 := Nat.pow_le_pow_left hk_L 3
        _ = (C_k + 1) ^ 3 * (4 ^ e_k) ^ 3 * (L ^ e_k) ^ 3 := by rw [mul_pow, mul_pow]
        _ = (C_k + 1) ^ 3 * 4 ^ (3 * e_k) * L ^ (3 * e_k) := by
            rw [← pow_mul, ← pow_mul, mul_comm e_k 3]
    have hL_ek : L ^ e_k ≤ L ^ (3 * e_k + 1) := Nat.pow_le_pow_right hL1 (by omega)
    have hL_3ek : L ^ (3 * e_k) ≤ L ^ (3 * e_k + 1) := Nat.pow_le_pow_right hL1 (by omega)
    have hL_1 : 1 ≤ L ^ (3 * e_k + 1) := Nat.one_le_pow _ _ hL1
    have h80 : 80 * k ^ 3 ≤ 80 * (C_k + 1) ^ 3 * 4 ^ (3 * e_k) * L ^ (3 * e_k + 1) := by
      calc 80 * k ^ 3 ≤ 80 * ((C_k + 1) ^ 3 * 4 ^ (3 * e_k) * L ^ (3 * e_k)) :=
            Nat.mul_le_mul_left 80 hk3
        _ = 80 * (C_k + 1) ^ 3 * 4 ^ (3 * e_k) * L ^ (3 * e_k) := by ring
        _ ≤ 80 * (C_k + 1) ^ 3 * 4 ^ (3 * e_k) * L ^ (3 * e_k + 1) :=
            Nat.mul_le_mul_left _ hL_3ek
    have h10 : 10 * k ≤ 10 * (C_k + 1) * 4 ^ e_k * L ^ (3 * e_k + 1) := by
      calc 10 * k ≤ 10 * ((C_k + 1) * 4 ^ e_k * L ^ e_k) := Nat.mul_le_mul_left 10 hk_L
        _ = 10 * (C_k + 1) * 4 ^ e_k * L ^ e_k := by ring
        _ ≤ 10 * (C_k + 1) * 4 ^ e_k * L ^ (3 * e_k + 1) := Nat.mul_le_mul_left _ hL_ek
    dsimp only [A_big] at hN_gt
    nlinarith
  -- Define the completion tree `C_raw` directly on `SoDAltVar N`!
  let zN : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let rowThresh : ℕ := N - 2 * k - 5
  let C_raw (p : PartialAssign (SoDAltVar N)) : DecisionTree (SoDAltVar N) Unit :=
    let nodes : List (Fin N × Fin N) := (insert (zN, zN) (sodAltTouched p)).toList
    let stage13 : List (DecisionTree (SoDAltVar N) Unit) := nodes.map sodAltCheckNode
    let stage2 : List (DecisionTree (SoDAltVar N) Unit) :=
      (nodes.filter fun u => decide (rowThresh ≤ u.1.val)).map (sodAltFollowPath (2 * k + 5))
    dtSeqUnit (stage13 ++ stage2)
  have hC_raw_depth : ∀ p : PartialAssign (SoDAltVar N), p.size ≤ k →
      (C_raw p).depth ≤ 20 * k ^ 3 := by
    intro p hp
    unfold C_raw
    dsimp only
    let nodes := (insert (zN, zN) (sodAltTouched p)).toList
    have hlen_nodes : nodes.length ≤ k + 1 := by
      rw [Finset.length_toList]
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (card_sodAltTouched_le p) hp) 1)
    have hlen_all : ((nodes.map sodAltCheckNode) ++
        ((nodes.filter fun u => decide (rowThresh ≤ u.1.val)).map
          (sodAltFollowPath (2 * k + 5)))).length ≤ 2 * (k + 1) := by
      simp only [List.length_append, List.length_map]
      have hf := List.length_filter_le (fun u : Fin N × Fin N => decide (rowThresh ≤ u.1.val)) nodes
      omega
    have hmax_d : ∀ T ∈ (nodes.map sodAltCheckNode) ++
        ((nodes.filter fun u => decide (rowThresh ≤ u.1.val)).map
          (sodAltFollowPath (2 * k + 5))),
        T.depth ≤ (2 * k + 5) * (k + 1) := by
      intro T hT
      rw [List.mem_append, List.mem_map, List.mem_map] at hT
      rcases hT with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
      · have h1 := depth_sodAltCheckNode_le u
        have : finBits N + 2 ≤ 2 * (k + 1) := by omega
        nlinarith
      · have h1 := depth_sodAltFollowPath_le (2 * k + 5) u
        have h2 : finBits N + 1 ≤ k + 1 := by omega
        exact le_trans h1 (Nat.mul_le_mul_left _ h2)
    have hseq := depth_dtSeqUnit_le _ _ hmax_d
    have hprod : 2 * (k + 1) * ((2 * k + 5) * (k + 1)) ≤ 20 * k ^ 3 := by
      have hk_sq : k ^ 3 = k * k * k := by ring
      have : 2 * (k + 1) ≤ 4 * k := by omega
      have : 2 * k + 5 ≤ 7 * k := by omega
      -- Actually for `k = 1`, `2 * 2 * (7 * 2) = 56 > 20`! Wait: `k ≥ B = clog 2 (N^2 + ...) ≥ 8`
      -- because `N ≥ 20`!
      have hN20 : 20 ≤ N := by omega
      have hB_ge8 : 8 ≤ B := by
        have hle : 2 ^ 7 < sodAltSeq.inputLen n + 2 := by
          rw [hcard_a]; nlinarith
        have hlt : 7 < B := by
          by_contra h7
          have hpow : sodAltSeq.inputLen n + 2 ≤ 2 ^ 7 :=
            (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
          omega
        omega
      have hk8 : 8 ≤ k := le_trans hB_ge8 hk_ge
      nlinarith [show k ^ 3 = k * k * k by ring]
    exact le_trans hseq (le_trans (Nat.mul_le_mul_right _ hlen_all) hprod)
  -- Structural invariant on any non-witnessing leaf `q ∈ completionSet (C_raw p) p` (`p.size ≤ k`).
  have hleaf_inv : ∀ (p : PartialAssign (SoDAltVar N)), p.size ≤ k →
      ∀ q ∈ completionSet (C_raw p) p, ¬ q.Witnessing (sodAltProblem N) →
      q.size ≤ k + 20 * k ^ 3 ∧
      q (Sum.inl (zN, zN)) = some true ∧
      (∀ u : Fin N × Fin N, q (Sum.inl u) = some true → u.1.val ≤ rowThresh) ∧
      (∀ (u : Fin N × Fin N) (t₀ : Fin (finBits N)), (q (Sum.inr (u, t₀))).isSome →
        (q (Sum.inl u)).isSome ∧
        (q (Sum.inl u) = some true →
          ∃ (h : u.1.val + 1 < N) (c : Fin N),
            (∀ t, (q (Sum.inr (u, t))).isSome) ∧
            (∀ x, q.Extends x → sodAltSucc x u = c) ∧
            q (Sum.inl (⟨u.1.val + 1, h⟩, c)) = some true)) := by
    intro p hp q hq hnw
    rcases hq with ⟨r, u_unit, hr, hcons, rfl⟩
    cases u_unit
    have hq_sz : (p.union r).size ≤ k + 20 * k ^ 3 :=
      le_trans (PartialAssign.size_union_le p r)
        (Nat.add_le_add hp (le_trans (dtPartialLeaves_size_le (C_raw p) hr) (hC_raw_depth p hp)))
    let nodes := (insert (zN, zN) (sodAltTouched p)).toList
    -- Helper: split `dtSeqUnit (L₁ ++ L₂)` at the boundary!
    have hseq_append : ∀ (L₁ L₂ : List (DecisionTree (SoDAltVar N) Unit))
        (a₀ a_end : PartialAssign (SoDAltVar N)),
        (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit (L₁ ++ L₂)) →
        ∃ a_mid, (a_mid, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit L₁) ∧
          (a_end, ()) ∈ dtPartialLeavesAux a_mid (dtSeqUnit L₂) := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ a₀ a_end h
        exact ⟨a₀, by simp [dtSeqUnit_nil, dtPartialLeavesAux_leaf], h⟩
      | cons T tl ih =>
        intro L₂ a₀ a_end h
        obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step T (tl ++ L₂) a₀ a_end h
        obtain ⟨a_mid, hm1, hm2⟩ := ih L₂ a₁ a_end h2
        -- Recombine leaves of `T` and `dtSeqUnit tl`.
        have hbind_mem : ∀ (U : DecisionTree (SoDAltVar N) Unit)
            (f : Unit → DecisionTree (SoDAltVar N) Unit)
            (x y z : PartialAssign (SoDAltVar N)),
            (y, ()) ∈ dtPartialLeavesAux x U →
            (z, ()) ∈ dtPartialLeavesAux y (f ()) →
            (z, ()) ∈ dtPartialLeavesAux x (U.bind f) := by
          intro U f
          induction U with
          | leaf u =>
            intro x y z hxy hyz
            cases u
            simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
              Prod.mk.injEq] at hxy
            rw [← hxy.1]; simpa [DecisionTree.bind] using hyz
          | node i l r' ihl ihr =>
            intro x y z hxy hyz
            simp only [DecisionTree.bind, dtPartialLeavesAux_node] at hxy ⊢
            cases hx : x i with
            | some c =>
              rw [hx] at hxy
              cases c with
              | false => exact ihl x y z hxy hyz
              | true => exact ihr x y z hxy hyz
            | none =>
              rw [hx, List.mem_append] at hxy
              rw [List.mem_append]
              rcases hxy with hl | hr'
              · exact Or.inl (ihl _ y z hl hyz)
              · exact Or.inr (ihr _ y z hr' hyz)
        exact ⟨a_mid, hbind_mem T (fun _ => dtSeqUnit tl) a₀ a₁ a_mid h1 hm1, hm2⟩
    -- Helper: extract leaf for any member `T ∈ L` of `dtSeqUnit L`!
    have hseq_mem : ∀ (L : List (DecisionTree (SoDAltVar N) Unit))
        (a₀ a_end : PartialAssign (SoDAltVar N)),
        (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit L) →
        (∀ v b, a₀ v = some b → a_end v = some b) ∧
        ∀ T ∈ L, ∃ a₁ a₂,
          (∀ v b, a₀ v = some b → a₁ v = some b) ∧
          (a₂, ()) ∈ dtPartialLeavesAux a₁ T ∧
          (∀ v b, a₂ v = some b → a_end v = some b) := by
      intro L
      induction L with
      | nil =>
        intro a₀ a_end h
        simp only [dtSeqUnit_nil, dtPartialLeavesAux_leaf,
          List.mem_singleton, Prod.mk.injEq] at h
        rw [h.1]; exact ⟨fun _ _ h => h, fun _ h => nomatch h⟩
      | cons T tl ih =>
        intro a₀ a_end h
        obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step T tl a₀ a_end h
        have hsub1 := (dtPartialLeavesAux_eval T a₀ h1).1
        obtain ⟨hsub2, hmem_tl⟩ := ih a₁ a_end h2
        refine ⟨fun v b hv => hsub2 v b (hsub1 v b hv), fun U hU => ?_⟩
        rcases List.mem_cons.mp hU with rfl | hU'
        · exact ⟨a₀, a₁, fun _ _ h => h, h1, hsub2⟩
        · obtain ⟨b₁, b₂, hb1, hb2, hb3⟩ := hmem_tl U hU'
          exact ⟨b₁, b₂, fun v b hv => hb1 v b (hsub1 v b hv), hb2, hb3⟩
    obtain ⟨r₁, hr₁, hr₂⟩ := hseq_append _ _ (PartialAssign.empty _) r hr
    have hr₁_sub := (hseq_mem _ _ _ hr₂).1
    -- Stage 1+3 properties on `r₁`:
    have hr₁_nodes : ∀ u ∈ nodes,
        (r₁ (Sum.inl u)).isSome ∧
        (∀ t : Fin (finBits N), (r₁ (Sum.inr (u, t))).isSome) ∧
        (∀ (h : u.1.val + 1 < N), r₁ (Sum.inl u) = some true →
          ∃ c : Fin N,
            (∀ x, r₁.Extends x → sodAltSucc x u = c) ∧
            (r₁ (Sum.inl (⟨u.1.val + 1, h⟩, c))).isSome) := by
      intro u hu
      obtain ⟨a₁, a₂, _, ha₂, hsub₂⟩ := (hseq_mem _ _ _ hr₁).2 (sodAltCheckNode u)
        (List.mem_map.mpr ⟨u, hu, rfl⟩)
      obtain ⟨_, ha_s, hs_s, hfwd, _⟩ := sodAltCheckNode_leaf_spec u a₁ a₂ ha₂
      refine ⟨?_, fun t => ?_, fun h htrue => ?_⟩
      · cases h2 : a₂ (Sum.inl u) with
        | none => simp [h2] at ha_s
        | some b => simp [hsub₂ _ _ h2]
      · cases h2 : a₂ (Sum.inr (u, t)) with
        | none => have := hs_s t; simp [h2] at this
        | some b => simp [hsub₂ _ _ h2]
      · have ha₂_t : a₂ (Sum.inl u) = some true := by
          cases h2 : a₂ (Sum.inl u) with
          | none => simp [h2] at ha_s
          | some b =>
            have := hsub₂ _ _ h2
            rw [htrue, Option.some.injEq] at this
            subst this; rfl
        obtain ⟨c, hsc, hnx⟩ := hfwd h ha₂_t
        refine ⟨c, fun x hx => hsc x (fun v b hv => hx v b (hsub₂ v b hv)), ?_⟩
        cases h2 : a₂ (Sum.inl (⟨u.1.val + 1, h⟩, c)) with
        | none => simp [h2] at hnx
        | some b => simp [hsub₂ _ _ h2]
    -- Every variable assigned in `r₁` is on `u ∈ nodes`, or `a_{(w.1+1, c)}` for active `w`.
    have hr₁_touch : ∀ v b, r₁ v = some b →
        (∃ u ∈ nodes, v = Sum.inl u ∨ ∃ t, v = Sum.inr (u, t)) ∨
        (∃ w ∈ nodes, ∃ (h : w.1.val + 1 < N) (c : Fin N),
          r₁ (Sum.inl w) = some true ∧ v = Sum.inl (⟨w.1.val + 1, h⟩, c)) := by
      have hgen : ∀ (L : List (Fin N × Fin N)) (a₀ a_end : PartialAssign (SoDAltVar N)),
          (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit (L.map sodAltCheckNode)) →
          ∀ v b, a_end v = some b → a₀ v = some b ∨
            (∃ u ∈ L, v = Sum.inl u ∨ ∃ t, v = Sum.inr (u, t)) ∨
            (∃ w ∈ L, ∃ (h : w.1.val + 1 < N) (c : Fin N),
              a_end (Sum.inl w) = some true ∧ v = Sum.inl (⟨w.1.val + 1, h⟩, c)) := by
        intro L
        induction L with
        | nil =>
          intro a₀ a_end h v b hv
          simp only [List.map_nil, dtSeqUnit_nil, dtPartialLeavesAux_leaf,
            List.mem_singleton, Prod.mk.injEq] at h
          rw [h.1] at hv; exact Or.inl hv
        | cons u tl ih =>
          intro a₀ a_end h v b hv
          obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step (sodAltCheckNode u)
            (tl.map sodAltCheckNode) a₀ a_end h
          have hsub_end := (hseq_mem _ _ _ h2).1
          rcases ih a₁ a_end h2 v b hv with ha₁ | ⟨w, hw, hvw⟩ | ⟨w, hw, hlt, c, hwt, rfl⟩
          · rcases (sodAltCheckNode_leaf_spec u a₀ a₁ h1).2.2.2.2 v b ha₁ with
                h0 | rfl | ⟨t, rfl⟩ | ⟨hlt, c, hut, rfl⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨u, List.mem_cons_self, Or.inl rfl⟩)
            · exact Or.inr (Or.inl ⟨u, List.mem_cons_self, Or.inr ⟨t, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨u, List.mem_cons_self, hlt, c, hsub_end _ _ hut, rfl⟩)
          · exact Or.inr (Or.inl ⟨w, List.mem_cons_of_mem u hw, hvw⟩)
          · exact Or.inr (Or.inr ⟨w, List.mem_cons_of_mem u hw, hlt, c, hwt, rfl⟩)
      intro v b hv
      rcases hgen nodes (PartialAssign.empty _) r₁ hr₁ v b hv with h0 | h1 | h2
      · cases h0
      · exact Or.inl h1
      · exact Or.inr h2
    -- Every `u ∈ nodes` with `rowThresh ≤ u.1.val` MUST have `r₁ (Sum.inl u) = some false`
    -- (otherwise Stage 2 witnesses a solution of `sodAltProblem N`, contradicting `hnw`!)
    have hr₁_band_false : ∀ u ∈ nodes, rowThresh ≤ u.1.val → r₁ (Sum.inl u) = some false := by
      intro u hu hrow
      have hs := (hr₁_nodes u hu).1
      cases hval : r₁ (Sum.inl u) with
      | none => simp [hval] at hs
      | some b =>
        cases b with
        | false => rfl
        | true =>
          exfalso
          have hmem2 : sodAltFollowPath (2 * k + 5) u ∈
              (nodes.filter fun w => decide (rowThresh ≤ w.1.val)).map
                (sodAltFollowPath (2 * k + 5)) :=
            List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, decide_eq_true hrow⟩, rfl⟩
          obtain ⟨a₁, a₂, hsub1, ha₂, hsub2⟩ := (hseq_mem _ _ _ hr₂).2 _ hmem2
          have ha₂_t : a₂ (Sum.inl u) = some true :=
            (dtPartialLeavesAux_eval _ a₁ ha₂).1 _ _ (hsub1 _ _ hval)
          have hw_a₂ : a₂.Witnessing (sodAltProblem N) :=
            sodAltFollowPath_witnessing (2 * k + 5) u a₁ a₂ (by omega) ha₂ ha₂_t
          have hw_r : r.Witnessing (sodAltProblem N) :=
            PartialAssign.witnessing_mono hsub2 hw_a₂
          have hw_q : (p.union r).Witnessing (sodAltProblem N) :=
            PartialAssign.witnessing_mono (fun v b hv => by
              cases hpv : p v with
              | none => simp [PartialAssign.union_apply, hpv, hv]
              | some b' =>
                have := hcons v b' b hpv hv; subst this; simp [PartialAssign.union_apply, hpv]) hw_r
          exact hnw hw_q
    -- Therefore Stage 2 does NOTHING (`r = r₁`)!!
    have hr_eq_r₁ : r = r₁ := by
      have hgen : ∀ (L : List (Fin N × Fin N)) (a₀ a_end : PartialAssign (SoDAltVar N)),
          (∀ u ∈ L, a₀ (Sum.inl u) = some false) →
          (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit (L.map (sodAltFollowPath (2 * k + 5)))) →
          a_end = a₀ := by
        intro L
        induction L with
        | nil =>
          intro a₀ a_end _ h
          simp only [List.map_nil, dtSeqUnit_nil, dtPartialLeavesAux_leaf,
            List.mem_singleton, Prod.mk.injEq] at h
          exact h.1
        | cons u tl ih =>
          intro a₀ a_end hall h
          obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step (sodAltFollowPath (2 * k + 5) u)
            (tl.map (sodAltFollowPath (2 * k + 5))) a₀ a_end h
          have ha1 : a₁ = a₀ :=
            sodAltFollowPath_of_false (2 * k + 5) u a₀ a₁ (hall u List.mem_cons_self) h1
          subst ha1
          exact ih a₁ a_end (fun w hw => hall w (List.mem_cons_of_mem u hw)) h2
      exact hgen _ r₁ r (fun u hu => by
        rcases List.mem_filter.mp hu with ⟨hun, hrow⟩
        exact hr₁_band_false u hun (of_decide_eq_true hrow)) hr₂
    -- Moreover, `p.union r = r` because every variable assigned by `p` is in `nodes`, hence
    -- assigned by `r₁ = r` (and consistent with `p`).
    have hq_eq_r : p.union r = r := by
      funext v
      cases hpv : p v with
      | none => simp [PartialAssign.union_apply, hpv]
      | some b =>
        have hrv_some : (r v).isSome := by
          rw [hr_eq_r₁]
          cases v with
          | inl u =>
            have hu : u ∈ nodes := Finset.mem_toList.mpr (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by simp [hpv])⟩))
            exact (hr₁_nodes u hu).1
          | inr ut =>
            rcases ut with ⟨u, t⟩
            have hu : u ∈ nodes := Finset.mem_toList.mpr (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨t, by simp [hpv]⟩⟩))
            exact (hr₁_nodes u hu).2.1 t
        cases hrv : r v with
        | none => simp [hrv] at hrv_some
        | some b' =>
          have hbb : b = b' := hcons v b b' hpv hrv
          subst hbb; simp [PartialAssign.union_apply, hpv, hrv]
    rw [hq_eq_r, hr_eq_r₁] at hnw ⊢
    -- Now read off all 4 conjuncts for `r₁`!
    have h00_mem : (zN, zN) ∈ nodes := Finset.mem_toList.mpr (Finset.mem_insert_self _ _)
    have h00_true : r₁ (Sum.inl (zN, zN)) = some true := by
      have hs := (hr₁_nodes (zN, zN) h00_mem).1
      cases h0 : r₁ (Sum.inl (zN, zN)) with
      | none => simp [h0] at hs
      | some b =>
        cases b with
        | true => rfl
        | false =>
          exfalso; exact hnw ⟨(zN, zN), fun x hx => Or.inl ⟨rfl, rfl, hx _ false h0⟩⟩
    have hrow_le : ∀ u : Fin N × Fin N, r₁ (Sum.inl u) = some true → u.1.val ≤ rowThresh := by
      intro u hu
      rcases hr₁_touch (Sum.inl u) true hu with ⟨w, hw, hvw | ⟨_, hbad⟩⟩ | ⟨w, hw, hlt, c, hwt, heq⟩
      · cases hvw
        by_contra hgt
        have hf := hr₁_band_false u hw (by omega)
        rw [hu] at hf; cases hf
      · cases hbad
      · cases heq
        by_cases hwr : rowThresh ≤ w.1.val
        · have hf := hr₁_band_false w hw hwr
          rw [hwt] at hf; cases hf
        · dsimp only; omega
    rw [hq_eq_r, hr_eq_r₁] at hq_sz
    refine ⟨hq_sz, h00_true, hrow_le, fun u t₀ ht₀ => ?_⟩
    -- Since `(r₁ (Sum.inr (u, t₀))).isSome`, `u ∈ nodes`!
    have hu_nodes : u ∈ nodes := by
      cases hval : r₁ (Sum.inr (u, t₀)) with
      | none => simp [hval] at ht₀
      | some b =>
        rcases hr₁_touch (Sum.inr (u, t₀)) b hval with
            ⟨w, hw, hbad | ⟨t, heq⟩⟩ | ⟨_, _, _, _, _, hbad⟩
        · cases hbad
        · cases heq; exact hw
        · cases hbad
    obtain ⟨ha_s, hs_s, hfwd⟩ := hr₁_nodes u hu_nodes
    refine ⟨ha_s, fun htrue => ?_⟩
    have hu_lt : u.1.val + 1 < N := by
      have := hrow_le u htrue; dsimp [rowThresh] at this; omega
    obtain ⟨c, hsc, hnx_s⟩ := hfwd hu_lt htrue
    have hnx_t : r₁ (Sum.inl (⟨u.1.val + 1, hu_lt⟩, c)) = some true := by
      cases h2 : r₁ (Sum.inl (⟨u.1.val + 1, hu_lt⟩, c)) with
      | none => simp [h2] at hnx_s
      | some b =>
        cases b with
        | true => rfl
        | false =>
          exfalso; exact hnw ⟨u, fun x hx => Or.inr (Or.inr ⟨hu_lt, hx _ true htrue,
            by rw [hsc x hx]; exact hx _ false h2⟩)⟩
    exact ⟨hu_lt, c, hs_s, hsc, hnx_t⟩
  -- Finish via `isKGlueable_reindex` and `sodAlt_adversary_lb`!
  refine ⟨fun p => dtRenameVars e.symm (C_raw (p ∘ e.symm)), fun p hp => ?_, ?_⟩
  · rw [depth_dtRenameVars]
    exact hC_raw_depth (p ∘ e.symm) (by rw [size_comp_equiv]; exact hP p hp)
  · refine isKGlueable_reindex e (sodAltProblem N) k P C_raw ?_
    intro q₁ hq₁ q₂ hq₂ hnw₁ hnw₂ hcons
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hq₁ hq₂
    rcases hq₁ with ⟨p₁, ⟨p₁', hp₁', rfl⟩, hq₁_c⟩
    rcases hq₂ with ⟨p₂, ⟨p₂', hp₂', rfl⟩, hq₂_c⟩
    have hp₁_sz : PartialAssign.size (p₁' ∘ e.symm) ≤ k := by
      rw [size_comp_equiv]; exact hP p₁' hp₁'
    have hp₂_sz : PartialAssign.size (p₂' ∘ e.symm) ≤ k := by
      rw [size_comp_equiv]; exact hP p₂' hp₂'
    obtain ⟨hsz₁, h00₁, hrow₁, hsc₁⟩ := hleaf_inv _ hp₁_sz q₁ hq₁_c hnw₁
    obtain ⟨hsz₂, h00₂, hrow₂, hsc₂⟩ := hleaf_inv _ hp₂_sz q₂ hq₂_c hnw₂
    set q := q₁.union q₂
    have hst_q : SodAltAdvState N q (rowThresh + 1) := {
      zeroActive := by
        change q₁.union q₂ (Sum.inl (zN, zN)) = some true
        simp only [PartialAssign.union_apply]
        rw [h00₁]; rfl
      activeRowLt := fun u hu => by
        simp only [q, PartialAssign.union_apply] at hu
        cases h1 : q₁ (Sum.inl u) with
        | none =>
          simp only [h1, Option.none_or] at hu
          have := hrow₂ u hu; omega
        | some b =>
          simp only [h1, Option.some_or, Option.some.injEq] at hu
          subst hu; have := hrow₁ u h1; omega
      succComplete := fun u t₀ ht₀ => by
        have hcase : (q₁ (Sum.inr (u, t₀))).isSome ∨ (q₂ (Sum.inr (u, t₀))).isSome := by
          simp only [q, PartialAssign.union_apply] at ht₀
          cases h1 : q₁ (Sum.inr (u, t₀)) with
          | none => simp only [h1, Option.none_or] at ht₀; exact Or.inr ht₀
          | some _ => exact Or.inl rfl
        rcases hcase with h1 | h2
        · obtain ⟨ha1, hsc⟩ := hsc₁ u t₀ h1
          refine ⟨by
            simp only [q, PartialAssign.union_apply]
            cases h : q₁ (Sum.inl u) with
            | none => simp [h] at ha1
            | some _ => rfl, fun htrue => ?_⟩
          have h1t : q₁ (Sum.inl u) = some true := by
            simp only [q, PartialAssign.union_apply] at htrue
            cases h : q₁ (Sum.inl u) with
            | none => simp [h] at ha1
            | some b => simp only [h, Option.some_or, Option.some.injEq] at htrue; rw [htrue]
          obtain ⟨h, c, hbits, hsc_c, hnxt⟩ := hsc h1t
          exact ⟨h, c, fun t => by
              simp only [q, PartialAssign.union_apply]
              cases h1b : q₁ (Sum.inr (u, t)) with
              | none => have := hbits t; simp [h1b] at this
              | some _ => rfl,
            fun x hx => hsc_c x ((PartialAssign.extends_union_iff hcons x).mp hx).1,
            by simp [q, PartialAssign.union_apply, hnxt]⟩
        · obtain ⟨ha2, hsc⟩ := hsc₂ u t₀ h2
          refine ⟨by
            simp only [q, PartialAssign.union_apply]
            cases h : q₁ (Sum.inl u) with
            | none => simpa [h] using ha2
            | some _ => rfl, fun htrue => ?_⟩
          have h2t : q₂ (Sum.inl u) = some true := by
            simp only [q, PartialAssign.union_apply] at htrue
            cases h : q₁ (Sum.inl u) with
            | none => simpa [h] using htrue
            | some b =>
              simp only [h, Option.some_or, Option.some.injEq] at htrue; subst htrue
              cases h2a : q₂ (Sum.inl u) with
              | none => simp [h2a] at ha2
              | some b₂ =>
                have := hcons (Sum.inl u) true b₂ h h2a; subst this; rfl
          obtain ⟨h, c, hbits, hsc_c, hnxt⟩ := hsc h2t
          refine ⟨h, c, fun t => ?_,
            fun x hx => hsc_c x ((PartialAssign.extends_union_iff hcons x).mp hx).2, ?_⟩
          · simp only [q, PartialAssign.union_apply]
            cases h1b : q₁ (Sum.inr (u, t)) with
            | none => simpa [h1b] using hbits t
            | some _ => rfl
          · simp only [q, PartialAssign.union_apply]
            cases h1n : q₁ (Sum.inl (⟨u.1.val + 1, h⟩, c)) with
            | none => simp [hnxt]
            | some b₁ =>
              have := hcons _ b₁ true h1n hnxt; subst this; rfl
    }
    have hcard_q : (sodAltTouched q).card + 2 * k + 2 < N := by
      have h1 : (sodAltTouched q).card ≤ q.size := card_sodAltTouched_le q
      have h2 : q.size ≤ q₁.size + q₂.size := PartialAssign.size_union_le q₁ q₂
      omega
    have hcap_q : rowThresh + 1 + k + 2 ≤ N := by dsimp [rowThresh]; omega
    have hlb : ∀ T : DecisionTree (SoDAltVar N) (Fin N × Fin N),
        dtSolvesRestricted (sodAltProblem N) q T → k < T.depth := fun T hT => by
      by_contra hle
      exact sodAlt_adversary_lb k T q (rowThresh + 1) (by omega) hst_q hcard_q hcap_q hT
    refine ⟨fun hw => ?_, hlb⟩
    rcases hw with ⟨o, ho⟩
    have hgt := hlb (DecisionTree.leaf o) (fun x hx => ho x hx)
    simp [DecisionTree.depth_leaf] at hgt

/-- **Theorem 4 (`thm:pls-ppp`, `main.tex:460-462`)**: `PLS^{dt} ⊈ PPP^{dt}` (witnessed by
`sodAltSeq`, or equivalently `sodSeq`). -/
public theorem theorem_pls_not_subset_ppp :
    ∃ R : QuerySearchProblemSeq, PLSdt R ∧ ¬ PPPdt R := by
  refine ⟨sodAltSeq, plsDt_sodAltSeq, fun hppp => ?_⟩
  have hppads_alt : PPADSdt sodAltSeq :=
    lemma_ppp_glueable_implies_ppads hppp lemma_sod_glueable
  exact not_ppadsDt_sodSeq (ppadsDt_sodSeq_of_sodAltSeq hppads_alt)

end

end Papers.arxiv_2205_02168
