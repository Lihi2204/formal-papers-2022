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

public import Papers.arxiv_2205_02168.GlueabilityEOPLCompletion
public import Papers.arxiv_2205_02168.GlueabilityPLS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Glueability of `EOPL*` and `EOPL^{dt} ⊈ UEOPL^{dt}` (Section 7.3, Theorem 5)

Formalizes Lemma `lem:eopl-glue` (`lemma_eopl_star_glueable`) and Theorem 5
(`theorem_eopl_not_subset_ueopl`: `EOPL^{dt} ⊈ UEOPL^{dt}`) of Göös et al.
(`arXiv:2205.02168`, `main.tex:464-466, 1772-1791`), and re-exports the full Section 7
glueability suite.
-/

namespace Papers.arxiv_2205_02168

open Cslib

public section

/-! ## Helper lemmas for `EOPL*` completion trees (`lem:eopl-glue`, `main.tex:1772-1791`) -/

private noncomputable def eoplStarCompTree {N : ℕ} [NeZero N] (k : ℕ)
    (p : PartialAssign (EoPLStarVar N)) : DecisionTree (EoPLStarVar N) Unit :=
  let _ := Classical.decEq (EoPLStarVar N)
  let rowLo : ℕ := k + 3
  let rowHi : ℕ := N - 2 * k - 5
  let zN : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let nodes : List (Fin N × Fin N) := (insert (zN, zN) (eoplStarTouched p)).toList
  let s1 : List (DecisionTree (EoPLStarVar N) Unit) := nodes.map eoplStarCheckNode
  let s2 : List (DecisionTree (EoPLStarVar N) Unit) :=
    (nodes.filter fun u => decide (u.1.val ≤ rowLo)).map (eoplStarFollowUp rowLo)
  let s3 : List (DecisionTree (EoPLStarVar N) Unit) :=
    (nodes.filter fun u => decide (rowHi ≤ u.1.val)).map (eoplStarFollowDown (2 * k + 6))
  dtSeqUnit (s1 ++ s2 ++ s3)

private theorem depth_eoplStarCompTree_le {N : ℕ} [NeZero N] {k : ℕ}
    (hk1 : 1 ≤ k) (hpb : ptrBits N ≤ k)
    (p : PartialAssign (EoPLStarVar N)) (hp : p.size ≤ k) :
    (eoplStarCompTree k p).depth ≤ 80 * k ^ 3 := by
  classical
  unfold eoplStarCompTree
  let rowLo : ℕ := k + 3
  let rowHi : ℕ := N - 2 * k - 5
  let zN : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  set nodes := (insert (zN, zN) (eoplStarTouched p)).toList
  have hlen : nodes.length ≤ k + 1 := by
    rw [Finset.length_toList]
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (card_eoplStarTouched_le p) hp) 1)
  have h1 : (nodes.map eoplStarCheckNode |>.map DecisionTree.depth).sum ≤
      nodes.length * (4 * ptrBits N + 3) := by
    rw [List.map_map]
    have hgen : ∀ L : List (Fin N × Fin N),
        (L.map (DecisionTree.depth ∘ eoplStarCheckNode)).sum ≤
          L.length * (4 * ptrBits N + 3) := fun L => by
      induction L with
      | nil => simp
      | cons u tl ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have hu := depth_eoplStarCheckNode_le u
        have : (tl.length + 1) * (4 * ptrBits N + 3) =
            (4 * ptrBits N + 3) + tl.length * (4 * ptrBits N + 3) := by ring
        dsimp only [Function.comp_def] at ih ⊢; omega
    exact hgen nodes
  have h2 : (((nodes.filter fun u => decide (u.1.val ≤ rowLo)).map
      (eoplStarFollowUp rowLo)).map DecisionTree.depth).sum ≤
      nodes.length * (rowLo * (2 * ptrBits N + 2)) := by
    rw [List.map_map]
    have hgen : ∀ L : List (Fin N × Fin N),
        (L.map (DecisionTree.depth ∘ eoplStarFollowUp rowLo)).sum ≤
          L.length * (rowLo * (2 * ptrBits N + 2)) := fun L => by
      induction L with
      | nil => simp
      | cons u tl ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have hu := depth_eoplStarFollowUp_le rowLo u
        have : (tl.length + 1) * (rowLo * (2 * ptrBits N + 2)) =
            rowLo * (2 * ptrBits N + 2) + tl.length * (rowLo * (2 * ptrBits N + 2)) := by ring
        dsimp only [Function.comp_def] at ih ⊢; omega
    exact le_trans (hgen _) (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
  have h3 : (((nodes.filter fun u => decide (rowHi ≤ u.1.val)).map
      (eoplStarFollowDown (2 * k + 6))).map DecisionTree.depth).sum ≤
      nodes.length * ((2 * k + 6) * (ptrBits N + 1)) := by
    rw [List.map_map]
    have hgen : ∀ L : List (Fin N × Fin N),
        (L.map (DecisionTree.depth ∘ eoplStarFollowDown (2 * k + 6))).sum ≤
          L.length * ((2 * k + 6) * (ptrBits N + 1)) := fun L => by
      induction L with
      | nil => simp
      | cons u tl ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have hu := depth_eoplStarFollowDown_le (2 * k + 6) u
        have : (tl.length + 1) * ((2 * k + 6) * (ptrBits N + 1)) =
            (2 * k + 6) * (ptrBits N + 1) +
              tl.length * ((2 * k + 6) * (ptrBits N + 1)) := by ring
        dsimp only [Function.comp_def] at ih ⊢; omega
    exact le_trans (hgen _) (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
  have hseq_sum : ∀ Ts : List (DecisionTree (EoPLStarVar N) Unit),
      (dtSeqUnit Ts).depth ≤ (Ts.map DecisionTree.depth).sum := fun Ts => by
    induction Ts with
    | nil => simp [dtSeqUnit_nil, DecisionTree.depth_leaf]
    | cons T tl ih =>
      simp only [dtSeqUnit_cons, List.map_cons, List.sum_cons]
      exact DecisionTree.depth_bind_le T _ fun _ => ih
  have hdt := hseq_sum ((nodes.map eoplStarCheckNode) ++
    ((nodes.filter fun u => decide (u.1.val ≤ rowLo)).map (eoplStarFollowUp rowLo)) ++
    ((nodes.filter fun u => decide (rowHi ≤ u.1.val)).map (eoplStarFollowDown (2 * k + 6))))
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append] at hdt
  have hk_cu : k ^ 2 ≤ k ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hk1
  have h1' : nodes.length * (4 * ptrBits N + 3) ≤ 14 * k ^ 3 := by
    have ha : nodes.length ≤ 2 * k := by omega
    have hb : 4 * ptrBits N + 3 ≤ 7 * k := by omega
    calc nodes.length * (4 * ptrBits N + 3) ≤ (2 * k) * (7 * k) := Nat.mul_le_mul ha hb
      _ = 14 * k ^ 2 := by ring
      _ ≤ 14 * k ^ 3 := Nat.mul_le_mul_left 14 hk_cu
  have h2' : nodes.length * (rowLo * (2 * ptrBits N + 2)) ≤ 32 * k ^ 3 := by
    have ha : nodes.length ≤ 2 * k := by omega
    have hb : rowLo ≤ 4 * k := by dsimp [rowLo]; omega
    have hc : 2 * ptrBits N + 2 ≤ 4 * k := by omega
    calc nodes.length * (rowLo * (2 * ptrBits N + 2))
        ≤ (2 * k) * ((4 * k) * (4 * k)) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
      _ = 32 * k ^ 3 := by ring
  have h3' : nodes.length * ((2 * k + 6) * (ptrBits N + 1)) ≤ 32 * k ^ 3 := by
    have ha : nodes.length ≤ 2 * k := by omega
    have hb : 2 * k + 6 ≤ 8 * k := by omega
    have hc : ptrBits N + 1 ≤ 2 * k := by omega
    calc nodes.length * ((2 * k + 6) * (ptrBits N + 1))
        ≤ (2 * k) * ((8 * k) * (2 * k)) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
      _ = 32 * k ^ 3 := by ring
  exact le_trans hdt (by omega)

private theorem dtPartialLeavesAux_seqUnit_append {N : ℕ}
    (L₁ L₂ : List (DecisionTree (EoPLStarVar N) Unit))
    (a₀ a_end : PartialAssign (EoPLStarVar N)) :
    (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit (L₁ ++ L₂)) →
    ∃ a_mid, (a_mid, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit L₁) ∧
      (a_end, ()) ∈ dtPartialLeavesAux a_mid (dtSeqUnit L₂) := by
  induction L₁ generalizing a₀ with
  | nil =>
    intro h
    exact ⟨a₀, by simp [dtSeqUnit_nil, dtPartialLeavesAux_leaf], h⟩
  | cons T tl ih =>
    intro h
    obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step T (tl ++ L₂) a₀ a_end h
    obtain ⟨a_mid, hm1, hm2⟩ := ih a₁ h2
    refine ⟨a_mid, ?_, hm2⟩
    have hbind_mem : ∀ (T₁ T₂ : DecisionTree (EoPLStarVar N) Unit)
        (b₀ b₁ b₂ : PartialAssign (EoPLStarVar N)),
        (b₁, ()) ∈ dtPartialLeavesAux b₀ T₁ → (b₂, ()) ∈ dtPartialLeavesAux b₁ T₂ →
        (b₂, ()) ∈ dtPartialLeavesAux b₀ (T₁.bind fun _ => T₂) := by
      intro T₁
      induction T₁ with
      | leaf _ =>
        intro T₂ b₀ b₁ b₂ h1' h2'
        simp only [dtPartialLeavesAux_leaf, List.mem_singleton,
          Prod.mk.injEq] at h1'
        rw [h1'.1] at h2'; simpa [DecisionTree.bind] using h2'
      | node i l r ihl ihr =>
        intro T₂ b₀ b₁ b₂ h1' h2'
        simp only [DecisionTree.bind, dtPartialLeavesAux_node] at h1' ⊢
        cases hb : b₀ i with
        | some c =>
          rw [hb] at h1'
          cases c with
          | false => exact ihl T₂ b₀ b₁ b₂ h1' h2'
          | true => exact ihr T₂ b₀ b₁ b₂ h1' h2'
        | none =>
          rw [hb, List.mem_append] at h1'
          rw [List.mem_append]
          rcases h1' with hl | hr
          · exact Or.inl (ihl T₂ _ b₁ b₂ hl h2')
          · exact Or.inr (ihr T₂ _ b₁ b₂ hr h2')
    exact hbind_mem T (dtSeqUnit tl) a₀ a₁ a_mid h1 hm1

private theorem dtPartialLeavesAux_seqUnit_mem {N : ℕ}
    (L : List (DecisionTree (EoPLStarVar N) Unit))
    (a₀ a_end : PartialAssign (EoPLStarVar N)) :
    (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit L) →
    (∀ v b, a₀ v = some b → a_end v = some b) ∧
    ∀ T ∈ L, ∃ a₁ a₂,
      (∀ v b, a₀ v = some b → a₁ v = some b) ∧
      (a₂, ()) ∈ dtPartialLeavesAux a₁ T ∧
      (∀ v b, a₂ v = some b → a_end v = some b) := by
  induction L generalizing a₀ with
  | nil =>
    intro h
    simp only [dtSeqUnit_nil, dtPartialLeavesAux_leaf,
      List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]; exact ⟨fun _ _ h => h, fun _ h => nomatch h⟩
  | cons T tl ih =>
    intro h
    obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step T tl a₀ a_end h
    have hsub1 := (dtPartialLeavesAux_eval T a₀ h1).1
    obtain ⟨hsub2, hmem_tl⟩ := ih a₁ h2
    refine ⟨fun v b hv => hsub2 v b (hsub1 v b hv), fun U hU => ?_⟩
    rcases List.mem_cons.mp hU with rfl | hU'
    · exact ⟨a₀, a₁, fun _ _ h => h, h1, hsub2⟩
    · obtain ⟨b₁, b₂, hb1, hb2, hb3⟩ := hmem_tl U hU'
      exact ⟨b₁, b₂, fun v b hv => hb1 v b (hsub1 v b hv), hb2, hb3⟩

private theorem eoplStar_stage1_touch {N : ℕ}
    (L : List (Fin N × Fin N)) (a₀ a_end : PartialAssign (EoPLStarVar N))
    (h : (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit (L.map eoplStarCheckNode))) :
    ∀ v b, a_end v = some b → a₀ v = some b ∨
      (∃ u ∈ L, v = Sum.inl u ∨ (∃ t, v = Sum.inr (false, u, t)) ∨
        (∃ t, v = Sum.inr (true, u, t))) ∨
      (∃ w ∈ L, ∃ (hlt : w.1.val + 1 < N) (c : Fin N),
        a_end (Sum.inl w) = some true ∧
        (∀ x, a_end.Extends x → eoplStarSucc x w = some c) ∧
        (v = Sum.inl (⟨w.1.val + 1, hlt⟩, c) ∨
          ∃ t, v = Sum.inr (true, (⟨w.1.val + 1, hlt⟩, c), t))) ∨
      (∃ w ∈ L, ∃ (hpos : 0 < w.1.val) (c : Fin N),
        a_end (Sum.inl w) = some true ∧
        (∀ x, a_end.Extends x → eoplStarPred x w = some c) ∧
        (v = Sum.inl (⟨w.1.val - 1, by omega⟩, c) ∨
          ∃ t, v = Sum.inr (false, (⟨w.1.val - 1, by omega⟩, c), t))) := by
  induction L generalizing a₀ with
  | nil =>
    intro v b hv
    simp only [List.map_nil, dtSeqUnit_nil, dtPartialLeavesAux_leaf,
      List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1] at hv; exact Or.inl hv
  | cons u tl ih =>
    intro v b hv
    obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step (eoplStarCheckNode u)
      (tl.map eoplStarCheckNode) a₀ a_end h
    have hsub_end := (dtPartialLeavesAux_seqUnit_mem _ _ _ h2).1
    rcases ih a₁ h2 v b hv with ha₁ | ⟨w, hw, hvw⟩ |
        ⟨w, hw, hlt, c, hwt, hsc, hv'⟩ | ⟨w, hw, hpos, c, hwt, hpc, hv'⟩
    · obtain ⟨_, _, _, _, optS, optP, hsp_e, _, ht1⟩ :=
        eoplStarCheckNode_leaf_spec u a₀ a₁ h1
      rcases ht1 v b ha₁ with h0 | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩ |
          ⟨hlt, c, hut, hos, hv'⟩ | ⟨hpos, c, hut, hop, hv'⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨u, List.mem_cons_self, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨u, List.mem_cons_self, Or.inr (Or.inl ⟨t, rfl⟩)⟩)
      · exact Or.inr (Or.inl ⟨u, List.mem_cons_self, Or.inr (Or.inr ⟨t, rfl⟩)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, List.mem_cons_self, hlt, c, hsub_end _ _ hut,
          fun x hx => by
            have := (hsp_e x (fun w' b' hw' => hx w' b' (hsub_end w' b' hw'))).1
            rwa [hos] at this, hv'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u, List.mem_cons_self, hpos, c, hsub_end _ _ hut,
          fun x hx => by
            have := (hsp_e x (fun w' b' hw' => hx w' b' (hsub_end w' b' hw'))).2
            rwa [hop] at this, hv'⟩))
    · exact Or.inr (Or.inl ⟨w, List.mem_cons_of_mem u hw, hvw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w, List.mem_cons_of_mem u hw, hlt, c, hwt, hsc, hv'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, List.mem_cons_of_mem u hw, hpos, c, hwt, hpc, hv'⟩))

private theorem eoplStar_stage2_list_inv {N : ℕ} [NeZero N] (rowLo : ℕ)
    (r₁₂ : PartialAssign (EoPLStarVar N)) (hnw : ¬ r₁₂.Witnessing (eoplStarProblem N))
    (L : List (Fin N × Fin N)) (a₀ a_end : PartialAssign (EoPLStarVar N))
    (hL : ∀ u ∈ L, u.1.val ≤ rowLo)
    (h : (a_end, ()) ∈ dtPartialLeavesAux a₀ (dtSeqUnit (L.map (eoplStarFollowUp rowLo))))
    (hsube : ∀ v b, a_end v = some b → r₁₂ v = some b) :
    (∀ w, a₀ (Sum.inl w) ≠ some true → a_end (Sum.inl w) = some true →
      w.1.val ≤ rowLo ∧
      ((w.1.val ≠ 0 ∨ w.2.val ≠ 0) → ∀ t, (r₁₂ (Sum.inr (true, w, t))).isSome)) ∧
    (∀ w t₀, a₀ (Sum.inr (false, w, t₀)) = none → (a_end (Sum.inr (false, w, t₀))).isSome →
      ∃ (hlt : w.1.val + 1 < N) (c : Fin N),
        r₁₂ (Sum.inl w) = some true ∧
        (∀ t, (r₁₂ (Sum.inr (false, w, t))).isSome) ∧
        (∀ x, r₁₂.Extends x → eoplStarSucc x w = some c) ∧
        r₁₂ (Sum.inl (⟨w.1.val + 1, hlt⟩, c)) = some true ∧
        (∀ t, (r₁₂ (Sum.inr (true, (⟨w.1.val + 1, hlt⟩, c), t))).isSome) ∧
        (∀ x, r₁₂.Extends x → eoplStarPred x (⟨w.1.val + 1, hlt⟩, c) = some w.2)) ∧
    (∀ w t₀, a₀ (Sum.inr (true, w, t₀)) = none → (a_end (Sum.inr (true, w, t₀))).isSome →
      w.1.val ≤ rowLo ∧ (w.1.val ≠ 0 ∨ w.2.val ≠ 0) ∧
      ∃ (hpos : 0 < w.1.val) (c : Fin N),
        r₁₂ (Sum.inl w) = some true ∧
        (∀ t, (r₁₂ (Sum.inr (true, w, t))).isSome) ∧
        (∀ x, r₁₂.Extends x → eoplStarPred x w = some c) ∧
        r₁₂ (Sum.inl (⟨w.1.val - 1, by omega⟩, c)) = some true ∧
        (∀ t, (r₁₂ (Sum.inr (false, (⟨w.1.val - 1, by omega⟩, c), t))).isSome) ∧
        (∀ x, r₁₂.Extends x → eoplStarSucc x (⟨w.1.val - 1, by omega⟩, c) = some w.2)) := by
  induction L generalizing a₀ with
  | nil =>
    simp only [List.map_nil, dtSeqUnit_nil, dtPartialLeavesAux_leaf,
      List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]
    exact ⟨fun _ h0 h1 => (h0 h1).elim,
      fun _ _ h0 h1 => by rw [h0] at h1; simp at h1,
      fun _ _ h0 h1 => by rw [h0] at h1; simp at h1⟩
  | cons u tl ih =>
    obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step (eoplStarFollowUp rowLo u)
      (tl.map (eoplStarFollowUp rowLo)) a₀ a_end h
    have hsub12 := (dtPartialLeavesAux_seqUnit_mem _ _ _ h2).1
    have hsub1q : ∀ v b, a₁ v = some b → r₁₂ v = some b := fun v b hv =>
      hsube v b (hsub12 v b hv)
    have hu_le : u.1.val ≤ rowLo := hL u List.mem_cons_self
    obtain ⟨_, _, h1a, h1s, h1p⟩ :=
      eoplStarFollowUp_spec rowLo u a₀ a₁ r₁₂ hu_le h1 hsub1q hnw
    obtain ⟨h2a, h2s, h2p⟩ :=
      ih a₁ (fun w hw => hL w (List.mem_cons_of_mem u hw)) h2
    have hlift1 : ∀ v, (a₁ v).isSome → (r₁₂ v).isSome := fun v hv => by
      cases h' : a₁ v with
      | none => simp [h'] at hv
      | some b => simp [hsub1q v b h']
    refine ⟨fun w h0 h_end => ?_, fun w t₀ h0 h_end => ?_, fun w t₀ h0 h_end => ?_⟩
    · by_cases h1t : a₁ (Sum.inl w) = some true
      · obtain ⟨hrow, hpw⟩ := h1a w h0 h1t
        exact ⟨le_trans hrow hu_le, fun hne t => hlift1 _ (hpw hne t)⟩
      · exact h2a w h1t h_end
    · by_cases h1n : a₁ (Sum.inr (false, w, t₀)) = none
      · exact h2s w t₀ h1n h_end
      · obtain ⟨hlt, c, ha1, hbits, hsc, ha2, hbp, hpc⟩ :=
          h1s w t₀ h0 (Option.isSome_iff_ne_none.mpr h1n)
        exact ⟨hlt, c, hsub1q _ _ ha1, fun t => hlift1 _ (hbits t), hsc,
          hsub1q _ _ ha2, fun t => hlift1 _ (hbp t), hpc⟩
    · by_cases h1n : a₁ (Sum.inr (true, w, t₀)) = none
      · exact h2p w t₀ h1n h_end
      · obtain ⟨hrow, hne', hpos, c, ha1, hbits, hpc, ha2, hbs, hsc⟩ :=
          h1p w t₀ h0 (Option.isSome_iff_ne_none.mpr h1n)
        exact ⟨le_trans hrow hu_le, hne', hpos, c, hsub1q _ _ ha1,
          fun t => hlift1 _ (hbits t), hpc, hsub1q _ _ ha2,
          fun t => hlift1 _ (hbs t), hsc⟩

private theorem eoplStar_stage2_prv_pred {N : ℕ} [NeZero N] {rowLo : ℕ} (hrow_pos : 0 < rowLo)
    (nodes : List (Fin N × Fin N)) (r₁ r₁₂ : PartialAssign (EoPLStarVar N))
    (hr₂ : (r₁₂, ()) ∈ dtPartialLeavesAux r₁
      (dtSeqUnit ((nodes.filter fun w => decide (w.1.val ≤ rowLo)).map (eoplStarFollowUp rowLo))))
    (hnw : ¬ r₁₂.Witnessing (eoplStarProblem N))
    {u : Fin N × Fin N} (hu : u ∈ nodes) (hrow : u.1.val ≤ rowLo)
    (hut : r₁₂ (Sum.inl u) = some true)
    (hpos : 0 < u.1.val) (c : Fin N)
    (hpc : ∀ x, r₁₂.Extends x → eoplStarPred x u = some c)
    (hne_prv : u.1.val - 1 ≠ 0 ∨ c.val ≠ 0) :
    ∀ t, (r₁₂ (Sum.inr (true, (⟨u.1.val - 1, by omega⟩, c), t))).isSome := by
  have hmem2 : eoplStarFollowUp rowLo u ∈
      (nodes.filter fun w => decide (w.1.val ≤ rowLo)).map (eoplStarFollowUp rowLo) :=
    List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, decide_eq_true hrow⟩, rfl⟩
  obtain ⟨a₁, a₂, _, ha₂, hsub₂⟩ := (dtPartialLeavesAux_seqUnit_mem _ _ _ hr₂).2 _ hmem2
  have hu_ne00 : ¬ (u.1.val = 0 ∧ u.2.val = 0) := by omega
  obtain ⟨f', hf'⟩ : ∃ f', rowLo = f' + 1 := ⟨rowLo - 1, by omega⟩
  rw [hf'] at ha₂
  simp only [eoplStarFollowUp_succ] at ha₂
  rw [dite_eq_right hu_ne00] at ha₂
  obtain ⟨bu, b₁, _, _, _, hb2u, hq1⟩ :=
    dtPartialLeavesAux_node_step (Sum.inl u) _ _ a₁ a₂ ha₂
  have hbu : bu = true := Option.some.inj ((hsub₂ _ _ hb2u).symm.trans hut)
  subst hbu
  simp only [↓reduceIte] at hq1
  obtain ⟨optP, _, hxp, b₂, _, _, _, _, hq2⟩ :=
    dtPartialLeavesAux_readPtrUnit true u _ b₁ a₂ hq1
  have hop : optP = some c := by
    let x₀ : EoPLStarVar N → Bool := fun v => (r₁₂ v).getD false
    have hx₀ : r₁₂.Extends x₀ := fun v b hv => by simp [x₀, hv]
    have h1 := hxp x₀ (fun v b hv => hx₀ v b (hsub₂ v b hv))
    have h2 := hpc x₀ hx₀
    simpa [h2] using h1.symm
  rw [hop] at hq2; dsimp only at hq2; rw [dite_eq_left hpos] at hq2
  let prv : Fin N × Fin N := (⟨u.1.val - 1, by omega⟩, c)
  obtain ⟨bp, b₃, _, _, _, hb2p, hq3⟩ :=
    dtPartialLeavesAux_node_step (Sum.inl prv) _ _ b₂ a₂ hq2
  have hbp : bp = true := by
    cases bp with
    | true => rfl
    | false =>
      exfalso
      exact hnw ⟨u, fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hpos, c, hx _ true hut, hpc x hx, Or.inl (hx _ false (hsub₂ _ _ hb2p))⟩)))))⟩
  subst hbp
  simp only [↓reduceIte] at hq3
  obtain ⟨_, _, _, b₄, _, _, _, _, hq4⟩ :=
    dtPartialLeavesAux_readPtrUnit false prv _ b₃ a₂ hq3
  have hrec := (eoplStarFollowUp_spec f' prv b₄ a₂ r₁₂
    (by dsimp [prv]; omega) hq4 hsub₂ hnw).2.1
  have hprv_p := hrec hb2p hne_prv
  intro t
  cases h : a₂ (Sum.inr (true, prv, t)) with
  | none => have := hprv_p t; simp [h] at this
  | some b =>
    have h2 : r₁₂ (Sum.inr (true, (⟨u.1.val - 1, by omega⟩, c), t)) = some b := hsub₂ _ _ h
    rw [h2]; rfl

private theorem eoplStarCompTree_leaf_inv {N : ℕ} [NeZero N] {k : ℕ}
    (hk1 : 1 ≤ k) (hpb : ptrBits N ≤ k) (hroom : 200 * k ^ 3 + 10 * k + 20 < N)
    (p : PartialAssign (EoPLStarVar N)) (hp : p.size ≤ k)
    (q : PartialAssign (EoPLStarVar N)) (hq : q ∈ completionSet (eoplStarCompTree k p) p)
    (hnw : ¬ q.Witnessing (eoplStarProblem N)) :
    q.size ≤ k + 80 * k ^ 3 ∧ EoPLStarAdvState N q (k + 2) (N - 2 * k - 5 + 1) := by
  classical
  let rowLo : ℕ := k + 3
  let rowHi : ℕ := N - 2 * k - 5
  let zN : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  rcases hq with ⟨r, _, hr, hcons, rfl⟩
  have hq_sz : (p.union r).size ≤ k + 80 * k ^ 3 :=
    le_trans (PartialAssign.size_union_le p r)
      (Nat.add_le_add hp (le_trans (dtPartialLeaves_size_le (eoplStarCompTree k p) hr)
        (depth_eoplStarCompTree_le hk1 hpb p hp)))
  set nodes := (insert (zN, zN) (eoplStarTouched p)).toList
  have hr' : (r, ()) ∈ dtPartialLeavesAux (PartialAssign.empty _)
      (dtSeqUnit ((nodes.map eoplStarCheckNode) ++
        ((nodes.filter fun u => decide (u.1.val ≤ rowLo)).map (eoplStarFollowUp rowLo)) ++
        ((nodes.filter fun u => decide (rowHi ≤ u.1.val)).map
          (eoplStarFollowDown (2 * k + 6))))) := hr
  obtain ⟨r₁₂, hr₁₂, hr₃⟩ := dtPartialLeavesAux_seqUnit_append _ _ (PartialAssign.empty _) r hr'
  obtain ⟨r₁, hr₁, hr₂⟩ := dtPartialLeavesAux_seqUnit_append _ _ (PartialAssign.empty _) r₁₂ hr₁₂
  have hr₁_to_r₁₂ := (dtPartialLeavesAux_seqUnit_mem _ _ _ hr₂).1
  have hr₁₂_to_r := (dtPartialLeavesAux_seqUnit_mem _ _ _ hr₃).1
  have hr₁_to_r : ∀ v b, r₁ v = some b → r v = some b := fun v b hv =>
    hr₁₂_to_r v b (hr₁_to_r₁₂ v b hv)
  -- Stage 1 properties on `r₁`.
  have hr₁_nodes : ∀ u ∈ nodes,
      (r₁ (Sum.inl u)).isSome ∧
      (∀ t, (r₁ (Sum.inr (false, u, t))).isSome) ∧
      (∀ t, (r₁ (Sum.inr (true, u, t))).isSome) ∧
      ∃ optS optP,
        (∀ x, r₁.Extends x → eoplStarSucc x u = optS ∧ eoplStarPred x u = optP) ∧
        (r₁ (Sum.inl u) = some true →
          (∀ (hlt : u.1.val + 1 < N) (c : Fin N), optS = some c →
            (r₁ (Sum.inl (⟨u.1.val + 1, hlt⟩, c))).isSome ∧
            (∀ t, (r₁ (Sum.inr (true, (⟨u.1.val + 1, hlt⟩, c), t))).isSome) ∧
            (∃ optPn, ∀ x, r₁.Extends x →
              eoplStarPred x (⟨u.1.val + 1, hlt⟩, c) = optPn)) ∧
          (∀ (hpos : 0 < u.1.val) (c : Fin N), optP = some c →
            (r₁ (Sum.inl (⟨u.1.val - 1, by omega⟩, c))).isSome ∧
            (∀ t, (r₁ (Sum.inr (false, (⟨u.1.val - 1, by omega⟩, c), t))).isSome) ∧
            (∃ optSp, ∀ x, r₁.Extends x →
              eoplStarSucc x (⟨u.1.val - 1, by omega⟩, c) = optSp))) := by
    intro u hu
    obtain ⟨a₁, a₂, _, ha₂, hsub₂⟩ := (dtPartialLeavesAux_seqUnit_mem _ _ _ hr₁).2
      (eoplStarCheckNode u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    obtain ⟨_, ha_s, hs_s, hp_s, optS, optP, hsp_e, hact_sp, _⟩ :=
      eoplStarCheckNode_leaf_spec u a₁ a₂ ha₂
    have hlift : ∀ v, (a₂ v).isSome → (r₁ v).isSome := fun v hv => by
      cases h : a₂ v with
      | none => simp [h] at hv
      | some b => simp [hsub₂ v b h]
    refine ⟨hlift _ ha_s, fun t => hlift _ (hs_s t), fun t => hlift _ (hp_s t), optS, optP,
      fun x hx => hsp_e x (fun v b hv => hx v b (hsub₂ v b hv)), fun ht => ?_⟩
    have ha₂_t : a₂ (Sum.inl u) = some true := by
      cases h : a₂ (Sum.inl u) with
      | none => simp [h] at ha_s
      | some b =>
        have := hsub₂ _ _ h; rw [ht, Option.some.injEq] at this; subst this; rfl
    obtain ⟨hfwd, hbwd⟩ := hact_sp ha₂_t
    refine ⟨fun hlt c hc => ?_, fun hpos c hc => ?_⟩
    · obtain ⟨h1, h2, optPn, h3⟩ := hfwd hlt c hc
      exact ⟨hlift _ h1, fun t => hlift _ (h2 t), optPn,
        fun x hx => h3 x (fun v b hv => hx v b (hsub₂ v b hv))⟩
    · obtain ⟨h1, h2, optSp, h3⟩ := hbwd hpos c hc
      exact ⟨hlift _ h1, fun t => hlift _ (h2 t), optSp,
        fun x hx => h3 x (fun v b hv => hx v b (hsub₂ v b hv))⟩
  have hr₁_touch : ∀ v b, r₁ v = some b →
      (∃ u ∈ nodes, v = Sum.inl u ∨ (∃ t, v = Sum.inr (false, u, t)) ∨
        (∃ t, v = Sum.inr (true, u, t))) ∨
      (∃ w ∈ nodes, ∃ (hlt : w.1.val + 1 < N) (c : Fin N),
        r₁ (Sum.inl w) = some true ∧ (∀ x, r₁.Extends x → eoplStarSucc x w = some c) ∧
        (v = Sum.inl (⟨w.1.val + 1, hlt⟩, c) ∨
          ∃ t, v = Sum.inr (true, (⟨w.1.val + 1, hlt⟩, c), t))) ∨
      (∃ w ∈ nodes, ∃ (hpos : 0 < w.1.val) (c : Fin N),
        r₁ (Sum.inl w) = some true ∧ (∀ x, r₁.Extends x → eoplStarPred x w = some c) ∧
        (v = Sum.inl (⟨w.1.val - 1, by omega⟩, c) ∨
          ∃ t, v = Sum.inr (false, (⟨w.1.val - 1, by omega⟩, c), t))) := by
    intro v b hv
    rcases eoplStar_stage1_touch nodes (PartialAssign.empty _) r₁ hr₁ v b hv with
      h0 | h1 | h2 | h3
    · cases h0
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  -- Every `u ∈ nodes` with `rowHi ≤ u.1.val` must have `r₁ (Sum.inl u) = some false`.
  have hr₁_band_false : ∀ u ∈ nodes, rowHi ≤ u.1.val → r₁ (Sum.inl u) = some false := by
    intro u hu hrow
    have hs := (hr₁_nodes u hu).1
    cases hval : r₁ (Sum.inl u) with
    | none => simp [hval] at hs
    | some b =>
      cases b with
      | false => rfl
      | true =>
        exfalso
        have hmem3 : eoplStarFollowDown (2 * k + 6) u ∈
            (nodes.filter fun w => decide (rowHi ≤ w.1.val)).map
              (eoplStarFollowDown (2 * k + 6)) :=
          List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, decide_eq_true hrow⟩, rfl⟩
        obtain ⟨a₁, a₂, hsub1, ha₂, hsub2⟩ := (dtPartialLeavesAux_seqUnit_mem _ _ _ hr₃).2 _ hmem3
        have ha₂_t : a₂ (Sum.inl u) = some true :=
          (dtPartialLeavesAux_eval _ a₁ ha₂).1 _ _ (hsub1 _ _ (hr₁_to_r₁₂ _ _ hval))
        have hw_a₂ : a₂.Witnessing (eoplStarProblem N) :=
          eoplStarFollowDown_witnessing (2 * k + 6) u a₁ a₂ (by dsimp [rowHi] at hrow; omega)
            ha₂ ha₂_t
        have hw_r : r.Witnessing (eoplStarProblem N) :=
          PartialAssign.witnessing_mono hsub2 hw_a₂
        have hw_q : (p.union r).Witnessing (eoplStarProblem N) :=
          PartialAssign.witnessing_mono (fun v b hv => by
            cases hpv : p v with
            | none => simp [PartialAssign.union_apply, hpv, hv]
            | some b' =>
              have := hcons v b' b hpv hv; subst this; simp [PartialAssign.union_apply, hpv]) hw_r
        exact hnw hw_q
  -- Stage 3 does nothing (`r = r₁₂`).
  have hr_eq_r₁₂ : r = r₁₂ := by
    have hgen : ∀ (L : List (Fin N × Fin N)) (a₀ a_end : PartialAssign (EoPLStarVar N)),
        (∀ u ∈ L, a₀ (Sum.inl u) = some false) →
        (a_end, ()) ∈ dtPartialLeavesAux a₀
          (dtSeqUnit (L.map (eoplStarFollowDown (2 * k + 6)))) →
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
        obtain ⟨a₁, h1, h2⟩ := dtPartialLeavesAux_seqUnit_step (eoplStarFollowDown (2 * k + 6) u)
          (tl.map (eoplStarFollowDown (2 * k + 6))) a₀ a_end h
        have ha1 : a₁ = a₀ :=
          eoplStarFollowDown_of_false (2 * k + 6) u a₀ a₁ (hall u List.mem_cons_self) h1
        subst ha1
        exact ih a₁ a_end (fun w hw => hall w (List.mem_cons_of_mem u hw)) h2
    exact hgen _ r₁₂ r (fun u hu => by
      rcases List.mem_filter.mp hu with ⟨hun, hrow⟩
      exact hr₁_to_r₁₂ _ _ (hr₁_band_false u hun (of_decide_eq_true hrow))) hr₃
  -- `p.union r = r` because Stage 1 assigns every variable touched by `p`.
  have hq_eq_r : p.union r = r := by
    funext v
    cases hpv : p v with
    | none => simp [PartialAssign.union_apply, hpv]
    | some b =>
      have hrv_some : (r v).isSome := by
        have h1 : (r₁ v).isSome := by
          cases v with
          | inl u =>
            have hu : u ∈ nodes := Finset.mem_toList.mpr (Finset.mem_insert_of_mem
              ((mem_eoplStarTouched p u).mpr (Or.inl (by simp [hpv]))))
            exact (hr₁_nodes u hu).1
          | inr ut =>
            rcases ut with ⟨isPred, u, t⟩
            cases isPred with
            | false =>
              have hu : u ∈ nodes := Finset.mem_toList.mpr (Finset.mem_insert_of_mem
                ((mem_eoplStarTouched p u).mpr (Or.inr (Or.inl ⟨t, by simp [hpv]⟩))))
              exact (hr₁_nodes u hu).2.1 t
            | true =>
              have hu : u ∈ nodes := Finset.mem_toList.mpr (Finset.mem_insert_of_mem
                ((mem_eoplStarTouched p u).mpr (Or.inr (Or.inr ⟨t, by simp [hpv]⟩))))
              exact (hr₁_nodes u hu).2.2.1 t
        cases hv1 : r₁ v with
        | none => simp [hv1] at h1
        | some b1 => simp [hr₁_to_r v b1 hv1]
      cases hrv : r v with
      | none => simp [hrv] at hrv_some
      | some b' =>
        have := hcons v b b' hpv hrv; subst this; simp [PartialAssign.union_apply, hpv, hrv]
  rw [hq_eq_r, hr_eq_r₁₂] at hnw hq_sz ⊢
  obtain ⟨ha2, hs2, hp2⟩ := eoplStar_stage2_list_inv rowLo r₁₂ hnw _ r₁ r₁₂
    (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2) hr₂ (fun _ _ h => h)
  -- Assemble all 5 fields of `EoPLStarAdvState N r₁₂ (k + 2) (rowHi + 1)`.
  have h00_mem : (zN, zN) ∈ nodes := Finset.mem_toList.mpr (Finset.mem_insert_self _ _)
  have h00_true : r₁₂ (Sum.inl (zN, zN)) = some true := by
    have hs := (hr₁_nodes (zN, zN) h00_mem).1
    cases h0 : r₁ (Sum.inl (zN, zN)) with
    | none => simp [h0] at hs
    | some b =>
      cases b with
      | true => exact hr₁_to_r₁₂ _ _ h0
      | false =>
        exfalso; exact hnw ⟨(zN, zN), fun x hx =>
          Or.inl ⟨rfl, rfl, hx _ false (hr₁_to_r₁₂ _ _ h0)⟩⟩
  have hact_lt : ∀ u : Fin N × Fin N, r₁₂ (Sum.inl u) = some true → u.1.val < rowHi + 1 := by
    intro u hu
    by_cases h1 : r₁ (Sum.inl u) = some true
    · rcases hr₁_touch (Sum.inl u) true h1 with
          ⟨w, hw, hvw | ⟨_, hbad⟩ | ⟨_, hbad⟩⟩ |
          ⟨w, hw, hlt, c, hwt, _, hvw | ⟨_, hbad⟩⟩ |
          ⟨w, hw, hpos, c, hwt, _, hvw | ⟨_, hbad⟩⟩
      · cases hvw
        by_contra hge
        have hf := hr₁_band_false u hw (by omega)
        rw [h1] at hf; cases hf
      · cases hbad
      · cases hbad
      · cases hvw
        by_cases hwr : rowHi ≤ w.1.val
        · have hf := hr₁_band_false w hw hwr; rw [hwt] at hf; cases hf
        · dsimp only; omega
      · cases hbad
      · cases hvw
        by_cases hwr : rowHi ≤ w.1.val
        · have hf := hr₁_band_false w hw hwr; rw [hwt] at hf; cases hf
        · dsimp only; omega
      · cases hbad
    · have hrow := (ha2 u h1 hu).1
      dsimp [rowLo, rowHi] at hrow ⊢; omega
  have hlow_pred : ∀ u : Fin N × Fin N, r₁₂ (Sum.inl u) = some true →
      (u.1.val ≠ 0 ∨ u.2.val ≠ 0) → u.1.val < k + 2 →
      ∀ t, (r₁₂ (Sum.inr (true, u, t))).isSome := by
    intro u hu hne hlt
    by_cases h1 : r₁ (Sum.inl u) = some true
    · rcases hr₁_touch (Sum.inl u) true h1 with
          ⟨w, hw, hvw | ⟨_, hbad⟩ | ⟨_, hbad⟩⟩ |
          ⟨w, hw, hltw, c, hwt, hsc, hvw | ⟨_, hbad⟩⟩ |
          ⟨w, hw, hposw, c, hwt, hpc, hvw | ⟨_, hbad⟩⟩
      · cases hvw
        intro t
        have ht := (hr₁_nodes u hw).2.2.1 t
        cases h : r₁ (Sum.inr (true, u, t)) with
        | none => simp [h] at ht
        | some b => simp [hr₁_to_r₁₂ _ _ h]
      · cases hbad
      · cases hbad
      · cases hvw
        obtain ⟨_, _, _, optS, _, hsp_e, hact_sp⟩ := hr₁_nodes w hw
        have hos : optS = some c := by
          let x₀ : EoPLStarVar N → Bool := fun v => (r₁ v).getD false
          have hx₀ : r₁.Extends x₀ := fun v b hv => by simp [x₀, hv]
          have h1' := (hsp_e x₀ hx₀).1; have h2' := hsc x₀ hx₀
          rw [h2'] at h1'; exact h1'.symm
        obtain ⟨_, hpn, _⟩ := (hact_sp hwt).1 hltw c hos
        intro t
        cases h : r₁ (Sum.inr (true, (⟨w.1.val + 1, hltw⟩, c), t)) with
        | none => have := hpn t; simp [h] at this
        | some b => simp [hr₁_to_r₁₂ _ _ h]
      · cases hbad
      · cases hvw
        have hw_row : w.1.val ≤ rowLo := by dsimp [rowLo] at *; omega
        exact eoplStar_stage2_prv_pred (by dsimp [rowLo]; omega) nodes r₁ r₁₂ hr₂ hnw hw hw_row
          (hr₁_to_r₁₂ _ _ hwt) hposw c
          (fun x hx => hpc x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))) hne
      · cases hbad
    · exact (ha2 u h1 hu).2 hne
  have hsucc_comp : ∀ (u : Fin N × Fin N) (t₀ : Fin (ptrBits N)),
      (r₁₂ (Sum.inr (false, u, t₀))).isSome →
      (r₁₂ (Sum.inl u)).isSome ∧
      (r₁₂ (Sum.inl u) = some false →
        (∀ t, (r₁₂ (Sum.inr (false, u, t))).isSome) ∧
        (∀ x, r₁₂.Extends x → eoplStarSucc x u = none)) ∧
      (r₁₂ (Sum.inl u) = some true →
        ∃ (h : u.1.val + 1 < N) (c : Fin N),
          (∀ t, (r₁₂ (Sum.inr (false, u, t))).isSome) ∧
          (∀ x, r₁₂.Extends x → eoplStarSucc x u = some c) ∧
          r₁₂ (Sum.inl (⟨u.1.val + 1, h⟩, c)) = some true ∧
          (∀ t, (r₁₂ (Sum.inr (true, (⟨u.1.val + 1, h⟩, c), t))).isSome) ∧
          (∀ x, r₁₂.Extends x → eoplStarPred x (⟨u.1.val + 1, h⟩, c) = some u.2)) := by
    intro u t₀ ht₀
    by_cases h1 : r₁ (Sum.inr (false, u, t₀)) = none
    · obtain ⟨hlt, c, hat, hbits, hsc, han, hbp, hpc⟩ := hs2 u t₀ h1 ht₀
      exact ⟨by simp [hat], (fun hf => by rw [hat] at hf; cases hf),
        fun _ => ⟨hlt, c, hbits, hsc, han, hbp, hpc⟩⟩
    · cases h1v : r₁ (Sum.inr (false, u, t₀)) with
      | none => exact (h1 h1v).elim
      | some b =>
        rcases hr₁_touch _ b h1v with
            ⟨w, hw, hbad | ⟨t', heq⟩ | ⟨_, hbad⟩⟩ |
            ⟨_, _, _, _, _, _, hbad | ⟨_, hbad⟩⟩ |
            ⟨w, hw, hposw, c, hwt, hpc, hbad | ⟨t', heq⟩⟩
        · cases hbad
        · injection heq with hpr; injection hpr with _ hpr2; injection hpr2 with hwu _
          subst hwu
          obtain ⟨ha1, hs1, _, optS, _, hsp_e, hact_sp⟩ := hr₁_nodes u hw
          have hlift : ∀ v, (r₁ v).isSome → (r₁₂ v).isSome := fun v hv => by
            cases h : r₁ v with
            | none => simp [h] at hv
            | some b' => simp [hr₁_to_r₁₂ v b' h]
          refine ⟨hlift _ ha1, fun hf => ⟨fun t => hlift _ (hs1 t), fun x hx => ?_⟩,
            fun ht => ?_⟩
          · have hsn : optS = none := by
              by_contra hne_n
              exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hy _ false hf, Or.inl (by
                  have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).1
                  rwa [this])⟩)))))⟩
            have := (hsp_e x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))).1
            rwa [hsn] at this
          · have h1t : r₁ (Sum.inl u) = some true := by
              cases h : r₁ (Sum.inl u) with
              | none => simp [h] at ha1
              | some b' =>
                have := hr₁_to_r₁₂ _ _ h; rw [ht, Option.some.injEq] at this; subst this; rfl
            have hu_lt : u.1.val + 1 < N := by
              have := hact_lt u ht; dsimp only [rowHi] at this; omega
            cases hos : optS with
            | none =>
              exfalso
              exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inl ⟨hu_lt, hy _ true ht, by
                have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).1
                rwa [hos] at this⟩))⟩
            | some c =>
              obtain ⟨han1, hbp1, optPn, hpn_e⟩ := (hact_sp h1t).1 hu_lt c hos
              have han_t : r₁₂ (Sum.inl (⟨u.1.val + 1, hu_lt⟩, c)) = some true := by
                cases h : r₁ (Sum.inl (⟨u.1.val + 1, hu_lt⟩, c)) with
                | none => simp [h] at han1
                | some b' =>
                  cases b' with
                  | true => exact hr₁_to_r₁₂ _ _ h
                  | false =>
                    exfalso
                    exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨hu_lt, c, hy _ true ht, by
                        have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).1
                        rwa [hos] at this,
                        Or.inl (hy _ false (hr₁_to_r₁₂ _ _ h))⟩)))⟩
              have hopn : optPn = some u.2 := by
                by_contra hne_p
                exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hu_lt, c, hy _ true ht, by
                    have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).1
                    rwa [hos] at this,
                    Or.inr (by
                      have := hpn_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))
                      rwa [this])⟩)))⟩
              exact ⟨hu_lt, c, fun t => hlift _ (hs1 t),
                fun x hx => by
                  have := (hsp_e x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))).1
                  rwa [hos] at this,
                han_t, fun t => hlift _ (hbp1 t),
                fun x hx => by
                  have := hpn_e x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))
                  rwa [hopn] at this⟩
        · cases hbad
        · cases hbad
        · cases hbad
        · cases hbad
        · injection heq with hpr; injection hpr with _ hpr2; injection hpr2 with hwu _
          subst hwu
          obtain ⟨_, _, hp_w, _, optP, hsp_w, hact_w⟩ := hr₁_nodes w hw
          have hop : optP = some c := by
            let x₀ : EoPLStarVar N → Bool := fun v => (r₁ v).getD false
            have hx₀ : r₁.Extends x₀ := fun v b hv => by simp [x₀, hv]
            have h1' := (hsp_w x₀ hx₀).2; have h2' := hpc x₀ hx₀
            rw [h2'] at h1'; exact h1'.symm
          obtain ⟨hap1, hsp1, optSp, hsp_e⟩ := (hact_w hwt).2 hposw c hop
          have hlift : ∀ v, (r₁ v).isSome → (r₁₂ v).isSome := fun v hv => by
            cases h : r₁ v with
            | none => simp [h] at hv
            | some b' => simp [hr₁_to_r₁₂ v b' h]
          have hap_t : r₁₂ (Sum.inl (⟨w.1.val - 1, by omega⟩, c)) = some true := by
            cases h : r₁ (Sum.inl (⟨w.1.val - 1, by omega⟩, c)) with
            | none => simp [h] at hap1
            | some b' =>
              cases b' with
              | true => exact hr₁_to_r₁₂ _ _ h
              | false =>
                exfalso
                exact hnw ⟨w, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hposw, c, hy _ true (hr₁_to_r₁₂ _ _ hwt),
                    hpc y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv)),
                    Or.inl (hy _ false (hr₁_to_r₁₂ _ _ h))⟩)))))⟩
          have hosp : optSp = some w.2 := by
            by_contra hne_s
            exact hnw ⟨w, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hposw, c, hy _ true (hr₁_to_r₁₂ _ _ hwt),
                hpc y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv)),
                Or.inr (by
                  have := hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))
                  rwa [this])⟩)))))⟩
          have hweq : (⟨(⟨w.1.val - 1, by omega⟩ : Fin N).val + 1, by dsimp; omega⟩, w.2) = w :=
            Prod.ext (Fin.ext (by dsimp; omega)) rfl
          refine ⟨by simp [hap_t], (fun hf => by rw [hap_t] at hf; cases hf), fun _ => ?_⟩
          exact ⟨by dsimp; omega, w.2, fun t => hlift _ (hsp1 t),
            fun x hx => by
              have := hsp_e x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))
              rwa [hosp] at this,
            by rw [hweq]; exact hr₁_to_r₁₂ _ _ hwt,
            fun t => by rw [hweq]; exact hlift _ (hp_w t),
            fun x hx => by rw [hweq]; exact hpc x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))⟩
  have hpred_comp : ∀ (u : Fin N × Fin N) (t₀ : Fin (ptrBits N)),
      (r₁₂ (Sum.inr (true, u, t₀))).isSome →
      (r₁₂ (Sum.inl u)).isSome ∧
      (r₁₂ (Sum.inl u) = some false →
        (∀ t, (r₁₂ (Sum.inr (true, u, t))).isSome) ∧
        (∀ x, r₁₂.Extends x → eoplStarPred x u = none)) ∧
      (r₁₂ (Sum.inl u) = some true → (u.1.val ≠ 0 ∨ u.2.val ≠ 0) →
        ∃ (h : 0 < u.1.val) (c : Fin N),
          (∀ t, (r₁₂ (Sum.inr (true, u, t))).isSome) ∧
          (∀ x, r₁₂.Extends x → eoplStarPred x u = some c) ∧
          r₁₂ (Sum.inl (⟨u.1.val - 1, by omega⟩, c)) = some true ∧
          (∀ t, (r₁₂ (Sum.inr (false, (⟨u.1.val - 1, by omega⟩, c), t))).isSome) ∧
          (∀ x, r₁₂.Extends x → eoplStarSucc x (⟨u.1.val - 1, by omega⟩, c) = some u.2)) := by
    intro u t₀ ht₀
    by_cases h1 : r₁ (Sum.inr (true, u, t₀)) = none
    · obtain ⟨_, _, hpos, c, hat, hbits, hpc, hap, hbs, hsc⟩ := hp2 u t₀ h1 ht₀
      exact ⟨by simp [hat], (fun hf => by rw [hat] at hf; cases hf),
        fun _ _ => ⟨hpos, c, hbits, hpc, hap, hbs, hsc⟩⟩
    · cases h1v : r₁ (Sum.inr (true, u, t₀)) with
      | none => exact (h1 h1v).elim
      | some b =>
        rcases hr₁_touch _ b h1v with
            ⟨w, hw, hbad | ⟨_, hbad⟩ | ⟨t', heq⟩⟩ |
            ⟨w, hw, hltw, c, hwt, hsc, hbad | ⟨t', heq⟩⟩ |
            ⟨_, _, _, _, _, _, hbad | ⟨_, hbad⟩⟩
        · cases hbad
        · cases hbad
        · injection heq with hpr; injection hpr with _ hpr2; injection hpr2 with hwu _
          subst hwu
          obtain ⟨ha1, _, hp1, _, optP, hsp_e, hact_sp⟩ := hr₁_nodes u hw
          have hlift : ∀ v, (r₁ v).isSome → (r₁₂ v).isSome := fun v hv => by
            cases h : r₁ v with
            | none => simp [h] at hv
            | some b' => simp [hr₁_to_r₁₂ v b' h]
          refine ⟨hlift _ ha1, fun hf => ⟨fun t => hlift _ (hp1 t), fun x hx => ?_⟩,
            fun ht hne => ?_⟩
          · have hpn : optP = none := by
              by_contra hne_n
              exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hy _ false hf, Or.inr (by
                  have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).2
                  rwa [this])⟩)))))⟩
            have := (hsp_e x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))).2
            rwa [hpn] at this
          · have h1t : r₁ (Sum.inl u) = some true := by
              cases h : r₁ (Sum.inl u) with
              | none => simp [h] at ha1
              | some b' =>
                have := hr₁_to_r₁₂ _ _ h; rw [ht, Option.some.injEq] at this; subst this; rfl
            have hu_pos : 0 < u.1.val := by
              by_contra h0; push Not at h0
              exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hy _ true ht, hne, Or.inl (by omega)⟩))))⟩
            cases hop : optP with
            | none =>
              exfalso
              exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hy _ true ht, hne, Or.inr (by
                  have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).2
                  rwa [hop] at this)⟩))))⟩
            | some c =>
              obtain ⟨hap1, hbs1, optSp, hsp_e'⟩ := (hact_sp h1t).2 hu_pos c hop
              have hap_t : r₁₂ (Sum.inl (⟨u.1.val - 1, by omega⟩, c)) = some true := by
                cases h : r₁ (Sum.inl (⟨u.1.val - 1, by omega⟩, c)) with
                | none => simp [h] at hap1
                | some b' =>
                  cases b' with
                  | true => exact hr₁_to_r₁₂ _ _ h
                  | false =>
                    exfalso
                    exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨hu_pos, c, hy _ true ht, by
                        have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).2
                        rwa [hop] at this,
                        Or.inl (hy _ false (hr₁_to_r₁₂ _ _ h))⟩)))))⟩
              have hosp : optSp = some u.2 := by
                by_contra hne_s
                exact hnw ⟨u, fun y hy => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hu_pos, c, hy _ true ht, by
                    have := (hsp_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))).2
                    rwa [hop] at this,
                    Or.inr (by
                      have := hsp_e' y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))
                      rwa [this])⟩)))))⟩
              exact ⟨hu_pos, c, fun t => hlift _ (hp1 t),
                fun x hx => by
                  have := (hsp_e x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))).2
                  rwa [hop] at this,
                hap_t, fun t => hlift _ (hbs1 t),
                fun x hx => by
                  have := hsp_e' x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))
                  rwa [hosp] at this⟩
        · cases hbad
        · injection heq with hpr; injection hpr with _ hpr2; injection hpr2 with hwu _
          subst hwu
          obtain ⟨_, hs_w, _, optS, _, hsp_w, hact_w⟩ := hr₁_nodes w hw
          have hos : optS = some c := by
            let x₀ : EoPLStarVar N → Bool := fun v => (r₁ v).getD false
            have hx₀ : r₁.Extends x₀ := fun v b hv => by simp [x₀, hv]
            have h1' := (hsp_w x₀ hx₀).1; have h2' := hsc x₀ hx₀
            rw [h2'] at h1'; exact h1'.symm
          obtain ⟨han1, hpn1, optPn, hpn_e⟩ := (hact_w hwt).1 hltw c hos
          have hlift : ∀ v, (r₁ v).isSome → (r₁₂ v).isSome := fun v hv => by
            cases h : r₁ v with
            | none => simp [h] at hv
            | some b' => simp [hr₁_to_r₁₂ v b' h]
          have han_t : r₁₂ (Sum.inl (⟨w.1.val + 1, hltw⟩, c)) = some true := by
            cases h : r₁ (Sum.inl (⟨w.1.val + 1, hltw⟩, c)) with
            | none => simp [h] at han1
            | some b' =>
              cases b' with
              | true => exact hr₁_to_r₁₂ _ _ h
              | false =>
                exfalso
                exact hnw ⟨w, fun y hy => Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hltw, c, hy _ true (hr₁_to_r₁₂ _ _ hwt),
                    hsc y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv)),
                    Or.inl (hy _ false (hr₁_to_r₁₂ _ _ h))⟩)))⟩
          have hopn : optPn = some w.2 := by
            by_contra hne_p
            exact hnw ⟨w, fun y hy => Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hltw, c, hy _ true (hr₁_to_r₁₂ _ _ hwt),
                hsc y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv)),
                Or.inr (by
                  have := hpn_e y (fun v b hv => hy v b (hr₁_to_r₁₂ v b hv))
                  rwa [this])⟩)))⟩
          have hweq : (⟨(⟨w.1.val + 1, hltw⟩ : Fin N).val - 1, by dsimp; omega⟩, w.2) = w :=
            Prod.ext (Fin.ext (by simp)) rfl
          refine ⟨by simp [han_t], (fun hf => by rw [han_t] at hf; cases hf), fun _ _ => ?_⟩
          exact ⟨Nat.succ_pos _, w.2, fun t => hlift _ (hpn1 t),
            fun x hx => by
              have := hpn_e x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))
              rwa [hopn] at this,
            by rw [hweq]; exact hr₁_to_r₁₂ _ _ hwt,
            fun t => by rw [hweq]; exact hlift _ (hs_w t),
            fun x hx => by rw [hweq]; exact hsc x (fun v b hv => hx v b (hr₁_to_r₁₂ v b hv))⟩
        · cases hbad
        · cases hbad
  exact ⟨hq_sz, ⟨h00_true, hact_lt, hlow_pred, hsucc_comp, hpred_comp⟩⟩

private theorem eoplStarAdvState_union {N : ℕ} [NeZero N] {lo hi : ℕ}
    {q₁ q₂ : PartialAssign (EoPLStarVar N)}
    (hst₁ : EoPLStarAdvState N q₁ lo hi) (hst₂ : EoPLStarAdvState N q₂ lo hi)
    (hcons : q₁.Consistent q₂) :
    EoPLStarAdvState N (q₁.union q₂) lo hi := by
  set q := q₁.union q₂
  have hunion_some : ∀ v, (q₁ v).isSome ∨ (q₂ v).isSome → (q v).isSome := fun v hv => by
    simp only [q, PartialAssign.union_apply]
    rcases hv with h1 | h2
    · cases h : q₁ v with | none => simp [h] at h1 | some _ => rfl
    · cases h : q₁ v with | none => simpa [h] using h2 | some _ => rfl
  have hunion_eq1 : ∀ v b, q₁ v = some b → q v = some b := fun v b h => by
    simp [q, PartialAssign.union_apply, h]
  have hunion_eq2 : ∀ v b, q₂ v = some b → q v = some b := fun v b h => by
    simp only [q, PartialAssign.union_apply]
    cases h1 : q₁ v with
    | none => simpa [h1] using h
    | some b₁ =>
      have := hcons v b₁ b h1 h; subst this; rfl
  have hq_from1 : ∀ v b, (q₁ v).isSome → q v = some b → q₁ v = some b := fun v b h1 hq => by
    simp only [q, PartialAssign.union_apply] at hq
    cases h : q₁ v with
    | none => simp [h] at h1
    | some b₁ => simp only [h, Option.some_or, Option.some.injEq] at hq; rw [hq]
  have hq_from2 : ∀ v b, (q₂ v).isSome → q v = some b → q₂ v = some b := fun v b h2 hq => by
    simp only [q, PartialAssign.union_apply] at hq
    cases h1 : q₁ v with
    | none => simpa [h1] using hq
    | some b₁ =>
      simp only [h1, Option.some_or, Option.some.injEq] at hq; subst hq
      cases h2v : q₂ v with
      | none => simp [h2v] at h2
      | some b₂ => have := hcons v b₁ b₂ h1 h2v; subst this; rfl
  exact {
    zeroActive := hunion_eq1 _ true hst₁.zeroActive
    activeRowLt := fun u hu => by
      simp only [q, PartialAssign.union_apply] at hu
      cases h1 : q₁ (Sum.inl u) with
      | none => simp only [h1, Option.none_or] at hu; exact hst₂.activeRowLt u hu
      | some b =>
        simp only [h1, Option.some_or, Option.some.injEq] at hu; subst hu
        exact hst₁.activeRowLt u h1
    lowPredAssigned := fun u hu hne hlow t => by
      simp only [q, PartialAssign.union_apply] at hu
      cases h1 : q₁ (Sum.inl u) with
      | none =>
        simp only [h1, Option.none_or] at hu
        exact hunion_some _ (Or.inr (hst₂.lowPredAssigned u hu hne hlow t))
      | some b =>
        simp only [h1, Option.some_or, Option.some.injEq] at hu; subst hu
        exact hunion_some _ (Or.inl (hst₁.lowPredAssigned u h1 hne hlow t))
    succComplete := fun u t₀ ht₀ => by
      have hcase : (q₁ (Sum.inr (false, u, t₀))).isSome ∨
          (q₂ (Sum.inr (false, u, t₀))).isSome := by
        simp only [q, PartialAssign.union_apply] at ht₀
        cases h1 : q₁ (Sum.inr (false, u, t₀)) with
        | none => simp only [h1, Option.none_or] at ht₀; exact Or.inr ht₀
        | some _ => exact Or.inl rfl
      rcases hcase with h1 | h2
      · obtain ⟨ha1, hfa1, hta1⟩ := hst₁.succComplete u t₀ h1
        refine ⟨hunion_some _ (Or.inl ha1), fun hf => ?_, fun ht => ?_⟩
        · obtain ⟨hb, hn⟩ := hfa1 (hq_from1 _ false ha1 hf)
          exact ⟨fun t => hunion_some _ (Or.inl (hb t)),
            fun x hx => hn x ((PartialAssign.extends_union_iff hcons x).mp hx).1⟩
        · obtain ⟨h, c, hb, hsc, ha', hbp, hpc⟩ := hta1 (hq_from1 _ true ha1 ht)
          exact ⟨h, c, fun t => hunion_some _ (Or.inl (hb t)),
            fun x hx => hsc x ((PartialAssign.extends_union_iff hcons x).mp hx).1,
            hunion_eq1 _ true ha', fun t => hunion_some _ (Or.inl (hbp t)),
            fun x hx => hpc x ((PartialAssign.extends_union_iff hcons x).mp hx).1⟩
      · obtain ⟨ha2, hfa2, hta2⟩ := hst₂.succComplete u t₀ h2
        refine ⟨hunion_some _ (Or.inr ha2), fun hf => ?_, fun ht => ?_⟩
        · obtain ⟨hb, hn⟩ := hfa2 (hq_from2 _ false ha2 hf)
          exact ⟨fun t => hunion_some _ (Or.inr (hb t)),
            fun x hx => hn x ((PartialAssign.extends_union_iff hcons x).mp hx).2⟩
        · obtain ⟨h, c, hb, hsc, ha', hbp, hpc⟩ := hta2 (hq_from2 _ true ha2 ht)
          exact ⟨h, c, fun t => hunion_some _ (Or.inr (hb t)),
            fun x hx => hsc x ((PartialAssign.extends_union_iff hcons x).mp hx).2,
            hunion_eq2 _ true ha', fun t => hunion_some _ (Or.inr (hbp t)),
            fun x hx => hpc x ((PartialAssign.extends_union_iff hcons x).mp hx).2⟩
    predComplete := fun u t₀ ht₀ => by
      have hcase : (q₁ (Sum.inr (true, u, t₀))).isSome ∨
          (q₂ (Sum.inr (true, u, t₀))).isSome := by
        simp only [q, PartialAssign.union_apply] at ht₀
        cases h1 : q₁ (Sum.inr (true, u, t₀)) with
        | none => simp only [h1, Option.none_or] at ht₀; exact Or.inr ht₀
        | some _ => exact Or.inl rfl
      rcases hcase with h1 | h2
      · obtain ⟨ha1, hfa1, hta1⟩ := hst₁.predComplete u t₀ h1
        refine ⟨hunion_some _ (Or.inl ha1), fun hf => ?_, fun ht hne => ?_⟩
        · obtain ⟨hb, hn⟩ := hfa1 (hq_from1 _ false ha1 hf)
          exact ⟨fun t => hunion_some _ (Or.inl (hb t)),
            fun x hx => hn x ((PartialAssign.extends_union_iff hcons x).mp hx).1⟩
        · obtain ⟨h, c, hb, hpc, ha', hbs, hsc⟩ := hta1 (hq_from1 _ true ha1 ht) hne
          exact ⟨h, c, fun t => hunion_some _ (Or.inl (hb t)),
            fun x hx => hpc x ((PartialAssign.extends_union_iff hcons x).mp hx).1,
            hunion_eq1 _ true ha', fun t => hunion_some _ (Or.inl (hbs t)),
            fun x hx => hsc x ((PartialAssign.extends_union_iff hcons x).mp hx).1⟩
      · obtain ⟨ha2, hfa2, hta2⟩ := hst₂.predComplete u t₀ h2
        refine ⟨hunion_some _ (Or.inr ha2), fun hf => ?_, fun ht hne => ?_⟩
        · obtain ⟨hb, hn⟩ := hfa2 (hq_from2 _ false ha2 hf)
          exact ⟨fun t => hunion_some _ (Or.inr (hb t)),
            fun x hx => hn x ((PartialAssign.extends_union_iff hcons x).mp hx).2⟩
        · obtain ⟨h, c, hb, hpc, ha', hbs, hsc⟩ := hta2 (hq_from2 _ true ha2 ht) hne
          exact ⟨h, c, fun t => hunion_some _ (Or.inr (hb t)),
            fun x hx => hpc x ((PartialAssign.extends_union_iff hcons x).mp hx).2,
            hunion_eq2 _ true ha', fun t => hunion_some _ (Or.inr (hbs t)),
            fun x hx => hsc x ((PartialAssign.extends_union_iff hcons x).mp hx).2⟩
  }

/-! ## Lemma `lem:eopl-glue` (`main.tex:1772-1791`) and Theorem 5 (`main.tex:464-466`) -/

/-- **Lemma `lem:eopl-glue` (`main.tex:1772-1791`)**: `eoplStarSeq` is glueable. -/
public theorem lemma_eopl_star_glueable : IsGlueable eoplStarSeq := by
  classical
  refine ⟨80, 3, fun C_k e_k => ?_⟩
  let A_big : ℕ := 300 * (C_k + 1) ^ 3 * 4 ^ (3 * e_k) + 100 * (C_k + 1) * 4 ^ e_k + 100
  obtain ⟨N₀, hN₀⟩ := exists_pow_gt_poly_log A_big (3 * e_k + 1)
  refine ⟨max N₀ 20, fun n hn k hk_ge hk_le P hP => ?_⟩
  let N := n + 1
  have hN_ge : N₀ ≤ N := by omega
  have hN_gt : A_big * (Nat.clog 2 N + 1) ^ (3 * e_k + 1) < N := hN₀ N hN_ge
  have : NeZero N := ⟨by omega⟩
  let e : Fin (eoplStarSeq.inputLen n) ≃ EoPLStarVar N :=
    (Fintype.equivFin (EoPLStarVar N)).symm
  set B := Nat.clog 2 (eoplStarSeq.inputLen n + 2)
  have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
  have hk1 : 1 ≤ k := le_trans hB1 hk_ge
  have hcard_a : eoplStarSeq.inputLen n = N * N + 2 * N * N * ptrBits N := by
    simp [eoplStarSeq_inputLen, N, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    ring
  have hpb_le_B : ptrBits N ≤ B := by
    have hle : N + 1 ≤ eoplStarSeq.inputLen n + 2 := by
      rw [hcard_a]; nlinarith [show 1 ≤ N by omega]
    exact Nat.clog_mono_right 2 hle
  have hpb_le_k : ptrBits N ≤ k := le_trans hpb_le_B hk_ge
  have hB_le_N : B ≤ 4 * (Nat.clog 2 N + 1) := by
    have hNle : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide) N
    have hpble : ptrBits N ≤ 2 * 2 ^ Nat.clog 2 N := by
      have : ptrBits N ≤ N + 1 :=
        (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
      have := Nat.two_pow_pos (Nat.clog 2 N); omega
    have h1 : eoplStarSeq.inputLen n + 2 ≤ 2 ^ (4 * (Nat.clog 2 N + 1)) := by
      rw [hcard_a]
      have hpos : 1 ≤ 2 ^ Nat.clog 2 N := Nat.two_pow_pos _
      have hsq : N * N ≤ 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N := Nat.mul_le_mul hNle hNle
      have hcu : 2 * N * N * ptrBits N ≤
          4 * (2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N) := by
        have := Nat.mul_le_mul hsq hpble; nlinarith
      have h3 : 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N * 2 ^ Nat.clog 2 N =
          2 ^ (3 * Nat.clog 2 N) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h4 : 2 ^ (3 * Nat.clog 2 N) ≤ 2 ^ (4 * Nat.clog 2 N) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 2 ^ (4 * (Nat.clog 2 N + 1)) = 16 * 2 ^ (4 * Nat.clog 2 N) := by
        rw [mul_add, mul_one, pow_add]; ring
      nlinarith
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr h1
  have hroom : 200 * k ^ 3 + 10 * k + 20 < N := by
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
    have hL1' : 1 ≤ L ^ (3 * e_k + 1) := Nat.one_le_pow _ _ hL1
    have h1 : 200 * k ^ 3 ≤ 200 * (C_k + 1) ^ 3 * 4 ^ (3 * e_k) * L ^ (3 * e_k + 1) := by
      have := Nat.mul_le_mul_left ((C_k + 1) ^ 3 * 4 ^ (3 * e_k)) hL_3ek
      nlinarith
    have h2 : 10 * k ≤ 10 * (C_k + 1) * 4 ^ e_k * L ^ (3 * e_k + 1) := by
      have := Nat.mul_le_mul_left ((C_k + 1) * 4 ^ e_k) hL_ek
      nlinarith
    dsimp only [A_big] at hN_gt; nlinarith
  -- Glue any two consistent non-witnessing completions via `eoplStar_adversary_lb`.
  refine ⟨fun p => dtRenameVars e.symm (eoplStarCompTree k (p ∘ e.symm)), fun p hp => ?_, ?_⟩
  · rw [depth_dtRenameVars]
    exact depth_eoplStarCompTree_le hk1 hpb_le_k (p ∘ e.symm)
      (by rw [size_comp_equiv]; exact hP p hp)
  · refine isKGlueable_reindex e (eoplStarProblem N) k P (eoplStarCompTree k) ?_
    intro q₁ hq₁ q₂ hq₂ hnw₁ hnw₂ hcons
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hq₁ hq₂
    rcases hq₁ with ⟨p₁, ⟨p₁', hp₁', rfl⟩, hq₁_c⟩
    rcases hq₂ with ⟨p₂, ⟨p₂', hp₂', rfl⟩, hq₂_c⟩
    have hp₁_sz : PartialAssign.size (p₁' ∘ e.symm) ≤ k := by
      rw [size_comp_equiv]; exact hP p₁' hp₁'
    have hp₂_sz : PartialAssign.size (p₂' ∘ e.symm) ≤ k := by
      rw [size_comp_equiv]; exact hP p₂' hp₂'
    obtain ⟨hsz₁, hst₁⟩ := eoplStarCompTree_leaf_inv hk1 hpb_le_k hroom _ hp₁_sz q₁ hq₁_c hnw₁
    obtain ⟨hsz₂, hst₂⟩ := eoplStarCompTree_leaf_inv hk1 hpb_le_k hroom _ hp₂_sz q₂ hq₂_c hnw₂
    have hst_q := eoplStarAdvState_union hst₁ hst₂ hcons
    have hcard_q : (eoplStarTouched (q₁.union q₂)).card + 2 * k + 4 < N := by
      have h1 : (eoplStarTouched (q₁.union q₂)).card ≤ (q₁.union q₂).size :=
        card_eoplStarTouched_le (q₁.union q₂)
      have h2 : (q₁.union q₂).size ≤ q₁.size + q₂.size := PartialAssign.size_union_le q₁ q₂
      omega
    have hhi_q : N - 2 * k - 5 + 1 + k + 2 ≤ N := by omega
    have hlb : ∀ T : DecisionTree (EoPLStarVar N) (Fin N × Fin N),
        dtSolvesRestricted (eoplStarProblem N) (q₁.union q₂) T → k < T.depth := fun T hT => by
      by_contra hle
      exact eoplStar_adversary_lb k T (q₁.union q₂) (k + 2) (N - 2 * k - 5 + 1)
        (by omega) hst_q hcard_q le_rfl hhi_q hT
    refine ⟨fun hw => ?_, hlb⟩
    rcases hw with ⟨o, ho⟩
    have hgt := hlb (DecisionTree.leaf o) (fun x hx => ho x hx)
    simp [DecisionTree.depth_leaf] at hgt

/-- **Theorem 5 (`thm:eopl-ueopl`, `main.tex:464-466`)**: `EOPL^{dt} ⊈ UEOPL^{dt}` (witnessed by
`eoplStarSeq`). -/
public theorem theorem_eopl_not_subset_ueopl :
    ∃ R : QuerySearchProblemSeq, EOPLdt R ∧ ¬ UEOPLdt R :=
  ⟨eoplStarSeq, eoplDt_eoplStarSeq, fun hueopl =>
    not_inFPdt_eoplStarSeq (lemma_ueopl_glueable_implies_fp hueopl lemma_eopl_star_glueable)⟩

end

end Papers.arxiv_2205_02168
