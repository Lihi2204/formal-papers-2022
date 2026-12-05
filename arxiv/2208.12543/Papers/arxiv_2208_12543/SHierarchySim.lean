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

public import Papers.arxiv_2208_12543.SHierarchyInv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stack-Machine Simulation for `dfsSolveFat` and `dfsBranchFat`

Proves `sim_solve_and_branch`: the explicit continuation stack machine `fatStep` simulates
`dfsSolveFat` and `dfsBranchFat` within the bounded-search-tree step counts while preserving
`StateOk` at every intermediate step.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

private lemma iterate_step_right {α : Type*} (f : α → α) {P : α → Prop} {x y z : α} {t : ℕ}
    (h1 : f^[t] x = y ∧ ∀ n ≤ t, P (f^[n] x)) (hstep : f y = z) (hz : P z) :
    f^[t + 1] x = z ∧ ∀ n ≤ t + 1, P (f^[n] x) := by
  refine ⟨by rw [Function.iterate_succ_apply', h1.1, hstep], fun n hn => ?_⟩
  rcases Nat.le_succ_iff.mp hn with hle | rfl
  · exact h1.2 n hle
  · rw [Function.iterate_succ_apply', h1.1, hstep]; exact hz

private lemma iterate_step_left {α : Type*} (f : α → α) {P : α → Prop} {x y z : α} {t : ℕ}
    (hstep : f x = y) (hx : P x) (h2 : f^[t] y = z ∧ ∀ n ≤ t, P (f^[n] y)) :
    f^[1 + t] x = z ∧ ∀ n ≤ 1 + t, P (f^[n] x) := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, Function.iterate_one, hstep, h2.1],
    fun n hn => ?_⟩
  cases n with
  | zero => exact hx
  | succ m =>
    rw [Function.iterate_succ_apply, hstep]
    exact h2.2 m (by omega)

private lemma sim_compLoop (G : Cslib.Complexity.Graph) (d k : ℕ) (autoInc : Bool) :
    let hdr : (Cslib.Complexity.Graph × ℕ) × (ℕ × Bool) := ((G, k), (d, autoInc))
    ∀ (d' : ℕ), d' ≤ d →
      (∀ (S : List ℕ) (stack : List FatFrame),
        (∀ v ∈ S, v ∈ G.vertices) → S.length ≤ G.vertices.length →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + (d' + 1) * (k + 2) ≤ (d + 1) * (k + 2) + 2 →
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ solveStepBound d' k * (S.length + 1) ∧
          fatStep^[t] (some (hdr, (Sum.inl (d', S), stack))) =
            some (hdr, (Sum.inr (Sum.inr (dfsSolveFat d' G k S)), stack)) ∧
          ∀ n ≤ t, ∃ st, fatStep^[n] (some (hdr, (Sum.inl (d', S), stack))) =
            some st ∧ StateOk G d k st) →
      ∀ (remDepth : ℕ) (S' U : List ℕ) (stack : List FatFrame),
        remDepth ≤ k → S'.Nodup → (∀ v ∈ S', v ∈ G.vertices) →
        U.Nodup → (∀ v ∈ U, v ∈ S') →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + 1 + (d' + 1) * (k + 2) ≤ (d + 1) * (k + 2) + 2 →
        let rem := S'.filter fun v => !(U.any (· == v))
        let comps := componentsOf G rem
        ∀ (pend done : List (List ℕ)) (accRev : List FatElimData),
          (∀ C ∈ pend, C ∈ comps) → (∀ C ∈ done, C ∈ comps) →
          pend.length + done.length ≤ comps.length → accRev.length = done.length →
          (∀ i (hi : i < accRev.length),
            TreeOkSub G d' (done.getD i []).length (accRev.reverse[i]'(by simp; omega))) →
          (∀ T ∈ accRev, TreeOk G d T) →
          (done.map List.length).sum + (pend.map List.length).sum ≤ S'.length →
          ∀ C, C ∈ comps →
          pend.length + 1 + done.length ≤ comps.length →
          (done.map List.length).sum + C.length + (pend.map List.length).sum ≤ S'.length →
          ∃ t : ℕ, 1 ≤ t ∧
            t ≤ (solveStepBound d' k + 1) *
              (C.length + (pend.map List.length).sum + pend.length + 1) ∧
            (match ((C :: pend).map fun X => dfsSolveFat d' G k X).find? Sum.isRight with
            | some (Sum.inr obs) =>
              ∃ (pend' : List (List ℕ)) (accRev' : List FatElimData),
                FrameOk G d k (Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend', accRev')))) ∧
                fatStep^[t] (some (hdr, (Sum.inl (d', C),
                  Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend, accRev))) :: stack))) =
                  some (hdr, (Sum.inr (Sum.inr (Sum.inr obs)),
                    Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend', accRev'))) :: stack))
            | _ =>
              let ts := ((C :: pend).map fun X => dfsSolveFat d' G k X).filterMap fun r =>
                match r with | Sum.inl T => some T | _ => none
              fatStep^[t] (some (hdr, (Sum.inl (d', C),
                Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend, accRev))) :: stack))) =
                some (hdr, (Sum.inr (Sum.inr (Sum.inl (mergeFat U (accRev.reverse ++ ts)))),
                  stack))) ∧
            ∀ n ≤ t, ∃ st, fatStep^[n] (some (hdr, (Sum.inl (d', C),
                Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend, accRev))) :: stack))) =
                some st ∧ StateOk G d k st := by
    intro hdr d' hd' hSolve remDepth S' U stack hrem hS'nd hS'G hUnd hUsub hstOk hstLen
    dsimp only
    set rem := S'.filter fun v => !(U.any (· == v))
    have hrem_nd : rem.Nodup := hS'nd.filter _
    have hrem_sub : ∀ v ∈ rem, v ∈ S' := fun v hv => (List.mem_filter.mp hv).1
    set comps := componentsOf G rem
    have hS'len : S'.length ≤ G.vertices.length := nodup_length_le_of_subset hS'nd hS'G
    have hUlen : U.length ≤ G.vertices.length :=
      (nodup_length_le_of_subset hUnd hUsub).trans hS'len
    have hS'ok : ListOk G G.vertices.length S' := ⟨hS'len, fun v hv => Or.inl (hS'G v hv)⟩
    have hUok : ListOk G G.vertices.length U := ⟨hUlen, fun v hv => Or.inl (hS'G v (hUsub v hv))⟩
    have hcomps_len : comps.length ≤ G.vertices.length :=
      ((componentsOf_length_le hrem_nd).trans (List.length_filter_le _ _)).trans hS'len
    intro pend
    induction pend with
    | nil =>
      intro done accRev _ _ _ haccLen haccOk haccTree _ C hC hlen_tot hsum_tot
      have hCG : ∀ v ∈ C, v ∈ G.vertices := fun v hv =>
        hS'G v (hrem_sub v ((mem_componentsOf_sublist hC).subset hv))
      have hClen : C.length ≤ G.vertices.length :=
        ((mem_componentsOf_sublist hC).length_le.trans (List.length_filter_le _ _)).trans hS'len
      have hfrOk : FrameOk G d k
          (Sum.inr (Sum.inl (((d', S'), (remDepth, U)), ([], accRev)))) :=
        ⟨hd', hrem, hS'ok, hUok, by simp, (fun _ h => nomatch h), by omega, haccTree⟩
      obtain ⟨t1, ht1_pos, ht1_le, ht1_eq, ht1_ok⟩ := hSolve C
        (Sum.inr (Sum.inl (((d', S'), (remDepth, U)), ([], accRev))) :: stack)
        hCG hClen
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact hfrOk
          · exact hstOk f hf')
        (by simp; omega)
      have hres_ok := dfsSolveFat_sub_and_ok d' G k C hCG hClen
      cases hres : dfsSolveFat d' G k C with
      | inr obs =>
        refine ⟨t1, ht1_pos, by simp; nlinarith, ?_, ht1_ok⟩
        simp only [List.map_cons, List.map_nil, hres, Sum.isRight]
        exact ⟨[], accRev, hfrOk, ht1_eq.trans (by rw [hres])⟩
      | inl T =>
        have hstep2 : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inl T)),
            Sum.inr (Sum.inl (((d', S'), (remDepth, U)), ([], accRev))) :: stack))) =
            some (hdr, (Sum.inr (Sum.inr (Sum.inl (mergeFat U (T :: accRev).reverse))),
              stack)) := by
          simp [fatStep_some, fatStepReturn_eq, fatStepRetComp_eq]
        have hTok : TreeOkSub G d' C.length T := hres_ok.1 T hres
        have hmOk : TreeOk G d (mergeFat U (T :: accRev).reverse) := by
          have hmer := mergeFat_treeOk G d' G.vertices.length U hUok (T :: accRev).reverse
            (done ++ [C]) (by simp [haccLen])
            (by simp only [List.map_append, List.map_singleton, List.sum_append,
                  List.sum_singleton]; simp at hsum_tot; omega)
            (by simp only [List.length_append, List.length_singleton]
                simp at hlen_tot; omega)
            (fun i hi => by
              have hrev : (T :: accRev).reverse = accRev.reverse ++ [T] := List.reverse_cons
              simp only [hrev] at hi ⊢
              by_cases hlt : i < accRev.length
              · have hget1 : (accRev.reverse ++ [T])[i] = accRev.reverse[i]'(by simp; omega) :=
                  List.getElem_append_left (by simp; omega)
                have hget2 : (done ++ [C]).getD i [] = done.getD i [] := by
                  rw [list_getD_eq _ _ (by simp; omega), list_getD_eq _ _ (by omega),
                    List.getElem_append_left (by omega)]
                rw [hget1, hget2]
                exact haccOk i hlt
              · have hi_eq : i = accRev.length := by simp at hi; omega
                subst hi_eq
                have hget1 : (accRev.reverse ++ [T])[accRev.length] = T := by
                  rw [List.getElem_append_right (by simp)]; simp
                have hget2 : (done ++ [C]).getD accRev.length [] = C := by
                  rw [list_getD_eq _ _ (by simp; omega), List.getElem_append_right (by omega)]
                  simp [haccLen]
                rw [hget1, hget2]
                exact hTok)
          exact ⟨hmer.1.trans (by nlinarith), hmer.2⟩
        have hfinOk : StateOk G d k
            (hdr, (Sum.inr (Sum.inr (Sum.inl (mergeFat U (T :: accRev).reverse))), stack)) :=
          ⟨rfl, le_rfl, rfl, hmOk, by nlinarith, hstOk⟩
        obtain ⟨heq_all, hok_all⟩ := iterate_step_right fatStep
          (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
          ⟨ht1_eq.trans (by rw [hres]), ht1_ok⟩ hstep2 ⟨_, rfl, hfinOk⟩
        refine ⟨t1 + 1, by omega, by simp; nlinarith, ?_, hok_all⟩
        simpa [hres, Sum.isRight, List.reverse_cons] using heq_all
    | cons C₁ pend' ihp =>
      intro done accRev hpend hdone hpdLen haccLen haccOk haccTree hsum_pd C hC hlen_tot hsum_tot
      have hCG : ∀ v ∈ C, v ∈ G.vertices := fun v hv =>
        hS'G v (hrem_sub v ((mem_componentsOf_sublist hC).subset hv))
      have hClen : C.length ≤ G.vertices.length :=
        ((mem_componentsOf_sublist hC).length_le.trans (List.length_filter_le _ _)).trans hS'len
      have hpendOk : ∀ X ∈ C₁ :: pend', ListOk G G.vertices.length X := fun X hX =>
        ⟨((mem_componentsOf_sublist (hpend X hX)).length_le.trans
            (List.length_filter_le _ _)).trans hS'len, fun v hv => Or.inl (hS'G v
            (hrem_sub v ((mem_componentsOf_sublist (hpend X hX)).subset hv)))⟩
      have hfrOk : FrameOk G d k
          (Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (C₁ :: pend', accRev)))) :=
        ⟨hd', hrem, hS'ok, hUok, by omega, hpendOk, by omega, haccTree⟩
      obtain ⟨t1, ht1_pos, ht1_le, ht1_eq, ht1_ok⟩ := hSolve C
        (Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (C₁ :: pend', accRev))) :: stack)
        hCG hClen
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact hfrOk
          · exact hstOk f hf')
        (by simp; omega)
      have hres_ok := dfsSolveFat_sub_and_ok d' G k C hCG hClen
      cases hres : dfsSolveFat d' G k C with
      | inr obs =>
        refine ⟨t1, ht1_pos, ?_, ?_, ht1_ok⟩
        · have hle1 : C.length + 1 ≤
              C.length + ((C₁ :: pend').map List.length).sum + (C₁ :: pend').length + 1 := by
            simp; omega
          have h1 := Nat.mul_le_mul (Nat.le_succ (solveStepBound d' k)) hle1
          exact ht1_le.trans h1
        · simp only [List.map_cons, hres, Sum.isRight]
          exact ⟨C₁ :: pend', accRev, hfrOk, ht1_eq.trans (by rw [hres])⟩
      | inl T =>
        have hstep2 : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inl T)),
            Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (C₁ :: pend', accRev))) :: stack))) =
            some (hdr, (Sum.inl (d', C₁),
              Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend', T :: accRev))) :: stack)) := by
          simp [fatStep_some, fatStepReturn_eq, fatStepRetComp_eq]
        have hTok : TreeOkSub G d' C.length T := hres_ok.1 T hres
        have hTtree : TreeOk G d T :=
          ⟨hTok.1.trans (by nlinarith), hTok.2⟩
        have hfrNext : FrameOk G d k
            (Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend', T :: accRev)))) :=
          ⟨hd', hrem, hS'ok, hUok, by simp at hpdLen; omega,
            fun X hX => hpendOk X (List.mem_cons_of_mem C₁ hX),
            by simp only [List.length_cons] at hlen_tot ⊢; omega, fun X hX => by
              rcases List.mem_cons.mp hX with rfl | hX'
              · exact hTtree
              · exact haccTree X hX'⟩
        have hmidOk : StateOk G d k
            (hdr, (Sum.inl (d', C₁),
              Sum.inr (Sum.inl (((d', S'), (remDepth, U)), (pend', T :: accRev))) :: stack)) := by
          refine ⟨rfl, le_rfl, rfl, ⟨hd', hpendOk C₁ List.mem_cons_self⟩, by simp; nlinarith,
            fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact hfrNext
          · exact hstOk f hf'
        obtain ⟨t2, ht2_pos, ht2_le, ht2_eq, ht2_ok⟩ := ihp (done ++ [C]) (T :: accRev)
          (fun X hX => hpend X (List.mem_cons_of_mem C₁ hX))
          (fun X hX => by
            rcases List.mem_append.mp hX with h1 | h2
            · exact hdone X h1
            · rw [List.mem_singleton.mp h2]; exact hC)
          (by simp at hlen_tot ⊢; omega)
          (by simp [haccLen])
          (fun i hi => by
            have hrev : (T :: accRev).reverse = accRev.reverse ++ [T] := List.reverse_cons
            simp only [hrev] at hi ⊢
            by_cases hlt : i < accRev.length
            · have hget1 : (accRev.reverse ++ [T])[i]'(by simp; omega) =
                  accRev.reverse[i]'(by simp; omega) :=
                List.getElem_append_left (by simp; omega)
              have hget2 : (done ++ [C]).getD i [] = done.getD i [] := by
                rw [list_getD_eq _ _ (by simp; omega), list_getD_eq _ _ (by omega),
                  List.getElem_append_left (by omega)]
              rw [hget1, hget2]; exact haccOk i hlt
            · have hi_eq : i = accRev.length := by simp at hi; omega
              subst hi_eq
              have hget1 : (accRev.reverse ++ [T])[accRev.length]'(by simp) = T := by
                rw [List.getElem_append_right (by simp)]; simp
              have hget2 : (done ++ [C]).getD accRev.length [] = C := by
                rw [list_getD_eq _ _ (by simp; omega), List.getElem_append_right (by omega)]
                simp [haccLen]
              rw [hget1, hget2]; exact hTok)
          (fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact hTtree
            · exact haccTree X hX')
          (by simp only [List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton] at hsum_tot ⊢; simp at hsum_tot; omega)
          C₁ (hpend C₁ List.mem_cons_self)
          (by simp at hlen_tot ⊢; omega)
          (by simp only [List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton]; simp at hsum_tot; omega)
        obtain ⟨heq12, hok12⟩ := iterate_step_right fatStep
          (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
          ⟨ht1_eq.trans (by rw [hres]), ht1_ok⟩ hstep2 ⟨_, rfl, hmidOk⟩
        obtain ⟨heq_all, hok_all⟩ := iterate_comp_ok fatStep
          (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
          (t₂ := t2) ⟨heq12, hok12⟩ ⟨rfl, ht2_ok⟩
        refine ⟨t1 + 1 + t2, by omega, ?_, ?_, hok_all⟩
        · simp only [List.map_cons, List.sum_cons, List.length_cons] at ht2_le ⊢
          nlinarith
        · simp only [List.map_cons, hres, List.find?_cons_of_neg, Sum.isRight,
            Bool.false_eq_true, not_false_eq_true]
          cases hfind : (dfsSolveFat d' G k C₁ :: pend'.map fun X => dfsSolveFat d' G k X).find?
              Sum.isRight with
          | none =>
            simp only [List.map_cons, hfind] at ht2_eq
            simpa [List.filterMap_cons, List.reverse_cons, List.append_assoc, heq_all] using ht2_eq
          | some r =>
            cases r with
            | inl T' =>
              have := List.find?_some hfind; simp [Sum.isRight] at this
            | inr obs =>
              simp only [List.map_cons, hfind] at ht2_eq
              obtain ⟨p', a', hf', heq'⟩ := ht2_eq
              exact ⟨p', a', hf', heq_all.trans heq'⟩

private lemma sim_branch (G : Cslib.Complexity.Graph) (d k : ℕ) (autoInc : Bool) :
    let hdr : (Cslib.Complexity.Graph × ℕ) × (ℕ × Bool) := ((G, k), (d, autoInc))
    ∀ (d' : ℕ), d' ≤ d →
      (∀ (S : List ℕ) (stack : List FatFrame),
        (∀ v ∈ S, v ∈ G.vertices) → S.length ≤ G.vertices.length →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + (d' + 1) * (k + 2) ≤ (d + 1) * (k + 2) + 2 →
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ solveStepBound d' k * (S.length + 1) ∧
          fatStep^[t] (some (hdr, (Sum.inl (d', S), stack))) =
            some (hdr, (Sum.inr (Sum.inr (dfsSolveFat d' G k S)), stack)) ∧
          ∀ n ≤ t, ∃ st, fatStep^[n] (some (hdr, (Sum.inl (d', S), stack))) =
            some st ∧ StateOk G d k st) →
      ∀ (remDepth : ℕ) (S' U : List ℕ) (stack : List FatFrame),
        remDepth ≤ k → S'.Nodup → (∀ v ∈ S', v ∈ G.vertices) →
        U.Nodup → (∀ v ∈ U, v ∈ S') →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + (d' + 1) * (k + 2) + (remDepth + 1) ≤ (d + 1) * (k + 2) + 2 →
        ∃ t : ℕ, 1 ≤ t ∧
          t ≤ branchStepBound (solveStepBound d' k) (dfsObsBound d' k) remDepth * (S'.length + 1) ∧
          fatStep^[t] (some (hdr, (Sum.inr (Sum.inl ((d', S'), (remDepth, U))), stack))) =
            some (hdr, (Sum.inr (Sum.inr (dfsBranchFat d' G k S' remDepth U)), stack)) ∧
          ∀ n ≤ t, ∃ st,
            fatStep^[n] (some (hdr, (Sum.inr (Sum.inl ((d', S'), (remDepth, U))), stack))) =
              some st ∧ StateOk G d k st := by
    intro hdr d' hd' hSolve remDepth
    induction remDepth with
    | zero =>
      intro S' U stack hrem hS'nd hS'G hUnd hUsub hstOk hstLen
      have hS'len : S'.length ≤ G.vertices.length := nodup_length_le_of_subset hS'nd hS'G
      have hUlen : U.length ≤ G.vertices.length :=
        (nodup_length_le_of_subset hUnd hUsub).trans hS'len
      have hS'ok : ListOk G G.vertices.length S' := ⟨hS'len, fun v hv => Or.inl (hS'G v hv)⟩
      have hUok : ListOk G G.vertices.length U := ⟨hUlen, fun v hv => Or.inl (hS'G v (hUsub v hv))⟩
      have hst0 : StateOk G d k (hdr, (Sum.inr (Sum.inl ((d', S'), (0, U))), stack)) :=
        ⟨rfl, le_rfl, rfl, ⟨hd', hrem, hS'ok, hUok⟩, by nlinarith, hstOk⟩
      set rem := S'.filter fun v => !(U.any (· == v))
      have hrem_nd : rem.Nodup := hS'nd.filter _
      have hrem_sub : ∀ v ∈ rem, v ∈ S' := fun v hv => (List.mem_filter.mp hv).1
      set comps := componentsOf G rem
      cases hcomps : comps with
      | nil =>
        have hcomps' : componentsOf G (S'.filter fun v => !(U.any (· == v))) = [] := hcomps
        refine ⟨1, le_rfl, by dsimp [branchStepBound_zero, branchStepBound_succ]; nlinarith, ?_,
          fun n hn => ?_⟩
        · rw [Function.iterate_one, dfsBranchFat]
          simp [fatStep_some, fatStepBranch_eq, hdr, hcomps']
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
          · exact ⟨_, rfl, hst0⟩
          · refine ⟨(hdr, (Sum.inr (Sum.inr (Sum.inl (mergeFat U []))), stack)),
              by rw [Function.iterate_one]; simp [fatStep_some, fatStepBranch_eq,
                hdr, hcomps'], rfl, le_rfl, rfl, ?_, by nlinarith, hstOk⟩
            have hm := mergeFat_treeOk G d' G.vertices.length U hUok [] [] rfl (by simp) (by simp)
              (fun _ hi => nomatch hi)
            exact ⟨hm.1.trans (by nlinarith), hm.2⟩
      | cons C₀ rest₀ =>
        have hcomps' : componentsOf G (S'.filter fun v => !(U.any (· == v))) = C₀ :: rest₀ := hcomps
        have hstep0 : fatStep (some (hdr, (Sum.inr (Sum.inl ((d', S'), (0, U))), stack))) =
            some (hdr, (Sum.inl (d', C₀),
              Sum.inr (Sum.inl (((d', S'), (0, U)), (rest₀, []))) :: stack)) := by
          simp [fatStep_some, fatStepBranch_eq, hdr, hcomps']
        have hcomps_sum : C₀.length + (rest₀.map List.length).sum ≤ S'.length := by
          have := (componentsOf_sum_length_le (G := G) hrem_nd).trans (List.length_filter_le _ _)
          simpa [comps, hcomps] using this
        have hcomps_len : rest₀.length + 1 ≤ S'.length := by
          have := (componentsOf_length_le (G := G) hrem_nd).trans (List.length_filter_le _ _)
          simpa [comps, hcomps] using this
        obtain ⟨t1, ht1_pos, ht1_le, ht1_eq, ht1_ok⟩ := sim_compLoop G d k autoInc d' hd' hSolve
          0 S' U stack hrem hS'nd hS'G hUnd hUsub hstOk (by omega)
          rest₀ [] []
          (fun X hX => by rw [hcomps']; exact List.mem_cons_of_mem C₀ hX)
          (fun _ h => nomatch h) (by simp [hcomps']) rfl (fun _ hi => nomatch hi)
          (fun _ h => nomatch h) (by simp; omega)
          C₀ (by rw [hcomps']; exact List.mem_cons_self) (by simp [hcomps']) (by simp; omega)
        obtain ⟨heq01, hok01⟩ := iterate_step_left fatStep
          (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
          hstep0 ⟨_, rfl, hst0⟩ ⟨rfl, ht1_ok⟩
        rw [dfsBranchFat]
        dsimp only
        change ∃ t : ℕ, 1 ≤ t ∧
          t ≤ branchStepBound (solveStepBound d' k) (dfsObsBound d' k) 0 * (S'.length + 1) ∧
          fatStep^[t] (some (hdr, (Sum.inr (Sum.inl ((d', S'), (0, U))), stack))) =
            some (hdr, (Sum.inr (Sum.inr (match (comps.map fun C => dfsSolveFat d' G k C).find?
              Sum.isRight with
              | some (Sum.inr obs) => Sum.inr obs
              | _ => Sum.inl (mergeFat U ((comps.map fun C => dfsSolveFat d' G k C).filterMap
                  fun r => match r with | Sum.inl T => some T | _ => none)))), stack)) ∧
          _
        rw [hcomps]
        cases hfind : ((C₀ :: rest₀).map fun X => dfsSolveFat d' G k X).find? Sum.isRight with
        | none =>
          simp only [hfind] at ht1_eq
          refine ⟨1 + t1, by omega,
            by dsimp [branchStepBound_zero, branchStepBound_succ]; nlinarith,
            by simpa using heq01.trans ht1_eq, hok01⟩
        | some r =>
          cases r with
          | inl T' =>
            have := List.find?_some hfind; simp [Sum.isRight] at this
          | inr obs =>
            simp only [hfind] at ht1_eq
            obtain ⟨p', a', hf', heq'⟩ := ht1_eq
            have hstep_end : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inr obs)),
                Sum.inr (Sum.inl (((d', S'), (0, U)), (p', a'))) :: stack))) =
                some (hdr, (Sum.inr (Sum.inr (Sum.inr obs)), stack)) := by
              simp [fatStep_some, fatStepReturn_eq, fatStepRetComp_eq]
            have hobs_ok : ListOk G (G.vertices.length + 1) obs := by
              have hst_hit := ht1_ok t1 le_rfl
              rw [heq'] at hst_hit
              obtain ⟨_, hsome, hok⟩ := hst_hit
              rcases Option.some.inj hsome with rfl
              exact hok.2.2.2.1
            have hfinOk : StateOk G d k (hdr, (Sum.inr (Sum.inr (Sum.inr obs)), stack)) :=
              ⟨rfl, le_rfl, rfl, hobs_ok, by nlinarith, hstOk⟩
            obtain ⟨heq_all, hok_all⟩ := iterate_step_right fatStep
              (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
              ⟨heq01.trans heq', hok01⟩ hstep_end ⟨_, rfl, hfinOk⟩
            exact ⟨1 + t1 + 1, by omega,
              by dsimp [branchStepBound_zero, branchStepBound_succ]; nlinarith, heq_all, hok_all⟩
    | succ r ihr =>
      intro S' U stack hrem hS'nd hS'G hUnd hUsub hstOk hstLen
      have hS'len : S'.length ≤ G.vertices.length := nodup_length_le_of_subset hS'nd hS'G
      have hUlen : U.length ≤ G.vertices.length :=
        (nodup_length_le_of_subset hUnd hUsub).trans hS'len
      have hS'ok : ListOk G G.vertices.length S' := ⟨hS'len, fun v hv => Or.inl (hS'G v hv)⟩
      have hUok : ListOk G G.vertices.length U := ⟨hUlen, fun v hv => Or.inl (hS'G v (hUsub v hv))⟩
      have hst0 : StateOk G d k (hdr, (Sum.inr (Sum.inl ((d', S'), (r + 1, U))), stack)) :=
        ⟨rfl, le_rfl, rfl, ⟨hd', hrem, hS'ok, hUok⟩, by nlinarith, hstOk⟩
      set rem := S'.filter fun v => !(U.any (· == v))
      have hrem_nd : rem.Nodup := hS'nd.filter _
      have hrem_sub : ∀ v ∈ rem, v ∈ S' ∧ v ∉ U := by
        intro v hv
        have hm := List.mem_filter.mp hv
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hm
        exact ⟨hm.1, fun h => hm.2 v h rfl⟩
      set comps := componentsOf G rem
      cases hcomps : comps with
      | nil =>
        have hcomps' : componentsOf G (S'.filter fun v => !(U.any (· == v))) = [] := hcomps
        have hnonneg : 0 ≤ dfsObsBound d' k *
            (branchStepBound (solveStepBound d' k) (dfsObsBound d' k) r + 1) := Nat.zero_le _
        refine ⟨1, le_rfl, by dsimp [branchStepBound_zero, branchStepBound_succ]; nlinarith, ?_,
          fun n hn => ?_⟩
        · rw [Function.iterate_one, dfsBranchFat]
          simp [fatStep_some, fatStepBranch_eq, hdr, hcomps']
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
          · exact ⟨_, rfl, hst0⟩
          · refine ⟨(hdr, (Sum.inr (Sum.inr (Sum.inl (mergeFat U []))), stack)),
              by rw [Function.iterate_one]; simp [fatStep_some, fatStepBranch_eq,
                hdr, hcomps'], rfl, le_rfl, rfl, ?_, by nlinarith, hstOk⟩
            have hm := mergeFat_treeOk G d' G.vertices.length U hUok [] [] rfl (by simp) (by simp)
              (fun _ hi => nomatch hi)
            exact ⟨hm.1.trans (by nlinarith), hm.2⟩
      | cons C₀ rest₀ =>
        have hcomps' : componentsOf G (S'.filter fun v => !(U.any (· == v))) = C₀ :: rest₀ := hcomps
        have hstep0 : fatStep (some (hdr, (Sum.inr (Sum.inl ((d', S'), (r + 1, U))), stack))) =
            some (hdr, (Sum.inl (d', C₀),
              Sum.inr (Sum.inl (((d', S'), (r + 1, U)), (rest₀, []))) :: stack)) := by
          simp [fatStep_some, fatStepBranch_eq, hdr, hcomps']
        have hcomps_sum : C₀.length + (rest₀.map List.length).sum ≤ S'.length := by
          have := (componentsOf_sum_length_le (G := G) hrem_nd).trans (List.length_filter_le _ _)
          simpa [comps, hcomps] using this
        have hcomps_len : rest₀.length + 1 ≤ S'.length := by
          have := (componentsOf_length_le (G := G) hrem_nd).trans (List.length_filter_le _ _)
          simpa [comps, hcomps] using this
        obtain ⟨t1, ht1_pos, ht1_le, ht1_eq, ht1_ok⟩ := sim_compLoop G d k autoInc d' hd' hSolve
          (r + 1) S' U stack hrem hS'nd hS'G hUnd hUsub hstOk (by omega)
          rest₀ [] []
          (fun X hX => by rw [hcomps']; exact List.mem_cons_of_mem C₀ hX)
          (fun _ h => nomatch h) (by simp [hcomps']) rfl (fun _ hi => nomatch hi)
          (fun _ h => nomatch h) (by simp; omega)
          C₀ (by rw [hcomps']; exact List.mem_cons_self) (by simp [hcomps']) (by simp; omega)
        obtain ⟨heq01, hok01⟩ := iterate_step_left fatStep
          (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
          hstep0 ⟨_, rfl, hst0⟩ ⟨rfl, ht1_ok⟩
        rw [dfsBranchFat]
        dsimp only
        change ∃ t : ℕ, 1 ≤ t ∧
          t ≤ branchStepBound (solveStepBound d' k) (dfsObsBound d' k) (r + 1) * (S'.length + 1) ∧
          fatStep^[t] (some (hdr, (Sum.inr (Sum.inl ((d', S'), (r + 1, U))), stack))) =
            some (hdr, (Sum.inr (Sum.inr (match (comps.map fun C => dfsSolveFat d' G k C).find?
              Sum.isRight with
              | some (Sum.inr obs) =>
                obs.foldl (fun acc v =>
                  match acc with
                  | Sum.inl T => Sum.inl T
                  | Sum.inr accObs =>
                    match dfsBranchFat d' G k S' r (v :: U) with
                    | Sum.inl T => Sum.inl T
                    | Sum.inr subObs => Sum.inr (accObs ++ subObs).dedup) (Sum.inr obs)
              | _ => Sum.inl (mergeFat U ((comps.map fun C => dfsSolveFat d' G k C).filterMap
                  fun r => match r with | Sum.inl T => some T | _ => none)))), stack)) ∧
          _
        rw [hcomps]
        have hnonneg : 0 ≤ dfsObsBound d' k *
            (branchStepBound (solveStepBound d' k) (dfsObsBound d' k) r + 1) := Nat.zero_le _
        cases hfind : ((C₀ :: rest₀).map fun X => dfsSolveFat d' G k X).find? Sum.isRight with
        | none =>
          simp only [hfind] at ht1_eq
          refine ⟨1 + t1, by omega,
            by dsimp [branchStepBound_zero, branchStepBound_succ]; nlinarith,
            by simpa using heq01.trans ht1_eq, hok01⟩
        | some res =>
          cases res with
          | inl T' =>
            have := List.find?_some hfind; simp [Sum.isRight] at this
          | inr obs =>
            simp only [hfind] at ht1_eq
            obtain ⟨p', a', hf', heq'⟩ := ht1_eq
            -- Extract obstruction properties: `obs ⊆ S' \ U` and `obs.length ≤ dfsObsBound d' k`
            have hmem_res := List.mem_of_find?_eq_some hfind
            obtain ⟨Chit, hChit, hChit_eq⟩ := List.mem_map.mp hmem_res
            have hChit_comp : Chit ∈ comps := by rw [hcomps]; exact hChit
            have hChit_sub : ∀ v ∈ Chit, v ∈ S' ∧ v ∉ U := fun v hv =>
              hrem_sub v ((mem_componentsOf_sublist hChit_comp).subset hv)
            have hChit_G : ∀ v ∈ Chit, v ∈ G.vertices := fun v hv => hS'G v (hChit_sub v hv).1
            have hChit_len : Chit.length ≤ G.vertices.length :=
              ((mem_componentsOf_sublist hChit_comp).length_le.trans
                (List.length_filter_le _ _)).trans hS'len
            have hobs_sub : ∀ v ∈ obs, v ∈ S' ∧ v ∉ U := fun v hv =>
              hChit_sub v
                (((dfsSolveFat_sub_and_ok d' G k Chit hChit_G hChit_len).2 obs hChit_eq).1 v hv)
            have hobs_ok : ListOk G (G.vertices.length + 1) obs :=
              ((dfsSolveFat_sub_and_ok d' G k Chit hChit_G hChit_len).2 obs hChit_eq).2
            have hobs_bound : obs.length ≤ dfsObsBound d' k := by
              have hChit_nd : Chit.Nodup := (mem_componentsOf_sublist hChit_comp).nodup hrem_nd
              have hChit_conn : IsConnectedSub G Chit.dedup := by
                rw [List.Nodup.dedup hChit_nd]
                exact ⟨mem_componentsOf_nonempty hChit_comp,
                  fun u hu v hv => mem_componentsOf_connected hChit_comp hu hv⟩
              exact dfsSolveFat_obs_le d' G k Chit hChit_conn hChit_eq
            cases hobs : obs with
            | nil =>
              have hstep_emp : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inr [])),
                  Sum.inr (Sum.inl (((d', S'), (r + 1, U)), (p', a'))) :: stack))) =
                  some (hdr, (Sum.inr (Sum.inr (Sum.inr [])), stack)) := by
                simp [fatStep_some, fatStepReturn_eq, fatStepRetComp_eq]
              have hfinOk : StateOk G d k (hdr, (Sum.inr (Sum.inr (Sum.inr [])), stack)) :=
                ⟨rfl, le_rfl, rfl, ⟨by simp, fun _ h => nomatch h⟩, by nlinarith, hstOk⟩
              obtain ⟨heq_all, hok_all⟩ := iterate_step_right fatStep
                (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                ⟨heq01.trans (by simpa [hobs] using heq'), hok01⟩ hstep_emp ⟨_, rfl, hfinOk⟩
              exact ⟨1 + t1 + 1, by omega,
                by dsimp [branchStepBound_zero, branchStepBound_succ]; nlinarith,
                by simpa using heq_all, hok_all⟩
            | cons v₀ vs₀ =>
              -- BranchLoop simulation over `v :: vs`
              set BStep := branchStepBound (solveStepBound d' k) (dfsObsBound d' k) r
              have hbrLoop : ∀ (vs : List ℕ) (v : ℕ) (accObs : List ℕ), v ∈ S' ∧ v ∉ U →
                  (∀ x ∈ vs, x ∈ S' ∧ x ∉ U) →
                  vs.length ≤ G.vertices.length + 1 →
                  ListOk G (G.vertices.length + 1) accObs →
                  ∃ t : ℕ, 1 ≤ t ∧
                    t ≤ (vs.length + 1) * (BStep * (S'.length + 1) + 1) ∧
                    fatStep^[t] (some (hdr, (Sum.inr (Sum.inl ((d', S'), (r, v :: U))),
                      Sum.inr (Sum.inr (((d', S'), (r, U)), (vs, accObs))) :: stack))) =
                      some (hdr, (Sum.inr (Sum.inr ((v :: vs).foldl (fun acc w =>
                        match acc with
                        | Sum.inl T => Sum.inl T
                        | Sum.inr aO =>
                          match dfsBranchFat d' G k S' r (w :: U) with
                          | Sum.inl T => Sum.inl T
                          | Sum.inr sO => Sum.inr (aO ++ sO).dedup) (Sum.inr accObs))), stack)) ∧
                    ∀ n ≤ t, ∃ st,
                      fatStep^[n] (some (hdr, (Sum.inr (Sum.inl ((d', S'), (r, v :: U))),
                        Sum.inr (Sum.inr (((d', S'), (r, U)), (vs, accObs))) :: stack))) =
                        some st ∧ StateOk G d k st := by
                intro vs
                induction vs with
                | nil =>
                  intro v accObs hv _ _ haccOk
                  have hfrBr : FrameOk G d k
                      (Sum.inr (Sum.inr (((d', S'), (r, U)), ([], accObs)))) :=
                    ⟨hd', by omega, hS'ok, hUok, ⟨by simp, fun _ h => nomatch h⟩, haccOk⟩
                  obtain ⟨tb, htb_pos, htb_le, htb_eq, htb_ok⟩ := ihr S' (v :: U)
                    (Sum.inr (Sum.inr (((d', S'), (r, U)), ([], accObs))) :: stack)
                    (by omega) hS'nd hS'G (List.nodup_cons.mpr ⟨hv.2, hUnd⟩)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hxU
                      · exact hv.1
                      · exact hUsub x hxU)
                    (fun f hf => by
                      rcases List.mem_cons.mp hf with rfl | hf'
                      · exact hfrBr
                      · exact hstOk f hf')
                    (by simp; omega)
                  cases hres : dfsBranchFat d' G k S' r (v :: U) with
                  | inl T =>
                    have hstepE : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inl T)),
                        Sum.inr (Sum.inr (((d', S'), (r, U)), ([], accObs))) :: stack))) =
                        some (hdr, (Sum.inr (Sum.inr (Sum.inl T)), stack)) := by
                      simp [fatStep_some, fatStepReturn_eq, fatStepRetBr_eq]
                    have hTok : TreeOk G d T := by
                      have hst_end := htb_ok tb le_rfl
                      rw [htb_eq, hres] at hst_end
                      obtain ⟨_, hsome, hok⟩ := hst_end
                      rcases Option.some.inj hsome with rfl
                      exact hok.2.2.2.1
                    have hfinOk : StateOk G d k (hdr, (Sum.inr (Sum.inr (Sum.inl T)), stack)) :=
                      ⟨rfl, le_rfl, rfl, hTok, by dsimp only; omega, hstOk⟩
                    obtain ⟨heq_all, hok_all⟩ := iterate_step_right fatStep
                      (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                      ⟨htb_eq.trans (by rw [hres]), htb_ok⟩ hstepE ⟨_, rfl, hfinOk⟩
                    exact ⟨tb + 1, by omega,
                      by simp only [List.length_nil, zero_add, one_mul]; omega,
                      by rw [List.foldl_cons, List.foldl_nil, hres]; exact heq_all, hok_all⟩
                  | inr subObs =>
                    have hstepE : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inr subObs)),
                        Sum.inr (Sum.inr (((d', S'), (r, U)), ([], accObs))) :: stack))) =
                        some (hdr, (Sum.inr (Sum.inr (Sum.inr (accObs ++ subObs).dedup)),
                          stack)) := by
                      simp [fatStep_some, fatStepReturn_eq, fatStepRetBr_eq]
                    have hsubOk : ListOk G (G.vertices.length + 1) subObs := by
                      have hst_end := htb_ok tb le_rfl
                      rw [htb_eq, hres] at hst_end
                      obtain ⟨_, hsome, hok⟩ := hst_end
                      rcases Option.some.inj hsome with rfl
                      exact hok.2.2.2.1
                    have hcombOk : ListOk G (G.vertices.length + 1) (accObs ++ subObs).dedup := by
                      have hmem : ∀ x ∈ (accObs ++ subObs).dedup, VertOk G x := fun x hx => by
                        rcases List.mem_append.mp (List.mem_dedup.mp hx) with h1 | h2
                        · exact haccOk.2 x h1
                        · exact hsubOk.2 x h2
                      have hlen : (accObs ++ subObs).dedup.length ≤ G.vertices.length + 1 := by
                        have hsub0 : ∀ x ∈ (accObs ++ subObs).dedup, x ∈ 0 :: G.vertices :=
                          fun x hx => by
                            rcases hmem x hx with h1 | rfl
                            · exact List.mem_cons_of_mem 0 h1
                            · exact List.mem_cons_self
                        exact (nodup_length_le_of_subset (List.nodup_dedup _) hsub0).trans (by simp)
                      exact ⟨hlen, hmem⟩
                    have hfinOk : StateOk G d k
                        (hdr, (Sum.inr (Sum.inr (Sum.inr (accObs ++ subObs).dedup)), stack)) :=
                      ⟨rfl, le_rfl, rfl, hcombOk, by dsimp only; omega, hstOk⟩
                    obtain ⟨heq_all, hok_all⟩ := iterate_step_right fatStep
                      (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                      ⟨htb_eq.trans (by rw [hres]), htb_ok⟩ hstepE ⟨_, rfl, hfinOk⟩
                    exact ⟨tb + 1, by omega,
                      by simp only [List.length_nil, zero_add, one_mul]; omega,
                      by rw [List.foldl_cons, List.foldl_nil, hres]; exact heq_all, hok_all⟩
                | cons v₁ vs' ihvs =>
                  intro v accObs hv hvs hvsLen haccOk
                  have hfrBr : FrameOk G d k
                      (Sum.inr (Sum.inr (((d', S'), (r, U)), (v₁ :: vs', accObs)))) :=
                    ⟨hd', by omega, hS'ok, hUok,
                      ⟨hvsLen, fun x hx => Or.inl (hS'G x (hvs x hx).1)⟩, haccOk⟩
                  obtain ⟨tb, htb_pos, htb_le, htb_eq, htb_ok⟩ := ihr S' (v :: U)
                    (Sum.inr (Sum.inr (((d', S'), (r, U)), (v₁ :: vs', accObs))) :: stack)
                    (by omega) hS'nd hS'G (List.nodup_cons.mpr ⟨hv.2, hUnd⟩)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hxU
                      · exact hv.1
                      · exact hUsub x hxU)
                    (fun f hf => by
                      rcases List.mem_cons.mp hf with rfl | hf'
                      · exact hfrBr
                      · exact hstOk f hf')
                    (by simp; omega)
                  cases hres : dfsBranchFat d' G k S' r (v :: U) with
                  | inl T =>
                    have hstepE : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inl T)),
                        Sum.inr (Sum.inr (((d', S'), (r, U)), (v₁ :: vs', accObs))) :: stack))) =
                        some (hdr, (Sum.inr (Sum.inr (Sum.inl T)), stack)) := by
                      simp [fatStep_some, fatStepReturn_eq, fatStepRetBr_eq]
                    have hTok : TreeOk G d T := by
                      have hst_end := htb_ok tb le_rfl
                      rw [htb_eq, hres] at hst_end
                      obtain ⟨_, hsome, hok⟩ := hst_end
                      rcases Option.some.inj hsome with rfl
                      exact hok.2.2.2.1
                    have hfinOk : StateOk G d k (hdr, (Sum.inr (Sum.inr (Sum.inl T)), stack)) :=
                      ⟨rfl, le_rfl, rfl, hTok, by dsimp only; omega, hstOk⟩
                    have hfold_inl : ∀ (L : List ℕ), L.foldl (fun acc w =>
                          match acc with
                          | Sum.inl T => Sum.inl T
                          | Sum.inr aO =>
                            match dfsBranchFat d' G k S' r (w :: U) with
                            | Sum.inl T => Sum.inl T
                            | Sum.inr sO => Sum.inr (aO ++ sO).dedup) (Sum.inl T) = Sum.inl T := by
                      intro L; induction L with | nil => rfl | cons _ _ ihL => exact ihL
                    obtain ⟨heq_all, hok_all⟩ := iterate_step_right fatStep
                      (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                      ⟨htb_eq.trans (by rw [hres]), htb_ok⟩ hstepE ⟨_, rfl, hfinOk⟩
                    have hbd : tb + 1 ≤ ((v₁ :: vs').length + 1) * (BStep * (S'.length + 1) + 1) :=
                      (Nat.add_le_add_right htb_le 1).trans
                        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
                    refine ⟨tb + 1, by omega, hbd, ?_, hok_all⟩
                    rw [List.foldl_cons, hres]
                    exact heq_all.trans (by rw [hfold_inl])
                  | inr subObs =>
                    set accObs' := (accObs ++ subObs).dedup
                    have hstepN : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inr subObs)),
                        Sum.inr (Sum.inr (((d', S'), (r, U)), (v₁ :: vs', accObs))) :: stack))) =
                        some (hdr, (Sum.inr (Sum.inl ((d', S'), (r, v₁ :: U))),
                          Sum.inr (Sum.inr (((d', S'), (r, U)), (vs', accObs'))) :: stack)) := by
                      simp [fatStep_some, fatStepReturn_eq, fatStepRetBr_eq, accObs']
                    have hsubOk : ListOk G (G.vertices.length + 1) subObs := by
                      have hst_end := htb_ok tb le_rfl
                      rw [htb_eq, hres] at hst_end
                      obtain ⟨_, hsome, hok⟩ := hst_end
                      rcases Option.some.inj hsome with rfl
                      exact hok.2.2.2.1
                    have hcombOk : ListOk G (G.vertices.length + 1) accObs' := by
                      have hmem : ∀ x ∈ accObs', VertOk G x := fun x hx => by
                        rcases List.mem_append.mp (List.mem_dedup.mp hx) with h1 | h2
                        · exact haccOk.2 x h1
                        · exact hsubOk.2 x h2
                      have hlen : accObs'.length ≤ G.vertices.length + 1 := by
                        have hsub0 : ∀ x ∈ accObs', x ∈ 0 :: G.vertices := fun x hx => by
                          rcases hmem x hx with h1 | rfl
                          · exact List.mem_cons_of_mem 0 h1
                          · exact List.mem_cons_self
                        exact (nodup_length_le_of_subset (List.nodup_dedup _) hsub0).trans (by simp)
                      exact ⟨hlen, hmem⟩
                    obtain ⟨t2, ht2_pos, ht2_le, ht2_eq, ht2_ok⟩ := ihvs v₁ accObs'
                      (hvs v₁ List.mem_cons_self)
                      (fun x hx => hvs x (List.mem_cons_of_mem v₁ hx))
                      (by simp at hvsLen; omega) hcombOk
                    obtain ⟨heq12, hok12⟩ := iterate_step_right fatStep
                      (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                      ⟨htb_eq.trans (by rw [hres]), htb_ok⟩ hstepN (ht2_ok 0 (Nat.zero_le _))
                    obtain ⟨heq_all, hok_all⟩ := iterate_comp_ok fatStep
                      (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                      ⟨heq12, hok12⟩ ⟨ht2_eq, ht2_ok⟩
                    have hbd : tb + 1 + t2 ≤
                        ((v₁ :: vs').length + 1) * (BStep * (S'.length + 1) + 1) := by
                      simp only [List.length_cons]
                      rw [Nat.succ_mul]
                      omega
                    refine ⟨tb + 1 + t2, by omega, hbd, ?_, hok_all⟩
                    rw [List.foldl_cons, hres]; exact heq_all
              -- Enter BranchLoop from CompLoop on `obs = v₀ :: vs₀`
              have hstep_enter : fatStep (some (hdr, (Sum.inr (Sum.inr (Sum.inr (v₀ :: vs₀))),
                  Sum.inr (Sum.inl (((d', S'), (r + 1, U)), (p', a'))) :: stack))) =
                  some (hdr, (Sum.inr (Sum.inl ((d', S'), (r, v₀ :: U))),
                    Sum.inr (Sum.inr (((d', S'), (r, U)), (vs₀, v₀ :: vs₀))) :: stack)) := by
                simp [fatStep_some, fatStepReturn_eq, fatStepRetComp_eq]
              obtain ⟨t2, ht2_pos, ht2_le, ht2_eq, ht2_ok⟩ := hbrLoop vs₀ v₀ (v₀ :: vs₀)
                (hobs_sub v₀ (by simp [hobs]))
                (fun x hx => hobs_sub x (by simp [hobs, hx]))
                (by have := hobs_ok.1; rw [hobs] at this; simp at this; omega)
                (by rw [← hobs]; exact hobs_ok)
              obtain ⟨heq12, hok12⟩ := iterate_step_right fatStep
                (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                ⟨heq01.trans (by simpa [hobs] using heq'), hok01⟩
                hstep_enter (ht2_ok 0 (Nat.zero_le _))
              obtain ⟨heq_all, hok_all⟩ := iterate_comp_ok fatStep
                (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
                ⟨heq12, hok12⟩ ⟨ht2_eq, ht2_ok⟩
              have hvs_len : vs₀.length + 1 ≤ dfsObsBound d' k := by
                simpa [hobs] using hobs_bound
              have hbd_all : 1 + t1 + 1 + t2 ≤
                  branchStepBound (solveStepBound d' k) (dfsObsBound d' k) (r + 1) *
                    (S'.length + 1) := by
                dsimp only [branchStepBound_zero, branchStepBound_succ]
                have hmul1 : (vs₀.length + 1) * (BStep * (S'.length + 1) + 1) ≤
                    dfsObsBound d' k * (BStep + 1) * (S'.length + 1) := by
                  have h1 : BStep * (S'.length + 1) + 1 ≤ (BStep + 1) * (S'.length + 1) := by
                    rw [Nat.succ_mul]; omega
                  calc (vs₀.length + 1) * (BStep * (S'.length + 1) + 1)
                      ≤ dfsObsBound d' k * ((BStep + 1) * (S'.length + 1)) :=
                        Nat.mul_le_mul hvs_len h1
                    _ = dfsObsBound d' k * (BStep + 1) * (S'.length + 1) := by ring
                have hmul2 : (solveStepBound d' k + 1) *
                    (C₀.length + (rest₀.map List.length).sum + rest₀.length + 1) + 2 ≤
                    (2 * solveStepBound d' k + 2) * (S'.length + 1) := by
                  have h1 : (solveStepBound d' k + 1) *
                      (C₀.length + (rest₀.map List.length).sum + rest₀.length + 1) ≤
                      (solveStepBound d' k + 1) * (2 * S'.length) :=
                    Nat.mul_le_mul_left _ (by omega)
                  have h3 : (2 * solveStepBound d' k + 2) * (S'.length + 1) =
                      (solveStepBound d' k + 1) * (2 * S'.length) +
                      2 * solveStepBound d' k + 2 := by ring
                  omega
                have hmul4 : (2 * solveStepBound d' k + 3 +
                    dfsObsBound d' k * (BStep + 1)) * (S'.length + 1) =
                    (2 * solveStepBound d' k + 2) * (S'.length + 1) +
                    dfsObsBound d' k * (BStep + 1) * (S'.length + 1) + (S'.length + 1) := by
                  ring
                change 1 + t1 + 1 + t2 ≤ (2 * solveStepBound d' k + 3 +
                  dfsObsBound d' k * (BStep + 1)) * (S'.length + 1)
                omega
              exact ⟨1 + t1 + 1 + t2, by omega, hbd_all, heq_all, hok_all⟩
public lemma sim_solve_and_branch (G : Cslib.Complexity.Graph) (d k : ℕ) (autoInc : Bool) :
    ∀ d' ≤ d, (∀ (S : List ℕ) (stack : List FatFrame),
        (∀ v ∈ S, v ∈ G.vertices) → S.length ≤ G.vertices.length →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + (d' + 1) * (k + 2) ≤ (d + 1) * (k + 2) + 2 →
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ solveStepBound d' k * (S.length + 1) ∧
          fatStep^[t] (some (((G, k), (d, autoInc)), (Sum.inl (d', S), stack))) =
            some (((G, k), (d, autoInc)), (Sum.inr (Sum.inr (dfsSolveFat d' G k S)), stack)) ∧
          ∀ n ≤ t, ∃ st, fatStep^[n] (some (((G, k), (d, autoInc)), (Sum.inl (d', S), stack))) =
            some st ∧ StateOk G d k st) ∧
      (∀ (remDepth : ℕ) (S' U : List ℕ) (stack : List FatFrame),
        remDepth ≤ k → S'.Nodup → (∀ v ∈ S', v ∈ G.vertices) →
        U.Nodup → (∀ v ∈ U, v ∈ S') →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + (d' + 1) * (k + 2) + (remDepth + 1) ≤ (d + 1) * (k + 2) + 2 →
        ∃ t : ℕ, 1 ≤ t ∧
          t ≤ branchStepBound (solveStepBound d' k) (dfsObsBound d' k) remDepth * (S'.length + 1) ∧
          fatStep^[t] (some (((G, k), (d, autoInc)),
              (Sum.inr (Sum.inl ((d', S'), (remDepth, U))), stack))) =
            some (((G, k), (d, autoInc)),
              (Sum.inr (Sum.inr (dfsBranchFat d' G k S' remDepth U)), stack)) ∧
          ∀ n ≤ t, ∃ st, fatStep^[n] (some (((G, k), (d, autoInc)),
              (Sum.inr (Sum.inl ((d', S'), (remDepth, U))), stack))) = some st ∧
            StateOk G d k st) := by
  set hdr : (Cslib.Complexity.Graph × ℕ) × (ℕ × Bool) := ((G, k), (d, autoInc))
  -- Main induction on `d'`
  intro d'
  induction d' with
  | zero =>
    intro hd'
    have hSolve0 : ∀ (S : List ℕ) (stack : List FatFrame),
        (∀ v ∈ S, v ∈ G.vertices) → S.length ≤ G.vertices.length →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + (0 + 1) * (k + 2) ≤ (d + 1) * (k + 2) + 2 →
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ solveStepBound 0 k * (S.length + 1) ∧
          fatStep^[t] (some (hdr, (Sum.inl (0, S), stack))) =
            some (hdr, (Sum.inr (Sum.inr (dfsSolveFat 0 G k S)), stack)) ∧
          ∀ n ≤ t, ∃ st, fatStep^[n] (some (hdr, (Sum.inl (0, S), stack))) =
            some st ∧ StateOk G d k st := by
      intro S stack hSG hSlen hstOk hstLen
      have hst0 : StateOk G d k (hdr, (Sum.inl (0, S), stack)) :=
        ⟨rfl, le_rfl, rfl, ⟨hd', hSlen, fun v hv => Or.inl (hSG v hv)⟩, by nlinarith, hstOk⟩
      have hstep : fatStep (some (hdr, (Sum.inl (0, S), stack))) =
          some (hdr, (Sum.inr (Sum.inr (dfsSolveFat 0 G k S)), stack)) := by
        rw [dfsSolveFat]
        dsimp only [fatStep_none, fatStep_some, fatStepSolve_eq]
        simp only [beq_self_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      have hresOk := dfsSolveFat_sub_and_ok 0 G k S hSG hSlen
      have htaskOk : TaskOk G d k (Sum.inr (Sum.inr (dfsSolveFat 0 G k S))) := by
        generalize hres : dfsSolveFat 0 G k S = res
        cases res with
        | inl T =>
          have := hresOk.1 T hres
          exact ⟨this.1.trans (by nlinarith), this.2⟩
        | inr O => exact (hresOk.2 O hres).2
      have hfinOk : StateOk G d k (hdr, (Sum.inr (Sum.inr (dfsSolveFat 0 G k S)), stack)) :=
        ⟨rfl, le_rfl, rfl, htaskOk, by nlinarith, hstOk⟩
      refine ⟨1, le_rfl, by dsimp [solveStepBound_zero, solveStepBound_succ]; omega,
        by rw [Function.iterate_one]; exact hstep, fun n hn => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · exact ⟨_, rfl, hst0⟩
      · rw [Function.iterate_one, hstep]; exact ⟨_, rfl, hfinOk⟩
    exact ⟨hSolve0, sim_branch G d k autoInc 0 hd' hSolve0⟩
  | succ d' ih =>
    intro hd'
    obtain ⟨_, hBrPrev⟩ := ih (by omega)
    have hSolveSucc : ∀ (S : List ℕ) (stack : List FatFrame),
        (∀ v ∈ S, v ∈ G.vertices) → S.length ≤ G.vertices.length →
        (∀ f ∈ stack, FrameOk G d k f) →
        stack.length + (d' + 1 + 1) * (k + 2) ≤ (d + 1) * (k + 2) + 2 →
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ solveStepBound (d' + 1) k * (S.length + 1) ∧
          fatStep^[t] (some (hdr, (Sum.inl (d' + 1, S), stack))) =
            some (hdr, (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S)), stack)) ∧
          ∀ n ≤ t, ∃ st, fatStep^[n] (some (hdr, (Sum.inl (d' + 1, S), stack))) =
            some st ∧ StateOk G d k st := by
      intro S stack hSG hSlen hstOk hstLen
      have hst0 : StateOk G d k (hdr, (Sum.inl (d' + 1, S), stack)) :=
        ⟨rfl, le_rfl, rfl, ⟨hd', hSlen, fun v hv => Or.inl (hSG v hv)⟩, by nlinarith, hstOk⟩
      set S' := S.dedup
      have hS'G : ∀ v ∈ S', v ∈ G.vertices := fun v hv => hSG v (list_dedup_subset S hv)
      have hS'len : S'.length ≤ S.length := list_dedup_length_le S
      have hS'nd : S'.Nodup := List.nodup_dedup S
      by_cases hemp : S'.isEmpty = true
      · have hstep : fatStep (some (hdr, (Sum.inl (d' + 1, S), stack))) =
            some (hdr, (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S)), stack)) := by
          rw [dfsSolveFat]; simp [fatStep_some, fatStepSolve_eq, S', hemp]
        have hfinOk : StateOk G d k
            (hdr, (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S)), stack)) := by
          have : dfsSolveFat (d' + 1) G k S = Sum.inl [] := by rw [dfsSolveFat]; simp [S', hemp]
          rw [this]
          exact ⟨rfl, le_rfl, rfl, ⟨by simp, fun _ h => nomatch h⟩, by nlinarith, hstOk⟩
        refine ⟨1, le_rfl, by dsimp [solveStepBound_zero, solveStepBound_succ]; nlinarith,
          by rw [Function.iterate_one]; exact hstep, fun n hn => ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
        · exact ⟨_, rfl, hst0⟩
        · rw [Function.iterate_one, hstep]; exact ⟨_, rfl, hfinOk⟩
      · set L := cappedPow2 ((d' + 2) * k) (S'.length + 1)
        set m := min L S'.length
        set bfs := bfsLayers G S' m
        have hbfs := bfsLayers_ok G S' m (fun v hv => Or.inl (hS'G v hv))
        have hempF : S'.isEmpty = false := Bool.eq_false_iff.mpr hemp
        by_cases hcond : (decide (L ≤ S'.length) && !bfs.2.isEmpty) = true
        · have hLle : L ≤ S'.length := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
          have hm_eq : m = L := Nat.min_eq_left hLle
          have hstep : fatStep (some (hdr, (Sum.inl (d' + 1, S), stack))) =
              some (hdr, (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S)), stack)) := by
            rw [dfsSolveFat]
            dsimp only [fatStep_none, fatStep_some, fatStepSolve_eq]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte]
            change (if S'.isEmpty = true then _ else
              if (decide (L ≤ S'.length) && !bfs.2.isEmpty) = true then
                some (hdr, (Sum.inr (Sum.inr (Sum.inr (bfsPath bfs.1 m (bfs.2.headD 0)))), stack))
              else _) =
              some (hdr, (Sum.inr (Sum.inr (if S'.isEmpty = true then _ else
                if (decide (L ≤ S'.length) && !bfs.2.isEmpty) = true then
                  Sum.inr (bfsPath bfs.1 L (bfs.2.headD 0))
                else _)), stack))
            simp only [hempF, hcond, Bool.false_eq_true, ↓reduceIte, hm_eq]
          have hresOk := dfsSolveFat_sub_and_ok (d' + 1) G k S hSG hSlen
          have htaskOk : TaskOk G d k (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S))) := by
            generalize hres : dfsSolveFat (d' + 1) G k S = res
            cases res with
            | inl T => exact ⟨(hresOk.1 T hres).1.trans (by nlinarith), (hresOk.1 T hres).2⟩
            | inr O => exact (hresOk.2 O hres).2
          have hfinOk : StateOk G d k
              (hdr, (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S)), stack)) :=
            ⟨rfl, le_rfl, rfl, htaskOk, by nlinarith, hstOk⟩
          refine ⟨1, le_rfl, by dsimp [solveStepBound_zero, solveStepBound_succ]; nlinarith,
            by rw [Function.iterate_one]; exact hstep, fun n hn => ?_⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
          · exact ⟨_, rfl, hst0⟩
          · rw [Function.iterate_one, hstep]; exact ⟨_, rfl, hfinOk⟩
        · have hcondF : (decide (L ≤ S'.length) && !bfs.2.isEmpty) = false :=
            Bool.eq_false_iff.mpr hcond
          have hstep0 : fatStep (some (hdr, (Sum.inl (d' + 1, S), stack))) =
              some (hdr, (Sum.inr (Sum.inl ((d', S'), (k, []))), Sum.inl (bfs.1, m) :: stack)) := by
            dsimp only [fatStep_none, fatStep_some, fatStepSolve_eq]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
              Nat.add_sub_cancel]
            change (if S'.isEmpty = true then _ else
              if (decide (L ≤ S'.length) && !bfs.2.isEmpty) = true then _ else
              some (hdr, (Sum.inr (Sum.inl ((d', S'), (k, []))), Sum.inl (bfs.1, m) :: stack))) = _
            simp only [hempF, hcondF, Bool.false_eq_true, ↓reduceIte]
          have hfrW : FrameOk G d k (Sum.inl (bfs.1, m)) := by
            have hm_le : m ≤ G.vertices.length := (Nat.min_le_right _ _).trans (hS'len.trans hSlen)
            have h1 : m * S'.length ≤ G.vertices.length * G.vertices.length :=
              Nat.mul_le_mul hm_le (hS'len.trans hSlen)
            have h2 : bfs.1.length ≤ 1 + m * S'.length := hbfs.1
            exact ⟨by omega, hm_le, hbfs.2.1⟩
          obtain ⟨tb, htb_pos, htb_le, htb_eq, htb_ok⟩ := hBrPrev k S' []
            (Sum.inl (bfs.1, m) :: stack) le_rfl hS'nd hS'G List.nodup_nil
            (fun _ h => nomatch h)
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hf'
              · exact hfrW
              · exact hstOk f hf')
            (by simp; nlinarith)
          have hresEq : dfsSolveFat (d' + 1) G k S =
              match dfsBranchFat d' G k S' k [] with
              | Sum.inl T => Sum.inl T
              | Sum.inr obsVerts => Sum.inr (connectToRoot bfs.1 m obsVerts) := by
            rw [dfsSolveFat]
            change (if S'.isEmpty = true then _ else
              if (decide (L ≤ S'.length) && !bfs.2.isEmpty) = true then _ else _) = _
            simp only [hempF, hcondF, Bool.false_eq_true, ↓reduceIte]
            rfl
          have hstep_end : fatStep (some (hdr, (Sum.inr (Sum.inr (dfsBranchFat d' G k S' k [])),
              Sum.inl (bfs.1, m) :: stack))) =
              some (hdr, (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S)), stack)) := by
            rw [hresEq]
            cases dfsBranchFat d' G k S' k [] <;> simp [fatStep_some,
              fatStepReturn_eq, fatStepRetWait_eq]
          have hresOk := dfsSolveFat_sub_and_ok (d' + 1) G k S hSG hSlen
          have htaskOk : TaskOk G d k (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S))) := by
            generalize hres : dfsSolveFat (d' + 1) G k S = res
            cases res with
            | inl T => exact ⟨(hresOk.1 T hres).1.trans (by nlinarith), (hresOk.1 T hres).2⟩
            | inr O => exact (hresOk.2 O hres).2
          have hfinOk : StateOk G d k
              (hdr, (Sum.inr (Sum.inr (dfsSolveFat (d' + 1) G k S)), stack)) :=
            ⟨rfl, le_rfl, rfl, htaskOk, by nlinarith, hstOk⟩
          obtain ⟨heq01, hok01⟩ := iterate_step_left fatStep
            (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
            hstep0 ⟨_, rfl, hst0⟩ ⟨htb_eq, htb_ok⟩
          obtain ⟨heq_all, hok_all⟩ := iterate_step_right fatStep
            (P := fun s => ∃ st, s = some st ∧ StateOk G d k st)
            ⟨heq01, hok01⟩ hstep_end ⟨_, rfl, hfinOk⟩
          refine ⟨1 + tb + 1, by omega, ?_, heq_all, hok_all⟩
          dsimp only [solveStepBound_zero, solveStepBound_succ]
          have hmul : branchStepBound (solveStepBound d' k) (dfsObsBound d' k) k * (S'.length + 1) ≤
              branchStepBound (solveStepBound d' k) (dfsObsBound d' k) k * (S.length + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
    exact ⟨hSolveSucc, sim_branch G d k autoInc (d' + 1) hd' hSolveSucc⟩


end Papers.arxiv_2208_12543
