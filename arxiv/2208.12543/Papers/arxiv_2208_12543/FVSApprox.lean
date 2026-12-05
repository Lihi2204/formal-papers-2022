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

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.ForestPeel
public import Papers.arxiv_2208_12543.GraphParams
import Papers.arxiv_2208_12543.FVSGraphBound
import Papers.arxiv_2208_12543.VertexCoverW3
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Polynomial-Time 3-Approximation for Undirected Feedback Vertex Set

Implements and verifies an unconditional polynomial-time 3-approximation algorithm `approxFVS`
for undirected Feedback Vertex Set via integer-weight Local Ratio + reverse-delete, used in
`Lemma lem:fvsmem` / `Theorem thm:fvs` of `arXiv:2208.12543`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Part 4: Integer-Weight Local Ratio 3-Approximation for FVS -/

/-- Lookup the integer weight of vertex `v` in association list `ws`. -/
@[expose] def weightOf (ws : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (ws.find? fun p => p.1 == v).elim 0 Prod.snd

/-- Pick a vertex `u ∈ rem` minimizing `w(u) / (degIn G rem u - 1)` via cross-multiplication. -/
@[expose] def pickMinRatio (G : Cslib.Complexity.Graph) (rem : List ℕ)
    (ws : List (ℕ × ℕ)) : ℕ :=
  match rem with
  | [] => 0
  | v₀ :: rest =>
    rest.foldl (fun best v =>
      let wb := weightOf ws best
      let db := degIn G rem best - 1
      let wv := weightOf ws v
      let dv := degIn G rem v - 1
      if wv * db < wb * dv then v else best) v₀

/-- Single Local Ratio iteration: peel `rem` to its 2-core `rem'`, pick `u = pickMinRatio`,
update integer weights `w'(v) = w(v) * (d(u) - 1) - w(u) * (d(v) - 1)`, remove `u`, and
append `u` to `rawW`. -/
@[expose] def lrStep (G : Cslib.Complexity.Graph)
    (st : List ℕ × List (ℕ × ℕ) × List ℕ) : List ℕ × List (ℕ × ℕ) × List ℕ :=
  let rem' := peelCore G st.1
  if rem'.isEmpty then ([], [], st.2.2)
  else
    let u := pickMinRatio G rem' st.2.1
    let α := degIn G rem' u - 1
    let β := weightOf st.2.1 u
    let remNext := rem'.filter (· != u)
    let wsNext := remNext.map fun v =>
      (v, α * weightOf st.2.1 v - β * (degIn G rem' v - 1))
    (remNext, wsNext, st.2.2 ++ [u])

/-- Raw FVS produced by iterating `lrStep G` `n` times from `(V, [(v, 1)], [])`. -/
@[expose] def approxFVSRaw (G : Cslib.Complexity.Graph) : List ℕ :=
  let V := G.distinctVertices
  let initWs := V.map fun v => (v, 1)
  ((lrStep G)^[V.length] (V, initWs, [])).2.2

/-- Reverse-delete phase: scan `rawW` from back to front and drop any vertex whose deletion
still leaves `G` acyclic. -/
@[expose] def reverseDeleteFVS (G : Cslib.Complexity.Graph) (rawW : List ℕ) : List ℕ :=
  rawW.reverse.foldl (fun cur u =>
    let cand := cur.filter (· != u)
    let rem := G.distinctVertices.filter fun v => !cand.any (· == v)
    if isAcyclicB G rem then cand else cur) rawW

/-- Polynomial-time 3-approximation algorithm for Feedback Vertex Set. -/
@[expose] def approxFVS (G : Cslib.Complexity.Graph) : List ℕ :=
  reverseDeleteFVS G (approxFVSRaw G)

/-! #### Correctness & 3-Approximation Proof for `approxFVS` -/

private theorem weightOf_map_eq {L : List ℕ} {f : ℕ → ℕ} {v : ℕ} (hv : v ∈ L) :
    weightOf (L.map fun x => (x, f x)) v = f v := by
  unfold weightOf
  induction L with
  | nil => exact (List.not_mem_nil hv).elim
  | cons a t ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases hav : a = v
    · subst hav; simp
    · have hne : (a == v) = false := beq_false_of_ne hav
      rw [hne]
      exact ih ((List.mem_cons.1 hv).resolve_left (Ne.symm hav))

private theorem weightOf_lt_of_forall {ws : List (ℕ × ℕ)} {B : ℕ}
    (hB : 0 < B) (h : ∀ p ∈ ws, p.2 < B) (v : ℕ) : weightOf ws v < B := by
  unfold weightOf
  cases hf : ws.find? (fun p => p.1 == v) with
  | none => exact hB
  | some p => exact h p (List.mem_of_find?_eq_some hf)

private theorem pickMinRatio_spec {G : Cslib.Complexity.Graph} {rem : List ℕ}
    {ws : List (ℕ × ℕ)} (hne : rem ≠ []) (hdeg : ∀ v ∈ rem, 2 ≤ degIn G rem v) :
    let u := pickMinRatio G rem ws
    u ∈ rem ∧ ∀ v ∈ rem, weightOf ws u * (degIn G rem v - 1) ≤
      weightOf ws v * (degIn G rem u - 1) := by
  cases rem with
  | nil => exact (hne rfl).elim
  | cons v₀ rest =>
    dsimp only [pickMinRatio]
    set S := v₀ :: rest
    set step : ℕ → ℕ → ℕ := fun best v =>
      if weightOf ws v * (degIn G S best - 1) < weightOf ws best * (degIn G S v - 1)
      then v else best
    suffices h : ∀ (L₁ L₂ : List ℕ) (best : ℕ),
        (∀ x ∈ L₁, x ∈ S) → (∀ x ∈ L₂, x ∈ S) → best ∈ S →
        (∀ v ∈ L₁, weightOf ws best * (degIn G S v - 1) ≤
          weightOf ws v * (degIn G S best - 1)) →
        let u := L₂.foldl step best
        u ∈ S ∧ ∀ v ∈ L₁ ++ L₂, weightOf ws u * (degIn G S v - 1) ≤
          weightOf ws v * (degIn G S u - 1) by
      obtain ⟨hm, hle⟩ := h [v₀] rest v₀ (by simp [S]) (fun x hx => List.mem_cons_of_mem _ hx)
        (List.mem_cons_self ..) (by simp)
      exact ⟨hm, fun v hv => hle v (by simpa [S] using hv)⟩
    intro L₁ L₂
    induction L₂ generalizing L₁ with
    | nil =>
      intro best _ _ hbm hle
      exact ⟨hbm, by simpa using hle⟩
    | cons a t ih =>
      intro best hL₁ hL₂ hbm hle
      simp only [List.foldl_cons]
      have haS : a ∈ S := hL₂ a (List.mem_cons_self ..)
      have htS : ∀ x ∈ t, x ∈ S := fun x hx => hL₂ x (List.mem_cons_of_mem _ hx)
      have hstep_mem : step best a ∈ S := by
        dsimp only [step]; split_ifs <;> assumption
      have hstep_le : ∀ v ∈ L₁ ++ [a],
          weightOf ws (step best a) * (degIn G S v - 1) ≤
          weightOf ws v * (degIn G S (step best a) - 1) := by
        intro v hv
        rw [List.mem_append, List.mem_singleton] at hv
        by_cases hlt : weightOf ws a * (degIn G S best - 1) <
            weightOf ws best * (degIn G S a - 1)
        · have heq : step best a = a := by simp [step, hlt]
          rw [heq]
          rcases hv with hv₁ | rfl
          · have hbv := hle v hv₁
            have hdb : 1 ≤ degIn G S best - 1 := by have := hdeg best hbm; omega
            have h1 : weightOf ws a * (degIn G S best - 1) * (degIn G S v - 1) ≤
                weightOf ws v * (degIn G S a - 1) * (degIn G S best - 1) := by
              calc weightOf ws a * (degIn G S best - 1) * (degIn G S v - 1)
                  ≤ weightOf ws best * (degIn G S a - 1) * (degIn G S v - 1) :=
                    Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
                _ = (weightOf ws best * (degIn G S v - 1)) * (degIn G S a - 1) := by ring
                _ ≤ (weightOf ws v * (degIn G S best - 1)) * (degIn G S a - 1) :=
                    Nat.mul_le_mul_right _ hbv
                _ = weightOf ws v * (degIn G S a - 1) * (degIn G S best - 1) := by ring
            have h2 : (weightOf ws a * (degIn G S v - 1)) * (degIn G S best - 1) ≤
                (weightOf ws v * (degIn G S a - 1)) * (degIn G S best - 1) := by
              linarith
            exact Nat.le_of_mul_le_mul_right h2 (by omega)
          · exact le_rfl
        · have heq : step best a = best := by simp [step, hlt]
          rw [heq]
          rcases hv with hv₁ | rfl
          · exact hle v hv₁
          · omega
      obtain ⟨hu_m, hu_le⟩ := ih (L₁ ++ [a]) (step best a)
        (fun x hx => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hL₁ x hx
          · exact haS)
        htS hstep_mem hstep_le
      exact ⟨hu_m, fun v hv => hu_le v (by simpa [List.append_assoc] using hv)⟩

/-- Peeling `S` preserves acyclicity after removing ANY vertex set `K`:
`G[S \ K]` is acyclic iff `G[peelCore G S \ K]` is acyclic. -/
private theorem isAcyclic_sdiff_iff_peelCore {G : Cslib.Complexity.Graph} {S K : List ℕ}
    (hS : S.Nodup) :
    (G.toSimpleGraph.induce {v | v ∈ S ∧ v ∉ K}).IsAcyclic ↔
    (G.toSimpleGraph.induce {v | v ∈ peelCore G S ∧ v ∉ K}).IsAcyclic := by
  have hcore_sub : List.Sublist (peelCore G S) S := (peelCore_spec hS).1
  constructor
  · intro hac
    let f : (G.toSimpleGraph.induce {v | v ∈ peelCore G S ∧ v ∉ K}) ↪g
        (G.toSimpleGraph.induce {v | v ∈ S ∧ v ∉ K}) :=
      { toFun := fun x => ⟨x.1, hcore_sub.subset x.2.1, x.2.2⟩
        inj' := fun _ _ h => Subtype.ext (congrArg (fun z : {v // v ∈ S ∧ v ∉ K} => z.1) h)
        map_rel_iff' := Iff.rfl }
    intro x w hw
    exact hac (w.map f.toHom) (hw.map f.injective)
  · intro hac
    suffices h : ∀ k,
        (G.toSimpleGraph.induce {v | v ∈ ((peelStep G)^[k] (S, [])).1 ∧ v ∉ K}).IsAcyclic →
        (G.toSimpleGraph.induce {v | v ∈ S ∧ v ∉ K}).IsAcyclic from h S.length hac
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hac'
      apply ih
      rw [Function.iterate_succ_apply'] at hac'
      set st := (peelStep G)^[k] (S, [])
      change (G.toSimpleGraph.induce {v | v ∈ (peelStep G st).1 ∧ v ∉ K}).IsAcyclic at hac'
      cases hf : st.1.find? (fun v => decide (degIn G st.1 v ≤ 1)) with
      | none =>
        have hpeel : (peelStep G st).1 = st.1 := by simp only [peelStep_eq]; rw [hf]
        rwa [hpeel] at hac'
      | some v =>
        have hpeel : (peelStep G st).1 = st.1.filter (· != v) := by simp only [peelStep_eq]; rw [hf]
        rw [hpeel] at hac'
        have hv_mem : v ∈ st.1 := List.mem_of_find?_eq_some hf
        have hv_deg : degIn G st.1 v ≤ 1 :=
          of_decide_eq_true (List.find?_some (p := fun v => decide (degIn G st.1 v ≤ 1)) hf)
        by_cases hvK : v ∈ K
        · let e : (G.toSimpleGraph.induce {u | u ∈ st.1 ∧ u ∉ K}) ≃g
              G.toSimpleGraph.induce {u | u ∈ st.1.filter (· != v) ∧ u ∉ K} :=
            { toFun := fun x => ⟨x.1, List.mem_filter.2 ⟨x.2.1,
                bne_iff_ne.2 fun h => x.2.2 (h ▸ hvK)⟩, x.2.2⟩
              invFun := fun y => ⟨y.1, (List.mem_filter.1 y.2.1).1, y.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          intro x w hw
          exact hac' (w.map e.toHom) (hw.map e.injective)
        · apply isAcyclic_of_deg_le_one (v := ⟨v, hv_mem, hvK⟩)
          · intro a b ha hb
            have ha' : a.1 ∈ nbrsIn G st.1 v := mem_nbrsIn_iff.2 ⟨a.2.1, ha.symm⟩
            have hb' : b.1 ∈ nbrsIn G st.1 v := mem_nbrsIn_iff.2 ⟨b.2.1, hb.symm⟩
            cases hnbrs : nbrsIn G st.1 v with
            | nil => rw [hnbrs] at ha'; exact (List.not_mem_nil ha').elim
            | cons x t =>
              have ht : t = [] := by
                have hlen : (x :: t).length ≤ 1 := hnbrs ▸ hv_deg
                exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
              subst ht
              rw [hnbrs, List.mem_singleton] at ha' hb'
              exact Subtype.ext (ha'.trans hb'.symm)
          · let e : ((G.toSimpleGraph.induce {u | u ∈ st.1 ∧ u ∉ K}).induce
                {u | u ≠ ⟨v, hv_mem, hvK⟩}) ≃g
                G.toSimpleGraph.induce {u | u ∈ st.1.filter (· != v) ∧ u ∉ K} :=
              { toFun := fun x => ⟨x.1.1, List.mem_filter.2 ⟨x.1.2.1, bne_iff_ne.2 fun h =>
                  x.2 (Subtype.ext h)⟩, x.1.2.2⟩
                invFun := fun y => ⟨⟨y.1, (List.mem_filter.1 y.2.1).1, y.2.2⟩, fun h =>
                  bne_iff_ne.1 (List.mem_filter.1 y.2.1).2 (congrArg Subtype.val h)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            intro x w hw
            exact hac' (w.map e.toHom) (hw.map e.injective)

/-- Invariant of iterating `lrStep G` `k` times from `(V, [(v, 1)], [])`. -/
private theorem lrStep_iter_inv (G : Cslib.Complexity.Graph) :
    ∀ k, let st := (lrStep G)^[k] (G.distinctVertices, G.distinctVertices.map (·, 1), [])
      List.Sublist st.1 G.distinctVertices ∧
      st.2.1.map Prod.fst = st.1 ∧
      st.2.2.Nodup ∧
      (∀ u ∈ st.2.2, u ∈ G.distinctVertices ∧ u ∉ st.1) ∧
      (∀ p ∈ st.2.1, p.2 < 2 ^ (k * G.distinctVertices.length + 1)) ∧
      (∀ K : List ℕ, (∀ u ∈ st.2.2, u ∈ K) →
        ((G.toSimpleGraph.induce {v | v ∈ G.distinctVertices ∧ v ∉ K}).IsAcyclic ↔
         (G.toSimpleGraph.induce {v | v ∈ st.1 ∧ v ∉ K}).IsAcyclic)) ∧
      (st.1.length + k ≤ G.distinctVertices.length ∨ st.1 = []) := by
  intro k
  induction k with
  | zero =>
    refine ⟨List.Sublist.refl _, by simp [Function.comp_def], by simp, by simp, ?_,
      fun K _ => Iff.rfl, Or.inl (by simp)⟩
    intro p hp
    simp only [Function.iterate_zero_apply] at hp
    rw [List.mem_map] at hp
    obtain ⟨v, _, rfl⟩ := hp
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hsub, hkeys, hndW, hW_disj, hw_lt, hac_iff, hprog⟩ := ih
    set st := (lrStep G)^[k] (G.distinctVertices, G.distinctVertices.map (·, 1), [])
    have hrem_nd : st.1.Nodup := hsub.nodup (Graph.nodup_distinctVertices G)
    set rem' := peelCore G st.1
    have hrem'_sub : List.Sublist rem' st.1 := (peelCore_spec hrem_nd).1
    have hrem'_deg : ∀ v ∈ rem', 2 ≤ degIn G rem' v := (peelCore_spec hrem_nd).2
    by_cases hemp : rem'.isEmpty = true
    · have hlr_eq : lrStep G st = ([], [], st.2.2) := by
        unfold lrStep; exact ite_eq_left_iff.2 fun h => (h hemp).elim
      have hnil : rem' = [] := List.isEmpty_iff.1 hemp
      dsimp only
      rw [hlr_eq]
      refine ⟨List.nil_sublist _, rfl, hndW, fun u hu => ⟨(hW_disj u hu).1, by simp⟩,
        by simp, fun K hK => ?_, Or.inr rfl⟩
      rw [hac_iff K hK, isAcyclic_sdiff_iff_peelCore hrem_nd]
      change (G.toSimpleGraph.induce {v | v ∈ rem' ∧ v ∉ K}).IsAcyclic ↔ _
      rw [hnil]
    · have hne : rem' ≠ [] := fun h => hemp (List.isEmpty_iff.2 h)
      obtain ⟨hu_mem, hu_min⟩ := pickMinRatio_spec (G := G) (ws := st.2.1) hne hrem'_deg
      set u := pickMinRatio G rem' st.2.1
      set α := degIn G rem' u - 1
      set β := weightOf st.2.1 u
      set remNext := rem'.filter (· != u)
      set wsNext := remNext.map fun v =>
        (v, α * weightOf st.2.1 v - β * (degIn G rem' v - 1))
      have hlr_eq : lrStep G st = (remNext, wsNext, st.2.2 ++ [u]) := by
        unfold lrStep; exact ite_eq_right_iff.2 fun h => (hemp h).elim
      dsimp only
      rw [hlr_eq]
      have hremNext_sub : List.Sublist remNext rem' := List.filter_sublist
      have hremNext_len : remNext.length < rem'.length := by
        have h1 : (rem'.filter (· != u)).length + (rem'.filter fun x => !(x != u)).length =
            rem'.length := by
          clear * -
          induction rem' with
          | nil => rfl
          | cons a t ih => cases hp : (a != u) <;> simp [hp] <;> omega
        have h2 : 0 < (rem'.filter fun x => !(x != u)).length :=
          List.length_pos_of_mem (a := u) (List.mem_filter.2 ⟨hu_mem, by simp⟩)
        change (rem'.filter (· != u)).length < rem'.length
        omega
      have hu_notW : u ∉ st.2.2 := fun huW => (hW_disj u huW).2 (hrem'_sub.subset hu_mem)
      refine ⟨(hremNext_sub.trans hrem'_sub).trans hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [wsNext, Function.comp_def]
      · simp only [List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
        exact ⟨hndW, fun a ha b hb => by subst hb; exact fun h => hu_notW (h ▸ ha)⟩
      · intro w hw
        rw [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact ⟨(hW_disj w hw).1, fun h =>
            (hW_disj w hw).2 (hrem'_sub.subset (hremNext_sub.subset h))⟩
        · exact ⟨hsub.subset (hrem'_sub.subset hu_mem), fun h =>
            bne_iff_ne.1 (List.mem_filter.1 h).2 rfl⟩
      · intro p hp
        rw [List.mem_map] at hp
        obtain ⟨v, _, rfl⟩ := hp
        have hα_le : α ≤ G.distinctVertices.length := by
          have h1 : degIn G rem' u ≤ rem'.length := List.length_filter_le ..
          have h2 : rem'.length ≤ st.1.length := hrem'_sub.length_le
          have h3 : st.1.length ≤ G.distinctVertices.length := hsub.length_le
          omega
        have hα_lt_pow : α < 2 ^ G.distinctVertices.length :=
          lt_of_le_of_lt hα_le Nat.lt_two_pow_self
        have hwv_lt : weightOf st.2.1 v < 2 ^ (k * G.distinctVertices.length + 1) :=
          weightOf_lt_of_forall (Nat.two_pow_pos _) hw_lt v
        calc α * weightOf st.2.1 v - β * (degIn G rem' v - 1)
            ≤ α * weightOf st.2.1 v := Nat.sub_le ..
          _ < 2 ^ G.distinctVertices.length * 2 ^ (k * G.distinctVertices.length + 1) := by
              by_cases hα0 : α = 0
              · rw [hα0, zero_mul]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
              · exact Nat.mul_lt_mul_of_lt_of_lt hα_lt_pow hwv_lt
          _ = 2 ^ ((k + 1) * G.distinctVertices.length + 1) := by
              rw [← Nat.pow_add]; congr 1; ring
      · intro K hK
        have hK_prev : ∀ w ∈ st.2.2, w ∈ K := fun w hw => hK w (List.mem_append_left _ hw)
        have huK : u ∈ K := hK u (List.mem_append_right _ (List.mem_singleton_self u))
        rw [hac_iff K hK_prev, isAcyclic_sdiff_iff_peelCore hrem_nd]
        let e : (G.toSimpleGraph.induce {v | v ∈ rem' ∧ v ∉ K}) ≃g
            (G.toSimpleGraph.induce {v | v ∈ remNext ∧ v ∉ K}) :=
          { toFun := fun x => ⟨x.1, List.mem_filter.2 ⟨x.2.1,
              bne_iff_ne.2 fun h => x.2.2 (h ▸ huK)⟩, x.2.2⟩
            invFun := fun y => ⟨y.1, (List.mem_filter.1 y.2.1).1, y.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact ⟨fun h x w hw => h (w.map e.symm.toHom) (hw.map e.symm.injective),
          fun h x w hw => h (w.map e.toHom) (hw.map e.injective)⟩
      · rcases hprog with hlen | hnil
        · left; dsimp only; have := hrem'_sub.length_le; omega
        · exfalso
          have : rem'.length ≤ st.1.length := hrem'_sub.length_le
          rw [hnil, List.length_nil] at this
          exact hne (List.eq_nil_of_length_eq_zero (by omega))


/-- Prefix tracking for `lrStep`: `(lrStep G)^[k] init`'s third component is a prefix of
`approxFVSRaw G`, and all elements added after step `k` lie inside `((lrStep G)^[k] init).1`. -/
private theorem lrStep_prefix_spec (G : Cslib.Complexity.Graph) :
    let init := (G.distinctVertices, G.distinctVertices.map (·, 1), [])
    ∀ k₁ k₂, k₁ ≤ k₂ →
      ∃ suff : List ℕ,
        ((lrStep G)^[k₂] init).2.2 = ((lrStep G)^[k₁] init).2.2 ++ suff ∧
        ∀ u ∈ suff, u ∈ ((lrStep G)^[k₁] init).1 := by
  intro init k₁ k₂ hle
  induction k₂, hle using Nat.le_induction with
  | base => exact ⟨[], by simp, by simp⟩
  | succ k hle ih =>
    obtain ⟨suff, heq, hsub⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := (lrStep G)^[k] init
    have hinv_k := lrStep_iter_inv G k
    have hrem_nd : st.1.Nodup := hinv_k.1.nodup (Graph.nodup_distinctVertices G)
    set rem' := peelCore G st.1
    have hrem'_sub : List.Sublist rem' st.1 := (peelCore_spec hrem_nd).1
    have hrem'_deg : ∀ v ∈ rem', 2 ≤ degIn G rem' v := (peelCore_spec hrem_nd).2
    -- Also show `st.1 ⊆ ((lrStep G)^[k₁] init).1` by monotonicity of `lrStep`
    have hmono : ∀ a b, a ≤ b → List.Sublist ((lrStep G)^[b] init).1 ((lrStep G)^[a] init).1 := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact List.Sublist.refl _
      | succ m hm ihm =>
        rw [Function.iterate_succ_apply']
        set stm := (lrStep G)^[m] init
        have hndm : stm.1.Nodup := (lrStep_iter_inv G m).1.nodup (Graph.nodup_distinctVertices G)
        dsimp only [lrStep]
        split_ifs
        · exact List.nil_sublist _
        · exact (List.filter_sublist.trans (peelCore_spec hndm).1).trans ihm
    dsimp only [lrStep]
    split_ifs with hemp
    · exact ⟨suff, heq, hsub⟩
    · have hne : rem' ≠ [] := fun h => hemp (List.isEmpty_iff.2 h)
      have hu_mem : pickMinRatio G rem' st.2.1 ∈ rem' :=
        (pickMinRatio_spec (G := G) (ws := st.2.1) hne hrem'_deg).1
      refine ⟨suff ++ [pickMinRatio G rem' st.2.1], by rw [heq, List.append_assoc], fun u hu => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hsub u hu
      · exact (hmono k₁ k hle).subset (hrem'_sub.subset hu_mem)

/-- Reverse-delete invariant: `W = reverseDeleteFVS G rawW` is a sublist of `rawW`, is an FVS of
`G`, and for every `i < rawW.length` with `rawW[i] ∈ W`, deleting `rawW.take i ∪ (W \ {rawW[i]})`
from `G` leaves a cycle. -/
private theorem reverseDeleteFVS_spec (G : Cslib.Complexity.Graph) (rawW : List ℕ)
    (hnd : rawW.Nodup)
    (hfvs : (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices ∧ v ∉ rawW}).IsAcyclic) :
    let W := reverseDeleteFVS G rawW
    List.Sublist W rawW ∧
    (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices ∧ v ∉ W}).IsAcyclic ∧
    (∀ (i : ℕ) (hi : i < rawW.length), rawW[i] ∈ W →
      ¬ (G.toSimpleGraph.induce
          {v | v ∈ G.distinctVertices ∧
            v ∉ rawW.take i ++ W.filter (· != rawW[i])}).IsAcyclic) := by
  set V := G.distinctVertices
  have hV_nd : V.Nodup := Graph.nodup_distinctVertices G
  set rdStep : List ℕ → ℕ → List ℕ := fun cur u =>
    let cand := cur.filter (· != u)
    let rem := V.filter fun v => !cand.any (· == v)
    if isAcyclicB G rem then cand else cur
  -- Helper: `isAcyclicB G (V.filter fun v => !K.any (· == v)) = true` iff `G[V \ K]` acyclic
  have hac_filt : ∀ K : List ℕ,
      isAcyclicB G (V.filter fun v => !K.any (· == v)) = true ↔
      (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ K}).IsAcyclic := by
    intro K
    rw [isAcyclicB_eq_true_iff (hV_nd.filter _)]
    have heq_set : {v | v ∈ V.filter fun v => !K.any (· == v)} = {v | v ∈ V ∧ v ∉ K} := by
      ext v
      simp only [Set.mem_ofPred_eq, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨hv, hfalse⟩
        exact ⟨hv, fun hvK => by
          have : (K.any fun x => x == v) = true := List.any_eq_true.2 ⟨v, hvK, beq_self_eq_true v⟩
          rw [this] at hfalse; cases hfalse⟩
      · rintro ⟨hv, hvK⟩
        refine ⟨hv, ?_⟩
        cases h : K.any (· == v)
        · rfl
        · obtain ⟨w, hwK, hwv⟩ := List.any_eq_true.1 h
          exact (hvK ((beq_iff_eq.1 hwv) ▸ hwK)).elim
    rw [heq_set]
  -- Track the invariant along `L₁ ++ L₂ = rawW.reverse`
  have hfold : ∀ (L₁ L₂ cur : List ℕ),
      L₁ ++ L₂ = rawW.reverse →
      List.Sublist cur rawW →
      (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ cur}).IsAcyclic →
      (∀ u ∈ L₂, u ∈ cur) →
      (∀ (i : ℕ) (hi : i < rawW.length), rawW[i] ∈ L₁ → rawW[i] ∈ cur →
        ¬ (G.toSimpleGraph.induce
            {v | v ∈ V ∧ v ∉ rawW.take i ++ cur.filter (· != rawW[i])}).IsAcyclic) →
      let res := L₂.foldl rdStep cur
      List.Sublist res cur ∧
      (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ res}).IsAcyclic ∧
      (∀ (i : ℕ) (hi : i < rawW.length), rawW[i] ∈ L₁ ++ L₂ → rawW[i] ∈ res →
        ¬ (G.toSimpleGraph.induce
            {v | v ∈ V ∧ v ∉ rawW.take i ++ res.filter (· != rawW[i])}).IsAcyclic) := by
    intro L₁ L₂
    induction L₂ generalizing L₁ with
    | nil =>
      intro cur _ _ hac _ hcrit
      exact ⟨List.Sublist.refl _, hac, fun i hi hm1 hm2 => hcrit i hi (by simpa using hm1) hm2⟩
    | cons a t ih =>
      intro cur hsplit hsub hac hL₂ hcrit
      simp only [List.foldl_cons]
      have hstep_sub : List.Sublist (rdStep cur a) cur := by
        dsimp only [rdStep]; split_ifs
        · exact List.filter_sublist
        · exact List.Sublist.refl _
      have hstep_ac : (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ rdStep cur a}).IsAcyclic := by
        by_cases hcond : isAcyclicB G (V.filter fun v => !(cur.filter (· != a)).any (· == v)) = true
        · have heq : rdStep cur a = cur.filter (· != a) := by
            dsimp only [rdStep]; exact ite_eq_left_iff.2 fun h => (h hcond).elim
          rw [heq]
          exact (hac_filt _).1 hcond
        · have heq : rdStep cur a = cur := by
            dsimp only [rdStep]; exact ite_eq_right_iff.2 fun h => (hcond h).elim
          rw [heq]; exact hac
      have ht_in : ∀ u ∈ t, u ∈ rdStep cur a := by
        intro u hu
        have hu_cur : u ∈ cur := hL₂ u (List.mem_cons_of_mem _ hu)
        have hua : u ≠ a := by
          have hnd_rev : (L₁ ++ a :: t).Nodup := hsplit ▸ List.nodup_reverse.2 hnd
          have hat := (List.nodup_append.1 hnd_rev).2.1
          exact fun heq => (List.nodup_cons.1 hat).1 (heq ▸ hu)
        dsimp only [rdStep]
        split_ifs
        · exact List.mem_filter.2 ⟨hu_cur, bne_iff_ne.2 hua⟩
        · exact hu_cur
      have hstep_crit : ∀ (i : ℕ) (hi : i < rawW.length),
          rawW[i] ∈ L₁ ++ [a] → rawW[i] ∈ rdStep cur a →
          ¬ (G.toSimpleGraph.induce
              {v | v ∈ V ∧ v ∉ rawW.take i ++ (rdStep cur a).filter (· != rawW[i])}).IsAcyclic := by
        intro i hi hmem hi_step
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | heq_a
        · intro hac_new
          apply hcrit i hi h1 (hstep_sub.subset hi_step)
          let f : (G.toSimpleGraph.induce
              {v | v ∈ V ∧ v ∉ rawW.take i ++ cur.filter (· != rawW[i])}) ↪g
              (G.toSimpleGraph.induce
                {v | v ∈ V ∧ v ∉ rawW.take i ++ (rdStep cur a).filter (· != rawW[i])}) :=
            { toFun := fun x => ⟨x.1, x.2.1, fun hm => x.2.2 (by
                rw [List.mem_append] at hm ⊢
                rcases hm with hm | hm
                · exact Or.inl hm
                · rw [List.mem_filter] at hm
                  exact Or.inr (List.mem_filter.2 ⟨hstep_sub.subset hm.1, hm.2⟩))⟩
              inj' := fun _ _ h => Subtype.ext (congrArg
                (fun z : {v // v ∈ V ∧ v ∉ rawW.take i ++ (rdStep cur a).filter (· != rawW[i])} =>
                  z.1) h)
              map_rel_iff' := Iff.rfl }
          intro x w hw
          exact hac_new (w.map f.toHom) (hw.map f.injective)
        · have hcond_false :
              ¬ isAcyclicB G (V.filter fun v => !(cur.filter (· != a)).any (· == v)) = true := by
            intro hcond
            have heq : rdStep cur a = cur.filter (· != a) := by
              dsimp only [rdStep]; exact ite_eq_left_iff.2 fun h => (h hcond).elim
            rw [heq, heq_a, List.mem_filter, bne_iff_ne] at hi_step
            exact hi_step.2 rfl
          have heq_step : rdStep cur a = cur := by
            dsimp only [rdStep]; exact ite_eq_right_iff.2 fun h => (hcond_false h).elim
          rw [heq_step]
          have hcyc_cur :
              ¬ (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ cur.filter (· != a)}).IsAcyclic :=
            fun h => hcond_false ((hac_filt _).2 h)
          have htake_sub : ∀ x ∈ rawW.take i, x ∈ cur.filter (· != a) := by
            intro x hx
            obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hx
            rw [List.length_take] at hj_len
            have hji : j < i := by omega
            have hj_rw : j < rawW.length := by omega
            have hx_eq : rawW[j] = x := by simpa [List.getElem_take] using hj_eq
            have hxa : x ≠ a := by
              rw [← hx_eq, ← heq_a]
              intro heq_ij
              have := (List.nodup_iff_injective_getElem.1 hnd)
                (a₁ := ⟨j, hj_rw⟩) (a₂ := ⟨i, hi⟩) heq_ij
              have : j = i := congrArg Fin.val this
              omega
            have hidx_a : rawW.length - 1 - i = L₁.length := by
              have hlen_tot : L₁.length + (t.length + 1) = rawW.length := by
                have := congrArg List.length hsplit
                simp at this; omega
              have hget1 : rawW.reverse[L₁.length]'(by rw [List.length_reverse]; omega) = a := by
                have h1 : (L₁ ++ a :: t)[L₁.length]'(by simp) = a := by
                  rw [List.getElem_append_right (le_refl _)]; simp
                simpa [hsplit] using h1
              have hget2 :
                  rawW.reverse[rawW.length - 1 - i]'(by rw [List.length_reverse]; omega) = a := by
                rw [List.getElem_reverse]
                have : rawW.length - 1 - (rawW.length - 1 - i) = i := by omega
                simpa [this] using heq_a
              have hinj := List.nodup_iff_injective_getElem.1 (List.nodup_reverse.2 hnd)
              have hfin := hinj (a₁ := ⟨rawW.length - 1 - i, by simp; omega⟩)
                (a₂ := ⟨L₁.length, by simp; omega⟩) (by simp [hget1, hget2])
              exact congrArg Fin.val hfin
            have hx_in_t : x ∈ t := by
              have hpos : L₁.length + 1 ≤ rawW.length - 1 - j := by omega
              have hlt : rawW.length - 1 - j < (L₁ ++ a :: t).length := by
                rw [hsplit, List.length_reverse]; omega
              have hlt' : rawW.length - 1 - j < L₁.length + (t.length + 1) := by
                simpa [List.length_append] using hlt
              have hget : (L₁ ++ a :: t)[rawW.length - 1 - j]'hlt = x := by
                have hget' :
                    rawW.reverse[rawW.length - 1 - j]'(by rw [List.length_reverse]; omega) = x := by
                  rw [List.getElem_reverse]
                  have : rawW.length - 1 - (rawW.length - 1 - j) = j := by omega
                  simpa [this] using hx_eq
                simpa [hsplit] using hget'
              rw [List.getElem_append_right (by omega)] at hget
              set d := rawW.length - 1 - j - L₁.length - 1
              have hidx_t : rawW.length - 1 - j - L₁.length = d + 1 := by omega
              have hk : d < t.length := by omega
              have hget_t : t[d]'hk = x := by
                have h1 : (a :: t)[d + 1]'(by simp; omega) = t[d]'hk := rfl
                rw [← h1]
                convert hget using 2
                exact hidx_t.symm
              exact hget_t ▸ List.getElem_mem hk
            exact List.mem_filter.2 ⟨hL₂ x (List.mem_cons_of_mem _ hx_in_t), bne_iff_ne.2 hxa⟩
          intro hac_new
          apply hcyc_cur
          let f : (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ cur.filter (· != a)}) ↪g
              (G.toSimpleGraph.induce
                {v | v ∈ V ∧ v ∉ rawW.take i ++ cur.filter (· != rawW[i])}) :=
            { toFun := fun x => ⟨x.1, x.2.1, fun hm => x.2.2 (by
                rw [List.mem_append] at hm
                rcases hm with hm | hm
                · exact htake_sub x.1 hm
                · exact heq_a ▸ hm)⟩
              inj' := fun _ _ h => Subtype.ext (congrArg
                (fun z : {v // v ∈ V ∧ v ∉ rawW.take i ++ cur.filter (· != rawW[i])} => z.1) h)
              map_rel_iff' := Iff.rfl }
          intro x w hw
          exact hac_new (w.map f.toHom) (hw.map f.injective)
      obtain ⟨hr1, hr2, hr3⟩ := ih (L₁ ++ [a]) (rdStep cur a)
        (by simpa [List.append_assoc] using hsplit) (hstep_sub.trans hsub) hstep_ac ht_in hstep_crit
      exact ⟨hr1.trans hstep_sub, hr2, fun i hi hm1 hm2 =>
        hr3 i hi (by simpa [List.append_assoc] using hm1) hm2⟩
  obtain ⟨hW_sub, hW_ac, hW_crit⟩ := hfold [] rawW.reverse rawW (by simp) (List.Sublist.refl _)
    hfvs (fun u hu => List.mem_reverse.1 hu) (by simp)
  exact ⟨hW_sub, hW_ac, fun i hi hmem =>
    hW_crit i hi (by simp [List.getElem_mem hi]) hmem⟩

/-- Local Ratio 3-approximation guarantee for `approxFVS G`. -/
theorem approxFVS_spec (G : Cslib.Complexity.Graph) :
    let W := approxFVS G
    W.Nodup ∧
    (∀ w ∈ W, w ∈ G.vertices) ∧
    (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices ∧ v ∉ W}).IsAcyclic ∧
    W.length ≤ 3 * graphFeedbackVertexNum G := by
  classical
  set V := G.distinctVertices
  set n := V.length
  let init := (V, V.map (·, 1), ([] : List ℕ))
  let state : ℕ → List ℕ × List (ℕ × ℕ) × List ℕ := fun k => (lrStep G)^[k] init
  set rawW := (state n).2.2
  have hinv_n := lrStep_iter_inv G n
  have hrem_n : (state n).1 = [] := by
    rcases hinv_n.2.2.2.2.2.2 with hlen | hnil
    · change (state n).1.length + n ≤ n at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    · exact hnil
  have hrawW_fvs : (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ rawW}).IsAcyclic := by
    rw [hinv_n.2.2.2.2.2.1 rawW (fun _ h => h), hrem_n]
    intro x; exact (List.not_mem_nil x.2.1).elim
  have hrawW_nd : rawW.Nodup := hinv_n.2.2.1
  obtain ⟨hW_sub, hW_ac, hW_crit⟩ := reverseDeleteFVS_spec G rawW hrawW_nd hrawW_fvs
  set W := approxFVS G
  have hW_nd : W.Nodup := hW_sub.nodup hrawW_nd
  have hW_verts : ∀ w ∈ W, w ∈ G.vertices := fun w hw =>
    Graph.mem_distinctVertices.1 (hinv_n.2.2.2.1 w (hW_sub.subset hw)).1
  -- Extract an optimal FVS `Fstar : Finset ℕ` of `G.induced` with `Fstar.card ≤ opt`
  obtain ⟨Wstar, hWstar_card, hWstar_fvs⟩ :=
    SimpleGraph.feedbackVertexNum_exists (G := G.induced)
  have hWstar_fin : Wstar.Finite := Set.toFinite Wstar
  let Fstar : Finset ℕ := (hWstar_fin.toFinset).image Subtype.val
  have hFstar_card : Fstar.card ≤ graphFeedbackVertexNum G := by
    have h1 : Fstar.card ≤ hWstar_fin.toFinset.card := Finset.card_image_le
    have h2 : (hWstar_fin.toFinset.card : ENat) = G.induced.feedbackVertexNum := by
      rw [← hWstar_card, ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    have h3 : hWstar_fin.toFinset.card = graphFeedbackVertexNum G := by
      simp only [graphFeedbackVertexNum_eq]
      rw [← h2, ENat.toNat_natCast]
    omega
  have hFstar_ac : (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ Fstar}).IsAcyclic := by
    have hW_ac' := SimpleGraph.isFeedbackVertexSet_iff.1 hWstar_fvs
    let f : (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ Fstar}) ↪g
        G.induced.induce Wstarᶜ :=
      { toFun := fun x => ⟨⟨x.1, Graph.mem_distinctVertices.1 x.2.1⟩, fun hxW =>
          x.2.2 (Finset.mem_image.2 ⟨⟨x.1, Graph.mem_distinctVertices.1 x.2.1⟩,
            hWstar_fin.mem_toFinset.2 hxW, rfl⟩)⟩
        inj' := fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h)
        map_rel_iff' := Iff.rfl }
    intro x w hw
    exact hW_ac' (w.map f.toHom) (hw.map f.injective)
  have hlr : ∀ m, m ≤ n →
      let k := n - m
      let rem := (state k).1
      let ws := (state k).2.1
      ∑ v ∈ rem.toFinset.filter (· ∈ W), weightOf ws v ≤
        3 * ∑ v ∈ rem.toFinset.filter (· ∈ Fstar), weightOf ws v := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hrem_n, List.toFinset_nil, Finset.filter_empty, Finset.sum_empty,
        mul_zero, le_refl]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      set k := n - (m + 1)
      have hk1 : n - m = k + 1 := by omega
      rw [hk1] at hih
      have hinv_k := lrStep_iter_inv G k
      set st := state k
      have hrem_nd : st.1.Nodup := hinv_k.1.nodup (Graph.nodup_distinctVertices G)
      set rem' := peelCore G st.1
      have hrem'_sub : List.Sublist rem' st.1 := (peelCore_spec hrem_nd).1
      have hrem'_nd : rem'.Nodup := hrem'_sub.nodup hrem_nd
      have hrem'_deg : ∀ v ∈ rem', 2 ≤ degIn G rem' v := (peelCore_spec hrem_nd).2
      have hW_in_rem' : ∀ w ∈ st.1, w ∈ W → w ∈ rem' := by
        intro w hw_st hwW
        have hstep1 : state (k + 1) = lrStep G st := Function.iterate_succ_apply' (lrStep G) k init
        obtain ⟨suff, hsuff_eq, hsuff_in⟩ := lrStep_prefix_spec G (k + 1) n (by omega)
        have hw_raw : w ∈ rawW := hW_sub.subset hwW
        change w ∈ (state n).2.2 at hw_raw
        rw [hsuff_eq, List.mem_append] at hw_raw
        change w ∈ (state (k + 1)).2.2 ∨ w ∈ suff at hw_raw
        change ∀ u ∈ suff, u ∈ (state (k + 1)).1 at hsuff_in
        rw [hstep1] at hw_raw hsuff_in
        dsimp only [lrStep] at hw_raw hsuff_in
        split_ifs at hw_raw hsuff_in with hemp
        · rcases hw_raw with hw_prev | hw_s
          · exact ((hinv_k.2.2.2.1 w hw_prev).2 hw_st).elim
          · exact (List.not_mem_nil (hsuff_in w hw_s)).elim
        · simp only [List.mem_append, List.mem_singleton] at hw_raw
          have hne : rem' ≠ [] := fun h => hemp (List.isEmpty_iff.2 h)
          rcases hw_raw with (hw_prev | rfl) | hw_s
          · exact ((hinv_k.2.2.2.1 w hw_prev).2 hw_st).elim
          · exact (pickMinRatio_spec (G := G) (ws := st.2.1) hne hrem'_deg).1
          · exact (List.mem_filter.1 (hsuff_in w hw_s)).1
      by_cases hemp : rem'.isEmpty = true
      · have hnil : rem' = [] := List.isEmpty_iff.1 hemp
        have hempty : st.1.toFinset.filter (· ∈ W) = ∅ := by
          ext w
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false]
          intro ⟨hw1, hw2⟩
          have := hW_in_rem' w hw1 hw2
          rw [hnil] at this; exact List.not_mem_nil this
        change ∑ v ∈ st.1.toFinset.filter (· ∈ W), weightOf st.2.1 v ≤ _
        rw [hempty, Finset.sum_empty]
        exact Nat.zero_le _
      · have hne : rem' ≠ [] := fun h => hemp (List.isEmpty_iff.2 h)
        obtain ⟨hu_mem, hu_min⟩ := pickMinRatio_spec (G := G) (ws := st.2.1) hne hrem'_deg
        set u := pickMinRatio G rem' st.2.1
        set α := degIn G rem' u - 1
        set β := weightOf st.2.1 u
        have hα_pos : 0 < α := by have := hrem'_deg u hu_mem; omega
        set remNext := rem'.filter (· != u)
        set wsNext := remNext.map fun v =>
          (v, α * weightOf st.2.1 v - β * (degIn G rem' v - 1))
        have hst1 : state (k + 1) = (remNext, wsNext, st.2.2 ++ [u]) := by
          change (lrStep G)^[k + 1] init = _
          rw [Function.iterate_succ_apply']
          change lrStep G st = _
          dsimp only [lrStep]
          exact ite_eq_right_iff.2 fun h => (hemp h).elim
        dsimp only at hih
        rw [hst1] at hih
        dsimp only at hih
        -- Build `H := G[rem']` and apply `sum_deg_sub_one_le_three_mul_opt`
        let : Fintype {v // v ∈ rem'} :=
          Fintype.ofEquiv rem'.toFinset (Equiv.subtypeEquivRight fun _ => List.mem_toFinset)
        let H := G.toSimpleGraph.induce {v | v ∈ rem'}
        let F_H : Finset {v // v ∈ rem'} := Finset.univ.filter fun x => x.1 ∈ W
        let Fstar_H : Finset {v // v ∈ rem'} := Finset.univ.filter fun x => x.1 ∈ Fstar
        have hH_deg : ∀ x : {v // v ∈ rem'}, H.degree x = degIn G rem' x.1 := fun x =>
          (degIn_eq_card_neighborFinset hrem'_nd x.2).symm
        have hH_min2 : ∀ x : {v // v ∈ rem'}, 2 ≤ H.degree x := fun x => by
          rw [hH_deg x]; exact hrem'_deg x.1 x.2
        have hFH_fvs : (H.induce {x | x ∉ F_H}).IsAcyclic := by
          let f : (H.induce {x | x ∉ F_H}) ↪g
              (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ W}) :=
            { toFun := fun z => ⟨z.1.1, hinv_k.1.subset (hrem'_sub.subset z.1.2),
                fun hw => z.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)⟩
              inj' := fun _ _ h => Subtype.ext (Subtype.ext
                (congrArg (fun a : {v // v ∈ V ∧ v ∉ W} => a.1) h))
              map_rel_iff' := Iff.rfl }
          intro x w hw
          exact hW_ac (w.map f.toHom) (hw.map f.injective)
        have hFstarH_fvs : (H.induce {x | x ∉ Fstar_H}).IsAcyclic := by
          let f : (H.induce {x | x ∉ Fstar_H}) ↪g
              (G.toSimpleGraph.induce {v | v ∈ V ∧ v ∉ Fstar}) :=
            { toFun := fun z => ⟨z.1.1, hinv_k.1.subset (hrem'_sub.subset z.1.2),
                fun hw => z.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)⟩
              inj' := fun _ _ h => Subtype.ext (Subtype.ext
                (congrArg (fun a : {v // v ∈ V ∧ v ∉ Fstar} => a.1) h))
              map_rel_iff' := Iff.rfl }
          intro x w hw
          exact hFstar_ac (w.map f.toHom) (hw.map f.injective)
        have hFH_min : ∀ x ∈ F_H, ¬ (H.induce {y | y ∉ F_H.erase x}).IsAcyclic := by
          intro x hx hac_x
          have hxW : x.1 ∈ W := (Finset.mem_filter.1 hx).2
          have hx_raw : x.1 ∈ rawW := hW_sub.subset hxW
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hx_raw
          obtain ⟨suff, hsuff_eq, _⟩ := lrStep_prefix_spec G k n (by omega)
          have hget_eq : ∀ (L₁ L₂ : List ℕ) (h : L₁ = L₂) (idx : ℕ) (h₁ : idx < L₁.length),
              L₁[idx]'h₁ = L₂[idx]'(h ▸ h₁) := by rintro _ _ rfl _ _; rfl
          -- `x.1 ∈ rem' ⊆ st.1`, so `x.1 ∉ st.2.2`, hence `st.2.2 ⊆ rawW.take i`
          have hx_not_prev : x.1 ∉ st.2.2 := fun hp =>
            (hinv_k.2.2.2.1 x.1 hp).2 (hrem'_sub.subset x.2)
          have hprev_sub_take : ∀ z ∈ st.2.2, z ∈ rawW.take i := by
            intro z hz
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hz
            have hlt : j < i := by
              by_contra hge
              have hle : i ≤ j := by omega
              have hi_len : i < st.2.2.length := by omega
              have : rawW[i] = st.2.2[i] := by
                change (state n).2.2[i] = _
                rw [hget_eq _ _ hsuff_eq i hi, List.getElem_append_left hi_len]
              exact hx_not_prev (hi_eq ▸ this ▸ List.getElem_mem hi_len)
            have hj_rw : j < rawW.length := by omega
            have hj_get : (rawW.take i)[j]'(by rw [List.length_take]; omega) = z := by
              rw [List.getElem_take]
              change (state n).2.2[j] = z
              rw [hget_eq _ _ hsuff_eq j hj_rw, List.getElem_append_left hj, hj_eq]
            exact hj_get ▸ List.getElem_mem (by rw [List.length_take]; omega)
          apply hW_crit i hi (hi_eq.symm ▸ hxW)
          set K := rawW.take i ++ W.filter (· != rawW[i])
          change (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices ∧ v ∉ K}).IsAcyclic
          rw [hinv_k.2.2.2.2.2.1 K (fun z hz => List.mem_append_left _ (hprev_sub_take z hz)),
            isAcyclic_sdiff_iff_peelCore hrem_nd]
          -- `G[rem' \ K]` embeds into `H[V(H) \ (F_H.erase x)]` because `W \ {x.1} ⊆ K`!
          let f : (G.toSimpleGraph.induce {v | v ∈ rem' ∧ v ∉ K}) ↪g
              (H.induce {y | y ∉ F_H.erase x}) :=
            { toFun := fun z => ⟨⟨z.1, z.2.1⟩, fun hmem => by
                rw [Finset.mem_erase] at hmem
                have hzW : z.1 ∈ W := (Finset.mem_filter.1 hmem.2).2
                have hzne : z.1 ≠ x.1 := fun h => hmem.1 (Subtype.ext h)
                exact z.2.2 (List.mem_append_right _ (List.mem_filter.2
                  ⟨hzW, bne_iff_ne.2 (hi_eq ▸ hzne)⟩))⟩
              inj' := fun _ _ h => Subtype.ext (congrArg (fun a => a.1.1) h)
              map_rel_iff' := Iff.rfl }
          intro a w hw
          exact hac_x (w.map f.toHom) (hw.map f.injective)
        -- Apply the 3-approximation graph inequality on `H = G[rem']`!
        have h3_raw := sum_deg_sub_one_le_three_mul_opt H hH_min2 F_H Fstar_H hFH_fvs hFH_min
          hFstarH_fvs
        -- Convert sums over `F_H` / `Fstar_H` to sums over `rem'.toFinset.filter ...`
        have hsum_deg_W : ∑ x ∈ F_H, (H.degree x - 1) =
            ∑ v ∈ rem'.toFinset.filter (· ∈ W), (degIn G rem' v - 1) := by
          refine Finset.sum_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_filter.2 ⟨List.mem_toFinset.2 x.2, (Finset.mem_filter.1 hx).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => ⟨⟨v, List.mem_toFinset.1 (Finset.mem_filter.1 hv).1⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩, rfl⟩)
            (fun x _ => by rw [hH_deg x])
        have hsum_deg_Fstar : ∑ x ∈ Fstar_H, (H.degree x - 1) =
            ∑ v ∈ rem'.toFinset.filter (· ∈ Fstar), (degIn G rem' v - 1) := by
          refine Finset.sum_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_filter.2 ⟨List.mem_toFinset.2 x.2, (Finset.mem_filter.1 hx).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => ⟨⟨v, List.mem_toFinset.1 (Finset.mem_filter.1 hv).1⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩, rfl⟩)
            (fun x _ => by rw [hH_deg x])
        have h3 : ∑ v ∈ rem'.toFinset.filter (· ∈ W), (degIn G rem' v - 1) ≤
            3 * ∑ v ∈ rem'.toFinset.filter (· ∈ Fstar), (degIn G rem' v - 1) := by
          rw [← hsum_deg_W, ← hsum_deg_Fstar]
          convert h3_raw
        -- Decompose `α * w(v) = w'(v) + β * (d(v) - 1)` for every `v ∈ rem'`
        have hdecomp : ∀ v ∈ rem',
            α * weightOf st.2.1 v =
              (if v = u then 0 else weightOf wsNext v) + β * (degIn G rem' v - 1) := by
          intro v hv
          by_cases hvu : v = u
          · subst hvu
            simp only [↓reduceIte, zero_add, α, β]
            ring
          · simp only [hvu, ↓reduceIte]
            have hv_next : v ∈ remNext := List.mem_filter.2 ⟨hv, bne_iff_ne.2 hvu⟩
            rw [weightOf_map_eq hv_next]
            have hle_sub : β * (degIn G rem' v - 1) ≤ α * weightOf st.2.1 v := by
              have := hu_min v hv
              dsimp only [α, β]
              linarith
            exact (Nat.sub_add_cancel hle_sub).symm
        -- Relate `rem'.toFinset.filter P` to `remNext.toFinset.filter P`
        have hsum_next : ∀ (P : ℕ → Prop) [DecidablePred P],
            ∑ v ∈ rem'.toFinset.filter P, (if v = u then 0 else weightOf wsNext v) =
              ∑ v ∈ remNext.toFinset.filter P, weightOf wsNext v := by
          intro P _
          have hsub_eq : (rem'.toFinset.filter P).erase u = remNext.toFinset.filter P := by
            ext v
            simp only [Finset.mem_erase, Finset.mem_filter, List.mem_toFinset, remNext,
              List.mem_filter, bne_iff_ne]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
          rw [← hsub_eq]
          by_cases huP : u ∈ rem'.toFinset.filter P
          · rw [← Finset.add_sum_erase _ _ huP]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun v hv => ?_
            simp [(Finset.mem_erase.1 hv).1]
          · rw [Finset.erase_eq_of_notMem huP]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne' : v ≠ u := fun h => huP (h ▸ hv)
            simp [hne']
        -- Also `st.1.toFinset.filter (· ∈ W) = rem'.toFinset.filter (· ∈ W)`
        have hW_set_eq : st.1.toFinset.filter (· ∈ W) = rem'.toFinset.filter (· ∈ W) := by
          ext v
          simp only [Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun ⟨h1, h2⟩ => ⟨hW_in_rem' v h1 h2, h2⟩,
            fun ⟨h1, h2⟩ => ⟨hrem'_sub.subset h1, h2⟩⟩
        have hFstar_sub : rem'.toFinset.filter (· ∈ Fstar) ⊆ st.1.toFinset.filter (· ∈ Fstar) :=
          fun v hv => Finset.mem_filter.2 ⟨List.mem_toFinset.2
            (hrem'_sub.subset (List.mem_toFinset.1 (Finset.mem_filter.1 hv).1)),
            (Finset.mem_filter.1 hv).2⟩
        -- Main Local Ratio inequality multiplied by `α > 0`
        have hmain : α * ∑ v ∈ st.1.toFinset.filter (· ∈ W), weightOf st.2.1 v ≤
            α * (3 * ∑ v ∈ st.1.toFinset.filter (· ∈ Fstar), weightOf st.2.1 v) := by
          rw [hW_set_eq, Finset.mul_sum]
          calc ∑ v ∈ rem'.toFinset.filter (· ∈ W), α * weightOf st.2.1 v
              = ∑ v ∈ rem'.toFinset.filter (· ∈ W),
                  ((if v = u then 0 else weightOf wsNext v) + β * (degIn G rem' v - 1)) :=
                Finset.sum_congr rfl fun v hv =>
                  hdecomp v (List.mem_toFinset.1 (Finset.mem_filter.1 hv).1)
            _ = (∑ v ∈ rem'.toFinset.filter (· ∈ W), (if v = u then 0 else weightOf wsNext v)) +
                  β * ∑ v ∈ rem'.toFinset.filter (· ∈ W), (degIn G rem' v - 1) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ = (∑ v ∈ remNext.toFinset.filter (· ∈ W), weightOf wsNext v) +
                  β * ∑ v ∈ rem'.toFinset.filter (· ∈ W), (degIn G rem' v - 1) := by
                rw [hsum_next (· ∈ W)]
            _ ≤ (3 * ∑ v ∈ remNext.toFinset.filter (· ∈ Fstar), weightOf wsNext v) +
                  β * (3 * ∑ v ∈ rem'.toFinset.filter (· ∈ Fstar), (degIn G rem' v - 1)) :=
                Nat.add_le_add hih (Nat.mul_le_mul_left β h3)
            _ = 3 * ((∑ v ∈ rem'.toFinset.filter (· ∈ Fstar),
                    (if v = u then 0 else weightOf wsNext v)) +
                  β * ∑ v ∈ rem'.toFinset.filter (· ∈ Fstar), (degIn G rem' v - 1)) := by
                rw [hsum_next (· ∈ Fstar)]; ring
            _ = 3 * ∑ v ∈ rem'.toFinset.filter (· ∈ Fstar), α * weightOf st.2.1 v := by
                congr 1
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun v hv =>
                  (hdecomp v (List.mem_toFinset.1 (Finset.mem_filter.1 hv).1)).symm
            _ = α * (3 * ∑ v ∈ rem'.toFinset.filter (· ∈ Fstar), weightOf st.2.1 v) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ α * (3 * ∑ v ∈ st.1.toFinset.filter (· ∈ Fstar), weightOf st.2.1 v) :=
                Nat.mul_le_mul_left α (Nat.mul_le_mul_left 3
                  (Finset.sum_le_sum_of_subset hFstar_sub))
        exact Nat.le_of_mul_le_mul_left hmain hα_pos
  -- Evaluate `hlr n (le_refl n)` at `k = 0`, where `ws = V.map (·, 1)`!
  have h0 := hlr n (le_refl n)
  simp only [Nat.sub_self, Function.iterate_zero_apply, state, init] at h0
  have hW_lhs : ∑ v ∈ V.toFinset.filter (· ∈ W), weightOf (V.map (·, 1)) v = W.length := by
    have h1 : ∑ v ∈ V.toFinset.filter (· ∈ W), weightOf (V.map (·, 1)) v =
        (V.toFinset.filter (· ∈ W)).card := by
      calc ∑ v ∈ V.toFinset.filter (· ∈ W), weightOf (V.map (·, 1)) v
          = ∑ _v ∈ V.toFinset.filter (· ∈ W), 1 :=
            Finset.sum_congr rfl fun v hv =>
              weightOf_map_eq (f := fun _ => 1) (List.mem_toFinset.1 (Finset.mem_filter.1 hv).1)
        _ = (V.toFinset.filter (· ∈ W)).card := by simp
    rw [h1, ← List.toFinset_card_of_nodup hW_nd]
    congr 1
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨(hinv_n.2.2.2.1 v (hW_sub.subset hw)).1, hw⟩⟩
  have hF_rhs : ∑ v ∈ V.toFinset.filter (· ∈ Fstar), weightOf (V.map (·, 1)) v ≤ Fstar.card := by
    calc ∑ v ∈ V.toFinset.filter (· ∈ Fstar), weightOf (V.map (·, 1)) v
        = ∑ _v ∈ V.toFinset.filter (· ∈ Fstar), 1 :=
          Finset.sum_congr rfl fun v hv =>
            weightOf_map_eq (f := fun _ => 1) (List.mem_toFinset.1 (Finset.mem_filter.1 hv).1)
      _ = (V.toFinset.filter (· ∈ Fstar)).card := by simp
      _ ≤ Fstar.card := Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
  have hW_bound : W.length ≤ 3 * graphFeedbackVertexNum G := by omega
  exact ⟨hW_nd, hW_verts, hW_ac, hW_bound⟩

/-! #### Polynomial-Time Computability of `approxFVS` -/

private theorem computableInPolyTime_weightOf :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => weightOf p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold weightOf
  set enc0 := encPair (encList (encPair encNat encNat)) encNat
  have hFind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.find? fun q => q.1 == p.2)
      enc0 (encOption (encPair encNat encNat)) := by
    refine ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.fst (encList (encPair encNat encNat)) encNat) ?_
    exact poly_binary_beq
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd enc0 (encPair encNat encNat)))
      ((ComputableInPolyTime.snd (encList (encPair encNat encNat)) encNat).comp
        (ComputableInPolyTime.fst enc0 (encPair encNat encNat)))
  exact hFind.optionElimWithInput (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd enc0 (encPair encNat encNat)))

private abbrev PickP := (Cslib.Complexity.Graph × List ℕ) × List (ℕ × ℕ)
private abbrev encPickP : PickP ↪ List Bool :=
  encPair (encPair encGraph (encList encNat)) (encList (encPair encNat encNat))

private theorem computableInPolyTime_pickMinRatioStep :
    ComputableInPolyTime
      (fun q : (PickP × ℕ) × ℕ =>
        let G := q.1.1.1.1
        let rem := q.1.1.1.2
        let ws := q.1.1.2
        let best := q.1.2
        let v := q.2
        if weightOf ws v * (degIn G rem best - 1) < weightOf ws best * (degIn G rem v - 1)
        then v else best)
      (encPair (encPair encPickP encNat) encNat) encNat := by
  set encQ := encPair (encPair encPickP encNat) encNat
  have hP : ComputableInPolyTime (fun q : (PickP × ℕ) × ℕ => q.1.1) encQ encPickP :=
    (ComputableInPolyTime.fst encPickP encNat).comp
      (ComputableInPolyTime.fst (encPair encPickP encNat) encNat)
  have hGrem : ComputableInPolyTime (fun q : (PickP × ℕ) × ℕ => q.1.1.1) encQ
      (encPair encGraph (encList encNat)) :=
    (ComputableInPolyTime.fst (encPair encGraph (encList encNat))
      (encList (encPair encNat encNat))).comp hP
  have hws : ComputableInPolyTime (fun q : (PickP × ℕ) × ℕ => q.1.1.2) encQ
      (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd (encPair encGraph (encList encNat))
      (encList (encPair encNat encNat))).comp hP
  have hbest : ComputableInPolyTime (fun q : (PickP × ℕ) × ℕ => q.1.2) encQ encNat :=
    (ComputableInPolyTime.snd encPickP encNat).comp
      (ComputableInPolyTime.fst (encPair encPickP encNat) encNat)
  have hv : ComputableInPolyTime (fun q : (PickP × ℕ) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd (encPair encPickP encNat) encNat
  have hwb := computableInPolyTime_weightOf.comp (hws.prod hbest)
  have hwv := computableInPolyTime_weightOf.comp (hws.prod hv)
  have hdb := ComputableInPolyTime.binary_sub'
    (computableInPolyTime_degIn.comp (hGrem.prod hbest)) (ComputableInPolyTime.const 1)
  have hdv := ComputableInPolyTime.binary_sub'
    (computableInPolyTime_degIn.comp (hGrem.prod hv)) (ComputableInPolyTime.const 1)
  have hlt := ComputableInPolyTime.binary_lt'
    (poly_binary_mul hwv hdb) (poly_binary_mul hwb hdv)
  exact (hlt.ite hv hbest).of_enc_eq fun q => by simp

private theorem computableInPolyTime_pickMinRatio :
    ComputableInPolyTime (fun p : PickP => pickMinRatio p.1.1 p.1.2 p.2) encPickP encNat := by
  have hRem : ComputableInPolyTime (fun p : PickP => p.1.2) encPickP (encList encNat) :=
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat))
        (encList (encPair encNat encNat)))
  have hEmpty := (ComputableInPolyTime.listIsEmpty' encNat).comp hRem
  have hHead := ComputableInPolyTime.listHeadDWithInput hRem (ComputableInPolyTime.const 0)
  have hTail := (ComputableInPolyTime.listTail encNat).comp hRem
  have hFold : ComputableInPolyTime
      (fun p : PickP =>
        p.1.2.tail.foldl (fun best v =>
          if weightOf p.2 v * (degIn p.1.1 p.1.2 best - 1) <
            weightOf p.2 best * (degIn p.1.1 p.1.2 v - 1)
          then v else best) (p.1.2.headD 0))
      encPickP encNat := by
    have hBound : PolyBounded (fun p : PickP => (encPickP p).length)
        (fun p : PickP => (encList encNat p.1.2).length) :=
      PolyBounded.self.mono fun p => by
        simp only [encPickP, encPair_apply, List.length_append, length_frame]; omega
    exact (ComputableInPolyTime.foldlWith_spec
      (step := fun (p : PickP) (best v : ℕ) =>
        if weightOf p.2 v * (degIn p.1.1 p.1.2 best - 1) <
          weightOf p.2 best * (degIn p.1.1 p.1.2 v - 1)
        then v else best)
      ComputableInPolyTime.id' hTail hHead computableInPolyTime_pickMinRatioStep
      (fun p _ acc => (p.1.2 = [] ∧ acc = 0) ∨ acc ∈ p.1.2)
      (fun p => by
        cases h : p.1.2 with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons a t => exact Or.inr (by simp))
      (fun p consumed acc v hpref hinv => by
        have hv : v ∈ p.1.2.tail := hpref.subset (by simp)
        rcases hinv with ⟨hnil, _⟩ | hacc
        · rw [hnil] at hv; simp at hv
        · right
          split_ifs
          · cases h : p.1.2 with
            | nil => rw [h] at hv; simp at hv
            | cons a t => rw [h] at hv; exact List.mem_cons_of_mem a hv
          · exact hacc)
      hBound
      (fun p _ acc _ hinv => by
        rcases hinv with ⟨_, rfl⟩ | hacc
        · simp [encNat_apply]
        · exact SizedListEncoding.length_elem_le (encL := encList encNat) p.1.2 acc hacc)).1
  exact (hEmpty.ite (ComputableInPolyTime.const 0) hFold).of_enc_eq fun p => by
    unfold pickMinRatio
    cases h : p.1.2 with
    | nil => simp [h]
    | cons a t => simp [h]

private abbrev LRSt := List ℕ × List (ℕ × ℕ) × List ℕ
private abbrev encLRSt : LRSt ↪ List Bool :=
  encPair (encList encNat) (encPair (encList (encPair encNat encNat)) (encList encNat))
private abbrev encLRIn : (Cslib.Complexity.Graph × LRSt) ↪ List Bool :=
  encPair encGraph encLRSt

private theorem computableInPolyTime_lrStep :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × LRSt => lrStep p.1 p.2)
      encLRIn encLRSt := by
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × LRSt => p.1)
      encLRIn encGraph := ComputableInPolyTime.fst encGraph encLRSt
  have hSt : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × LRSt => p.2)
      encLRIn encLRSt := ComputableInPolyTime.snd encGraph encLRSt
  have hRem : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × LRSt => p.2.1)
      encLRIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat)
      (encPair (encList (encPair encNat encNat)) (encList encNat))).comp hSt
  have hWs : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × LRSt => p.2.2.1)
      encLRIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.fst (encList (encPair encNat encNat)) (encList encNat)).comp
      ((ComputableInPolyTime.snd (encList encNat)
        (encPair (encList (encPair encNat encNat)) (encList encNat))).comp hSt)
  have hRaw : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × LRSt => p.2.2.2)
      encLRIn (encList encNat) :=
    (ComputableInPolyTime.snd (encList (encPair encNat encNat)) (encList encNat)).comp
      ((ComputableInPolyTime.snd (encList encNat)
        (encPair (encList (encPair encNat encNat)) (encList encNat))).comp hSt)
  have hRem' := computableInPolyTime_peelCore.comp (hG.prod hRem)
  have hEmp := (ComputableInPolyTime.listIsEmpty' encNat).comp hRem'
  have hThen : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × LRSt => (([], [], p.2.2.2) : LRSt))
      encLRIn encLRSt :=
    (ComputableInPolyTime.const []).prod ((ComputableInPolyTime.const []).prod hRaw)
  have hu := computableInPolyTime_pickMinRatio.comp ((hG.prod hRem').prod hWs)
  have hα := ComputableInPolyTime.binary_sub'
    (computableInPolyTime_degIn.comp ((hG.prod hRem').prod hu)) (ComputableInPolyTime.const 1)
  have hβ := computableInPolyTime_weightOf.comp (hWs.prod hu)
  have hRemNext : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × LRSt =>
        (peelCore p.1 p.2.1).filter (· != pickMinRatio p.1 (peelCore p.1 p.2.1) p.2.2.1))
      encLRIn (encList encNat) := by
    have hpred : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × LRSt) × ℕ =>
          q.2 != pickMinRatio q.1.1 (peelCore q.1.1 q.1.2.1) q.1.2.2.1)
        (encPair encLRIn encNat) encBool :=
      (poly_bool_not (poly_binary_beq
        (ComputableInPolyTime.snd encLRIn encNat)
        (hu.comp (ComputableInPolyTime.fst encLRIn encNat)))).of_enc_eq fun q => by simp [bne]
    exact (ComputableInPolyTime.filterWithInput hRem' hpred).of_enc_eq fun _ => rfl
  have hWsNext : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × LRSt =>
        let rem' := peelCore p.1 p.2.1
        let u := pickMinRatio p.1 rem' p.2.2.1
        let α := degIn p.1 rem' u - 1
        let β := weightOf p.2.2.1 u
        (rem'.filter (· != u)).map fun v =>
          (v, α * weightOf p.2.2.1 v - β * (degIn p.1 rem' v - 1)))
      encLRIn (encList (encPair encNat encNat)) := by
    have hf1 : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × LRSt) × ℕ => q.1)
        (encPair encLRIn encNat) encLRIn := ComputableInPolyTime.fst encLRIn encNat
    have hqv : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × LRSt) × ℕ => q.2)
        (encPair encLRIn encNat) encNat := ComputableInPolyTime.snd encLRIn encNat
    have hqv_w := computableInPolyTime_weightOf.comp ((hWs.comp hf1).prod hqv)
    have hqv_d := ComputableInPolyTime.binary_sub'
      (computableInPolyTime_degIn.comp (((hG.comp hf1).prod (hRem'.comp hf1)).prod hqv))
      (ComputableInPolyTime.const 1)
    have hval := ComputableInPolyTime.binary_sub'
      (poly_binary_mul (hα.comp hf1) hqv_w) (poly_binary_mul (hβ.comp hf1) hqv_d)
    exact (ComputableInPolyTime.mapWithInput hRemNext (hqv.prod hval)).of_enc_eq fun _ => rfl
  have hRawNext : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × LRSt =>
        p.2.2.2 ++ [pickMinRatio p.1 (peelCore p.1 p.2.1) p.2.2.1])
      encLRIn (encList encNat) :=
    ((ComputableInPolyTime.listAppend encNat).comp
      (hRaw.prod ((ComputableInPolyTime.cons encNat).comp
        (hu.prod (ComputableInPolyTime.const []))))).of_enc_eq fun _ => rfl
  exact (hEmp.ite hThen (hRemNext.prod (hWsNext.prod hRawNext))).of_enc_eq fun p => by
    unfold lrStep; rfl

theorem computableInPolyTime_approxFVSRaw :
    ComputableInPolyTime approxFVSRaw encGraph (encList encNat) := by
  unfold approxFVSRaw
  have hV := Graph.computableInPolyTime_distinctVertices
  have hSteps := (ComputableInPolyTime.length_list encNat).comp hV
  have hInitWs : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.map fun v => (v, 1))
      encGraph (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.mapWithInput hV
      ((ComputableInPolyTime.snd encGraph encNat).prod
        (ComputableInPolyTime.const 1))).of_enc_eq fun _ => rfl
  have hInit : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (G.distinctVertices, G.distinctVertices.map (·, 1), ([] : List ℕ)))
      encGraph encLRSt :=
    hV.prod (hInitWs.prod (ComputableInPolyTime.const []))
  have hBound : PolyBounded (fun G : Cslib.Complexity.Graph => (encGraph G).length)
      (fun G : Cslib.Complexity.Graph =>
        let B := (encList encNat G.distinctVertices).length
        let n := G.distinctVertices.length
        let Wb := 2 * (B + (n * n + 1)) + 4
        let Rb := n * (2 * B + 1)
        2 * (B + (2 * (n * (2 * Wb + 1) + Rb) + 4)) + 4) := by
    refine ((((PolyBounded.const 40).mul
      ((hV.polyBounded_length.add (.const 2)).pow 4)).add (.const 100)).mono fun G => ?_)
    dsimp only
    set B := (encList encNat G.distinctVertices).length
    set n := G.distinctVertices.length
    have hn_le : n ≤ B := SizedListEncoding.length_le (encA := encNat) G.distinctVertices
    set M := B + 2
    have hBM : B ≤ M := by omega
    have hn2 : n + 2 ≤ M := by omega
    have hM2 : 2 ≤ M := by omega
    have h1 : n * n + 1 ≤ M * M := by nlinarith
    have h2 : 2 * (B + (n * n + 1)) + 4 ≤ 4 * (M * M) := by nlinarith
    have h3 : n * (2 * (2 * (B + (n * n + 1)) + 4) + 1) ≤ 9 * (M * (M * M)) := by nlinarith
    have h4 : n * (2 * B + 1) ≤ 3 * (M * M) := by nlinarith
    have hpow : M ^ 4 = M * (M * (M * M)) := by ring
    rw [hpow]
    nlinarith
  have hIter := (ComputableInPolyTime.iterateWith_spec
    (step := lrStep) ComputableInPolyTime.id' hSteps hInit computableInPolyTime_lrStep
    (fun G k st =>
      List.Sublist st.1 G.distinctVertices ∧
      st.2.1.map Prod.fst = st.1 ∧
      st.2.2.Nodup ∧
      (∀ u ∈ st.2.2, u ∈ G.distinctVertices ∧ u ∉ st.1) ∧
      (∀ p ∈ st.2.1, p.2 < 2 ^ (k * G.distinctVertices.length + 1)))
    (fun G => ⟨List.Sublist.refl _, by simp [Function.comp_def], by simp, by simp, fun p hp => by
      rw [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; simp⟩)
    (fun G k st _ ⟨hsub, _hkeys, hndW, hW_disj, hw_lt⟩ => by
      have hrem_nd : st.1.Nodup := hsub.nodup (Graph.nodup_distinctVertices G)
      set rem' := peelCore G st.1
      have hrem'_sub : List.Sublist rem' st.1 := (peelCore_spec hrem_nd).1
      have hrem'_deg : ∀ v ∈ rem', 2 ≤ degIn G rem' v := (peelCore_spec hrem_nd).2
      dsimp only [lrStep]
      split_ifs with hemp
      · exact ⟨List.nil_sublist _, rfl, hndW, fun u hu => ⟨(hW_disj u hu).1, by simp⟩, by simp⟩
      · have hne : rem' ≠ [] := fun h => hemp (List.isEmpty_iff.2 h)
        obtain ⟨hu_mem, _⟩ := pickMinRatio_spec (G := G) (ws := st.2.1) hne hrem'_deg
        set u := pickMinRatio G rem' st.2.1
        set α := degIn G rem' u - 1
        set β := weightOf st.2.1 u
        set remNext := rem'.filter (· != u)
        have hremNext_sub : List.Sublist remNext rem' := List.filter_sublist
        have hu_notW : u ∉ st.2.2 := fun huW => (hW_disj u huW).2 (hrem'_sub.subset hu_mem)
        refine ⟨(hremNext_sub.trans hrem'_sub).trans hsub, by simp [Function.comp_def], ?_, ?_, ?_⟩
        · simp only [List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
          exact ⟨hndW, fun a ha b hb => by subst hb; exact fun h => hu_notW (h ▸ ha)⟩
        · intro w hw
          rw [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact ⟨(hW_disj w hw).1,
              fun h => (hW_disj w hw).2 (hrem'_sub.subset (hremNext_sub.subset h))⟩
          · exact ⟨hsub.subset (hrem'_sub.subset hu_mem),
              fun h => bne_iff_ne.1 (List.mem_filter.1 h).2 rfl⟩
        · intro p hp
          rw [List.mem_map] at hp
          obtain ⟨v, _, rfl⟩ := hp
          have hα_le : α ≤ G.distinctVertices.length := by
            have h1 : degIn G rem' u ≤ rem'.length := List.length_filter_le ..
            have h2 : rem'.length ≤ st.1.length := hrem'_sub.length_le
            have h3 : st.1.length ≤ G.distinctVertices.length := hsub.length_le
            omega
          have hα_lt_pow : α < 2 ^ G.distinctVertices.length :=
            lt_of_le_of_lt hα_le Nat.lt_two_pow_self
          have hwv_lt : weightOf st.2.1 v < 2 ^ (k * G.distinctVertices.length + 1) :=
            weightOf_lt_of_forall (Nat.two_pow_pos _) hw_lt v
          calc α * weightOf st.2.1 v - β * (degIn G rem' v - 1)
              ≤ α * weightOf st.2.1 v := Nat.sub_le ..
            _ < 2 ^ G.distinctVertices.length * 2 ^ (k * G.distinctVertices.length + 1) := by
                by_cases hα0 : α = 0
                · rw [hα0, zero_mul]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
                · exact Nat.mul_lt_mul_of_lt_of_lt hα_lt_pow hwv_lt
            _ = 2 ^ ((k + 1) * G.distinctVertices.length + 1) := by
                rw [← Nat.pow_add]; congr 1; ring)
    hBound
    (fun G k st hk ⟨hsub, hkeys, hndW, hW_in, hw_lt⟩ => by
      set B := (encList encNat G.distinctVertices).length
      set n := G.distinctVertices.length
      have hk' : k ≤ n := hk
      have h1 : (encList encNat st.1).length ≤ B := length_encList_sublist encNat hsub
      have hW_len : st.2.2.length ≤ n := by
        rw [← List.toFinset_card_of_nodup hndW]
        change st.2.2.toFinset.card ≤ G.distinctVertices.length
        rw [← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G)]
        exact Finset.card_le_card fun u hu =>
          List.mem_toFinset.2 (hW_in u (List.mem_toFinset.1 hu)).1
      have h3 : (encList encNat st.2.2).length ≤ n * (2 * B + 1) := by
        refine (length_encList_le encNat st.2.2 fun u hu =>
          SizedListEncoding.length_elem_le (encL := encList encNat) _ u (hW_in u hu).1).trans ?_
        exact Nat.mul_le_mul_right _ hW_len
      have hWs_len : st.2.1.length ≤ n := by
        have := congrArg List.length hkeys
        rw [List.length_map] at this
        rw [this]; exact hsub.length_le
      have h2 : (encList (encPair encNat encNat) st.2.1).length ≤
          n * (2 * (2 * (B + (n * n + 1)) + 4) + 1) := by
        refine (length_encList_le (encPair encNat encNat) st.2.1 fun p hp => ?_).trans
          (Nat.mul_le_mul_right _ hWs_len)
        have hp1_mem : p.1 ∈ G.distinctVertices := by
          have : p.1 ∈ st.2.1.map Prod.fst := List.mem_map.2 ⟨p, hp, rfl⟩
          rw [hkeys] at this; exact hsub.subset this
        have hp1 : (encNat p.1).length ≤ B :=
          SizedListEncoding.length_elem_le (encL := encList encNat) _ p.1 hp1_mem
        have hp2_lt : p.2 < 2 ^ (n * n + 1) := lt_of_lt_of_le (hw_lt p hp)
          (Nat.pow_le_pow_right (by omega) (by have := Nat.mul_le_mul_right n hk'; omega))
        have hp2 : (encNat p.2).length ≤ n * n + 1 := by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le.2 hp2_lt
        simp only [encPair_apply, List.length_append, length_frame]; omega
      simp only [encLRSt, encPair_apply, List.length_append, length_frame]
      omega)).1
  exact ((ComputableInPolyTime.snd (encList (encPair encNat encNat)) (encList encNat)).comp
    ((ComputableInPolyTime.snd (encList encNat)
      (encPair (encList (encPair encNat encNat)) (encList encNat))).comp hIter)).of_enc_eq
      fun _ => rfl

theorem computableInPolyTime_approxFVS :
    ComputableInPolyTime approxFVS encGraph (encList encNat) := by
  unfold approxFVS reverseDeleteFVS
  have hRaw := computableInPolyTime_approxFVSRaw
  have hRev := (ComputableInPolyTime.listReverse encNat).comp hRaw
  have hV := Graph.computableInPolyTime_distinctVertices
  have hStep : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        let cand := q.1.2.filter (· != q.2)
        let rem := q.1.1.distinctVertices.filter fun v => !cand.any (· == v)
        if isAcyclicB q.1.1 rem then cand else q.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
    set encQ := encPair (encPair encGraph (encList encNat)) encNat
    have hqG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.1)
        encQ encGraph :=
      (ComputableInPolyTime.fst encGraph (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat)
    have hqCur : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
        encQ (encList encNat) :=
      (ComputableInPolyTime.snd encGraph (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat)
    have hqu : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.2)
        encQ encNat := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat
    have hCand : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2.filter (· != q.2))
        encQ (encList encNat) := by
      have hpred : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => r.2 != r.1.2)
          (encPair encQ encNat) encBool :=
        (poly_bool_not (poly_binary_beq
          (ComputableInPolyTime.snd encQ encNat)
          (hqu.comp (ComputableInPolyTime.fst encQ encNat)))).of_enc_eq fun r => by simp [bne]
      exact (ComputableInPolyTime.filterWithInput hqCur hpred).of_enc_eq fun _ => rfl
    have hRem : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
          q.1.1.distinctVertices.filter fun v => !(q.1.2.filter (· != q.2)).any (· == v))
        encQ (encList encNat) := by
      have hpred : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
            !(r.1.1.2.filter (· != r.1.2)).any (· == r.2))
          (encPair encQ encNat) encBool := by
        refine (poly_bool_not (ComputableInPolyTime.anyWithInput
          (hCand.comp (ComputableInPolyTime.fst encQ encNat)) ?_)).of_enc_eq fun _ => rfl
        exact poly_binary_beq
          (ComputableInPolyTime.snd (encPair encQ encNat) encNat)
          ((ComputableInPolyTime.snd encQ encNat).comp
            (ComputableInPolyTime.fst (encPair encQ encNat) encNat))
      exact (ComputableInPolyTime.filterWithInput (hV.comp hqG) hpred).of_enc_eq fun _ => rfl
    have hCond := computableInPolyTime_isAcyclicB.comp (hqG.prod hRem)
    exact (hCond.ite hCand hqCur).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.foldlWith_spec
    (step := fun (G : Cslib.Complexity.Graph) (cur : List ℕ) (u : ℕ) =>
      let cand := cur.filter (· != u)
      let rem := G.distinctVertices.filter fun v => !cand.any (· == v)
      if isAcyclicB G rem then cand else cur)
    ComputableInPolyTime.id' hRev hRaw hStep
    (fun G _ acc => List.Sublist acc (approxFVSRaw G))
    (fun _ => List.Sublist.refl _)
    (fun G _ cur u _ hsub => by
      change (if isAcyclicB G (G.distinctVertices.filter fun v =>
          !(cur.filter (· != u)).any (· == v)) = true
        then cur.filter (· != u) else cur).Sublist (approxFVSRaw G)
      split_ifs
      · exact List.filter_sublist.trans hsub
      · exact hsub)
    hRaw.polyBounded_length
    (fun _ _ _ _ hsub => length_encList_sublist encNat hsub)).1

end

end Papers.arxiv_2208_12543
