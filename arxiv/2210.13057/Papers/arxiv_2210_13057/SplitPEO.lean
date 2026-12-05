module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.EMGraphQueries

import Mathlib.Tactic.Ring

/-!
# Section 3.1: External-Memory Perfect Elimination Ordering Verification (Proposition 1)

This module formalizes Algorithm 1 (`algo:peo`) and Proposition 1 (`prop:peo`) of Section 3.1:

- `emVerifyPEORelabeled` & `emVerifyPEORelabeled_run`: verifying whether a relabeled graph
  `dirEdgeArray W H` has the identity ordering as a PEO in `≤ 12 * sortIO M B (2 * m)` I/Os
  (`O(sort(m))`, independent of `n`), returning `none` iff PEO else an invalidating triple
  `(i, j, k)` with `i < j < k`, `H.Adj i j`, `H.Adj i k`, `¬ H.Adj j k`.
- `emVerifyPEO` & **`prop_peo`**: full `O(sort(n + m))`-I/O PEO verification from `AdjRowRep W B G`
  and `rankArray W σ`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Helper: edge-count invariance and strict ordering of `dirEdgeArray` -/

theorem edgeFinset_comap_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n ≃ Fin n) :
    (G.comap σ).edgeFinset.card = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => e.map σ) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b => exact he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective σ.injective h
  · intro e he
    refine ⟨e.map σ.symm, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b => simpa using he
    · rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id]; rfl

theorem dirEdgeArray_pairwise_strict {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (dirEdgeArray W H).Pairwise fun a b =>
      a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val) := by
  rw [dirEdgeArray_eq_flatMap]
  rw [List.pairwise_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (adjList_pairwise_lt H v).imp fun {u₁ u₂} hlt => ?_
    right
    simp only [mkElem_eq_mk, finOfNat_val (by omega : v.val < W),
      finOfNat_val (by omega : u₁.val < W), finOfNat_val (by omega : u₂.val < W)]
    exact ⟨trivial, hlt⟩
  · refine (List.pairwise_lt_finRange n).imp fun {v₁ v₂} hlt x hx y hy => ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨u₁, _, rfl⟩ := hx
    obtain ⟨u₂, _, rfl⟩ := hy
    left
    simp only [mkElem_eq_mk, finOfNat_val (by omega : v₁.val < W),
      finOfNat_val (by omega : v₂.val < W)]
    exact hlt

/-! ### Algorithm 1 & Proposition 1: PEO Verification (`emVerifyPEO`, `prop_peo`) -/

/-- Scan-map step emitting PEO verification messages `(min H(v), x, v, 0)` for every higher
neighbor `x ∈ H(v) \ {min H(v)}` while streaming `dirEdgeArray W H`.
State: `Option (Fin W × Fin W)` storing `some (curV, minHigherV)`. -/
@[expose]
def peoMsgStep {W : ℕ} [NeZero W] :
    Option (Fin W × Fin W) → EMElem W → Option (Fin W × Fin W) × Option (EMElem W)
  | st, e =>
      if e.f0.val < e.f1.val then
        match st with
        | some (curV, minU) =>
            if curV = e.f0 then
              (some (curV, minU), some (mkElem W minU.val e.f1.val curV.val 0))
            else
              (some (e.f0, e.f1), none)
        | none => (some (e.f0, e.f1), none)
      else
        (st, none)

private theorem stepBlock_peoMsgStep_vertex {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (v : Fin n)
    (st : Option (Fin W × Fin W)) (hst : ∀ c u, st = some (c, u) → c.val < v.val) :
    let res := stepBlock (peoMsgStep (W := W)) st
      ((adjList H v).map fun u => mkElem W v.val u.val 0 0)
    (∀ c u, res.1 = some (c, u) → c.val ≤ v.val) ∧
      (∀ e, e ∈ res.2 ↔
        ∃ (u₀ x : Fin n), v < u₀ ∧ u₀ < x ∧ H.Adj v u₀ ∧ H.Adj v x ∧
          (∀ w : Fin n, v < w → H.Adj v w → u₀ ≤ w) ∧
          e = mkElem W u₀.val x.val v.val 0) := by
  have hvW : v.val < W := by omega
  have hgen : ∀ (us : List (Fin n)), us.Pairwise (· < ·) →
      (∀ u ∈ us, H.Adj v u) →
      ∀ (st₀ : Option (Fin W × Fin W)),
        (∀ c u, st₀ = some (c, u) →
          c.val < v.val ∨ (c.val = v.val ∧ u.val < n ∧
            ∃ hu : u.val < n, v < ⟨u.val, hu⟩ ∧ H.Adj v ⟨u.val, hu⟩ ∧
              (∀ w ∈ us, v < w → ⟨u.val, hu⟩ < w))) →
        let r := stepBlock (peoMsgStep (W := W)) st₀
          (us.map fun u => mkElem W v.val u.val 0 0)
        (∀ c u, r.1 = some (c, u) → c.val ≤ v.val) ∧
          (∀ e, e ∈ r.2 ↔
            match st₀ with
            | some (c, u₀) =>
                if c.val = v.val then
                  ∃ x ∈ us, v < x ∧ e = mkElem W u₀.val x.val v.val 0
                else
                  ∃ u₀ ∈ us, ∃ x ∈ us, v < u₀ ∧ u₀ < x ∧
                    (∀ w ∈ us, v < w → u₀ ≤ w) ∧ e = mkElem W u₀.val x.val v.val 0
            | none =>
                ∃ u₀ ∈ us, ∃ x ∈ us, v < u₀ ∧ u₀ < x ∧
                  (∀ w ∈ us, v < w → u₀ ≤ w) ∧ e = mkElem W u₀.val x.val v.val 0) := by
    intro us
    induction us with
    | nil =>
        intro _ _ st₀ hst₀
        dsimp only
        simp only [List.map_nil, stepBlock_nil, List.not_mem_nil, false_and, exists_false]
        refine ⟨fun c u heq => ?_, fun e => ?_⟩
        · rcases hst₀ c u heq with hlt | ⟨heqv, _⟩ <;> omega
        · cases st₀ with
          | none => simp
          | some p => by_cases h : p.1.val = v.val <;> simp [h]
    | cons a atail ih =>
        intro hpw hadj st₀ hst₀
        rw [List.pairwise_cons] at hpw
        have haW : a.val < W := by omega
        have he_f0 : (mkElem W v.val a.val 0 0).f0 = ⟨v.val, hvW⟩ := by
          ext; simp [finOfNat_val hvW]
        have he_f1 : (mkElem W v.val a.val 0 0).f1 = ⟨a.val, haW⟩ := by
          ext; simp [finOfNat_val haW]
        dsimp only
        rw [List.map_cons, stepBlock_cons]
        by_cases hva : v < a
        · have hv_lt_a : v.val < a.val := hva
          cases st₀ with
          | none =>
              have hstep : peoMsgStep none (mkElem W v.val a.val 0 0) =
                  (some (⟨v.val, hvW⟩, ⟨a.val, haW⟩), none) := by
                simp only [peoMsgStep, he_f0, he_f1, hv_lt_a, ↓reduceIte]
              rw [hstep]; dsimp only
              have ⟨h1, h2⟩ := ih hpw.2 (fun u hu => hadj u (List.mem_cons_of_mem a hu))
                (some (⟨v.val, hvW⟩, ⟨a.val, haW⟩)) (fun c u heq => by
                  simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  exact Or.inr ⟨rfl, a.isLt, a.isLt, hva, hadj a List.mem_cons_self,
                    fun w hw _ => hpw.1 w hw⟩)
              refine ⟨h1, fun e => ?_⟩
              rw [h2 e]; simp only [↓reduceIte]
              constructor
              · rintro ⟨x, hxt, hvx, rfl⟩
                refine ⟨a, List.mem_cons_self, x, List.mem_cons_of_mem a hxt, hva, hpw.1 x hxt,
                  fun w hw _ => ?_, rfl⟩
                rcases List.mem_cons.mp hw with rfl | hwt
                · exact le_rfl
                · exact le_of_lt (hpw.1 w hwt)
              · rintro ⟨u₀, hu₀, x, hx, hvu₀, hu₀x, hmin, rfl⟩
                have hua : u₀ = a := le_antisymm (hmin a List.mem_cons_self hva) (by
                  rcases List.mem_cons.mp hu₀ with rfl | hu₀t
                  · exact le_rfl
                  · exact le_of_lt (hpw.1 u₀ hu₀t))
                subst hua
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact absurd hu₀x (lt_irrefl _)
                · exact ⟨x, hxt, hvu₀.trans hu₀x, rfl⟩
          | some p =>
              rcases p with ⟨c, u₀⟩
              by_cases hcv : c.val = v.val
              · have hceq : c = ⟨v.val, hvW⟩ := Fin.ext hcv
                have hstep : peoMsgStep (some (c, u₀)) (mkElem W v.val a.val 0 0) =
                    (some (c, u₀), some (mkElem W u₀.val a.val c.val 0)) := by
                  simp only [peoMsgStep, he_f0, he_f1, hv_lt_a, ↓reduceIte, hceq]
                rw [hstep]; dsimp only
                have ⟨h1, h2⟩ := ih hpw.2 (fun u hu => hadj u (List.mem_cons_of_mem a hu))
                  (some (c, u₀)) (fun c' u' heq => by
                    rcases hst₀ c' u' heq with hlt | ⟨heqv, hun, hu, hvu, hwu, hall⟩
                    · exact Or.inl hlt
                    · exact Or.inr ⟨heqv, hun, hu, hvu, hwu,
                        fun w hw hvw => hall w (List.mem_cons_of_mem a hw) hvw⟩)
                refine ⟨h1, fun e => ?_⟩
                simp only [hcv, ↓reduceIte, List.mem_cons, h2 e]
                constructor
                · rintro (rfl | ⟨x, hxt, hvx, rfl⟩)
                  · exact ⟨a, Or.inl rfl, hva, rfl⟩
                  · exact ⟨x, Or.inr hxt, hvx, rfl⟩
                · rintro ⟨x, hx, hvx, rfl⟩
                  rcases hx with rfl | hxt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨x, hxt, hvx, rfl⟩
              · have hcne : c ≠ ⟨v.val, hvW⟩ := fun h => hcv (congrArg Fin.val h)
                have hstep : peoMsgStep (some (c, u₀)) (mkElem W v.val a.val 0 0) =
                    (some (⟨v.val, hvW⟩, ⟨a.val, haW⟩), none) := by
                  simp only [peoMsgStep, he_f0, he_f1, hv_lt_a, ↓reduceIte, hcne]
                rw [hstep]; dsimp only
                have ⟨h1, h2⟩ := ih hpw.2 (fun u hu => hadj u (List.mem_cons_of_mem a hu))
                  (some (⟨v.val, hvW⟩, ⟨a.val, haW⟩)) (fun c' u' heq => by
                    simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    exact Or.inr ⟨rfl, a.isLt, a.isLt, hva, hadj a List.mem_cons_self,
                      fun w hw _ => hpw.1 w hw⟩)
                refine ⟨h1, fun e => ?_⟩
                simp only [hcv, ↓reduceIte]
                rw [h2 e]; simp only [↓reduceIte]
                constructor
                · rintro ⟨x, hxt, hvx, rfl⟩
                  refine ⟨a, List.mem_cons_self, x, List.mem_cons_of_mem a hxt, hva, hpw.1 x hxt,
                    fun w hw _ => ?_, rfl⟩
                  rcases List.mem_cons.mp hw with rfl | hwt
                  · exact le_rfl
                  · exact le_of_lt (hpw.1 w hwt)
                · rintro ⟨u₁, hu₁, x, hx, hvu₁, hu₁x, hmin, rfl⟩
                  have hua : u₁ = a := le_antisymm (hmin a List.mem_cons_self hva) (by
                    rcases List.mem_cons.mp hu₁ with rfl | hu₁t
                    · exact le_rfl
                    · exact le_of_lt (hpw.1 u₁ hu₁t))
                  subst hua
                  rcases List.mem_cons.mp hx with rfl | hxt
                  · exact absurd hu₁x (lt_irrefl _)
                  · exact ⟨x, hxt, hvu₁.trans hu₁x, rfl⟩
        · have hv_nlt_a : ¬ v.val < a.val := hva
          have hstep : peoMsgStep st₀ (mkElem W v.val a.val 0 0) = (st₀, none) := by
            simp only [peoMsgStep, he_f0, he_f1, hv_nlt_a, ↓reduceIte]
          rw [hstep]; dsimp only
          have ⟨h1, h2⟩ := ih hpw.2 (fun u hu => hadj u (List.mem_cons_of_mem a hu)) st₀
            (fun c u heq => by
              rcases hst₀ c u heq with hlt | ⟨heqv, hun, hu, hvu, hwu, hall⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨heqv, hun, hu, hvu, hwu,
                  fun w hw hvw => hall w (List.mem_cons_of_mem a hw) hvw⟩)
          refine ⟨h1, fun e => ?_⟩
          rw [h2 e]
          cases st₀ with
          | none =>
              constructor
              · rintro ⟨u₀, hu₀, x, hx, hvu₀, hu₀x, hmin, rfl⟩
                refine ⟨u₀, List.mem_cons_of_mem a hu₀, x, List.mem_cons_of_mem a hx, hvu₀, hu₀x,
                  fun w hw hvw => ?_, rfl⟩
                rcases List.mem_cons.mp hw with rfl | hwt
                · exact absurd hvw hva
                · exact hmin w hwt hvw
              · rintro ⟨u₀, hu₀, x, hx, hvu₀, hu₀x, hmin, rfl⟩
                rcases List.mem_cons.mp hu₀ with rfl | hu₀t
                · exact absurd hvu₀ hva
                · rcases List.mem_cons.mp hx with rfl | hxt
                  · exact absurd (hvu₀.trans hu₀x) hva
                  · exact ⟨u₀, hu₀t, x, hxt, hvu₀, hu₀x,
                      fun w hw hvw => hmin w (List.mem_cons_of_mem a hw) hvw, rfl⟩
          | some p =>
              rcases p with ⟨c, u₀⟩
              by_cases hcv : c.val = v.val
              · simp only [hcv, ↓reduceIte]
                constructor
                · rintro ⟨x, hxt, hvx, rfl⟩
                  exact ⟨x, List.mem_cons_of_mem a hxt, hvx, rfl⟩
                · rintro ⟨x, hx, hvx, rfl⟩
                  rcases List.mem_cons.mp hx with rfl | hxt
                  · exact absurd hvx hva
                  · exact ⟨x, hxt, hvx, rfl⟩
              · simp only [hcv, ↓reduceIte]
                constructor
                · rintro ⟨u₁, hu₁, x, hx, hvu₁, hu₁x, hmin, rfl⟩
                  refine ⟨u₁, List.mem_cons_of_mem a hu₁, x, List.mem_cons_of_mem a hx, hvu₁, hu₁x,
                    fun w hw hvw => ?_, rfl⟩
                  rcases List.mem_cons.mp hw with rfl | hwt
                  · exact absurd hvw hva
                  · exact hmin w hwt hvw
                · rintro ⟨u₁, hu₁, x, hx, hvu₁, hu₁x, hmin, rfl⟩
                  rcases List.mem_cons.mp hu₁ with rfl | hu₁t
                  · exact absurd hvu₁ hva
                  · rcases List.mem_cons.mp hx with rfl | hxt
                    · exact absurd (hvu₁.trans hu₁x) hva
                    · exact ⟨u₁, hu₁t, x, hxt, hvu₁, hu₁x,
                        fun w hw hvw => hmin w (List.mem_cons_of_mem a hw) hvw, rfl⟩
  have ⟨h1, h2⟩ := hgen (adjList H v) (adjList_pairwise_lt H v)
    (fun u hu => (mem_adjList H).mp hu) st (fun c u heq => Or.inl (hst c u heq))
  refine ⟨h1, fun e => ?_⟩
  rw [h2 e]
  have hiff : (∃ u₀ ∈ adjList H v, ∃ x ∈ adjList H v, v < u₀ ∧ u₀ < x ∧
      (∀ w ∈ adjList H v, v < w → u₀ ≤ w) ∧ e = mkElem W u₀.val x.val v.val 0) ↔
      ∃ (u₀ x : Fin n), v < u₀ ∧ u₀ < x ∧ H.Adj v u₀ ∧ H.Adj v x ∧
        (∀ w : Fin n, v < w → H.Adj v w → u₀ ≤ w) ∧ e = mkElem W u₀.val x.val v.val 0 := by
    constructor
    · rintro ⟨u₀, hu₀, x, hx, h1, h2, hmin, rfl⟩
      exact ⟨u₀, x, h1, h2, (mem_adjList H).mp hu₀, (mem_adjList H).mp hx,
        fun w hvw hadj => hmin w ((mem_adjList H).mpr hadj) hvw, rfl⟩
    · rintro ⟨u₀, x, h1, h2, hu₀, hx, hmin, rfl⟩
      exact ⟨u₀, (mem_adjList H).mpr hu₀, x, (mem_adjList H).mpr hx, h1, h2,
        fun w hw hvw => hmin w hvw ((mem_adjList H).mp hw), rfl⟩
  cases st with
  | none => exact hiff
  | some p =>
      have hne : p.1.val ≠ v.val := ne_of_lt (hst p.1 p.2 rfl)
      simp only [hne, ↓reduceIte]
      exact hiff

private theorem stepBlock_peoMsgStep_dirEdge {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∀ e, e ∈ (stepBlock (peoMsgStep (W := W)) none (dirEdgeArray W H)).2 ↔
      ∃ (v u₀ x : Fin n), v < u₀ ∧ u₀ < x ∧ H.Adj v u₀ ∧ H.Adj v x ∧
        (∀ w : Fin n, v < w → H.Adj v w → u₀ ≤ w) ∧
        e = mkElem W u₀.val x.val v.val 0 := by
  have htake : ∀ (k : ℕ), k ≤ n →
      let r := stepBlock (peoMsgStep (W := W)) none
        (((List.finRange n).take k).flatMap
          fun v => (adjList H v).map fun u => mkElem W v.val u.val 0 0)
      (∀ c u, r.1 = some (c, u) → c.val < k) ∧
        (∀ e, e ∈ r.2 ↔
          ∃ (v : Fin n), v.val < k ∧ ∃ (u₀ x : Fin n), v < u₀ ∧ u₀ < x ∧
            H.Adj v u₀ ∧ H.Adj v x ∧
            (∀ w : Fin n, v < w → H.Adj v w → u₀ ≤ w) ∧
            e = mkElem W u₀.val x.val v.val 0) := by
    intro k hk
    induction k with
    | zero =>
        simp [stepBlock_nil]
    | succ k' ih =>
        have hk'lt : k' < n := by omega
        have ⟨h1, h2⟩ := ih (by omega)
        have htk : (List.finRange n).take (k' + 1) =
            (List.finRange n).take k' ++ [⟨k', hk'lt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        dsimp only
        rw [htk, List.flatMap_append, List.flatMap_singleton, stepBlock_append]
        dsimp only
        have ⟨hv1, hv2⟩ := stepBlock_peoMsgStep_vertex hnW H ⟨k', hk'lt⟩
          (stepBlock (peoMsgStep (W := W)) none (((List.finRange n).take k').flatMap
            fun v => (adjList H v).map fun u => mkElem W v.val u.val 0 0)).1 h1
        refine ⟨fun c u heq => Nat.lt_succ_of_le (hv1 c u heq), fun e => ?_⟩
        rw [List.mem_append, h2 e, hv2 e]
        constructor
        · rintro (⟨v, hv, u₀, x, h⟩ | ⟨u₀, x, h⟩)
          · exact ⟨v, by omega, u₀, x, h⟩
          · exact ⟨⟨k', hk'lt⟩, by dsimp only; omega, u₀, x, h⟩
        · rintro ⟨v, hv, u₀, x, h⟩
          by_cases hvk : v.val < k'
          · exact Or.inl ⟨v, hvk, u₀, x, h⟩
          · have hveq : v = ⟨k', hk'lt⟩ := Fin.ext (by dsimp only; omega)
            subst hveq
            exact Or.inr ⟨u₀, x, h⟩
  intro e
  have h := (htake n le_rfl).2 e
  rw [List.take_of_length_le (by simp)] at h
  rw [dirEdgeArray_eq_flatMap]
  rw [h]
  constructor
  · rintro ⟨v, _, rest⟩; exact ⟨v, rest⟩
  · rintro ⟨v, rest⟩; exact ⟨v, v.isLt, rest⟩

/-- Two-stream step checking that every message `(u₀, x, v, 0)` in `L` (sorted by `(f0, f1)`)
appears as an edge `(u₀, x, 0, 0)` in `R = dirEdgeArray W H` (strictly sorted by `(f0, f1)`),
recording the first failing triple `(v, u₀, x)` with `0` disk writes. -/
@[expose]
def peoCheckStep {W : ℕ} :
    Option (Fin W × Fin W × Fin W) → Option (EMElem W) → Option (EMElem W) →
      Option (Fin W × Fin W × Fin W) × Bool × Bool × Option (EMElem W)
  | some ans, some _, _ => (some ans, true, false, none)
  | some ans, none, some _ => (some ans, false, true, none)
  | some ans, none, none => (some ans, false, false, none)
  | none, some msg, some e =>
      if msg.f0.val < e.f0.val ∨ (msg.f0.val = e.f0.val ∧ msg.f1.val < e.f1.val) then
        (some (msg.f2, msg.f0, msg.f1), true, false, none)
      else if msg.f0.val = e.f0.val ∧ msg.f1.val = e.f1.val then
        (none, true, false, none)
      else
        (none, false, true, none)
  | none, some msg, none => (some (msg.f2, msg.f0, msg.f1), true, false, none)
  | none, none, some _ => (none, false, true, none)
  | none, none, none => (none, false, false, none)

private theorem runTwoStream_peoCheck_some {W : ℕ} (ans : Fin W × Fin W × Fin W)
    (xs ys : List (EMElem W)) :
    runTwoStream (peoCheckStep (W := W)) (some ans) xs ys = (some ans, []) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]; simp only [peoCheckStep]
              exact ih yt.length (by simp at hd; omega) [] yt (by simp)
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [peoCheckStep]
              exact ih xt.length (by simp at hd; omega) xt [] (by simp)
          | cons y yt =>
              rw [runTwoStream_cons_cons]
              simp only [peoCheckStep, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
              exact ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega) xt (y :: yt) rfl

private theorem runTwoStream_peoCheck_spec {W : ℕ} (xs ys : List (EMElem W))
    (hxs : xs.Pairwise fun a b => leF0F1 a b = true)
    (hys : ys.Pairwise fun a b =>
      a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val)) :
    let r := runTwoStream (peoCheckStep (W := W)) none xs ys
    r.2 = [] ∧
      (∀ v u x, r.1 = some (v, u, x) →
        ∃ msg ∈ xs, msg.f2 = v ∧ msg.f0 = u ∧ msg.f1 = x ∧
          ∀ e ∈ ys, ¬ (e.f0 = u ∧ e.f1 = x)) ∧
      (r.1 = none → ∀ msg ∈ xs, ∃ e ∈ ys, e.f0 = msg.f0 ∧ e.f1 = msg.f1) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      dsimp only
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]; simp only [peoCheckStep]
              rw [List.pairwise_cons] at hys
              have ⟨h2, hs, _⟩ := ih yt.length (by simp at hd; omega) [] yt
                List.Pairwise.nil hys.2 (by simp)
              exact ⟨h2, fun v u x hw => by
                exfalso; obtain ⟨msg, hmsg, _⟩ := hs v u x hw; simp at hmsg,
                fun _ msg hmsg => by simp at hmsg⟩
      | cons m mt =>
          rw [List.pairwise_cons] at hxs
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [peoCheckStep]
              rw [runTwoStream_peoCheck_some]
              refine ⟨rfl, fun v u x hw => ?_, fun h => by simp at h⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl, rfl⟩
              exact ⟨m, List.mem_cons_self, rfl, rfl, rfl, fun _ he => by simp at he⟩
          | cons e et =>
              rw [List.pairwise_cons] at hys
              rw [runTwoStream_cons_cons]; simp only [peoCheckStep]
              by_cases hlt : m.f0.val < e.f0.val ∨ (m.f0.val = e.f0.val ∧ m.f1.val < e.f1.val)
              · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                rw [runTwoStream_peoCheck_some]
                refine ⟨rfl, fun v u x hw => ?_, fun h => by simp at h⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hw
                rcases hw with ⟨rfl, rfl, rfl⟩
                refine ⟨m, List.mem_cons_self, rfl, rfl, rfl, fun z hz hzeq => ?_⟩
                have hzf0 : z.f0.val = m.f0.val := congrArg Fin.val hzeq.1
                have hzf1 : z.f1.val = m.f1.val := congrArg Fin.val hzeq.2
                rcases List.mem_cons.mp hz with rfl | hzt
                · omega
                · have hltz := hys.1 z hzt; omega
              · by_cases heq : m.f0.val = e.f0.val ∧ m.f1.val = e.f1.val
                · simp only [heq.1, heq.2, lt_irrefl, and_false, or_self, and_self, ↓reduceIte,
                    Bool.true_or, Bool.false_eq_true]
                  have ⟨h2, hs, hn⟩ := ih (mt.length + (e :: et).length) (by simp at hd ⊢; omega)
                    mt (e :: et) hxs.2 (List.pairwise_cons.mpr hys) rfl
                  refine ⟨h2, fun v u x hw => ?_, fun hnone msg hmsg => ?_⟩
                  · obtain ⟨msg, hmt, h1, h2', h3, hnot⟩ := hs v u x hw
                    exact ⟨msg, List.mem_cons_of_mem m hmt, h1, h2', h3, hnot⟩
                  · rcases List.mem_cons.mp hmsg with rfl | hmt
                    · exact ⟨e, List.mem_cons_self, Fin.ext heq.1.symm, Fin.ext heq.2.symm⟩
                    · exact hn hnone msg hmt
                · simp only [hlt, heq, ↓reduceIte, Bool.or_false, Bool.not_true,
                    Bool.false_eq_true]
                  have ⟨h2, hs, hn⟩ := ih ((m :: mt).length + et.length) (by simp at hd ⊢; omega)
                    (m :: mt) et (List.pairwise_cons.mpr hxs) hys.2 rfl
                  refine ⟨h2, fun v u x hw => ?_, fun hnone msg hmsg => ?_⟩
                  · obtain ⟨msg, hmsg, h1, h2', h3, hnot⟩ := hs v u x hw
                    refine ⟨msg, hmsg, h1, h2', h3, fun z hz hzeq => ?_⟩
                    rcases List.mem_cons.mp hz with rfl | hzt
                    · have hle : m.f0.val < msg.f0.val ∨
                          (m.f0.val = msg.f0.val ∧ m.f1.val ≤ msg.f1.val) := by
                        rcases List.mem_cons.mp hmsg with rfl | hmt
                        · exact Or.inr ⟨rfl, le_rfl⟩
                        · have hp := hxs.1 msg hmt
                          simp only [leF0F1_eq_true] at hp; omega
                      have hzf0 : z.f0.val = msg.f0.val := by rw [hzeq.1, h2']
                      have hzf1 : z.f1.val = msg.f1.val := by rw [hzeq.2, h3]
                      omega
                    · exact hnot z hzt hzeq
                  · obtain ⟨z, hzt, hz1, hz2⟩ := hn hnone msg hmsg
                    exact ⟨z, List.mem_cons_of_mem e hzt, hz1, hz2⟩

/-- First-order EM program verifying whether `H` (given as `dirEdgeArray W H` at `dirBase`, length
`twoM`) has the identity ordering `0, 1, ..., n - 1` as a PEO, using scratch buffers
`(bufMsg, bufSort, bufScr)` in `O(sort(m))` I/Os.
Input: `(dirBase, twoM, bufMsg, bufSort, bufScr)`.
Output: `Option (Fin W × Fin W × Fin W)` (`none` if PEO, `some (i, j, k)` if not). -/
@[expose]
def emVerifyPEORelabeled {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) (Option (Fin W × Fin W × Fin W)) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let s1 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp =>
        let (dirBase, twoM, bufMsg, _, _) := inp
        (inp, (dirBase, finOfNat W (numBlocks B twoM.val), bufMsg,
          (none : Option (Fin W × Fin W))))).comp
      (((emScanMap (W := W) (M := M) (B := B) (by omega) (peoMsgStep (W := W))).first In).comp
        (EMProg.pure fun (inp, (_, msgLen)) => (inp, msgLen)))
  let s2 : EMProg W M B (In × Fin W) (In × Fin W) :=
    (EMProg.pure fun st =>
        let ((_, _, bufMsg, bufSort, bufScr), msgLen) := st
        (st, (bufMsg, finOfNat W (numBlocks B msgLen.val), bufScr, bufSort))).comp
      (((emSort (W := W) (M := M) (B := B) (leF0F1 (W := W))).first (In × Fin W)).comp
        (EMProg.pure fun (st, _) => st))
  let s3 : EMProg W M B (In × Fin W) (Option (Fin W × Fin W × Fin W)) :=
    (EMProg.pure fun ((dirBase, twoM, _, bufSort, bufScr), msgLen) =>
        (bufSort, finOfNat W (numBlocks B msgLen.val),
          dirBase, finOfNat W (numBlocks B twoM.val), bufScr,
          (none : Option (Fin W × Fin W × Fin W)))).comp
      ((emTwoStream (W := W) (M := M) (B := B) (by omega) (peoCheckStep (W := W))).comp
        (EMProg.pure fun (ans, _) => ans))
  s1.comp (s2.comp s3)

/-- **Operational Relabeled PEO Verification Theorem (`emVerifyPEORelabeled_run`)**: given
`dirEdgeArray W H` at `dirBase`, verifies `H.IsPerfectElimination (Equiv.refl (Fin n))` in at
most `12 * sortIO M B (2 * m)` I/Os (`O(sort(m))`, independent of `n`). -/
theorem emVerifyPEORelabeled_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnW : n < W) (hmW : 4 * H.edgeFinset.card < W)
    {dirBase bufMsg bufSort bufScr : Fin W}
    (hdisj :
      let S := numBlocks B (4 * H.edgeFinset.card)
      (bufMsg.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ bufMsg.val) ∧
      (bufSort.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ bufSort.val) ∧
      (bufScr.val + S ≤ dirBase.val ∨ dirBase.val + S ≤ bufScr.val) ∧
      (bufSort.val + S ≤ bufMsg.val ∨ bufMsg.val + S ≤ bufSort.val) ∧
      (bufScr.val + S ≤ bufMsg.val ∨ bufMsg.val + S ≤ bufScr.val) ∧
      (bufSort.val + S ≤ bufScr.val ∨ bufScr.val + S ≤ bufSort.val))
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hdir : DiskSlice cfg.disk B dirBase.val (dirEdgeArray W H)) :
    ∃ res cfg' io,
      (emVerifyPEORelabeled (W := W) (M := M) (B := B) hF).Run
        (dirBase, ⟨2 * H.edgeFinset.card, by omega⟩, bufMsg, bufSort, bufScr) cfg res cfg' io ∧
      io ≤ 12 * sortIO M B (2 * H.edgeFinset.card) ∧
      (res = none ↔ H.IsPerfectElimination (Equiv.refl (Fin n))) ∧
      (∀ iF jF kF, res = some (iF, jF, kF) →
        ∃ (i j k : Fin n), i.val = iF.val ∧ j.val = jF.val ∧ k.val = kF.val ∧
          i < j ∧ j < k ∧ H.Adj i j ∧ H.Adj i k ∧ ¬ H.Adj j k) ∧
      (∀ a,
        (a < bufMsg.val ∨ bufMsg.val + numBlocks B (2 * H.edgeFinset.card) ≤ a) →
        (a < bufSort.val ∨ bufSort.val + numBlocks B (2 * H.edgeFinset.card) ≤ a) →
        (a < bufScr.val ∨ bufScr.val + numBlocks B (2 * H.edgeFinset.card) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  set twoM := 2 * H.edgeFinset.card
  set fourM := 4 * H.edgeFinset.card
  dsimp only at hdisj
  rcases hdisj with ⟨hd_md, hd_sd, hd_rd, hd_sm, hd_rm, hd_sr⟩
  have hdl : (dirEdgeArray W H).length = twoM := dirEdgeArray_length W H
  have hnb2_4 : numBlocks B twoM ≤ numBlocks B fourM := numBlocks_mono (by omega)
  have hnbMW : numBlocks B twoM < W := by have := numBlocks_le_self (B := B) (N := twoM) hB; omega
  have hfnM : finOfNat W (numBlocks B twoM) = ⟨numBlocks B twoM, hnbMW⟩ := by
    ext; exact finOfNat_val hnbMW
  -- Step 1: emit messages via emScanMap
  obtain ⟨cfg₁, hrun₁, hds₁, hout₁⟩ := emScanMap_run hB (by omega) (peoMsgStep (W := W))
    (inBase := dirBase) (outBase := bufMsg) (xs := dirEdgeArray W H)
    (by rw [hdl]; omega)
    (by rw [hdl]; rcases hd_md with h | h <;> [left; right] <;> omega) none cfg hwf hdir
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  set msgs := (stepBlock (peoMsgStep (W := W)) none (dirEdgeArray W H)).2
  have hmsgs_le : msgs.length ≤ twoM := by
    rw [← hdl]; exact stepBlock_length_le (peoMsgStep (W := W)) none (dirEdgeArray W H)
  have hnbMsg_le : numBlocks B msgs.length ≤ numBlocks B twoM := numBlocks_mono hmsgs_le
  have hnbSum_le : numBlocks B (msgs.length + twoM) ≤ numBlocks B fourM :=
    numBlocks_mono (by omega)
  have hnbMsgW : numBlocks B msgs.length < W := by omega
  have hfnMsg : finOfNat W (numBlocks B msgs.length) = ⟨numBlocks B msgs.length, hnbMsgW⟩ := by
    ext; exact finOfNat_val hnbMsgW
  have hdir₁ : DiskSlice cfg₁.disk B dirBase.val (dirEdgeArray W H) := by
    refine hdir.frame_unchanged fun j hj => hout₁ _ ?_
    rw [hdl] at hj; rcases hd_md with h | h <;> [right; left] <;> omega
  -- Step 2: sort msgs by leF0F1 into bufSort
  obtain ⟨smsgs, cfg₂, io₂, hrun₂, hio₂, hperm, hpw, hds₂, hout₂⟩ :=
    emSort_run hB hF (leF0F1 (W := W)) leF0F1_trans leF0F1_total
      (inBase := bufMsg) (scratchBase := bufScr) (outBase := bufSort) (xs := msgs)
      (by omega)
      (by rcases hd_sm with h | h <;> [left; right] <;> omega)
      (by rcases hd_rm with h | h <;> [left; right] <;> omega)
      (by rcases hd_sr with h | h <;> [left; right] <;> omega)
      hwf₁ hds₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hsmsgs_len : smsgs.length = msgs.length := hperm.length_eq
  have hdir₂ : DiskSlice cfg₂.disk B dirBase.val (dirEdgeArray W H) := by
    refine hdir₁.frame_unchanged fun j hj => hout₂ _ ?_ ?_
    · rw [hdl] at hj; rcases hd_sd with h | h <;> [right; left] <;> omega
    · rw [hdl] at hj; rcases hd_rd with h | h <;> [right; left] <;> omega
  -- Step 3: two-stream check smsgs against dirEdgeArray W H
  have hspec := runTwoStream_peoCheck_spec smsgs (dirEdgeArray W H) hpw
    (dirEdgeArray_pairwise_strict hnW H)
  obtain ⟨cfg₃, hrun₃, _, hout₃⟩ := emTwoStream_run hB (by omega) (peoCheckStep (W := W))
    (baseL := bufSort) (baseR := dirBase) (outBase := bufScr)
    (xs := smsgs) (ys := dirEdgeArray W H)
    (by rw [hsmsgs_len, hdl]; omega)
    (by rw [hsmsgs_len, hdl]; rcases hd_sr with h | h <;> [right; left] <;> omega)
    (by rw [hsmsgs_len, hdl]; rcases hd_rd with h | h <;> [left; right] <;> omega)
    none cfg₂ hwf₂ hds₂ hdir₂
  set res := (runTwoStream (peoCheckStep (W := W)) none smsgs (dirEdgeArray W H)).1
  have hout3_nil : (runTwoStream (peoCheckStep (W := W)) none smsgs (dirEdgeArray W H)).2 = [] :=
    hspec.1
  -- Correctness of `res`
  have hiff_peo : res = none ↔ H.IsPerfectElimination (Equiv.refl (Fin n)) := by
    rw [isPerfectElimination_iff_minHigherAdj]
    constructor
    · intro hnone v hne u₀ x hx hxu₀
      have hmin_mem : u₀ ∈ higherNeighbors H (Equiv.refl (Fin n)) v := Finset.min'_mem _ hne
      rw [mem_higherNeighbors] at hmin_mem
      rw [mem_higherNeighbors] at hx ⊢
      have hu₀_le : ∀ w : Fin n, v < w → H.Adj v w → u₀ ≤ w := fun w hvw hadj =>
        Finset.min'_le _ w (mem_higherNeighbors.mpr ⟨hvw, hadj⟩)
      have hu₀_lt_x : u₀ < x := lt_of_le_of_ne (hu₀_le x hx.1 hx.2) hxu₀.symm
      have hmsg_mem : mkElem W u₀.val x.val v.val 0 ∈ smsgs := by
        rw [hperm.mem_iff]
        exact (stepBlock_peoMsgStep_dirEdge hnW H _).mpr
          ⟨v, u₀, x, hmin_mem.1, hu₀_lt_x, hmin_mem.2, hx.2, hu₀_le, rfl⟩
      obtain ⟨e, he, hf0, hf1⟩ := hspec.2.2 hnone _ hmsg_mem
      rw [mem_dirEdgeArray_iff] at he
      obtain ⟨a, b, hab, rfl⟩ := he
      have ha : a = u₀ := Fin.ext (by
        have h := congrArg Fin.val hf0
        simpa only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
          finOfNat_val (by omega : u₀.val < W)] using h)
      have hb : b = x := Fin.ext (by
        have h := congrArg Fin.val hf1
        simpa only [mkElem_eq_mk, finOfNat_val (by omega : b.val < W),
          finOfNat_val (by omega : x.val < W)] using h)
      exact ⟨hu₀_lt_x, by simpa [ha, hb] using hab⟩
    · intro hmin
      cases hres : res with
      | none => rfl
      | some triple =>
          exfalso
          rcases triple with ⟨vF, uF, xF⟩
          obtain ⟨msg, hmsg, hv, hu, hx, hnot⟩ := hspec.2.1 vF uF xF hres
          rw [hperm.mem_iff, stepBlock_peoMsgStep_dirEdge hnW H] at hmsg
          obtain ⟨v, u₀, x, hvu₀, hu₀x, hadj1, hadj2, hle, rfl⟩ := hmsg
          have hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty :=
            ⟨u₀, mem_higherNeighbors.mpr ⟨hvu₀, hadj1⟩⟩
          have hu₀_eq : u₀ = (higherNeighbors H (Equiv.refl (Fin n)) v).min' hne := by
            apply le_antisymm
            · have hm := mem_higherNeighbors.mp (Finset.min'_mem _ hne)
              exact hle _ hm.1 hm.2
            · exact Finset.min'_le _ u₀ (mem_higherNeighbors.mpr ⟨hvu₀, hadj1⟩)
          have hx_hi : x ∈ higherNeighbors H (Equiv.refl (Fin n)) v :=
            mem_higherNeighbors.mpr ⟨hvu₀.trans hu₀x, hadj2⟩
          have hx_ne : x ≠ (higherNeighbors H (Equiv.refl (Fin n)) v).min' hne := by
            rw [← hu₀_eq]; exact hu₀x.ne'
          have hadj_ux : H.Adj u₀ x := by
            have h := mem_higherNeighbors.mp (hmin v hne x hx_hi hx_ne)
            simpa [← hu₀_eq] using h.2
          exact hnot (mkElem W u₀.val x.val 0 0)
            ((mem_dirEdgeArray_iff H).mpr ⟨u₀, x, hadj_ux, rfl⟩)
            ⟨by rw [← hu]; rfl, by rw [← hx]; rfl⟩
  have hsome_spec : ∀ iF jF kF, res = some (iF, jF, kF) →
      ∃ (i j k : Fin n), i.val = iF.val ∧ j.val = jF.val ∧ k.val = kF.val ∧
        i < j ∧ j < k ∧ H.Adj i j ∧ H.Adj i k ∧ ¬ H.Adj j k := by
    intro iF jF kF hres
    obtain ⟨msg, hmsg, hi, hj, hk, hnot⟩ := hspec.2.1 iF jF kF hres
    rw [hperm.mem_iff, stepBlock_peoMsgStep_dirEdge hnW H] at hmsg
    obtain ⟨v, u₀, x, hvu₀, hu₀x, hadj1, hadj2, _, rfl⟩ := hmsg
    refine ⟨v, u₀, x, ?_, ?_, ?_, hvu₀, hu₀x, hadj1, hadj2, fun hadj_ux => ?_⟩
    · rw [← hi]; simp [finOfNat_val (by omega : v.val < W)]
    · rw [← hj]; simp [finOfNat_val (by omega : u₀.val < W)]
    · rw [← hk]; simp [finOfNat_val (by omega : x.val < W)]
    · exact hnot (mkElem W u₀.val x.val 0 0)
        ((mem_dirEdgeArray_iff H).mpr ⟨u₀, x, hadj_ux, rfl⟩)
        ⟨by rw [← hj]; rfl, by rw [← hk]; rfl⟩
  -- I/O bound
  have hio_tot : (numBlocks B twoM + numBlocks B msgs.length) +
      (io₂ + (numBlocks B msgs.length + numBlocks B twoM)) ≤ 12 * sortIO M B twoM := by
    have h1 : numBlocks B twoM ≤ sortIO M B twoM :=
      (numBlocks_le_scanIO B twoM).trans (scanIO_le_sortIO M B twoM)
    have h2 : sortIO M B msgs.length ≤ sortIO M B twoM := sortIO_mono hmsgs_le
    omega
  -- Wire operational run
  have hmsgs_len' : (stepBlock (peoMsgStep (W := W)) none (dirEdgeArray W H)).2.length =
      msgs.length := rfl
  have hrun₁' := hrun₁; simp only [hdl, hmsgs_len'] at hrun₁'
  have hrun₃' := hrun₃
  simp only [hsmsgs_len, hdl, hout3_nil, List.length_nil, numBlocks_zero, Nat.add_zero] at hrun₃'
  refine ⟨res, cfg₃, (numBlocks B twoM + numBlocks B msgs.length) +
    (io₂ + (numBlocks B msgs.length + numBlocks B twoM)), ?_, hio_tot, hiff_peo, hsome_spec,
    fun a hm hs hr => ?_⟩
  · dsimp only [emVerifyPEORelabeled]
    have hfnM' : finOfNat W (numBlocks B (2 * H.edgeFinset.card)) = ⟨numBlocks B twoM, hnbMW⟩ :=
      hfnM
    let inp0 := (dirBase, (⟨2 * H.edgeFinset.card, by omega⟩ : Fin W), bufMsg, bufSort, bufScr)
    let mlF : Fin W := ⟨msgs.length, by omega⟩
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, mlF)) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B twoM + numBlocks B msgs.length)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp0, hfnM']
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁')
          (EMProg.run_pure (fun p : (Fin W × Fin W × Fin W × Fin W × Fin W) ×
            (Option (Fin W × Fin W) × Fin W) => (p.1, p.2.2)) _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, mlF)) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, mlF, hfnMsg]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
      · rw [← Nat.zero_add (numBlocks B msgs.length + numBlocks B twoM)]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simp only [inp0, mlF, hfnMsg, hfnM']
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₂ hrun₃' (EMProg.run_pure _ _ cfg₃)
  · change a < bufMsg.val ∨ bufMsg.val + numBlocks B twoM ≤ a at hm
    change a < bufSort.val ∨ bufSort.val + numBlocks B twoM ≤ a at hs
    change a < bufScr.val ∨ bufScr.val + numBlocks B twoM ≤ a at hr
    rw [hout₃ a (by rw [hout3_nil, List.length_nil, numBlocks_zero]; omega),
      hout₂ a (by rcases hs with h | h <;> [left; right] <;> omega)
        (by rcases hr with h | h <;> [left; right] <;> omega),
      hout₁ a (by rcases hm with h | h <;> [left; right] <;> omega)]

/-- First-order EM program verifying whether an ordering `σ` (given as `rankArray W σ` at
`rankBase`) of `G` (given as `AdjRowRep` at `(ptrBase, edgeBase)`) is a PEO, using 5 contiguous
`S`-block scratch slots starting at `workBase` (`S = numBlocks B (n + 4 * m + 1)`).
Input: `(ptrBase, edgeBase, rankBase, n, twoM, workBase)`.
Output: `Option (Fin W × Fin W × Fin W)` (`none` if PEO, `some (i, j, k)` in `σ`-ranks if not). -/
@[expose]
def emVerifyPEO {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
      (Option (Fin W × Fin W × Fin W)) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let slot (wb n twoM : Fin W) (idx : ℕ) : Fin W :=
    finOfNat W (wb.val + idx * numBlocks B (n.val + 2 * twoM.val + 1))
  let s1 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (ptrBase, edgeBase, _, n, twoM, wb) := inp
        (inp, (ptrBase, finOfNat W (numBlocks B (n.val + 1)),
          edgeBase, finOfNat W (numBlocks B twoM.val), slot wb n twoM 0,
          (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      (((emTwoStream (W := W) (M := M) (B := B) (by omega) (matDirStep (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, _, rankBase, n, twoM, wb) := inp
        (inp, (slot wb n twoM 0, rankBase, n, twoM,
          slot wb n twoM 1, slot wb n twoM 2, slot wb n twoM 3, slot wb n twoM 4))).comp
      (((emRelabelDirEdges (W := W) (M := M) (B := B) hF).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  let s3 : EMProg W M B In (Option (Fin W × Fin W × Fin W)) :=
    (EMProg.pure fun inp =>
        let (_, _, _, n, twoM, wb) := inp
        (slot wb n twoM 4, twoM, slot wb n twoM 0, slot wb n twoM 1, slot wb n twoM 2)).comp
      (emVerifyPEORelabeled (W := W) (M := M) (B := B) hF)
  s1.comp (s2.comp s3)

/-- **Proposition 1 (`prop:peo`, `main.tex` L208–226)**: verifying whether a vertex ordering `σ`
(in particular any non-decreasing degree ordering `α`) of a graph `G` with `n` vertices and `m`
edges is a perfect elimination ordering requires `O(sort(n + m))` I/Os
(`≤ 36 * sortIO M B (n + 2 * m + 1)`), returning `none` iff `G.IsPerfectElimination σ`, else
three invalidating ranks `(i, j, k)` with `i < j < k`, `G.Adj (σ i) (σ j)`, `G.Adj (σ i) (σ k)`,
`¬ G.Adj (σ j) (σ k)`. -/
theorem prop_peo {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    {ptrBase edgeBase rankBase workBase : Fin W}
    (hworkW : workBase.val + 5 * numBlocks B (n + 4 * G.edgeFinset.card + 1) < W)
    (hnmW : n + 4 * G.edgeFinset.card + 1 < W)
    (hdisj_ptr : workBase.val + 5 * numBlocks B (n + 4 * G.edgeFinset.card + 1) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ workBase.val)
    (hdisj_edge : workBase.val + 5 * numBlocks B (n + 4 * G.edgeFinset.card + 1) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ workBase.val)
    (hdisj_rank : workBase.val + 5 * numBlocks B (n + 4 * G.edgeFinset.card + 1) ≤ rankBase.val ∨
      rankBase.val + numBlocks B n ≤ workBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val)
    (hrank : DiskSlice cfg.disk B rankBase.val (rankArray W σ)) :
    ∃ res cfg' io,
      (emVerifyPEO (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, rankBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, workBase)
        cfg res cfg' io ∧
      io ≤ 36 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      (res = none ↔ G.IsPerfectElimination σ) ∧
      (∀ iF jF kF, res = some (iF, jF, kF) →
        ∃ (i j k : Fin n), i.val = iF.val ∧ j.val = jF.val ∧ k.val = kF.val ∧
          i < j ∧ j < k ∧ G.Adj (σ i) (σ j) ∧ G.Adj (σ i) (σ k) ∧ ¬ G.Adj (σ j) (σ k)) ∧
      (∀ a, a < workBase.val ∨
        workBase.val + 5 * numBlocks B (n + 4 * G.edgeFinset.card + 1) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  set S := numBlocks B (n + 4 * G.edgeFinset.card + 1)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_4m : numBlocks B (4 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_mn : numBlocks B (2 * G.edgeFinset.card + n) ≤ S := numBlocks_mono (by omega)
  have hS_n1m : numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hslot : ∀ (k : ℕ) (hk : k ≤ 4), finOfNat W (workBase.val + k * S) =
      ⟨workBase.val + k * S, by have := Nat.mul_le_mul_right S hk; omega⟩ :=
    fun k hk => by ext; exact finOfNat_val (by have := Nat.mul_le_mul_right S hk; omega)
  let b0 : Fin W := ⟨workBase.val + 0 * S, by omega⟩
  let b1 : Fin W := ⟨workBase.val + 1 * S, by omega⟩
  let b2 : Fin W := ⟨workBase.val + 2 * S, by omega⟩
  let b3 : Fin W := ⟨workBase.val + 3 * S, by omega⟩
  let b4 : Fin W := ⟨workBase.val + 4 * S, by omega⟩
  -- Step 1: materialize dirEdgeArray W G at b0
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdir₁, hout₁⟩ :=
    emMaterializeDirEdges_run hB (by omega) G (by omega)
      (ptrBase := ptrBase) (edgeBase := edgeBase) (outBase := b0)
      (by dsimp only [b0]; rcases hdisj_ptr with h | h <;> [left; right] <;> omega)
      (by dsimp only [b0]; rcases hdisj_edge with h | h <;> [left; right] <;> omega)
      hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrank₁ : DiskSlice cfg₁.disk B rankBase.val (rankArray W σ) := by
    refine hrank.frame_unchanged fun j hj => hout₁ _ ?_
    rw [rankArray_length] at hj
    dsimp only [b0]; rcases hdisj_rank with h | h <;> [right; left] <;> omega
  -- Step 2: relabel dirEdgeArray W G -> dirEdgeArray W (G.comap σ) at b4
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdir₂, hout₂⟩ :=
    emRelabelDirEdges_run hB hF G σ (by omega)
      (dirBase := b0) (rankBase := rankBase) (buf1 := b1) (buf2 := b2)
      (bufScr := b3) (outBase := b4)
      (by
        dsimp only [b0, b1, b2, b3, b4]
        refine ⟨Or.inr (by omega), ?_, Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
          ?_, ?_, Or.inr (by omega), Or.inr (by omega)⟩
        · rcases hdisj_rank with h | h <;> [left; right] <;> omega
        · rcases hdisj_rank with h | h <;> [left; right] <;> omega
        · rcases hdisj_rank with h | h <;> [left; right] <;> omega)
      hwf₁ hdir₁ hrank₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  -- Step 3: verify PEO on H = G.comap σ
  have hcard_comap : (G.comap σ).edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  obtain ⟨res, cfg₃, io₃, hrun₃, hio₃, hiff₃, hsome₃, hout₃⟩ :=
    emVerifyPEORelabeled_run hB hF (G.comap σ) (by omega) (by rw [hcard_comap]; omega)
      (dirBase := b4) (bufMsg := b0) (bufSort := b1) (bufScr := b2)
      (by
        rw [hcard_comap]; dsimp only [b0, b1, b2, b4]
        exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
          Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩)
      hwf₂ hdir₂
  have hpeo_iff : (G.comap σ).IsPerfectElimination (Equiv.refl (Fin n)) ↔
      G.IsPerfectElimination σ := by
    simp [SimpleGraph.isPerfectElimination_iff]
  have hnb1W : numBlocks B (n + 1) < W := by
    have := numBlocks_le_self (B := B) (N := n + 1) hB; omega
  have hnbMW : numBlocks B (2 * G.edgeFinset.card) < W := by
    have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega
  have hfn1 : finOfNat W (numBlocks B (n + 1)) = ⟨numBlocks B (n + 1), hnb1W⟩ := by
    ext; exact finOfNat_val hnb1W
  have hfnM : finOfNat W (numBlocks B (2 * G.edgeFinset.card)) =
      ⟨numBlocks B (2 * G.edgeFinset.card), hnbMW⟩ := by
    ext; exact finOfNat_val hnbMW
  have hrun₃' : (emVerifyPEORelabeled (W := W) (M := M) (B := B) hF).Run
      (b4, ⟨2 * G.edgeFinset.card, by omega⟩, b0, b1, b2) cfg₂ res cfg₃ io₃ := by
    simpa only [hcard_comap] using hrun₃
  have hio_tot : io₁ + (io₂ + io₃) ≤ 36 * sortIO M B (n + 2 * G.edgeFinset.card + 1) := by
    have h1 : scanIO B (n + 2 * G.edgeFinset.card + 1) ≤
        sortIO M B (n + 2 * G.edgeFinset.card + 1) := scanIO_le_sortIO M B _
    have h2 : sortIO M B (2 * (G.comap σ).edgeFinset.card) ≤
        sortIO M B (n + 2 * G.edgeFinset.card + 1) := by
      rw [hcard_comap]; exact sortIO_mono (by omega)
    omega
  have hS_eq : numBlocks B (n + 2 * (2 * G.edgeFinset.card) + 1) = S := by
    have : n + 2 * (2 * G.edgeFinset.card) + 1 = n + 4 * G.edgeFinset.card + 1 := by omega
    rw [this]
  refine ⟨res, cfg₃, io₁ + (io₂ + io₃), ?_, hio_tot, hiff₃.trans hpeo_iff,
    fun iF jF kF hres => by
      obtain ⟨i, j, k, hi, hj, hk, hij, hjk, h1, h2, h3⟩ := hsome₃ iF jF kF hres
      exact ⟨i, j, k, hi, hj, hk, hij, hjk, h1, h2, h3⟩,
    fun a ha => ?_⟩
  · dsimp only [emVerifyPEO]
    let inp0 := (ptrBase, edgeBase, rankBase, (⟨n, by omega⟩ : Fin W),
      (⟨2 * G.edgeFinset.card, by omega⟩ : Fin W), workBase)
    have hs0 : finOfNat W (workBase.val + 0 * S) = b0 := hslot 0 (by omega)
    have hs1 : finOfNat W (workBase.val + 1 * S) = b1 := hslot 1 (by omega)
    have hs2 : finOfNat W (workBase.val + 2 * S) = b2 := hslot 2 (by omega)
    have hs3 : finOfNat W (workBase.val + 3 * S) = b3 := hslot 3 (by omega)
    have hs4 : finOfNat W (workBase.val + 4 * S) = b4 := hslot 4 (by omega)
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
    · rw [← Nat.zero_add io₁]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp0, hfn1, hfnM, hS_eq, hs0]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := inp0) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, hS_eq, hs0, hs1, hs2, hs3, hs4]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
      · rw [← Nat.zero_add io₃]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simp only [inp0, hS_eq, hs0, hs1, hs2, hs4]
        exact hrun₃'
  · rw [hout₃ a (by rw [hcard_comap]; dsimp only [b0]; omega)
        (by rw [hcard_comap]; dsimp only [b1]; omega)
        (by rw [hcard_comap]; dsimp only [b2]; omega),
      hout₂ a (by dsimp only [b1]; omega) (by dsimp only [b2]; omega)
        (by dsimp only [b3]; omega) (by dsimp only [b4]; omega),
      hout₁ a (by dsimp only [b0]; omega)]

end Papers.arxiv_2210_13057
