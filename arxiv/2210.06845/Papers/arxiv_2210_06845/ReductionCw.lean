/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.ReductionPoly

import CslibFrontier.Computability.PolyTime.CSP.Vars
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Linear Clique-Width Bound (`claim:cw-bound`)

This module proves the linear clique-width bound and combined Claim `claim:cw-bound`
(`main-homocliquewidth.tex:818-861`) of Ganian, Hamm, Korchemna, Okrasa, and Simonov
(`arXiv:2210.06845`):

* **`RedSetup.qcspToHomExt_linearCliqueWidth_le`** & **`RedSetup.qcspToHomExt_cwParam_le`**: for
  every $\varphi$, `(S.qcspToHomExt φ).graph.induced.linearCliqueWidth ≤ φ.numVars + (S.stride + 2)`
  and consequently `homExtCwParam (S.qcspToHomExt φ) ≤ φ.numVars + (S.stride + 2)`.
* **`RedSetup.claim_cw_bound`** (`\label{claim:cw-bound}`): combined polynomial-time and
  clique-width guarantee.
-/

public section

open Cslib.Complexity Cslib.Logic.PL Function PaperLib PaperLib.Computability
open PaperLib.SimpleGraph Set Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

namespace RedSetup

section CwBound

variable {V : Type} {H : _root_.SimpleGraph V}
  {F : SymmFactorization (ofSimpleGraph H)} {i : Fin F.m} {q : ℕ}
  (S : RedSetup F i q)

private def introStrideOps (n str : ℕ) :
    ∀ r : ℕ, r ≤ str → List (_root_.SimpleGraph.LcwOp (n + 1 + str))
  | 0, _ => []
  | r + 1, hr =>
      introStrideOps n str r (by omega) ++
        [_root_.SimpleGraph.LcwOp.intro ⟨n + 1 + r, by omega⟩]

private lemma foldl_introStrideOps (n str : ℕ) (st : _root_.SimpleGraph.LcwState (n + 1 + str)) :
    ∀ (r : ℕ) (hr : r ≤ str),
      let res := (introStrideOps n str r hr).foldl _root_.SimpleGraph.LcwState.step st
      res.size = st.size + r ∧
      (∀ u v, res.adj u v ↔ st.adj u v) ∧
      (∀ u < st.size, res.label u = st.label u) ∧
      (∀ (off : ℕ) (hoff : off < r),
        res.label (st.size + off) = some ⟨n + 1 + off, by omega⟩)
  | 0, _ => ⟨by simp [introStrideOps], fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | r + 1, hr => by
      obtain ⟨hsz, hadj, hlbl_old, hlbl_new⟩ := foldl_introStrideOps n str st r (by omega)
      simp only [introStrideOps, List.foldl_append, List.foldl_cons, List.foldl_nil,
        _root_.SimpleGraph.LcwState.step_intro]
      refine ⟨by omega, hadj, fun u hu ↦ ?_, fun off hoff ↦ ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hlbl_old u hu
      · by_cases heq : off = r
        · subst off
          rw [show st.size + r =
              ((introStrideOps n str r _).foldl _root_.SimpleGraph.LcwState.step st).size
            from hsz.symm, Function.update_self]
        · rw [Function.update_of_ne (by omega)]
          exact hlbl_new off (by omega)

private lemma foldl_joins_spec {K : ℕ} (js : List (_root_.SimpleGraph.LcwOp K))
    (st : _root_.SimpleGraph.LcwState K)
    (hjs : ∀ op ∈ js, ∃ a b hne, op = _root_.SimpleGraph.LcwOp.join a b hne) :
    (js.foldl _root_.SimpleGraph.LcwState.step st).size = st.size ∧
    (∀ u, (js.foldl _root_.SimpleGraph.LcwState.step st).label u = st.label u) ∧
    (∀ u v, (js.foldl _root_.SimpleGraph.LcwState.step st).adj u v ↔
      st.adj u v ∨ ∃ a b hne, _root_.SimpleGraph.LcwOp.join a b hne ∈ js ∧
        ((st.label u = some a ∧ st.label v = some b) ∨
         (st.label u = some b ∧ st.label v = some a))) := by
  induction js generalizing st with
  | nil => simp
  | cons op js ih =>
      obtain ⟨a, b, hne, rfl⟩ := hjs op List.mem_cons_self
      obtain ⟨hsz, hlbl, hadj⟩ := ih (st.step (.join a b hne))
        fun o ho ↦ hjs o (List.mem_cons_of_mem _ ho)
      refine ⟨hsz, hlbl, fun u v ↦ ?_⟩
      rw [List.foldl_cons, hadj u v]
      simp only [_root_.SimpleGraph.LcwState.step_join]
      constructor
      · rintro ((h | h) | ⟨a', b', hne', hmem, hpair⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, b, hne, List.mem_cons_self, h⟩
        · exact Or.inr ⟨a', b', hne', List.mem_cons_of_mem _ hmem, hpair⟩
      · rintro (h | ⟨a', b', hne', hmem, hpair⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hmem with heq | hmem
          · cases heq; exact Or.inl (Or.inr hpair)
          · exact Or.inr ⟨a', b', hne', hmem, hpair⟩

private def relabelWorkOps (n str : ℕ) (tgt : Fin str → Fin (n + 1 + str))
    (htgt : ∀ off, (tgt off).1 ≤ n) :
    ∀ r : ℕ, r ≤ str → List (_root_.SimpleGraph.LcwOp (n + 1 + str))
  | 0, _ => []
  | r + 1, hr =>
      let off : Fin str := ⟨r, hr⟩
      let src : Fin (n + 1 + str) := ⟨n + 1 + r, by omega⟩
      relabelWorkOps n str tgt htgt r (by omega) ++
        [_root_.SimpleGraph.LcwOp.relabel src (tgt off) (fun heq ↦ by
          have hv := congrArg Fin.val heq
          have := htgt off
          dsimp [src] at hv
          omega)]

private lemma foldl_relabelWorkOps (n str : ℕ) (tgt : Fin str → Fin (n + 1 + str))
    (htgt : ∀ off, (tgt off).1 ≤ n)
    (st : _root_.SimpleGraph.LcwState (n + 1 + str)) (base : ℕ)
    (hbase : ∀ u < base, ∀ l, st.label u = some l → l.1 ≤ n)
    (hwork : ∀ off : Fin str, st.label (base + off.1) = some ⟨n + 1 + off.1, by omega⟩) :
    ∀ (r : ℕ) (hr : r ≤ str),
      let res := (relabelWorkOps n str tgt htgt r hr).foldl _root_.SimpleGraph.LcwState.step st
      res.size = st.size ∧
      (∀ u v, res.adj u v ↔ st.adj u v) ∧
      (∀ u < base, res.label u = st.label u) ∧
      (∀ (off : Fin str),
        res.label (base + off.1) =
          if off.1 < r then some (tgt off) else some ⟨n + 1 + off.1, by omega⟩)
  | 0, _ => ⟨rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun off ↦ by simp [relabelWorkOps, hwork off]⟩
  | r + 1, hr => by
      obtain ⟨hsz, hadj, hlbl_old, hlbl_w⟩ :=
        foldl_relabelWorkOps n str tgt htgt st base hbase hwork r (by omega)
      simp only [relabelWorkOps, List.foldl_append, List.foldl_cons, List.foldl_nil,
        _root_.SimpleGraph.LcwState.step_relabel]
      refine ⟨hsz, hadj, fun u hu ↦ ?_, fun off ↦ ?_⟩
      · rw [hlbl_old u hu]
        rcases hlu : st.label u with _ | l
        · simp
        · have hle := hbase u hu l hlu
          have hne : l ≠ ⟨n + 1 + r, by omega⟩ := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp [hne]
      · rw [hlbl_w off]
        by_cases hlt : off.1 < r
        · have hlt1 : off.1 < r + 1 := by omega
          have hle := htgt off
          have hne : tgt off ≠ ⟨n + 1 + r, by omega⟩ := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp [hlt, hlt1, hne]
        · by_cases heq : off.1 = r
          · have hlt1 : off.1 < r + 1 := by omega
            have hoff_eq : off = ⟨r, hr⟩ := Fin.ext heq
            subst hoff_eq
            simp [hlt1]
          · have hnl1 : ¬ off.1 < r + 1 := by omega
            have hne_f : (⟨n + 1 + off.1, by omega⟩ : Fin (n + 1 + str)) ≠
                ⟨n + 1 + r, by omega⟩ := fun h ↦ by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hlt, hnl1, hne_f]

private theorem buildMainHomExt_hasLinearCliqueWidth (φ : CSP (List (List ℕ)) ℕ) :
    (S.buildMainHomExt φ.denseRelabel).graph.induced.HasLinearCliqueWidth
      (φ.numVars + 1 + S.stride) := by
  classical
  let φ' := φ.denseRelabel
  let m := φ'.length
  let n := φ.numVars
  have hn_eq : φ'.numVars = n := CSP.numVars_denseRelabel φ
  let L := m * (n * S.rI + 1)
  have hL_eq : m * (φ'.numVars * S.rI + 1) = L := by rw [hn_eq]
  let K := n + 1 + S.stride
  let varLbl (x : Fin n) : Fin K := ⟨x.1, by omega⟩
  let doneLbl : Fin K := ⟨n, by omega⟩
  let workLbl (off : Fin S.stride) : Fin K := ⟨n + 1 + off.1, by omega⟩
  have hvar_lt_c : ∀ {c : Constraint (List (List ℕ)) ℕ}, c ∈ φ' →
      ∀ {s : ℕ}, s < (clauseVars c).length → (clauseVars c).getD s 0 < n := by
    intro c hc s hs
    have hx_mem_cv : (clauseVars c).getD s 0 ∈ clauseVars c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
      exact List.getElem_mem hs
    have hx_sc : (clauseVars c).getD s 0 ∈ c.scope := mem_clauseVars.mp hx_mem_cv
    have hx_vars : (clauseVars c).getD s 0 ∈ φ'.vars.toFinset :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hx_sc⟩)
    rwa [CSP.vars_denseRelabel_toFinset, Finset.mem_range] at hx_vars
  let isActV (c : Constraint (List (List ℕ)) ℕ) (off : Fin S.stride) (x : Fin n) : Prop :=
    ∃ (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI),
      S.activeV c s k d = true ∧ S.vOff (S.tripleIdx s k d) = off.1 ∧
        (clauseVars c).getD s.1 0 = x.1
  have isActV_unique : ∀ {c off x₁ x₂}, isActV c off x₁ → isActV c off x₂ → x₁ = x₂ := by
    rintro c off x₁ x₂ ⟨s₁, k₁, d₁, _, hv1, hx1⟩ ⟨s₂, k₂, d₂, _, hv2, hx2⟩
    obtain ⟨rfl, _, _⟩ := S.tripleIdx_inj (S.vOff_inj (hv1.trans hv2.symm))
    exact Fin.ext (hx1.symm.trans hx2)
  let tgtLbl (c : Constraint (List (List ℕ)) ℕ) (off : Fin S.stride) : Fin K :=
    if hex : ∃ x : Fin n, isActV c off x then varLbl (Classical.choose hex) else doneLbl
  have htgt_le : ∀ c off, (tgtLbl c off).1 ≤ n := by
    intro c off; dsimp [tgtLbl]
    split_ifs with hex <;> [exact (Classical.choose hex).isLt.le; exact le_rfl]
  have htgt_eq_varLbl_iff : ∀ c off (x : Fin n), tgtLbl c off = varLbl x ↔ isActV c off x := by
    intro c off x
    dsimp [tgtLbl]
    split_ifs with hex
    · constructor
      · intro heq
        have hx_eq : Classical.choose hex = x :=
          Fin.ext (by simpa [varLbl] using congrArg Fin.val heq)
        exact hx_eq ▸ Classical.choose_spec hex
      · intro hx
        congr 1
        exact isActV_unique (Classical.choose_spec hex) hx
    · constructor
      · intro heq
        have hv := congrArg Fin.val heq
        dsimp [doneLbl, varLbl] at hv
        exact absurd hv x.isLt.ne'
      · intro hx
        exact (hex ⟨x, hx⟩).elim
  let intraJoins (c : Constraint (List (List ℕ)) ℕ) : List (_root_.SimpleGraph.LcwOp K) :=
    (S.iterEdges c 0).filterMap fun e ↦
      if h : e.1 < S.stride ∧ e.2 < S.stride ∧ e.1 ≠ e.2 then
        some (.join (workLbl ⟨e.1, h.1⟩) (workLbl ⟨e.2, h.2.1⟩) (fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp [workLbl] at hv; exact h.2.2 (by omega)))
      else none
  let crossJoinsIter (c : Constraint (List (List ℕ)) ℕ) : List (_root_.SimpleGraph.LcwOp K) :=
    (List.finRange q).flatMap fun s₂ ↦
      (List.finRange (S.B ^ q)).flatMap fun k₂ ↦
        (List.finRange S.rI).filterMap fun d₂ ↦
          if S.activeU c s₂ k₂ d₂ then
            if hx : (clauseVars c).getD s₂.1 0 < n then
              let uo : Fin S.stride :=
                ⟨S.uOff (S.tripleIdx s₂ k₂ d₂), S.uOff_lt_stride _⟩
              some (.join (workLbl uo) (varLbl ⟨(clauseVars c).getD s₂.1 0, hx⟩) (fun heq ↦ by
                have hv := congrArg Fin.val heq; dsimp [workLbl, varLbl] at hv; omega))
            else none
          else none
  let iterOps (j : ℕ) : List (_root_.SimpleGraph.LcwOp K) :=
    let c := φ'.getD (j % m) ⟨[], []⟩
    introStrideOps n S.stride S.stride le_rfl ++
      intraJoins c ++
      crossJoinsIter c ++
      relabelWorkOps n S.stride (tgtLbl c) (htgt_le c) S.stride le_rfl
  let prefAdj (J : ℕ) (u v : ℕ) : Prop :=
    u ≠ v ∧ u < J * S.stride ∧ v < J * S.stride ∧
      (((∃ j < J, (u, v) ∈ S.iterEdges (φ'.getD (j % m) ⟨[], []⟩) j ∨
          (v, u) ∈ S.iterEdges (φ'.getD (j % m) ⟨[], []⟩) j)) ∨
       (∃ j₁ j₂, j₁ < j₂ ∧ j₂ < J ∧
         ((∃ s₁ k₁ d₁ s₂ k₂ d₂,
            S.activeV (φ'.getD (j₁ % m) ⟨[], []⟩) s₁ k₁ d₁ = true ∧
            S.activeU (φ'.getD (j₂ % m) ⟨[], []⟩) s₂ k₂ d₂ = true ∧
            (clauseVars (φ'.getD (j₁ % m) ⟨[], []⟩)).getD s₁.1 0 =
              (clauseVars (φ'.getD (j₂ % m) ⟨[], []⟩)).getD s₂.1 0 ∧
            ((u = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) ∧
              v = j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂)) ∨
             (v = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) ∧
              u = j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂)))))))
  have hstr_pos := S.stride_pos
  have hInv : ∀ (J : ℕ), J ≤ L →
      let ops := (List.range J).flatMap iterOps
      let st := _root_.SimpleGraph.LcwState.run ops
      st.size = J * S.stride ∧
      (∀ u < J * S.stride, ∃ l, st.label u = some l ∧ l.1 ≤ n) ∧
      (∀ u < J * S.stride, ∀ x : Fin n,
        st.label u = some (varLbl x) ↔
          isActV (φ'.getD ((u / S.stride) % m) ⟨[], []⟩) ⟨u % S.stride, Nat.mod_lt u hstr_pos⟩ x) ∧
      (∀ u v, st.adj u v ↔ prefAdj J u v) := by
    intro J
    induction J with
    | zero =>
        intro _
        refine ⟨by simp, fun _ h ↦ absurd h (by simp), fun _ h ↦ absurd h (by simp),
          fun u v ↦ ?_⟩
        simp [prefAdj]
    | succ J ih =>
        intro hJL
        have hJ_lt : J < L := hJL
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := by omega
          simp [L, this] at hJ_lt
        have hcJ_mem : φ'.getD (J % m) ⟨[], []⟩ ∈ φ' := by
          have hrm : J % m < m := Nat.mod_lt J hm_pos
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrm, Option.getD_some]
          exact List.getElem_mem hrm
        obtain ⟨hsz0, hle0, hvar0, hadj0⟩ := ih (Nat.le_of_succ_le hJL)
        set st₀ := _root_.SimpleGraph.LcwState.run ((List.range J).flatMap iterOps)
        have hwf0 := _root_.SimpleGraph.LcwState.isWellFormed_run ((List.range J).flatMap iterOps)
        set c := φ'.getD (J % m) ⟨[], []⟩
        let st₁ := (introStrideOps n S.stride S.stride le_rfl).foldl
          _root_.SimpleGraph.LcwState.step st₀
        let st₂ := (intraJoins c).foldl _root_.SimpleGraph.LcwState.step st₁
        let st₃ := (crossJoinsIter c).foldl _root_.SimpleGraph.LcwState.step st₂
        let st₄ := (relabelWorkOps n S.stride (tgtLbl c) (htgt_le c) S.stride le_rfl).foldl
          _root_.SimpleGraph.LcwState.step st₃
        have hrun_succ : _root_.SimpleGraph.LcwState.run ((List.range (J + 1)).flatMap iterOps) =
            st₄ := by
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, _root_.SimpleGraph.LcwState.run, List.foldl_append, iterOps]
          rfl
        obtain ⟨hsz1, hadj1, hlbl1_old, hlbl1_new⟩ :=
          foldl_introStrideOps n S.stride st₀ S.stride le_rfl
        have hintra_j : ∀ op ∈ intraJoins c,
            ∃ a b hne, op = _root_.SimpleGraph.LcwOp.join a b hne := by
          intro op hop
          rw [List.mem_filterMap] at hop
          obtain ⟨e, _, hif⟩ := hop
          split_ifs at hif with h
          exact ⟨_, _, _, (Option.some.inj hif).symm⟩
        obtain ⟨hsz2, hlbl2, hadj2⟩ := foldl_joins_spec (intraJoins c) st₁ hintra_j
        have hcross_j : ∀ op ∈ crossJoinsIter c,
            ∃ a b hne, op = _root_.SimpleGraph.LcwOp.join a b hne := by
          intro op hop
          simp only [crossJoinsIter, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_filterMap] at hop
          obtain ⟨s₂, k₂, d₂, hif⟩ := hop
          split_ifs at hif
          exact ⟨_, _, _, (Option.some.inj hif).symm⟩
        obtain ⟨hsz3, hlbl3, hadj3⟩ := foldl_joins_spec (crossJoinsIter c) st₂ hcross_j
        have hst3_base : ∀ u < J * S.stride, ∀ l, st₃.label u = some l → l.1 ≤ n := by
          intro u hu l hl
          rw [hlbl3, hlbl2, hlbl1_old u (hsz0 ▸ hu)] at hl
          obtain ⟨l', hl', hle'⟩ := hle0 u hu
          rw [hl'] at hl
          exact (Option.some.inj hl) ▸ hle'
        have hst3_work : ∀ off : Fin S.stride,
            st₃.label (J * S.stride + off.1) = some (workLbl off) := by
          intro off
          rw [hlbl3, hlbl2, show J * S.stride = st₀.size from hsz0.symm]
          exact hlbl1_new off.1 off.isLt
        obtain ⟨hsz4, hadj4, hlbl4_old, hlbl4_w⟩ :=
          foldl_relabelWorkOps n S.stride (tgtLbl c) (htgt_le c) st₃ (J * S.stride)
            hst3_base hst3_work S.stride le_rfl
        have hsz_tot : st₄.size = (J + 1) * S.stride := by
          rw [hsz4, hsz3, hsz2, hsz1, hsz0]; ring
        have hwork_iff : ∀ u (off : Fin S.stride),
            st₁.label u = some (workLbl off) ↔ u = J * S.stride + off.1 := by
          intro u off
          constructor
          · intro hl
            by_cases hu_old : u < J * S.stride
            · rw [hlbl1_old u (hsz0 ▸ hu_old)] at hl
              obtain ⟨l', hl', hle'⟩ := hle0 u hu_old
              rw [hl'] at hl
              have hv := congrArg Fin.val (Option.some.inj hl)
              dsimp [workLbl] at hv; omega
            · by_cases hu_new : u < (J + 1) * S.stride
              · have hoff' : u - J * S.stride < S.stride := by
                  have : (J + 1) * S.stride = J * S.stride + S.stride := by ring
                  omega
                have hu_eq : u = st₀.size + (u - J * S.stride) := by omega
                rw [hu_eq, hlbl1_new _ hoff'] at hl
                have hv := congrArg Fin.val (Option.some.inj hl)
                dsimp [workLbl] at hv
                omega
              · have hwf1 := _root_.SimpleGraph.LcwState.isWellFormed_foldl hwf0
                  (introStrideOps n S.stride S.stride le_rfl)
                have hge_sz : st₁.size ≤ u := by
                  rw [hsz1, hsz0]
                  have hmul : (J + 1) * S.stride = J * S.stride + S.stride := by ring
                  omega
                have hnone := hwf1.2.2.1 u hge_sz
                rw [hnone] at hl; cases hl
          · rintro rfl
            rw [show J * S.stride = st₀.size from hsz0.symm]
            exact hlbl1_new off.1 off.isLt
        have hvar_st2_iff : ∀ u (x : Fin n),
            st₂.label u = some (varLbl x) ↔ u < J * S.stride ∧ st₀.label u = some (varLbl x) := by
          intro u x
          rw [hlbl2]
          by_cases hu : u < J * S.stride
          · rw [hlbl1_old u (hsz0 ▸ hu)]
            simp [hu]
          · refine ⟨fun hl ↦ ?_, fun h ↦ (hu h.1).elim⟩
            by_cases hu2 : u < (J + 1) * S.stride
            · have hoff' : u - J * S.stride < S.stride := by
                have : (J + 1) * S.stride = J * S.stride + S.stride := by ring
                omega
              have hu_eq : u = st₀.size + (u - J * S.stride) := by omega
              rw [hu_eq, hlbl1_new _ hoff'] at hl
              have hv := congrArg Fin.val (Option.some.inj hl)
              dsimp [varLbl] at hv; have := x.isLt; omega
            · have hwf1 := _root_.SimpleGraph.LcwState.isWellFormed_foldl hwf0
                (introStrideOps n S.stride S.stride le_rfl)
              have hge_sz : st₁.size ≤ u := by
                rw [hsz1, hsz0]
                have hmul : (J + 1) * S.stride = J * S.stride + S.stride := by ring
                omega
              have hnone := hwf1.2.2.1 u hge_sz
              rw [hnone] at hl; cases hl
        dsimp only
        rw [hrun_succ]
        refine ⟨hsz_tot, ?_, ?_, ?_⟩
        · intro u hu
          by_cases hu0 : u < J * S.stride
          · rw [hlbl4_old u hu0, hlbl3, hlbl2, hlbl1_old u (hsz0 ▸ hu0)]
            exact hle0 u hu0
          · have hoff : u - J * S.stride < S.stride := by
              have : (J + 1) * S.stride = J * S.stride + S.stride := by ring
              omega
            have hu_eq : u = J * S.stride + (u - J * S.stride) := by omega
            rw [hu_eq, hlbl4_w ⟨u - J * S.stride, hoff⟩]
            simp only [hoff, ↓reduceIte]
            exact ⟨_, rfl, htgt_le c _⟩
        · intro u hu x
          by_cases hu0 : u < J * S.stride
          · rw [hlbl4_old u hu0, hlbl3, hlbl2, hlbl1_old u (hsz0 ▸ hu0)]
            exact hvar0 u hu0 x
          · set rem := u - J * S.stride
            have hoff : rem < S.stride := by
              have : (J + 1) * S.stride = J * S.stride + S.stride := by ring
              omega
            have hu_eq : u = J * S.stride + rem := by omega
            have hu_eq' : u = S.stride * J + rem := by linarith [mul_comm J S.stride]
            have hdiv : u / S.stride = J := by
              rw [hu_eq', Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt hoff, add_zero]
            have hmod : u % S.stride = rem := by
              rw [hu_eq', Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
            have hfin_mod : (⟨u % S.stride, Nat.mod_lt u hstr_pos⟩ : Fin S.stride) =
                ⟨rem, hoff⟩ := Fin.ext hmod
            conv_lhs => rw [hu_eq]
            rw [hlbl4_w ⟨rem, hoff⟩, hdiv, hfin_mod]
            simp only [hoff, ↓reduceIte, Option.some.injEq]
            exact htgt_eq_varLbl_iff c ⟨rem, hoff⟩ x
        · intro u v
          rw [hadj4, hadj3, hadj2, hadj1, hadj0]
          have hintra_iff : (∃ a b hne, _root_.SimpleGraph.LcwOp.join a b hne ∈ intraJoins c ∧
              ((st₁.label u = some a ∧ st₁.label v = some b) ∨
               (st₁.label u = some b ∧ st₁.label v = some a))) ↔
              (u ≠ v ∧ J * S.stride ≤ u ∧ u < (J + 1) * S.stride ∧
                J * S.stride ≤ v ∧ v < (J + 1) * S.stride ∧
                ((u, v) ∈ S.iterEdges c J ∨ (v, u) ∈ S.iterEdges c J)) := by
            have hmulJ : (J + 1) * S.stride = J * S.stride + S.stride := by ring
            constructor
            · rintro ⟨a, b, _, hmem, hpair⟩
              rw [List.mem_filterMap] at hmem
              obtain ⟨e, he0, hif⟩ := hmem
              split_ifs at hif with he_b
              obtain ⟨rfl, rfl⟩ := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
              rw [hwork_iff, hwork_iff, hwork_iff, hwork_iff] at hpair
              dsimp only at hpair
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · refine ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ?_⟩
                rw [S.iterEdges_eq_map_zero]
                exact List.mem_map.mpr ⟨e, he0, rfl⟩
              · refine ⟨by omega, by omega, by omega, by omega, by omega, Or.inr ?_⟩
                rw [S.iterEdges_eq_map_zero]
                exact List.mem_map.mpr ⟨e, he0, rfl⟩
            · rintro ⟨huv_ne, hu_ge, hu_lt, hv_ge, hv_lt, heJ | heJ⟩
              · rw [S.iterEdges_eq_map_zero, List.mem_map] at heJ
                obtain ⟨e, he0, he_eq⟩ := heJ
                obtain ⟨he1_lt, he2_lt⟩ := S.iterEdges0_lt_stride c he0
                obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj he_eq
                have he12_ne : e.1 ≠ e.2 := by omega
                have hcond : e.1 < S.stride ∧ e.2 < S.stride ∧ e.1 ≠ e.2 :=
                  ⟨he1_lt, he2_lt, he12_ne⟩
                refine ⟨workLbl ⟨e.1, he1_lt⟩, workLbl ⟨e.2, he2_lt⟩,
                  fun h ↦ he12_ne (by have hv := congrArg Fin.val h; dsimp [workLbl] at hv; omega),
                  List.mem_filterMap.mpr ⟨e, he0, by simp [hcond]⟩,
                  Or.inl ⟨(hwork_iff u ⟨e.1, he1_lt⟩).mpr hu_eq.symm,
                    (hwork_iff v ⟨e.2, he2_lt⟩).mpr hv_eq.symm⟩⟩
              · rw [S.iterEdges_eq_map_zero, List.mem_map] at heJ
                obtain ⟨e, he0, he_eq⟩ := heJ
                obtain ⟨he1_lt, he2_lt⟩ := S.iterEdges0_lt_stride c he0
                obtain ⟨hv_eq, hu_eq⟩ := Prod.mk.inj he_eq
                have he12_ne : e.1 ≠ e.2 := by omega
                have hcond : e.1 < S.stride ∧ e.2 < S.stride ∧ e.1 ≠ e.2 :=
                  ⟨he1_lt, he2_lt, he12_ne⟩
                refine ⟨workLbl ⟨e.1, he1_lt⟩, workLbl ⟨e.2, he2_lt⟩,
                  fun h ↦ he12_ne (by have hv := congrArg Fin.val h; dsimp [workLbl] at hv; omega),
                  List.mem_filterMap.mpr ⟨e, he0, by simp [hcond]⟩,
                  Or.inr ⟨(hwork_iff u ⟨e.2, he2_lt⟩).mpr hu_eq.symm,
                    (hwork_iff v ⟨e.1, he1_lt⟩).mpr hv_eq.symm⟩⟩
          have hcross_iff : (∃ a b hne, _root_.SimpleGraph.LcwOp.join a b hne ∈ crossJoinsIter c ∧
              ((st₂.label u = some a ∧ st₂.label v = some b) ∨
               (st₂.label u = some b ∧ st₂.label v = some a))) ↔
              ∃ j₁ < J, ∃ s₁ k₁ d₁ s₂ k₂ d₂,
                S.activeV (φ'.getD (j₁ % m) ⟨[], []⟩) s₁ k₁ d₁ = true ∧
                S.activeU c s₂ k₂ d₂ = true ∧
                (clauseVars (φ'.getD (j₁ % m) ⟨[], []⟩)).getD s₁.1 0 =
                  (clauseVars c).getD s₂.1 0 ∧
                ((u = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) ∧
                  v = J * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂)) ∨
                 (v = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) ∧
                  u = J * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂))) := by
            constructor
            · rintro ⟨a, b, _, hmem, hpair⟩
              simp only [crossJoinsIter, List.mem_flatMap, List.mem_finRange, true_and,
                List.mem_filterMap] at hmem
              obtain ⟨s₂, k₂, d₂, hif⟩ := hmem
              split_ifs at hif with hact2 hx_lt
              obtain ⟨rfl, rfl⟩ := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
              rcases hpair with ⟨hu_w, hv_v⟩ | ⟨hu_v, hv_w⟩
              · rw [hlbl2, hwork_iff] at hu_w
                obtain ⟨hv_ltJ, hv_lbl⟩ := (hvar_st2_iff v _).mp hv_v
                rw [hvar0 v hv_ltJ] at hv_lbl
                obtain ⟨s₁, k₁, d₁, hact1, hvoff1, hvar1⟩ := hv_lbl
                let j₁ := v / S.stride
                have hj₁_lt : j₁ < J := (Nat.div_lt_iff_lt_mul hstr_pos).mpr hv_ltJ
                have hv_eq : v = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) := by
                  dsimp only at hvoff1
                  dsimp only [j₁]
                  linarith [Nat.div_add_mod v S.stride, mul_comm S.stride (v / S.stride)]
                exact ⟨j₁, hj₁_lt, s₁, k₁, d₁, s₂, k₂, d₂, hact1, hact2, hvar1,
                  Or.inr ⟨hv_eq, hu_w⟩⟩
              · rw [hlbl2, hwork_iff] at hv_w
                obtain ⟨hu_ltJ, hu_lbl⟩ := (hvar_st2_iff u _).mp hu_v
                rw [hvar0 u hu_ltJ] at hu_lbl
                obtain ⟨s₁, k₁, d₁, hact1, hvoff1, hvar1⟩ := hu_lbl
                let j₁ := u / S.stride
                have hj₁_lt : j₁ < J := (Nat.div_lt_iff_lt_mul hstr_pos).mpr hu_ltJ
                have hu_eq : u = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) := by
                  dsimp only at hvoff1
                  dsimp only [j₁]
                  linarith [Nat.div_add_mod u S.stride, mul_comm S.stride (u / S.stride)]
                exact ⟨j₁, hj₁_lt, s₁, k₁, d₁, s₂, k₂, d₂, hact1, hact2, hvar1,
                  Or.inl ⟨hu_eq, hv_w⟩⟩
            · rintro ⟨j₁, hj₁_lt, s₁, k₁, d₁, s₂, k₂, d₂, hact1, hact2, hvar_eq, hdir⟩
              have hs2_lt : s₂.1 < (clauseVars c).length :=
                ((S.activeU_eq_true_iff _ _ _ _).mp hact2).1
              have hx_lt : (clauseVars c).getD s₂.1 0 < n := hvar_lt_c hcJ_mem hs2_lt
              let xFin : Fin n := ⟨(clauseVars c).getD s₂.1 0, hx_lt⟩
              let uo : Fin S.stride := ⟨S.uOff (S.tripleIdx s₂ k₂ d₂), S.uOff_lt_stride _⟩
              have hne_lbl : workLbl uo ≠ varLbl xFin := fun h ↦ by
                have hv := congrArg Fin.val h; dsimp [workLbl, varLbl] at hv; omega
              have hj_mem : _root_.SimpleGraph.LcwOp.join (workLbl uo) (varLbl xFin) hne_lbl ∈
                  crossJoinsIter c := by
                simp only [crossJoinsIter, List.mem_flatMap, List.mem_finRange, true_and,
                  List.mem_filterMap]
                exact ⟨s₂, k₂, d₂, by rw [ite_eq_left hact2, dite_eq_left hx_lt]⟩
              have hvoff_lt := S.vOff_lt_stride (S.tripleIdx s₁ k₁ d₁)
              have hw1_lt : j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) < J * S.stride := by
                calc j₁ * S.stride + S.vOff _ < j₁ * S.stride + S.stride :=
                      Nat.add_lt_add_left hvoff_lt _
                  _ = (j₁ + 1) * S.stride := by ring
                  _ ≤ J * S.stride := Nat.mul_le_mul_right _ (by omega)
              have hw1_div : (j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁)) / S.stride = j₁ := by
                rw [mul_comm j₁ _, Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt hvoff_lt, add_zero]
              have hw1_mod : (j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁)) % S.stride =
                  S.vOff (S.tripleIdx s₁ k₁ d₁) := by
                rw [mul_comm j₁ _, Nat.mul_add_mod, Nat.mod_eq_of_lt hvoff_lt]
              have hw1_lbl : st₂.label (j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁)) =
                  some (varLbl xFin) := by
                rw [hvar_st2_iff]
                refine ⟨hw1_lt, (hvar0 _ hw1_lt xFin).mpr ?_⟩
                rw [hw1_div]
                exact ⟨s₁, k₁, d₁, hact1, hw1_mod.symm, hvar_eq⟩
              have hw2_lbl : st₂.label (J * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂)) =
                  some (workLbl uo) := by
                rw [hlbl2, hwork_iff]
              rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨workLbl uo, varLbl xFin, hne_lbl, hj_mem, Or.inr ⟨hw1_lbl, hw2_lbl⟩⟩
              · exact ⟨workLbl uo, varLbl xFin, hne_lbl, hj_mem, Or.inl ⟨hw2_lbl, hw1_lbl⟩⟩
          rw [hintra_iff, hcross_iff]
          have hmulJ : (J + 1) * S.stride = J * S.stride + S.stride := by ring
          constructor
          · rintro ((hp0 | ⟨hne, hu1, hu2, hv1, hv2, heJ⟩) |
              ⟨j₁, hj₁J, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hveq, hdir⟩)
            · obtain ⟨hne, huJ, hvJ, hor⟩ := hp0
              refine ⟨hne, by omega, by omega, ?_⟩
              rcases hor with ⟨j, hjJ, hej⟩ | ⟨j₁, j₂, h12, h2J, hex⟩
              · exact Or.inl ⟨j, Nat.lt_succ_of_lt hjJ, hej⟩
              · exact Or.inr ⟨j₁, j₂, h12, Nat.lt_succ_of_lt h2J, hex⟩
            · exact ⟨hne, hu2, hv2, Or.inl ⟨J, Nat.lt_succ_self J, heJ⟩⟩
            · have hv1_lt := S.vOff_lt_stride (S.tripleIdx s₁ k₁ d₁)
              have hu2_lt := S.uOff_lt_stride (S.tripleIdx s₂ k₂ d₂)
              have hb1 : j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) < J * S.stride := by
                calc j₁ * S.stride + S.vOff _ < j₁ * S.stride + S.stride :=
                      Nat.add_lt_add_left hv1_lt _
                  _ = (j₁ + 1) * S.stride := by ring
                  _ ≤ J * S.stride := Nat.mul_le_mul_right _ (by omega)
              have hb2 : J * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂) < (J + 1) * S.stride := by
                omega
              rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hb2, Or.inr ⟨j₁, J, hj₁J, Nat.lt_succ_self J,
                  s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hveq, Or.inl ⟨rfl, rfl⟩⟩⟩
              · exact ⟨by omega, hb2, by omega, Or.inr ⟨j₁, J, hj₁J, Nat.lt_succ_self J,
                  s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hveq, Or.inr ⟨rfl, rfl⟩⟩⟩
          · rintro ⟨hne, hu_lt, hv_lt, ⟨j, hj_succ, hej⟩ | ⟨j₁, j₂, h12, h2_succ, hex⟩⟩
            · by_cases hjJ : j < J
              · have hbounds : u < J * S.stride ∧ v < J * S.stride := by
                  rcases hej with he | he <;>
                  · rw [S.iterEdges_eq_map_zero, List.mem_map] at he
                    obtain ⟨e, he0, heq⟩ := he
                    obtain ⟨h1, h2⟩ := S.iterEdges0_lt_stride _ he0
                    obtain ⟨hA, hB⟩ := Prod.mk.inj heq
                    have hcap : (j + 1) * S.stride ≤ J * S.stride :=
                      Nat.mul_le_mul_right _ (by omega)
                    have : j * S.stride + S.stride = (j + 1) * S.stride := by ring
                    exact ⟨by omega, by omega⟩
                exact Or.inl (Or.inl ⟨hne, hbounds.1, hbounds.2, Or.inl ⟨j, hjJ, hej⟩⟩)
              · have hj_eq : j = J := by omega
                subst j
                have hge : J * S.stride ≤ u ∧ J * S.stride ≤ v := by
                  rcases hej with he | he <;>
                  · rw [S.iterEdges_eq_map_zero, List.mem_map] at he
                    obtain ⟨e, _, heq⟩ := he
                    obtain ⟨hA, hB⟩ := Prod.mk.inj heq
                    exact ⟨by omega, by omega⟩
                exact Or.inl (Or.inr ⟨hne, hge.1, hu_lt, hge.2, hv_lt, hej⟩)
            · by_cases h2J : j₂ < J
              · obtain ⟨s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hveq, hdir⟩ := hex
                have hv1_lt := S.vOff_lt_stride (S.tripleIdx s₁ k₁ d₁)
                have hu2_lt := S.uOff_lt_stride (S.tripleIdx s₂ k₂ d₂)
                have hb1 : j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) < J * S.stride := by
                  calc j₁ * S.stride + S.vOff _ < j₁ * S.stride + S.stride :=
                        Nat.add_lt_add_left hv1_lt _
                    _ = (j₁ + 1) * S.stride := by ring
                    _ ≤ J * S.stride := Nat.mul_le_mul_right _ (by omega)
                have hb2 : j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂) < J * S.stride := by
                  calc j₂ * S.stride + S.uOff _ < j₂ * S.stride + S.stride :=
                        Nat.add_lt_add_left hu2_lt _
                    _ = (j₂ + 1) * S.stride := by ring
                    _ ≤ J * S.stride := Nat.mul_le_mul_right _ (by omega)
                rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl (Or.inl ⟨hne, hb1, hb2, Or.inr ⟨j₁, j₂, h12, h2J,
                    s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hveq, Or.inl ⟨rfl, rfl⟩⟩⟩)
                · exact Or.inl (Or.inl ⟨hne, hb2, hb1, Or.inr ⟨j₁, j₂, h12, h2J,
                    s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hveq, Or.inr ⟨rfl, rfl⟩⟩⟩)
              · have h2_eq : j₂ = J := by omega
                subst j₂
                exact Or.inr ⟨j₁, h12, hex⟩
  obtain ⟨hszL, _, _, hadjL⟩ := hInv L le_rfl
  let totalOps := (List.range L).flatMap iterOps
  have hverts_eq : (S.buildMainHomExt φ').graph.vertices = List.range (L * S.stride) := by
    rw [S.buildMainHomExt_vertices, hL_eq]
  let eqV : Fin (_root_.SimpleGraph.LcwState.run totalOps).size ≃
      {u // u ∈ (S.buildMainHomExt φ').graph.vertices} :=
    (finCongr hszL).trans
      { toFun := fun x ↦ ⟨x.1, by rw [hverts_eq, List.mem_range]; exact x.isLt⟩
        invFun := fun v ↦ ⟨v.1, List.mem_range.mp (hverts_eq ▸ v.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine ⟨totalOps, ⟨⟨eqV, fun {x y} ↦ ?_⟩⟩⟩
  rw [_root_.SimpleGraph.lcwGraph_adj, hadjL x.1 y.1, Graph.induced_adj, Graph.toSimpleGraph_adj]
  have hx_lt : x.1 < L * S.stride := hszL ▸ x.isLt
  have hy_lt : y.1 < L * S.stride := hszL ▸ y.isLt
  have heqv : (eqV x).1 = x.1 ∧ (eqV y).1 = y.1 := ⟨rfl, rfl⟩
  dsimp only [prefAdj]
  rw [heqv.1, heqv.2]
  have edges_iff : ∀ a b : ℕ,
      (a, b) ∈ (S.buildMainHomExt φ').graph.edges ↔
        (∃ j < L, (a, b) ∈ S.iterEdges (φ'.getD (j % m) ⟨[], []⟩) j) ∨
        (∃ j₁ j₂, j₁ < j₂ ∧ j₂ < L ∧
          ∃ s₁ k₁ d₁ s₂ k₂ d₂,
            S.activeV (φ'.getD (j₁ % m) ⟨[], []⟩) s₁ k₁ d₁ = true ∧
            S.activeU (φ'.getD (j₂ % m) ⟨[], []⟩) s₂ k₂ d₂ = true ∧
            (clauseVars (φ'.getD (j₁ % m) ⟨[], []⟩)).getD s₁.1 0 =
              (clauseVars (φ'.getD (j₂ % m) ⟨[], []⟩)).getD s₂.1 0 ∧
            a = j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) ∧
            b = j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂)) := by
    intro a b
    rw [S.buildMainHomExt_edges, hL_eq, List.mem_append, List.mem_flatMap]
    refine or_congr ⟨fun ⟨j, hj, he⟩ ↦ ⟨j, List.mem_range.mp hj, he⟩,
      fun ⟨j, hj, he⟩ ↦ ⟨j, List.mem_range.mpr hj, he⟩⟩ ?_
    rw [S.mem_crossEdges_iff]
    exact ⟨fun ⟨j₁, _, j₂, hj₂L, h12, rest⟩ ↦ ⟨j₁, j₂, h12, hj₂L, rest⟩,
      fun ⟨j₁, j₂, h12, hj₂L, rest⟩ ↦ ⟨j₁, lt_trans h12 hj₂L, j₂, hj₂L, h12, rest⟩⟩
  rw [edges_iff x.1 y.1, edges_iff y.1 x.1]
  constructor
  · rintro ⟨hne, (⟨j, hj, he⟩ | ⟨j₁, j₂, h12, hj₂, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hv, h1, h2⟩) |
      (⟨j, hj, he⟩ | ⟨j₁, j₂, h12, hj₂, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hv, h1, h2⟩)⟩
    · exact ⟨hne, hx_lt, hy_lt, Or.inl ⟨j, hj, Or.inl he⟩⟩
    · exact ⟨hne, hx_lt, hy_lt, Or.inr ⟨j₁, j₂, h12, hj₂, s₁, k₁, d₁, s₂, k₂, d₂,
        ha1, ha2, hv, Or.inl ⟨h1, h2⟩⟩⟩
    · exact ⟨hne, hx_lt, hy_lt, Or.inl ⟨j, hj, Or.inr he⟩⟩
    · exact ⟨hne, hx_lt, hy_lt, Or.inr ⟨j₁, j₂, h12, hj₂, s₁, k₁, d₁, s₂, k₂, d₂,
        ha1, ha2, hv, Or.inr ⟨h1, h2⟩⟩⟩
  · rintro ⟨hne, _, _, ⟨j, hj, he | he⟩ |
      ⟨j₁, j₂, h12, hj₂, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · exact ⟨hne, Or.inl (Or.inl ⟨j, hj, he⟩)⟩
    · exact ⟨hne, Or.inr (Or.inl ⟨j, hj, he⟩)⟩
    · exact ⟨hne, Or.inl (Or.inr ⟨j₁, j₂, h12, hj₂, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hv, h1, h2⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨j₁, j₂, h12, hj₂, s₁, k₁, d₁, s₂, k₂, d₂, ha1, ha2, hv, h1, h2⟩)⟩

/-- **Linear Clique-Width Bound for `qcspToHomExt`**: for every CSP instance $\varphi$,
`(S.qcspToHomExt φ).graph.induced.linearCliqueWidth ≤ φ.numVars + (S.stride + 2)`. -/
theorem qcspToHomExt_linearCliqueWidth_le (φ : CSP (List (List ℕ)) ℕ) :
    (S.qcspToHomExt φ).graph.induced.linearCliqueWidth ≤ φ.numVars + (S.stride + 2) := by
  classical
  have hempty_lcw : (emptyHomExtInst V).graph.induced.linearCliqueWidth ≤
      φ.numVars + (S.stride + 2) := by
    have : IsEmpty {u // u ∈ (emptyHomExtInst V).graph.vertices} := ⟨fun x ↦ nomatch x.2⟩
    calc (emptyHomExtInst V).graph.induced.linearCliqueWidth
        ≤ Nat.card {u // u ∈ (emptyHomExtInst V).graph.vertices} :=
          _root_.SimpleGraph.linearCliqueWidth_le_card _
      _ = 0 := by simp
      _ ≤ φ.numVars + (S.stride + 2) := Nat.zero_le _
  have hno_lcw : S.noInst.graph.induced.linearCliqueWidth ≤ φ.numVars + (S.stride + 2) := by
    have hcard : Nat.card {u // u ∈ S.noInst.graph.vertices} = 2 := by
      have hverts_no : S.noInst.graph.vertices = [0, 1] := rfl
      rw [hverts_no, Nat.card_eq_fintype_card]
      decide
    calc S.noInst.graph.induced.linearCliqueWidth
        ≤ Nat.card {u // u ∈ S.noInst.graph.vertices} :=
          _root_.SimpleGraph.linearCliqueWidth_le_card _
      _ = 2 := hcard
      _ ≤ φ.numVars + (S.stride + 2) := by omega
  have hmain_lcw : (S.buildMainHomExt φ.denseRelabel).graph.induced.linearCliqueWidth ≤
      φ.numVars + (S.stride + 2) := by
    rw [_root_.SimpleGraph.linearCliqueWidth_le_iff]
    exact (S.buildMainHomExt_hasLinearCliqueWidth φ).mono (by omega)
  by_cases h1 : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true
  · by_cases h2 : φ.isEmpty = true
    · rw [S.qcspToHomExt_of_isEmpty h1 h2]; exact hempty_lcw
    · rw [Bool.not_eq_true] at h2
      by_cases h3 : (φ.numVars == 0) = true
      · by_cases h4 : (φ.all fun c ↦ decide ([] ∈ c.rel)) = true
        · rw [S.qcspToHomExt_of_numVars_zero_sat h1 h2 h3 h4]; exact hempty_lcw
        · rw [Bool.not_eq_true] at h4
          rw [S.qcspToHomExt_of_numVars_zero_unsat h1 h2 h3 h4]; exact hno_lcw
      · rw [Bool.not_eq_true] at h3
        by_cases h5 : (φ.denseRelabel.all fun c ↦ !(satTuples S.B c).isEmpty) = true
        · rw [S.qcspToHomExt_of_main h1 h2 h3 h5]; exact hmain_lcw
        · rw [Bool.not_eq_true] at h5
          rw [S.qcspToHomExt_of_unsat_clause h1 h2 h3 h5]; exact hno_lcw
  · rw [Bool.not_eq_true] at h1
    rw [S.qcspToHomExt_of_not_all_le h1]; exact hno_lcw

/-- Clique-width parameter bound `homExtCwParam (S.qcspToHomExt φ) ≤ φ.numVars + (S.stride + 2)`.
-/
theorem qcspToHomExt_cwParam_le (φ : CSP (List (List ℕ)) ℕ) :
    homExtCwParam (S.qcspToHomExt φ) ≤ φ.numVars + (S.stride + 2) :=
  (_root_.SimpleGraph.cliqueWidth_le_linearCliqueWidth _).trans
    (S.qcspToHomExt_linearCliqueWidth_le φ)

/-- **Claim (`claim:cw-bound`, `main-homocliquewidth.tex:818-861`)**: `S.qcspToHomExt` runs in
polynomial time and produces instances whose linear clique-width (and hence clique-width) exceeds
`φ.numVars` by at most the target-dependent constant `S.stride + 2`. -/
theorem claim_cw_bound {rV : ℕ} (eV : V ≃ Fin rV) :
    ComputableInPolyTime S.qcspToHomExt encTableCSP (encHomExtInst V (encOfEquivFin eV)) ∧
      ∀ φ : CSP (List (List ℕ)) ℕ,
        (S.qcspToHomExt φ).graph.induced.linearCliqueWidth ≤ φ.numVars + (S.stride + 2) ∧
          homExtCwParam (S.qcspToHomExt φ) ≤ φ.numVars + (S.stride + 2) :=
  ⟨S.computableInPolyTime_qcspToHomExt eV, fun φ ↦
    ⟨S.qcspToHomExt_linearCliqueWidth_le φ, S.qcspToHomExt_cwParam_le φ⟩⟩

end CwBound

end RedSetup

end Papers.arxiv_2210_06845
