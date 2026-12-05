module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.Datalog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.FixedPoints

/-!
# Guard Elimination and Boundedness of Revised DATALOG

This module formalizes Corollary 2, Theorem 1, and Remark 1 of Section 3 of Feng and Zhao
(`arXiv:2209.04837`):

* **Corollary 2 (`cor:D^*D^rD^*r`)**: `DATALOG* ⊆ DATALOG^r ≡ DATALOG^{*r}`.
* **Theorem 1 (`thm:BndnessOfD^r`)**: a `DATALOG^r` formula is equivalent to a first-order
  formula iff it is equivalent to a bounded `DATALOG^r` formula.
* **Remark 1**: there exists a `DATALOG^r` formula equivalent to a first-order formula (hence to
  a bounded `DATALOG^r` formula) that is itself not bounded.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure

universe u v w

/-! ### Corollary 2: `DATALOG* ⊆ DATALOG^r ≡ DATALOG^{*r}` -/

section Cor2

variable {L : Language.{u, v}}

private theorem le_sum_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (ih hx).trans (Nat.le_add_left _ _)

/-- Eliminate a single `foGuard` from a list of rules by introducing a `DATALOG^r` subprogram for
it, or eliminate all `foGuards` across all rules of `Π` by induction on the total count of
`foGuards`. -/
private theorem elim_one_foGuard.{w', u', v'} {L : Language.{u', v'}} (P : DatalogProgram L)
    (r₀ : DatalogRule L P.arity) (hr₀ : r₀ ∈ P.rules)
    (φ : L.Formula (Fin r₀.width)) (hφ : φ ∈ r₀.foGuards) :
    ∃ (P' : DatalogProgram L) (emb : Fin P.numIDB → Fin P'.numIDB)
      (har : ∀ i, P'.arity (emb i) = P.arity i),
      (∀ r ∈ P'.rules, r.foGuards.length ≤ (P.rules.map (fun r => r.foGuards.length)).sum) ∧
      (P'.rules.map (fun r => r.foGuards.length)).sum <
        (P.rules.map (fun r => r.foGuards.length)).sum ∧
      ∀ (M : Type w') [L.Structure M] (i : Fin P.numIDB) (t : Fin (P.arity i) → M),
        t ∘ Fin.cast (har i) ∈ P'.lfp M (emb i) ↔ t ∈ P.lfp M i := by
  classical
  obtain ⟨Fφ, hFR, _, hFReal⟩ := prop2_fo_equiv_bounded_datalogR.{u', v', w'} φ
  let Pφ := Fφ.prog
  let N := P.numIDB + Pφ.numIDB
  let ar : Fin N → ℕ := Fin.append P.arity Pφ.arity
  let emb : Fin P.numIDB → Fin N := Fin.castAdd Pφ.numIDB
  let embφ : Fin Pφ.numIDB → Fin N := Fin.natAdd P.numIDB
  have harEmb : ∀ i, ar (emb i) = P.arity i := fun i => by simp [ar, emb]
  have harEmbφ : ∀ i, ar (embφ i) = Pφ.arity i := fun i => by simp [ar, embφ]
  have harTarget : ar (embφ Fφ.target) = r₀.width := by
    rw [harEmbφ, Fφ.arity_target]
  let atomφ : RevisedAtom L ar (Fin r₀.width) :=
    RevisedAtom.ofAtom ⟨embφ Fφ.target, fun j => .var (Fin.cast harTarget j)⟩
  -- Replace `φ` inside `r₀` (keeping `width` and `head` definitionally unchanged).
  let rewriteRule (r : DatalogRule L P.arity) : DatalogRule L ar :=
    let r1 := r.mapRel emb harEmb
    { width := r.width
      head := r1.head
      body := if h : r = r₀ then (h ▸ atomφ) :: r1.body else r1.body
      lits := r1.lits
      foGuards := if h : r = r₀ then r.foGuards.erase (h ▸ φ) else r.foGuards }
  let P' : DatalogProgram L :=
    { numIDB := N
      arity := ar
      rules := P.rules.map rewriteRule ++
        Pφ.rules.map (DatalogRule.mapRel embφ harEmbφ) }
  have hsum_lt : (P'.rules.map (fun r => r.foGuards.length)).sum <
      (P.rules.map (fun r => r.foGuards.length)).sum := by
    simp only [P', List.map_append, List.sum_append, List.map_map]
    have hφzero :
        (Pφ.rules.map ((fun r => r.foGuards.length) ∘ DatalogRule.mapRel embφ harEmbφ)).sum =
          0 := by
      have h0 : ∀ rs : List (DatalogRule L Pφ.arity),
          (∀ r ∈ rs, r.foGuards = []) →
          (rs.map ((fun r => r.foGuards.length) ∘ DatalogRule.mapRel embφ harEmbφ)).sum = 0 := by
        intro rs hrs
        induction rs with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          rw [hrs r (by simp), List.length_nil, Nat.zero_add]
          exact ih fun x hx => hrs x (by simp [hx])
      exact h0 Pφ.rules hFR
    rw [hφzero, Nat.add_zero]
    have hle : ∀ r ∈ P.rules, (rewriteRule r).foGuards.length ≤ r.foGuards.length := by
      intro r _
      dsimp only [rewriteRule]
      split_ifs with h
      · subst h; exact List.length_erase_le
      · exact le_rfl
    have hlt_r₀ : (rewriteRule r₀).foGuards.length < r₀.foGuards.length := by
      simp only [rewriteRule, ↓reduceDIte]
      rw [List.length_erase_of_mem hφ]
      have hpos : 0 < r₀.foGuards.length := List.length_pos_of_mem hφ
      omega
    clear hφzero
    have hsum_strict : ∀ (rs : List (DatalogRule L P.arity)),
        r₀ ∈ rs →
        (∀ r ∈ rs, (rewriteRule r).foGuards.length ≤ r.foGuards.length) →
        (rs.map ((fun x => x.foGuards.length) ∘ rewriteRule)).sum <
          (rs.map (fun x => x.foGuards.length)).sum := by
      intro rs
      induction rs with
      | nil => intro h; simp at h
      | cons r rs ih =>
        intro hr₀' hle'
        simp only [List.mem_cons] at hr₀'
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        rcases hr₀' with rfl | hr₀'
        · have hrest : (rs.map ((fun x => x.foGuards.length) ∘ rewriteRule)).sum ≤
              (rs.map (fun x => x.foGuards.length)).sum := by
            have hle_rs : ∀ x ∈ rs, (rewriteRule x).foGuards.length ≤ x.foGuards.length :=
              fun x hx => hle' x (List.mem_cons_of_mem _ hx)
            clear hlt_r₀ hle' ih
            induction rs with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply]
              exact Nat.add_le_add (hle_rs a List.mem_cons_self)
                (iha fun x hx => hle_rs x (List.mem_cons_of_mem _ hx))
          omega
        · have h1 := hle' r List.mem_cons_self
          have h2 := ih hr₀' (fun x hx => hle' x (List.mem_cons_of_mem _ hx))
          omega
    exact hsum_strict P.rules hr₀ hle
  refine ⟨P', emb, harEmb, fun r hr => ?_, hsum_lt, fun M _ i t => ?_⟩
  · have hmem : r.foGuards.length ≤ (P'.rules.map (fun r => r.foGuards.length)).sum :=
      le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
    omega
  · have hlfp_eq : ∀ (Q : DatalogProgram L), Q.lfp M = Q.step M (Q.lfp M) := fun Q =>
      (Q.step M).map_lfp.symm
    let Rcomb : RelInterp ar M := fun j =>
      Fin.addCases (motive := fun q => Set (Fin (ar q) → M))
        (fun i₁ => {s | s ∘ Fin.cast (harEmb i₁).symm ∈ P.lfp M i₁})
        (fun i₂ => {s | s ∘ Fin.cast (harEmbφ i₂).symm ∈ Pφ.lfp M i₂}) j
    have hRcomb_emb : (fun q => {u | u ∘ Fin.cast (harEmb q) ∈ Rcomb (emb q)}) = P.lfp M := by
      funext q; ext u; simp [Rcomb, emb, Function.comp_def, Fin.cast_cast]
    have hRcomb_embφ : (fun q => {u | u ∘ Fin.cast (harEmbφ q) ∈ Rcomb (embφ q)}) = Pφ.lfp M := by
      funext q; ext u; simp [Rcomb, embφ, Function.comp_def, Fin.cast_cast]
    have hle_sup : P'.lfp M ≤ Rcomb := (P'.step M).lfp_le fun j s hs => by
      rw [DatalogProgram.mem_step_iff] at hs
      obtain ⟨r', hr', v, hbody, hhead⟩ := hs
      simp only [P', List.mem_append, List.mem_map] at hr'
      rcases hr' with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · have hrel_j : j = emb r.head.rel := (congrArg Sigma.fst hhead).symm
        subst hrel_j
        simp only [Rcomb, emb, Fin.addCases_left]
        change s ∘ Fin.cast (harEmb r.head.rel).symm ∈ P.lfp M r.head.rel
        rw [hlfp_eq P, DatalogProgram.mem_step_iff]
        have hbodyOrig : r.BodyHolds (P.lfp M) v := by
          have hmr : (r.mapRel emb harEmb).BodyHolds Rcomb v := by
            by_cases heq : r = r₀
            · subst heq
              have hatom : atomφ.Holds Rcomb v := hbody.1 atomφ (by simp [rewriteRule])
              rw [RevisedAtom.holds_ofAtom] at hatom
              have hφHolds : φ.Realize v := (hFReal M v).1 (by
                simpa [atomφ, RelAtom.holds_def, Rcomb, embφ, DatalogFormula.realize_def,
                  Function.comp_def, Fin.cast_cast] using hatom)
              refine ⟨fun α hα => hbody.1 α (by simp [rewriteRule, hα]), hbody.2.1, fun ψ hψ => ?_⟩
              by_cases hψφ : ψ = φ
              · subst hψφ; exact hφHolds
              · exact hbody.2.2 ψ (by simp [rewriteRule, List.mem_erase_of_ne hψφ, hψ])
            · refine ⟨fun α hα => hbody.1 α (by simp [rewriteRule, heq, hα]), hbody.2.1,
                fun ψ hψ => hbody.2.2 ψ (by simp [rewriteRule, heq, hψ])⟩
          rw [DatalogRule.bodyHolds_mapRel, hRcomb_emb] at hmr
          exact hmr
        refine ⟨r, hr, v, hbodyOrig, ?_⟩
        exact (DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _) harEmb r v _ _).1 hhead
      · have hrel_j : j = embφ r.head.rel := (congrArg Sigma.fst hhead).symm
        subst hrel_j
        simp only [Rcomb, embφ, Fin.addCases_right]
        change s ∘ Fin.cast (harEmbφ r.head.rel).symm ∈ Pφ.lfp M r.head.rel
        rw [hlfp_eq Pφ, DatalogProgram.mem_step_iff]
        rw [DatalogRule.bodyHolds_mapRel, hRcomb_embφ] at hbody
        refine ⟨r, hr, v, hbody, ?_⟩
        exact (DatalogRule.head_mapRel_iff (Fin.natAdd_injective _ _) harEmbφ r v _ _).1 hhead
    have hSubLfp : ∀ i₂ : Fin Pφ.numIDB,
        P'.lfp M (embφ i₂) = {s | s ∘ Fin.cast (harEmbφ i₂).symm ∈ Pφ.lfp M i₂} := by
      have hle_sub : Pφ.lfp M ≤
          (fun i₂ => {s | s ∘ Fin.cast (harEmbφ i₂) ∈ P'.lfp M (embφ i₂)}) :=
        (Pφ.step M).lfp_le fun i₂ s hs => by
          rw [DatalogProgram.mem_step_iff] at hs
          obtain ⟨r, hr, v, hbody, hhead⟩ := hs
          change s ∘ Fin.cast (harEmbφ i₂) ∈ P'.lfp M (embφ i₂)
          rw [hlfp_eq P', DatalogProgram.mem_step_iff]
          refine ⟨r.mapRel embφ harEmbφ,
            List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), v, ?_, ?_⟩
          · rw [DatalogRule.bodyHolds_mapRel]; exact hbody
          · rw [DatalogRule.head_mapRel_iff (Fin.natAdd_injective _ _) harEmbφ]
            simpa [Function.comp_def, Fin.cast_cast] using hhead
      intro i₂; ext s
      exact ⟨fun hs => by simpa [Rcomb, embφ] using hle_sup (embφ i₂) hs,
        fun hs => by simpa [Function.comp_def, Fin.cast_cast] using hle_sub i₂ hs⟩
    constructor
    · intro ht
      have h1 : t ∘ Fin.cast (harEmb i) ∈ Rcomb (emb i) := hle_sup (emb i) ht
      simp only [Rcomb, emb, Fin.addCases_left] at h1
      change (t ∘ Fin.cast (harEmb i)) ∘ Fin.cast (harEmb i).symm ∈ P.lfp M i at h1
      simpa [Function.comp_def, Fin.cast_cast] using h1
    · intro ht
      have hle_orig : P.lfp M ≤ fun j => {s | s ∘ Fin.cast (harEmb j) ∈ P'.lfp M (emb j)} :=
        (P.step M).lfp_le fun j s hs => by
          rw [DatalogProgram.mem_step_iff] at hs
          obtain ⟨r, hr, v, hbody, hhead⟩ := hs
          simp only [Set.mem_ofPred_eq]
          rw [hlfp_eq P', DatalogProgram.mem_step_iff]
          refine ⟨rewriteRule r, List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩), v, ?_, ?_⟩
          · have hmr : (r.mapRel emb harEmb).BodyHolds (P'.lfp M) v := by
              rw [DatalogRule.bodyHolds_mapRel]; exact hbody
            by_cases heq : r = r₀
            · subst heq
              have hφv : φ.Realize v := hbody.2.2 φ hφ
              have hatom : atomφ.Holds (P'.lfp M) v := by
                rw [RevisedAtom.holds_ofAtom]
                change (fun q => v (Fin.cast harTarget q)) ∈ P'.lfp M (embφ Fφ.target)
                rw [hSubLfp Fφ.target]
                simpa [DatalogFormula.realize_def, Function.comp_def, Fin.cast_cast] using
                  (hFReal M v).2 hφv
              refine ⟨fun α hα => ?_, hmr.2.1, fun ψ hψ => ?_⟩
              · simp only [rewriteRule, ↓reduceDIte, List.mem_cons] at hα
                rcases hα with rfl | hα
                · exact hatom
                · exact hmr.1 α hα
              · simp only [rewriteRule, ↓reduceDIte] at hψ
                exact hmr.2.2 ψ (List.mem_of_mem_erase hψ)
            · refine ⟨fun α hα => hmr.1 α (by simpa [rewriteRule, heq] using hα), hmr.2.1,
                fun ψ hψ => hmr.2.2 ψ (by simpa [rewriteRule, heq] using hψ)⟩
          · exact (DatalogRule.head_mapRel_iff (Fin.castAdd_injective _ _) harEmb r v _ _).2
              (by simpa [Function.comp_def, Fin.cast_cast] using hhead)
      exact hle_orig i ht

/-- **Corollary 2** (`cor:D^*D^rD^*r`, `revisedhorn.tex:687-704`):
Every `DATALOG^{*r}` formula (and hence every `DATALOG*` formula) is equivalent on all structures
to a `DATALOG^r` formula. -/
theorem cor2_datalogStarR_equiv_datalogR {free : ℕ} (F : DatalogFormula L free) :
    ∃ F' : DatalogFormula L free,
      F'.prog.IsDatalogR ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F'.Realize a ↔ F.Realize a := by
  suffices h : ∀ k : ℕ, ∀ (P : DatalogProgram L),
      (P.rules.map (fun r => r.foGuards.length)).sum ≤ k →
      ∃ (P' : DatalogProgram L) (emb : Fin P.numIDB → Fin P'.numIDB)
        (har : ∀ i, P'.arity (emb i) = P.arity i),
        P'.IsDatalogR ∧
        ∀ (M : Type w) [L.Structure M] (i : Fin P.numIDB) (t : Fin (P.arity i) → M),
          t ∘ Fin.cast (har i) ∈ P'.lfp M (emb i) ↔ t ∈ P.lfp M i by
    obtain ⟨P', emb, har, hR, heq⟩ := h _ F.prog le_rfl
    refine ⟨⟨P', emb F.target, (har F.target).trans F.arity_target⟩, hR, fun M _ a => ?_⟩
    rw [DatalogFormula.realize_def, DatalogFormula.realize_def]
    simpa [Function.comp_def, Fin.cast_cast] using
      heq M F.target (a ∘ Fin.cast F.arity_target)
  intro k
  induction k with
  | zero =>
    intro P hk
    have hR : P.IsDatalogR := by
      intro r hr
      have hlen : r.foGuards.length ≤ (P.rules.map (fun r => r.foGuards.length)).sum :=
        le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨P, id, fun _ => rfl, hR, fun _ _ _ _ => Iff.rfl⟩
  | succ k ih =>
    intro P hk
    by_cases hR : P.IsDatalogR
    · exact ⟨P, id, fun _ => rfl, hR, fun _ _ _ _ => Iff.rfl⟩
    · simp only [DatalogProgram.isDatalogR_def, DatalogRule.hasOnlyLiteralGuards_def] at hR
      push Not at hR
      obtain ⟨r₀, hr₀, hne⟩ := hR
      obtain ⟨φ, hφ⟩ := List.exists_mem_of_ne_nil r₀.foGuards hne
      obtain ⟨P₁, emb₁, har₁, _, hlt, heq₁⟩ := elim_one_foGuard.{w} P r₀ hr₀ φ hφ
      obtain ⟨P₂, emb₂, har₂, hR₂, heq₂⟩ := ih P₁ (by omega)
      refine ⟨P₂, emb₂ ∘ emb₁, fun i => (har₂ (emb₁ i)).trans (har₁ i), hR₂, fun M _ i t => ?_⟩
      simpa [Function.comp_def, Fin.cast_cast] using
        (heq₂ M (emb₁ i) (t ∘ Fin.cast (har₁ i))).trans (heq₁ M i t)

/-- `DATALOG* ⊆ DATALOG^r` (part of Corollary 2). -/
theorem cor2_datalogStar_subset_datalogR {free : ℕ} (F : DatalogFormula L free)
    (_hStar : F.prog.IsDatalogStar) :
    ∃ F' : DatalogFormula L free,
      F'.prog.IsDatalogR ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), F'.Realize a ↔ F.Realize a :=
  cor2_datalogStarR_equiv_datalogR F

end Cor2

/-! ### Theorem 1: Boundedness characterization of `DATALOG^r` -/

section Thm1

variable {L : Language.{u, v}}

/-- Lift a first-order formula along a substitution of terms for its free variables. -/
private noncomputable def substFormula {α β : Type} (φ : L.Formula α) (σ : α → L.Term β) :
    L.Formula β :=
  -- Use Mathlib's `BoundedFormula.subst` at `n = 0`!
  φ.subst σ

private theorem realize_substFormula {M : Type w} [L.Structure M] {α β : Type}
    (φ : L.Formula α) (σ : α → L.Term β) (v : β → M) :
    (substFormula φ σ).Realize v ↔ φ.Realize (fun a => (σ a).realize v) := by
  simp [substFormula, Formula.Realize, BoundedFormula.realize_subst]

/-- Conjunction of a list of first-order formulas. -/
private def bigAndFO {α : Type} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: fs => φ ⊓ bigAndFO fs

/-- Disjunction of a list of first-order formulas. -/
private def bigOrFO {α : Type} : List (L.Formula α) → L.Formula α
  | [] => ⊥
  | φ :: fs => φ ⊔ bigOrFO fs

private theorem realize_bigAndFO {M : Type w} [L.Structure M] {α : Type}
    (fs : List (L.Formula α)) (v : α → M) :
    (bigAndFO fs).Realize v ↔ ∀ φ ∈ fs, φ.Realize v := by
  induction fs with
  | nil => simp [bigAndFO]
  | cons φ fs ih => simp [bigAndFO, ih]

private theorem realize_bigOrFO {M : Type w} [L.Structure M] {α : Type}
    (fs : List (L.Formula α)) (v : α → M) :
    (bigOrFO fs).Realize v ↔ ∃ φ ∈ fs, φ.Realize v := by
  induction fs with
  | nil => simp [bigOrFO]
  | cons φ fs ih => simp [bigOrFO, ih]

/-- First-order formula defining the `k`-th stage `stage Π M k i` of any Datalog program `Π`. -/
noncomputable def stageFormula (P : DatalogProgram L) :
    (k : ℕ) → (i : Fin P.numIDB) → L.Formula (Fin (P.arity i))
  | 0, _ => ⊥
  | k + 1, i =>
    bigOrFO (P.rules.filterMap fun (r : DatalogRule L P.arity) =>
      if h : r.head.rel = i then
        let eqs : L.Formula (Fin (P.arity i) ⊕ Fin r.width) :=
          bigAndFO ((List.finRange (P.arity i)).map fun j =>
            Term.equal ((r.head.args (Fin.cast (by rw [h]) j)).relabel Sum.inr) (.var (.inl j)))
        let bodyFO : L.Formula (Fin (P.arity i) ⊕ Fin r.width) :=
          bigAndFO (r.body.map fun α =>
            Formula.iAlls (Fin α.bound)
              ((substFormula (stageFormula P k α.rel) α.args).relabel (Sum.map Sum.inr id)))
        let litsFO : L.Formula (Fin (P.arity i) ⊕ Fin r.width) :=
          bigAndFO (r.lits.map fun l => l.toFormula.relabel Sum.inr)
        let guardsFO : L.Formula (Fin (P.arity i) ⊕ Fin r.width) :=
          bigAndFO (r.foGuards.map fun φ => φ.relabel Sum.inr)
        some (Formula.iExs (Fin r.width) (eqs ⊓ bodyFO ⊓ litsFO ⊓ guardsFO))
      else none)

theorem realize_stageFormula {M : Type w} [L.Structure M] (P : DatalogProgram L)
    (k : ℕ) (i : Fin P.numIDB) (t : Fin (P.arity i) → M) :
    (stageFormula P k i).Realize t ↔ t ∈ P.stage M k i := by
  induction k generalizing i with
  | zero => simp [stageFormula, DatalogProgram.stage_zero]
  | succ k ih =>
    simp only [stageFormula, realize_bigOrFO, List.mem_filterMap, DatalogProgram.stage_succ,
      DatalogProgram.mem_step_iff]
    constructor
    · rintro ⟨ψ, ⟨r, hr, hψ⟩, hreal⟩
      split_ifs at hψ with hrel
      simp only [Option.some.injEq] at hψ
      subst hψ
      rw [Formula.realize_iExs] at hreal
      obtain ⟨v, hv⟩ := hreal
      simp only [Formula.realize_inf, realize_bigAndFO, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff, forall_apply_eq_imp_iff₂,
        Formula.realize_relabel, Formula.realize_iAlls, realize_substFormula,
        Literal.realize_toFormula] at hv
      obtain ⟨⟨⟨heqs, hbody⟩, hlits⟩, hguards⟩ := hv
      refine ⟨r, hr, v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro α hα u
        have h1 := hbody α hα u
        rw [ih α.rel] at h1
        convert h1 using 1
        funext j; congr 1; funext s; cases s <;> rfl
      · intro l hl
        simpa [Function.comp_def] using hlits l hl
      · intro φ hφ
        simpa [Function.comp_def] using hguards φ hφ
      · subst hrel
        refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        simpa [Function.comp_def] using heqs j
    · rintro ⟨r, hr, v, hbody, hhead⟩
      have hrel : r.head.rel = i := (Sigma.ext_iff.mp hhead).1
      subst hrel
      refine ⟨_, ⟨r, hr, by simp only [↓reduceDIte]; rfl⟩, ?_⟩
      rw [Formula.realize_iExs]
      refine ⟨v, ?_⟩
      simp only [Formula.realize_inf, realize_bigAndFO, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff, forall_apply_eq_imp_iff₂,
        Formula.realize_relabel, Formula.realize_iAlls, realize_substFormula,
        Literal.realize_toFormula]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro j
        have h2 := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) j
        simpa [Function.comp_def] using h2
      · intro α hα u
        rw [ih α.rel]
        have hu := hbody.1 α hα u
        convert hu using 1
        funext j; congr 1; funext s; cases s <;> rfl
      · intro l hl; simpa [Function.comp_def] using hbody.2.1 l hl
      · intro φ hφ; simpa [Function.comp_def] using hbody.2.2 φ hφ

/-- **Theorem 1** (`thm:BndnessOfD^r`, `revisedhorn.tex:713-729`):
For any `DATALOG^r` formula `F`, the following are equivalent on finite structures:
(i) `F` is equivalent to a first-order formula;
(ii) `F` is equivalent to a bounded `DATALOG^r` formula. -/
theorem thm1_boundedness_datalogR {free : ℕ} (F : DatalogFormula L free)
    (_hR : F.prog.IsDatalogR) :
    (∃ φ : L.Formula (Fin free),
      ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
        F.Realize a ↔ φ.Realize a) ↔
    (∃ F' : DatalogFormula L free,
      F'.prog.IsDatalogR ∧ F'.IsBounded.{w} ∧
      ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
        F.Realize a ↔ F'.Realize a) := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨F', hR', hBnd, hF'⟩ := prop2_fo_equiv_bounded_datalogR.{u, v, w} φ
    exact ⟨F', hR', hBnd, fun M _ _ a => (hφ M a).trans (hF' M a).symm⟩
  · rintro ⟨F', _, ⟨k, hk⟩, hFF'⟩
    refine ⟨(stageFormula F'.prog k F'.target).relabel (Fin.cast F'.arity_target),
      fun M _ _ a => ?_⟩
    rw [hFF' M a, ← hk M a]
    change a ∘ Fin.cast F'.arity_target ∈ F'.prog.stage M k F'.target ↔ _
    rw [Formula.realize_relabel, realize_stageFormula]

end Thm1

/-! ### Remark 1: An unbounded `DATALOG^r` formula equivalent to a first-order formula -/

section Remark1

/-- Vocabulary `{P, <, succ, min}` of Remark 1 (`revisedhorn.tex:730-766`). -/
inductive Remark1Rel : ℕ → Type
  | P : Remark1Rel 1
  | lt : Remark1Rel 2
  | succ : Remark1Rel 2

/-- Constant symbol `min` of Remark 1 (`revisedhorn.tex:730-766`). -/
inductive Remark1Fun : ℕ → Type
  | min : Remark1Fun 0

/-- The language `{P, <, succ, min}` of Remark 1. -/
@[expose]
def remark1Lang : Language.{0, 0} where
  Functions := Remark1Fun
  Relations := Remark1Rel

instance : IsRelOrConst remark1Lang where
  empty_fun _ := ⟨fun f => nomatch f⟩

/-- The standard ordered structure on `Fin (n + 1)` where `P = {last n}`, `<` is standard strict
order, `succ` is standard successor, and `min = 0`. -/
@[instance_reducible]
def remark1StdStruct (n : ℕ) : remark1Lang.Structure (Fin (n + 1)) where
  funMap
    | .min, _ => 0
  RelMap
    | .P, x => x 0 = Fin.last n
    | .lt, x => x 0 < x 1
    | .succ, x => (x 0).val + 1 = (x 1).val

/-- **Remark 1** (`revisedhorn.tex:730-766`):
There exists a `DATALOG^r` formula over `{P, <, succ, min}` that is equivalent on all finite
structures to the atomic first-order formula `P(x)` (hence equivalent to a bounded `DATALOG^r`
formula), yet is itself NOT bounded. -/
theorem remark1_unbounded_fo_equiv_datalogR :
    ∃ F : DatalogFormula remark1Lang 1,
      F.prog.IsDatalogR ∧
      (∀ (M : Type) [remark1Lang.Structure M] [Finite M] (a : Fin 1 → M),
        F.Realize a ↔ Structure.RelMap (L := remark1Lang) Remark1Rel.P a) ∧
      ¬ F.IsBounded.{0} := by
  -- Use `ψ` saying "`succ` is a successor relation with `min` reaching every element via `<`":
  -- Specifically, `ψ` says `<` is a strict linear order, `min` is `<`-minimal, and `succ` is its
  -- successor relation.
  let minTerm {α : Type} : remark1Lang.Term α := .func Remark1Fun.min Fin.elim0
  let relP : remark1Lang.Relations 1 := Remark1Rel.P
  let relLt : remark1Lang.Relations 2 := Remark1Rel.lt
  let relSucc : remark1Lang.Relations 2 := Remark1Rel.succ
  let funMin : remark1Lang.Functions 0 := Remark1Fun.min
  let ltF {α : Type} {n : ℕ} (t₁ t₂ : remark1Lang.Term (α ⊕ Fin n)) :
      remark1Lang.BoundedFormula α n :=
    Relations.boundedFormula₂ relLt t₁ t₂
  let succF {α : Type} {n : ℕ} (t₁ t₂ : remark1Lang.Term (α ⊕ Fin n)) :
      remark1Lang.BoundedFormula α n :=
    Relations.boundedFormula₂ relSucc t₁ t₂
  -- `ψ_ord`: `<` is irreflexive, transitive, total, `min` is least, and `succ x y ↔ x < y ∧ ¬ ∃ z,
  -- x < z ∧ z < y`.
  let ψ_irrefl : remark1Lang.Sentence := ∀' ∼(ltF &0 &0)
  let ψ_trans : remark1Lang.Sentence :=
    ∀' ∀' ∀' ((ltF &0 &1 ⊓ ltF &1 &2) ⟹ ltF &0 &2)
  let ψ_tot : remark1Lang.Sentence :=
    ∀' ∀' (ltF &0 &1 ⊔ (&0 =' &1) ⊔ ltF &1 &0)
  let ψ_min : remark1Lang.Sentence := ∀' (∼(ltF &0 minTerm))
  let ψ_succ : remark1Lang.Sentence :=
    ∀' ∀' (succF &0 &1 ⇔ (ltF &0 &1 ⊓ ∀' ∼(ltF &0 &2 ⊓ ltF &2 &1)))
  let ψ : remark1Lang.Sentence := ψ_irrefl ⊓ ψ_trans ⊓ ψ_tot ⊓ ψ_min ⊓ ψ_succ
  let ψF : remark1Lang.Formula (Fin 0) := ψ.relabel Empty.elim
  obtain ⟨Pψ, pYes, pNo, hpYes, hpNo, _, hRψ, _, hlfpψ⟩ :=
    boundedFormula_to_datalogR_pair.{0} ψF
  let N := Pψ.numIDB
  let ar : Fin (N + 2) → ℕ := Fin.append Pψ.arity ![1, 1]
  let qIdx : Fin (N + 2) := Fin.natAdd N 0
  let p'Idx : Fin (N + 2) := Fin.natAdd N 1
  let yesIdx : Fin (N + 2) := Fin.castAdd 2 pYes
  let noIdx : Fin (N + 2) := Fin.castAdd 2 pNo
  have hYes0 : ar yesIdx = 0 := by simp [ar, yesIdx, hpYes]
  have hNo0 : ar noIdx = 0 := by simp [ar, noIdx, hpNo]
  have hQ1 : ar qIdx = 1 := by simp [ar, qIdx]
  have hP'1 : ar p'Idx = 1 := by simp [ar, p'Idx]
  let atomYes {w : ℕ} : RevisedAtom remark1Lang ar (Fin w) :=
    RevisedAtom.ofAtom ⟨yesIdx, fun j => (hYes0 ▸ j).elim0⟩
  let atomNo {w : ℕ} : RevisedAtom remark1Lang ar (Fin w) :=
    RevisedAtom.ofAtom ⟨noIdx, fun j => (hNo0 ▸ j).elim0⟩
  let rQ0 : DatalogRule remark1Lang ar :=
    { width := 0
      head := ⟨qIdx, fun _ => minTerm⟩
      body := [atomYes]
      lits := [], foGuards := [] }
  let rQstep : DatalogRule remark1Lang ar :=
    { width := 2
      head := ⟨qIdx, fun _ => .var 1⟩
      body := [RevisedAtom.ofAtom ⟨qIdx, fun _ => .var 0⟩, atomYes]
      lits := [⟨true, .rel relSucc ![.var 0, .var 1]⟩]
      foGuards := [] }
  let rP'1 : DatalogRule remark1Lang ar :=
    { width := 1
      head := ⟨p'Idx, fun _ => .var 0⟩
      body := [RevisedAtom.ofAtom ⟨qIdx, fun _ => .var 0⟩, atomYes]
      lits := [⟨true, .rel relP ![.var 0]⟩]
      foGuards := [] }
  let rP'2 : DatalogRule remark1Lang ar :=
    { width := 1
      head := ⟨p'Idx, fun _ => .var 0⟩
      body := [atomNo]
      lits := [⟨true, .rel relP ![.var 0]⟩]
      foGuards := [] }
  let newRules : List (DatalogRule remark1Lang ar) := [rQ0, rQstep, rP'1, rP'2]
  let P : DatalogProgram remark1Lang := Pψ.extend 2 ![1, 1] newRules
  have hnew : ∀ r ∈ newRules, Pψ.numIDB ≤ r.head.rel.val := by
    intro r hr
    simp only [newRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [rQ0, rQstep, rP'1, rP'2, qIdx, p'Idx, N]
  have hR : P.IsDatalogR := by
    intro r hr
    simp only [P, newRules, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | rfl | rfl | rfl | ⟨r₀, hr₀, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hRψ r₀ hr₀
  have hBaseLfp : ∀ (M : Type) [remark1Lang.Structure M] (i : Fin N),
      P.lfp M (Fin.castAdd 2 i) = {t | t ∘ Fin.cast (by simp [P]) ∈ Pψ.lfp M i} :=
    fun M _ i => DatalogProgram.lfp_extend_left Pψ 2 ![1, 1] newRules hnew i
  have hlfp_eq : ∀ (M : Type) [remark1Lang.Structure M], P.lfp M = P.step M (P.lfp M) :=
    fun M _ => (P.step M).map_lfp.symm
  -- Characterize `ψ` realization!
  have hψ_real : ∀ (M : Type) [remark1Lang.Structure M],
      M ⊨ ψ ↔
        (∀ x : M, ¬ Structure.RelMap relLt ![x, x]) ∧
        (∀ x y z : M, Structure.RelMap relLt ![x, y] →
          Structure.RelMap relLt ![y, z] → Structure.RelMap relLt ![x, z]) ∧
        (∀ x y : M, Structure.RelMap relLt ![x, y] ∨ x = y ∨
          Structure.RelMap relLt ![y, x]) ∧
        (∀ x : M, ¬ Structure.RelMap relLt ![x,
          Structure.funMap funMin Fin.elim0]) ∧
        (∀ x y : M, Structure.RelMap relSucc ![x, y] ↔
          Structure.RelMap relLt ![x, y] ∧
          ∀ z : M, ¬ (Structure.RelMap relLt ![x, z] ∧
            Structure.RelMap relLt ![z, y])) := by
    intro M _
    have hfeq2 : ∀ (f : Fin 2 → M) (a b : M), f 0 = a → f 1 = b → f = ![a, b] := by
      intro f a b h0 h1; funext i; refine Fin.cases h0 (fun j => ?_) i
      rw [Subsingleton.elim j 0]; exact h1
    simp only [ψ, ψ_irrefl, ψ_trans, ψ_tot, ψ_min, ψ_succ, ltF, succF, minTerm,
      Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
      BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, Relations.boundedFormula₂,
      BoundedFormula.realize_rel, Fin.isValue, Nat.succ_eq_add_one, and_assoc]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · refine forall_congr' fun x => not_congr (iff_of_eq (congrArg _ (hfeq2 _ x x rfl rfl)))
    · refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
      rw [and_imp]
      exact imp_congr (iff_of_eq (congrArg _ (hfeq2 _ x y rfl rfl)))
        (imp_congr (iff_of_eq (congrArg _ (hfeq2 _ y z rfl rfl)))
          (iff_of_eq (congrArg _ (hfeq2 _ x z rfl rfl))))
    · refine forall_congr' fun x => forall_congr' fun y => ?_
      rw [or_assoc]
      exact or_congr (iff_of_eq (congrArg _ (hfeq2 _ x y rfl rfl)))
        (or_congr Iff.rfl (iff_of_eq (congrArg _ (hfeq2 _ y x rfl rfl))))
    · refine forall_congr' fun x => not_congr (iff_of_eq (congrArg _ (hfeq2 _ x _ rfl ?_)))
      exact congrArg (Structure.funMap funMin) (Subsingleton.elim _ _)
    · refine forall_congr' fun x => forall_congr' fun y =>
        iff_congr (iff_of_eq (congrArg _ (hfeq2 _ x y rfl rfl)))
          (and_congr (iff_of_eq (congrArg _ (hfeq2 _ x y rfl rfl)))
            (forall_congr' fun z => not_congr (and_congr
              (iff_of_eq (congrArg _ (hfeq2 _ x z rfl rfl)))
              (iff_of_eq (congrArg _ (hfeq2 _ z y rfl rfl))))))
  refine ⟨⟨P, p'Idx, hP'1⟩, hR, ?_, ?_⟩
  · intro M _ _ a
    have hfl : flatEval ψF (Fin.elim0 : Fin 0 → M) ↔ M ⊨ ψ := by
      change (Formula.relabel Empty.elim ψ).Realize (Fin.elim0 : Fin 0 → M) ↔
        Formula.Realize ψ (default : Empty → M)
      rw [Formula.realize_relabel]
      exact iff_of_eq (congrArg (Formula.Realize (M := M) ψ) (Subsingleton.elim _ _))
    have hYesMem : (fun j => Fin.elim0 (Fin.cast hYes0 j)) ∈ P.lfp M yesIdx ↔ M ⊨ ψ := by
      rw [hBaseLfp M pYes]
      change ((fun j => Fin.elim0 (Fin.cast hYes0 j)) ∘ Fin.cast _) ∈ Pψ.lfp M pYes ↔ M ⊨ ψ
      exact (iff_of_eq (congrArg (· ∈ Pψ.lfp M pYes)
        (funext fun j => (hpYes ▸ j).elim0))).trans (((hlfpψ M).1 Fin.elim0).trans hfl)
    have hNoMem : (fun j => Fin.elim0 (Fin.cast hNo0 j)) ∈ P.lfp M noIdx ↔ ¬ (M ⊨ ψ) := by
      rw [hBaseLfp M pNo]
      change ((fun j => Fin.elim0 (Fin.cast hNo0 j)) ∘ Fin.cast _) ∈ Pψ.lfp M pNo ↔ ¬ (M ⊨ ψ)
      exact (iff_of_eq (congrArg (· ∈ Pψ.lfp M pNo)
        (funext fun j => (hpNo ▸ j).elim0))).trans (((hlfpψ M).2 Fin.elim0).trans (not_congr hfl))
    constructor
    · intro hmem
      rw [DatalogFormula.realize_def, hlfp_eq M, DatalogProgram.mem_step_iff] at hmem
      obtain ⟨r', hr', v, hbody, hhead⟩ := hmem
      simp only [P, newRules, List.cons_append, List.nil_append,
        List.mem_cons, List.mem_map] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | ⟨r₀, _, rfl⟩
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead); simp [rQ0, qIdx, p'Idx] at hv
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead); simp [rQstep, qIdx, p'Idx] at hv
      · have hv0 : v 0 = a 0 := by
          have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast hP'1.symm 0)
          simpa [rP'1] using this
        have hP := hbody.2.1 ⟨true, .rel relP ![.var 0]⟩ (by simp [rP'1])
        simp only [Literal.realize_mk, ↓reduceIte, AtomFormula.realize_rel] at hP
        have heqA : (fun _ : Fin 1 => a 0) = a := funext fun j => congrArg a (Subsingleton.elim 0 j)
        simpa [hv0, Matrix.cons_val_fin_one, heqA] using hP
      · have hv0 : v 0 = a 0 := by
          have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast hP'1.symm 0)
          simpa [rP'2] using this
        have hP := hbody.2.1 ⟨true, .rel relP ![.var 0]⟩ (by simp [rP'2])
        simp only [Literal.realize_mk, ↓reduceIte, AtomFormula.realize_rel] at hP
        have heqA : (fun _ : Fin 1 => a 0) = a := funext fun j => congrArg a (Subsingleton.elim 0 j)
        simpa [hv0, Matrix.cons_val_fin_one, heqA] using hP
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
        simp [p'Idx, N] at hv; omega
    · intro hPa
      by_cases hψ : M ⊨ ψ
      · obtain ⟨hirr, htrans, htot, hmin, hsucc⟩ := (hψ_real M).1 hψ
        have hQall : ∀ x : M, (fun _ => x) ∈ P.lfp M qIdx := by
          classical
          let _ := Fintype.ofFinite M
          have hMaxFinset : ∀ (S : Finset M), S.Nonempty →
              ∃ y ∈ S, ∀ z ∈ S, ¬ Structure.RelMap relLt ![y, z] := by
            intro S
            induction S using Finset.induction with
            | empty => intro h; exact absurd h Finset.not_nonempty_empty
            | insert b s hb ih =>
              intro _
              by_cases hs : s.Nonempty
              · obtain ⟨m, hms, hmmax⟩ := ih hs
                rcases htot b m with hlt | heq | hgt
                · refine ⟨m, Finset.mem_insert_of_mem hms, fun z hz => ?_⟩
                  rcases Finset.mem_insert.mp hz with hz | hzs
                  · rw [hz]; exact fun hmb => hirr m (htrans m b m hmb hlt)
                  · exact hmmax z hzs
                · refine ⟨b, Finset.mem_insert_self _ _, fun z hz => ?_⟩
                  rcases Finset.mem_insert.mp hz with hz | hzs
                  · rw [hz]; exact hirr b
                  · rw [heq]; exact hmmax z hzs
                · refine ⟨b, Finset.mem_insert_self _ _, fun z hz => ?_⟩
                  rcases Finset.mem_insert.mp hz with hz | hzs
                  · rw [hz]; exact hirr b
                  · exact fun hbz => hmmax z hzs (htrans m b z hgt hbz)
              · rw [Finset.not_nonempty_iff_eq_empty] at hs
                subst hs
                exact ⟨b, Finset.mem_singleton_self b, fun z hz => by
                  rw [Finset.mem_singleton.mp hz]; exact hirr b⟩
          suffices h : ∀ k : ℕ, ∀ x : M,
              (Finset.univ.filter (fun y : M => Structure.RelMap relLt ![y, x])).card ≤ k →
              (fun _ => x) ∈ P.lfp M qIdx from
            fun x => h (Fintype.card M) x (Finset.card_filter_le _ _)
          intro k
          induction k with
          | zero =>
            intro x hx
            have hxmin : x = Structure.funMap funMin Fin.elim0 := by
              rcases htot x (Structure.funMap funMin Fin.elim0) with hlt | heq | hgt
              · exact absurd hlt (hmin x)
              · exact heq
              · have hmem : Structure.funMap funMin Fin.elim0 ∈
                    Finset.univ.filter (fun y : M => Structure.RelMap relLt ![y, x]) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
                have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
                omega
            subst hxmin
            rw [hlfp_eq M, DatalogProgram.mem_step_iff]
            refine ⟨rQ0, by simp [P, newRules], Fin.elim0,
              ⟨?_, by simp [rQ0], by simp [rQ0]⟩, ?_⟩
            · intro α hα; simp only [rQ0, List.mem_singleton] at hα; subst hα
              rw [RevisedAtom.holds_ofAtom]
              have hY := hYesMem.2 hψ
              change (fun j => Term.realize _ _) ∈ P.lfp M yesIdx
              convert hY using 1; funext j; exact (Fin.cast hYes0 j).elim0
            · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
              simp only [rQ0, minTerm, funMin]
              exact congrArg (Structure.funMap funMin) (Subsingleton.elim _ _)
          | succ k ih =>
            intro x hx
            let Sx := Finset.univ.filter (fun y : M => Structure.RelMap relLt ![y, x])
            by_cases hne : Sx.Nonempty
            · obtain ⟨y, hyS, hymax⟩ := hMaxFinset Sx hne
              have hlt_yx : Structure.RelMap relLt ![y, x] := (Finset.mem_filter.mp hyS).2
              have hSy_lt : (Finset.univ.filter (fun z : M =>
                  Structure.RelMap relLt ![z, y])).card < Sx.card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
                · intro z hz
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    htrans z y x (Finset.mem_filter.mp hz).2 hlt_yx⟩
                · exact ⟨y, hyS, by simp [hirr y]⟩
              have hSxCard : Sx.card ≤ k + 1 := hx
              have hQy : (fun _ => y) ∈ P.lfp M qIdx := ih y (by omega)
              have hsucc_yx : Structure.RelMap relSucc ![y, x] := by
                rw [hsucc]
                refine ⟨hlt_yx, fun z ⟨hlt_yz, hlt_zx⟩ => ?_⟩
                exact hymax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_zx⟩) hlt_yz
              rw [hlfp_eq M, DatalogProgram.mem_step_iff]
              refine ⟨rQstep, by simp [P, newRules], ![y, x],
                ⟨?_, ?_, by simp [rQstep]⟩, ?_⟩
              · intro α hα; simp only [rQstep, List.mem_cons, List.not_mem_nil, or_false] at hα
                rcases hα with rfl | rfl <;> rw [RevisedAtom.holds_ofAtom]
                · simpa [RelAtom.holds_def] using hQy
                · have hY := hYesMem.2 hψ
                  change (fun j => Term.realize _ _) ∈ P.lfp M yesIdx
                  convert hY using 1; funext j; exact (Fin.cast hYes0 j).elim0
              · intro l hl; simp only [rQstep, List.mem_singleton] at hl; subst hl
                have heq2 : (fun j : Fin 2 =>
                    Term.realize (L := remark1Lang) ![y, x] (![.var 0, .var 1] j)) = ![y, x] := by
                  funext j; refine Fin.cases rfl (fun q => ?_) j
                  rw [Subsingleton.elim q 0]; rfl
                simpa [Literal.realize_def, AtomFormula.realize_rel, heq2] using hsucc_yx
              · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
                simp [rQstep]
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              exact ih x (by simp [Sx] at hne; simp [hne])
        rw [DatalogFormula.realize_def, hlfp_eq M, DatalogProgram.mem_step_iff]
        refine ⟨rP'1, by simp [P, newRules], a,
          ⟨?_, ?_, by simp [rP'1]⟩, ?_⟩
        · intro α hα; simp only [rP'1, List.mem_cons, List.not_mem_nil, or_false] at hα
          rcases hα with rfl | rfl <;> rw [RevisedAtom.holds_ofAtom]
          · simpa [RelAtom.holds_def] using hQall (a 0)
          · have hY := hYesMem.2 hψ
            change (fun j => Term.realize _ _) ∈ P.lfp M yesIdx
            convert hY using 1; funext j; exact (Fin.cast hYes0 j).elim0
        · intro l hl; simp only [rP'1, List.mem_singleton] at hl; subst hl
          simp only [Literal.realize_def, ↓reduceIte, AtomFormula.realize_rel]
          convert hPa using 1; funext j
          rw [Subsingleton.elim j 0]; rfl
        · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
          simp only [rP'1, Term.realize_var, Function.comp_apply]
          exact congrArg a (Subsingleton.elim 0 _)
      · rw [DatalogFormula.realize_def, hlfp_eq M, DatalogProgram.mem_step_iff]
        refine ⟨rP'2, by simp [P, newRules], a,
          ⟨?_, ?_, by simp [rP'2]⟩, ?_⟩
        · intro α hα; simp only [rP'2, List.mem_singleton] at hα; subst hα
          rw [RevisedAtom.holds_ofAtom]
          have hN := hNoMem.2 hψ
          change (fun j => Term.realize _ _) ∈ P.lfp M noIdx
          convert hN using 1; funext j; exact (Fin.cast hNo0 j).elim0
        · intro l hl; simp only [rP'2, List.mem_singleton] at hl; subst hl
          simp only [Literal.realize_def, ↓reduceIte, AtomFormula.realize_rel]
          convert hPa using 1; funext j
          rw [Subsingleton.elim j 0]; rfl
        · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
          simp only [rP'2, Term.realize_var, Function.comp_apply]
          exact congrArg a (Subsingleton.elim 0 _)
  · -- Prove `¬ F.IsBounded` using `remark1StdStruct (k + 1)`!
    rintro ⟨k, hk⟩
    let _ : remark1Lang.Structure (Fin (k + 2)) := remark1StdStruct (k + 1)
    have hψ_std : Fin (k + 2) ⊨ ψ := by
      rw [hψ_real]
      refine ⟨fun x => lt_irrefl x, fun x y z => lt_trans, fun x y => lt_trichotomy x y,
        fun x => Nat.not_lt_zero x.val, fun x y => ?_⟩
      change x.val + 1 = y.val ↔ x < y ∧ ∀ z : Fin (k + 2), ¬ (x < z ∧ z < y)
      constructor
      · intro h
        refine ⟨by omega, fun z ⟨h1, h2⟩ => by omega⟩
      · rintro ⟨hlt, hno⟩
        by_contra hne
        have hlt2 : x.val + 1 < y.val := by omega
        exact hno ⟨x.val + 1, by omega⟩
          ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩
    have hflStd : flatEval ψF (Fin.elim0 : Fin 0 → Fin (k + 2)) ↔ Fin (k + 2) ⊨ ψ := by
      change (Formula.relabel Empty.elim ψ).Realize (Fin.elim0 : Fin 0 → Fin (k + 2)) ↔
        Formula.Realize ψ (default : Empty → Fin (k + 2))
      rw [Formula.realize_relabel]
      exact iff_of_eq (congrArg (Formula.Realize (M := Fin (k + 2)) ψ) (Subsingleton.elim _ _))
    have hNoEmpty : ∀ m, (fun j => Fin.elim0 (Fin.cast hNo0 j)) ∉ P.stage (Fin (k +
      2)) m noIdx := by
      intro m hmem
      have hle := P.stage_le_lfp (Fin (k + 2)) m noIdx hmem
      rw [hBaseLfp (Fin (k + 2)) pNo] at hle
      change ((fun j => Fin.elim0 (Fin.cast hNo0 j)) ∘ Fin.cast _) ∈
        Pψ.lfp (Fin (k + 2)) pNo at hle
      have hle' : (Fin.elim0 : Fin 0 → Fin (k + 2)) ∘ Fin.cast hpNo ∈
          Pψ.lfp (Fin (k + 2)) pNo := by
        convert hle using 1; funext j; exact (hpNo ▸ j).elim0
      exact (((hlfpψ (Fin (k + 2))).2 Fin.elim0).1 hle') (hflStd.2 hψ_std)
    have hQbound : ∀ m (x : Fin (k + 2)),
        (fun _ => x) ∈ P.stage (Fin (k + 2)) m qIdx → x.val < m := by
      intro m
      induction m with
      | zero => intro x hx; exact absurd hx (by simp [DatalogProgram.stage_zero])
      | succ m ih =>
        intro x hx
        rw [DatalogProgram.stage_succ, DatalogProgram.mem_step_iff] at hx
        obtain ⟨r', hr', v, hbody, hhead⟩ := hx
        simp only [P, newRules, List.cons_append, List.nil_append,
          List.mem_cons, List.mem_map] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | ⟨r₀, _, rfl⟩
        · have hx0 : x = 0 := by
            have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast hQ1.symm 0)
            have hmin0 : Term.realize v (minTerm : remark1Lang.Term (Fin 0)) = (0 : Fin (k + 2)) :=
              rfl
            simpa [rQ0, hmin0] using this.symm
          subst hx0; exact Nat.zero_lt_succ m
        · have hv1 : v 1 = x := by
            have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast hQ1.symm 0)
            simpa [rQstep] using this
          have hQv0 : (fun _ => v 0) ∈ P.stage (Fin (k + 2)) m qIdx := by
            have := hbody.1 _ List.mem_cons_self
            rw [RevisedAtom.holds_ofAtom] at this
            simpa [RelAtom.holds_def] using this
          have hsucc_v : (v 0).val + 1 = (v 1).val := by
            have := hbody.2.1 ⟨true, .rel relSucc ![.var 0, .var 1]⟩ (by simp [rQstep])
            have heq2 : (fun j : Fin 2 =>
                Term.realize (L := remark1Lang) v (![.var 0, .var 1] j)) = ![v 0, v 1] := by
              funext j; refine Fin.cases rfl (fun q => ?_) j
              rw [Subsingleton.elim q 0]; rfl
            simp only [Literal.realize_def, ↓reduceIte, AtomFormula.realize_rel, heq2] at this
            exact this
          have := ih (v 0) hQv0
          omega
        · have hv := congrArg Fin.val (congrArg Sigma.fst hhead); simp [rP'1, qIdx, p'Idx] at hv
        · have hv := congrArg Fin.val (congrArg Sigma.fst hhead); simp [rP'2, qIdx, p'Idx] at hv
        · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
          simp [qIdx, N] at hv; omega
    have hReal : (⟨P, p'Idx, hP'1⟩ : DatalogFormula remark1Lang 1).Realize ![Fin.last (k + 1)] := by
      have hYes : (fun j => Fin.elim0 (Fin.cast hYes0 j)) ∈ P.lfp (Fin (k + 2)) yesIdx := by
        rw [hBaseLfp (Fin (k + 2)) pYes]
        change ((fun j => Fin.elim0 (Fin.cast hYes0 j)) ∘ Fin.cast _) ∈ Pψ.lfp (Fin (k + 2)) pYes
        have hY := ((hlfpψ (Fin (k + 2))).1 Fin.elim0).2 (hflStd.2 hψ_std)
        convert hY using 1; funext j; exact (hpYes ▸ j).elim0
      have hQstd : ∀ (i : ℕ) (hi : i < k + 2),
          (fun _ => (⟨i, hi⟩ : Fin (k + 2))) ∈ P.lfp (Fin (k + 2)) qIdx := by
        intro i
        induction i with
        | zero =>
          intro hi
          rw [hlfp_eq (Fin (k + 2)), DatalogProgram.mem_step_iff]
          refine ⟨rQ0, by simp [P, newRules], Fin.elim0,
            ⟨?_, by simp [rQ0], by simp [rQ0]⟩, ?_⟩
          · intro α hα; simp only [rQ0, List.mem_singleton] at hα; subst hα
            rw [RevisedAtom.holds_ofAtom]
            change (fun j => Term.realize _ _) ∈ P.lfp (Fin (k + 2)) yesIdx
            convert hYes using 1; funext j; exact (Fin.cast hYes0 j).elim0
          · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_)); simp [rQ0, minTerm]; rfl
        | succ i ih =>
          intro hi
          rw [hlfp_eq (Fin (k + 2)), DatalogProgram.mem_step_iff]
          refine ⟨rQstep, by simp [P, newRules],
            ![(⟨i, by omega⟩ : Fin (k + 2)), (⟨i + 1, hi⟩ : Fin (k + 2))],
            ⟨?_, ?_, by simp [rQstep]⟩, ?_⟩
          · intro α hα; simp only [rQstep, List.mem_cons, List.not_mem_nil, or_false] at hα
            rcases hα with rfl | rfl <;> rw [RevisedAtom.holds_ofAtom]
            · simpa [RelAtom.holds_def] using ih (by omega)
            · change (fun j => Term.realize _ _) ∈ P.lfp (Fin (k + 2)) yesIdx
              convert hYes using 1; funext j; exact (Fin.cast hYes0 j).elim0
          · intro l hl; simp only [rQstep, List.mem_singleton] at hl; subst hl
            rfl
          · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_)); simp [rQstep]
      rw [DatalogFormula.realize_def, hlfp_eq (Fin (k + 2)), DatalogProgram.mem_step_iff]
      refine ⟨rP'1, by simp [P, newRules], ![Fin.last (k + 1)],
        ⟨?_, ?_, by simp [rP'1]⟩, ?_⟩
      · intro α hα; simp only [rP'1, List.mem_cons, List.not_mem_nil, or_false] at hα
        rcases hα with rfl | rfl <;> rw [RevisedAtom.holds_ofAtom]
        · have hlast : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
          simpa [RelAtom.holds_def, hlast] using hQstd (k + 1) (by omega)
        · change (fun j => Term.realize _ _) ∈ P.lfp (Fin (k + 2)) yesIdx
          convert hYes using 1; funext j; exact (Fin.cast hYes0 j).elim0
      · intro l hl; simp only [rP'1, List.mem_singleton] at hl; subst hl; rfl
      · refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        simp only [rP'1, Term.realize_var, Function.comp_apply]
        exact congrArg ![Fin.last (k + 1)] (Subsingleton.elim 0 _)
    have hSt := (hk (Fin (k + 2)) ![Fin.last (k + 1)]).2 hReal
    cases k with
    | zero => exact hSt
    | succ k' =>
      rw [DatalogFormula.stageRealize_def, DatalogProgram.stage_succ,
        DatalogProgram.mem_step_iff] at hSt
      obtain ⟨r', hr', v, hbody, hhead⟩ := hSt
      simp only [P, newRules, List.cons_append, List.nil_append,
        List.mem_cons, List.mem_map] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | ⟨r₀, _, rfl⟩
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead); simp [rQ0, qIdx, p'Idx] at hv
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead); simp [rQstep, qIdx, p'Idx] at hv
      · have hv0 : v 0 = Fin.last (k' + 2) := by
          have := congrFun (eq_of_heq (Sigma.ext_iff.mp hhead).2) (Fin.cast hP'1.symm 0)
          simpa [rP'1] using this
        have hQv0 : (fun _ => v 0) ∈ P.stage (Fin (k' + 3)) k' qIdx := by
          have := hbody.1 _ List.mem_cons_self
          rw [RevisedAtom.holds_ofAtom] at this
          simpa [RelAtom.holds_def] using this
        have hlt := hQbound k' (v 0) hQv0
        rw [hv0] at hlt
        simp at hlt
      · have hNo := hbody.1 atomNo (by simp [rP'2])
        rw [RevisedAtom.holds_ofAtom, RelAtom.holds_def] at hNo
        refine hNoEmpty k' ?_
        convert hNo using 1; funext j; exact (Fin.cast hNo0 j).elim0
      · have hv := congrArg Fin.val (congrArg Sigma.fst hhead)
        simp [p'Idx, N] at hv; omega

end Remark1

end Papers.arxiv_2209_04837
