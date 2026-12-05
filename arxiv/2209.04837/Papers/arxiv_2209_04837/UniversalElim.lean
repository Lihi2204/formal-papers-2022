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

public import Papers.arxiv_2209_04837.Collapse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic

/-!
# Universal Second-Order Quantifier Elimination (Proposition 1 and Corollary 1)

This module formalizes the repaired Proposition 1 and Corollary 1 of Section 3 of Feng and Zhao
(`arXiv:2209.04837`):

* **Proposition 1 (repaired)** (`prop1_existential_collapse`): every generalized second-order
  revised Horn formula over a relational-and-constant language `L` is equivalent on all structures
  to an existential generalized revised Horn formula whose second-order guards are relabeled from
  the original guards and whose literal guards are either relabeled from the original literals or
  equality/inequality literals (`t₁ = t₂`, `t₁ ≠ t₂`). Atomic body structure is preserved.
* **Corollary 1** (`corollary1_soHornR_collapse`, `corollary1_soHornStarR_collapse`,
  `soHorn_collapse`, `soHornStar_collapse`): `SO-HORN`, `SO-HORN*`, `SO-HORN^r`, and
  `SO-HORN^{*r}` all collapse to their existential fragments on all structures.

## Main results

* `Papers.arxiv_2209_04837.prop1_existential_collapse`: repaired Proposition 1.
* `Papers.arxiv_2209_04837.soHorn_existential_collapse`: existential collapse preserving all four
  second-order Horn fragments.
* `Papers.arxiv_2209_04837.corollary1_soHornR_collapse`,
  `Papers.arxiv_2209_04837.corollary1_soHornStarR_collapse`: Corollary 1.

## References

* S. Feng and X. Zhao, *The Complexity and Expressive Power of Second-Order Extended Logic*,
  Studies in Logic 5 (2012), 11–34, `arXiv:2209.04837`, Section 3.
* E. Grädel, *The expressive power of second order Horn logic*, STACS 1991, Theorem 5.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Repaired Proposition 1: Eliminating Universal Second-Order Quantifiers -/

section EliminateUniversal

variable {L : Language.{u, v}} {free : ℕ}

/-- Count of universal second-order quantifiers in a formula prefix. -/
private def countAll (Φ : GenHornFormula L free) : ℕ :=
  (List.finRange Φ.numRel).countP (fun i => Φ.quant i == .all)

private theorem countP_all_eq_card {n : ℕ} (q : Fin n → SOQuantifier) :
    (List.finRange n).countP (fun i => q i == .all) =
      (Finset.univ.filter (fun i : Fin n => q i = .all)).card := by
  rw [List.countP_eq_length_filter]
  have hflt : (List.finRange n).filter (fun i => q i == .all) =
      (List.finRange n).filter (fun i => decide (q i = .all)) :=
    congrArg (List.filter · (List.finRange n)) (funext fun i => by cases q i <;> rfl)
  rw [hflt]
  have hnd : ((List.finRange n).filter (fun i => decide (q i = .all))).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp

/-- Pack `Fin d ⊕ Fin m ⊕ Fin m ⊕ Unit` into `Fin (d + m + m + 1)`. -/
private def packNewEquiv (d m : ℕ) : Fin d ⊕ Fin m ⊕ Fin m ⊕ Unit ≃ Fin (d + m + m + 1) :=
  ((Equiv.sumAssoc (Fin d) (Fin m) (Fin m ⊕ Unit)).symm.trans
    ((Equiv.sumAssoc (Fin d ⊕ Fin m) (Fin m) Unit).symm.trans
      (Equiv.sumCongr (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
        (Equiv.equivPUnit (Fin 1)).symm))).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)

private theorem set_comp_finCast_heq {M : Type w} {n₁ n₂ : ℕ} (h : n₂ = n₁)
    (S : Set (Fin n₂ → M)) :
    HEq {t : Fin n₁ → M | t ∘ Fin.cast h ∈ S} S := by
  subst h; rfl

private theorem relInterp_cast_heq {V : Type} {M : Type w} {ar₁ ar₂ : V → ℕ}
    (h : ar₁ = ar₂) (R : RelInterp ar₁ M) (i : V) :
    HEq ((h ▸ R) i) (R i) := by
  subst h; rfl

private theorem realize_finAppend {L : Language.{u, v}} {α : Type*} {M : Type w}
    [L.Structure M] {m n : ℕ} (σ : α → M)
    (u : Fin m → L.Term α) (v : Fin n → L.Term α) :
    (fun k => (Fin.append u v k).realize σ) =
      Fin.append (fun k => (u k).realize σ) (fun k => (v k).realize σ) := by
  funext k; exact Fin.addCases (fun i => by simp) (fun j => by simp) k

/-- Single-step elimination of the innermost universal second-order quantifier in a
`GenHornFormula`. -/
private theorem eliminate_one_all [IsRelOrConst L] (Φ : GenHornFormula L free)
    (hpos : 0 < countAll Φ) :
    ∃ Ψ : GenHornFormula L free,
      countAll Ψ < countAll Φ ∧
      GuardsFrom Φ Ψ ∧
      (Φ.IsAtomicBody → Ψ.IsAtomicBody) ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
  have hexAll : ∃ i : Fin Φ.numRel, Φ.quant i = .all := by
    by_contra hall
    push Not at hall
    have h0 : countAll Φ = 0 := by
      unfold countAll
      rw [List.countP_eq_zero]
      intro i _; simp [hall i]
    omega
  classical
  let S : Finset (Fin Φ.numRel) := Finset.univ.filter (fun i => Φ.quant i = .all)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hexAll
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let dFin : Fin Φ.numRel := S.max' hSne
  have hdAll : Φ.quant dFin = .all := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hdMax : ∀ j : Fin Φ.numRel, dFin < j → Φ.quant j = .ex := by
    intro j hj
    cases hqj : Φ.quant j with
    | ex => rfl
    | all =>
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqj⟩
      exact absurd (Finset.le_max' S j hmem) (not_le_of_gt hj)
  let d : ℕ := dFin.val
  let m : ℕ := Φ.numRel - d - 1
  have hnum : d + 1 + m = Φ.numRel := by omega
  let castIdx : Fin (d + 1 + m) ≃ Fin Φ.numRel := finCongr hnum
  let arU : Fin d → ℕ :=
    fun i => Φ.arity (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) i)))
  let p : ℕ :=
    Φ.arity (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.natAdd d (0 : Fin (1 + m)))))
  let arR : Fin m → ℕ := fun j =>
    Φ.arity (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.natAdd d ⟨j.val + 1, by omega⟩)))
  let V_mid := Fin d ⊕ Unit ⊕ Fin m
  let arMid : V_mid → ℕ := Sum.elim arU (Sum.elim (fun _ => p) arR)
  let toMid : Fin Φ.numRel → V_mid := fun i =>
    if h : i.val < d then .inl ⟨i.val, h⟩
    else if h' : i.val = d then .inr (.inl ())
    else .inr (.inr ⟨i.val - d - 1, by omega⟩)
  have hArMid : ∀ i : Fin Φ.numRel, arMid (toMid i) = Φ.arity i := by
    intro i
    simp only [toMid]
    split_ifs with h h'
    · simp only [arMid, Sum.elim_inl, arU, castIdx, finCongr_apply]
      congr 1
    · simp only [arMid, Sum.elim_inr, Sum.elim_inl, p, castIdx, finCongr_apply]
      congr 1; exact Fin.ext (by simp [Fin.natAdd, h'])
    · simp only [arMid, Sum.elim_inr, arR, castIdx, finCongr_apply]
      congr 1; exact Fin.ext (by simp [Fin.natAdd]; omega)
  let midClauses : List (GenHornClause L arMid free) :=
    Φ.clauses.map (mapClauseRel toMid hArMid)
  let V_new := Fin d ⊕ Fin m ⊕ Fin m ⊕ Unit
  let arNew : V_new → ℕ :=
    Sum.elim arU (Sum.elim (fun j => p + arR j) (Sum.elim arR (fun _ => 1)))
  let topClause (C : GenHornClause L arMid free) : List (GenHornClause L arNew free) :=
    let mapBody : List (RevisedAtom L arNew (Fin free ⊕ Fin C.width)) :=
      C.body.filterMap fun α =>
        match α.rel, α.args with
        | .inl i, args => some ⟨α.bound, .inl i, args⟩
        | .inr (.inl ()), _ => none
        | .inr (.inr j), args => some ⟨α.bound, .inr (.inr (.inl j)), args⟩
    match C.head with
    | none => [⟨C.width, mapBody, C.lits, C.soGuards, none⟩]
    | some ⟨.inl i, args⟩ => [⟨C.width, mapBody, C.lits, C.soGuards, some ⟨.inl i, args⟩⟩]
    | some ⟨.inr (.inl ()), _⟩ => []
    | some ⟨.inr (.inr j), args⟩ =>
        [⟨C.width, mapBody, C.lits, C.soGuards, some ⟨.inr (.inr (.inl j)), args⟩⟩]
  let coatomClauses (C : GenHornClause L arMid free) : List (GenHornClause L arNew free) :=
    let w' := p + C.width
    let liftVar : Fin free ⊕ Fin C.width → Fin free ⊕ Fin w' :=
      Sum.map id (Fin.natAdd p)
    let yTerm (k : Fin p) : L.Term (Fin free ⊕ Fin w') := .var (.inr (Fin.castAdd C.width k))
    let mapBody : List (RevisedAtom L arNew (Fin free ⊕ Fin w')) :=
      C.body.filterMap fun α =>
        match α.rel, α.args with
        | .inl i, args =>
          some ⟨α.bound, .inl i, fun k => (args k).relabel (Sum.map liftVar id)⟩
        | .inr (.inr j), args =>
          some ⟨α.bound, .inr (.inl j),
            Fin.append (fun k => (yTerm k).relabel Sum.inl)
              (fun k => (args k).relabel (Sum.map liftVar id))⟩
        | .inr (.inl ()), _ =>
          if p = 0 ∧ 0 < α.bound then
            some ⟨1, .inr (.inr (.inr ())), ![.var (.inr 0)]⟩
          else none
    let disjs : List (List (Literal L (Fin free ⊕ Fin w'))) :=
      C.body.filterMap fun α =>
        match α.rel, α.args with
        | .inr (.inl ()), args =>
          if 0 < p then
            some (neDisjuncts (fun k => (args k).relabel (Sum.map liftVar id)) yTerm)
          else if α.bound = 0 then
            some []
          else none
        | _, _ => none
    let baseLits := C.lits.map (Literal.relabel liftVar)
    let baseSO := C.soGuards.map (SOFormula.relabel liftVar)
    match C.head with
    | none => expandDisjs mapBody baseLits baseSO none disjs
    | some ⟨.inl i, args⟩ =>
      expandDisjs mapBody baseLits baseSO
        (some ⟨.inl i, fun k => (args k).relabel liftVar⟩) disjs
    | some ⟨.inr (.inr j), args⟩ =>
      expandDisjs mapBody baseLits baseSO
        (some ⟨.inr (.inl j), Fin.append yTerm (fun k => (args k).relabel liftVar)⟩) disjs
    | some ⟨.inr (.inl ()), args⟩ =>
      let eqLits : List (Literal L (Fin free ⊕ Fin w')) :=
        (List.finRange p).map fun k => Literal.eq ((args k).relabel liftVar) (yTerm k)
      expandDisjs mapBody (eqLits ++ baseLits) baseSO none disjs
  let emptyClause : GenHornClause L arNew free :=
    { width := 1
      body := [RevisedAtom.ofAtom ⟨.inr (.inr (.inr ())), ![.var (.inr 0)]⟩]
      lits := []
      soGuards := []
      head := none }
  let newClausesV : List (GenHornClause L arNew free) :=
    emptyClause :: (midClauses.flatMap topClause ++ midClauses.flatMap coatomClauses)
  let eNew := packNewEquiv d m
  let arFin : Fin (d + m + m + 1) → ℕ := fun i => arNew (eNew.symm i)
  let qFin : Fin (d + m + m + 1) → SOQuantifier := fun i =>
    match eNew.symm i with
    | .inl j => Φ.quant (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) j)))
    | .inr _ => .ex
  let Ψ : GenHornFormula L free :=
    { numRel := d + m + m + 1
      arity := arFin
      quant := qFin
      clauses := newClausesV.map (mapClauseRel eNew (fun v => by simp [arFin])) }
  have heNew_inl : ∀ i : Fin d,
      eNew (.inl i) = Fin.cast (by omega) (Fin.castAdd (m + m + 1) i) := by
    intro i; apply Fin.ext; simp [eNew, packNewEquiv, Equiv.sumAssoc, finSumFinEquiv]
  -- 1. Show `countAll Ψ < countAll Φ`.
  have hcount : countAll Ψ < countAll Φ := by
    unfold countAll
    rw [countP_all_eq_card Ψ.quant, countP_all_eq_card Φ.quant]
    let f₀ : Fin d → Fin Φ.numRel :=
      fun i => castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) i))
    have hcard : (Finset.univ.filter (fun i : Fin Ψ.numRel => Ψ.quant i = .all)).card =
        (Finset.univ.filter (fun i : Fin d => Φ.quant (f₀ i) = .all)).card := by
      refine (Finset.card_bij (fun i _ => eNew (.inl i)) ?_ ?_ ?_).symm
      · intro i hi
        have hqi := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Ψ, qFin, f₀, hqi]⟩
      · intro i₁ _ i₂ _ heq
        have heq' : (Sum.inl i₁ : V_new) = .inl i₂ := eNew.injective heq
        exact Sum.inl.inj heq'
      · intro j hj
        have hqj := (Finset.mem_filter.mp hj).2
        simp only [Ψ, qFin] at hqj
        revert hqj
        cases hs : eNew.symm j with
        | inr _ => intro hqj; exact False.elim (SOQuantifier.noConfusion hqj)
        | inl i =>
          intro hqj
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqj⟩,
            ((Equiv.symm_apply_eq eNew).mp hs).symm⟩
    have hinj : Function.Injective f₀ := fun i₁ i₂ h =>
      Fin.ext (by have := congrArg Fin.val h; simpa [f₀, castIdx] using this)
    rw [hcard, ← Finset.card_image_of_injective _ hinj]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩)
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · have hdMem : dFin ∈ Finset.univ.filter (fun i : Fin Φ.numRel => Φ.quant i = .all) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdAll⟩
      rw [← hEq, Finset.mem_image] at hdMem
      obtain ⟨i, _, hi⟩ := hdMem
      have hval := congrArg Fin.val hi
      simp only [f₀, castIdx, finCongr_apply, Fin.val_cast, Fin.val_castAdd] at hval
      exact absurd hval (ne_of_lt i.isLt)
  -- 2. Show `GuardsFrom Φ Ψ`.
  have hGuards : GuardsFrom Φ Ψ := by
    refine ⟨fun C' hC' β' hβ' => ?_, fun C' hC' l' hl' => ?_⟩
    · simp only [Ψ, List.mem_map] at hC'
      obtain ⟨C₀, hC₀, rfl⟩ := hC'
      rw [mapClauseRel_soGuards] at hβ'
      simp only [newClausesV, List.mem_cons, List.mem_append, List.mem_flatMap] at hC₀
      rcases hC₀ with rfl | ⟨Cm, hCm, htop⟩ | ⟨Cm, hCm, hco⟩
      · simp [emptyClause] at hβ'
      · simp only [midClauses, List.mem_map] at hCm
        obtain ⟨C, hC, hCm_eq⟩ := hCm
        have hrefl : ∀ {w₀} (β₀ : SOFormula L [] (Fin free ⊕ Fin w₀)),
            β₀ = β₀.relabel (Sum.map id id) := fun β₀ => by
          rw [sum_map_id_id, soFormula_relabel_id]
        dsimp only [topClause] at htop
        cases hhd : Cm.head with
        | none =>
          rw [hhd] at htop; simp only [List.mem_singleton] at htop; subst htop; subst hCm_eq
          exact ⟨C, hC, β', hβ', id, hrefl β'⟩
        | some hd =>
          rw [hhd] at htop
          rcases hd with ⟨r, args⟩
          cases r with
          | inl i =>
            simp only [List.mem_singleton] at htop; subst htop; subst hCm_eq
            exact ⟨C, hC, β', hβ', id, hrefl β'⟩
          | inr s =>
            cases s with
            | inl u => simp at htop
            | inr j =>
              simp only [List.mem_singleton] at htop; subst htop; subst hCm_eq
              exact ⟨C, hC, β', hβ', id, hrefl β'⟩
      · simp only [midClauses, List.mem_map] at hCm
        obtain ⟨C, hC, hCm_eq⟩ := hCm
        have hPso : ∀ β ∈ Cm.soGuards.map
            (SOFormula.relabel (Sum.map id (Fin.natAdd p))),
            ∃ C₁ ∈ Φ.clauses, ∃ β₁ ∈ C₁.soGuards, ∃ f : Fin C₁.width → Fin (p + Cm.width),
              β = β₁.relabel (Sum.map id f) := by
          intro β hβ
          subst hCm_eq
          simp only [List.mem_map] at hβ
          obtain ⟨β₁, hβ₁, rfl⟩ := hβ
          exact ⟨C, hC, β₁, hβ₁, Fin.natAdd p, rfl⟩
        let Pso : ∀ {w}, SOFormula L [] (Fin free ⊕ Fin w) → Prop := fun {w} β =>
          ∃ C₁ ∈ Φ.clauses, ∃ β₁ ∈ C₁.soGuards, ∃ f : Fin C₁.width → Fin w,
            β = β₁.relabel (Sum.map id f)
        dsimp only [coatomClauses] at hco
        rcases hhd : Cm.head with _ | ⟨r, args⟩
        · rw [hhd] at hco; exact expandDisjs_soGuards_mem (P := Pso) hPso hco β' hβ'
        · rw [hhd] at hco
          cases r with
          | inl i => exact expandDisjs_soGuards_mem (P := Pso) hPso hco β' hβ'
          | inr s =>
            cases s with
            | inl u => exact expandDisjs_soGuards_mem (P := Pso) hPso hco β' hβ'
            | inr j => exact expandDisjs_soGuards_mem (P := Pso) hPso hco β' hβ'
    · simp only [Ψ, List.mem_map] at hC'
      obtain ⟨C₀, hC₀, rfl⟩ := hC'
      rw [mapClauseRel_lits] at hl'
      simp only [newClausesV, List.mem_cons, List.mem_append, List.mem_flatMap] at hC₀
      rcases hC₀ with rfl | ⟨Cm, hCm, htop⟩ | ⟨Cm, hCm, hco⟩
      · simp [emptyClause] at hl'
      · simp only [midClauses, List.mem_map] at hCm
        obtain ⟨C, hC, hCm_eq⟩ := hCm
        have hidLit : ∀ {w₀} (l₀ : Literal L (Fin free ⊕ Fin w₀)),
            l₀ = l₀.relabel (Sum.map id id) := fun l₀ => by
          rw [sum_map_id_id, literal_relabel_id]
        dsimp only [topClause] at htop
        cases hhd : Cm.head with
        | none =>
          rw [hhd] at htop; simp only [List.mem_singleton] at htop; subst htop; subst hCm_eq
          exact .inr ⟨C, hC, l', hl', id, hidLit l'⟩
        | some hd =>
          rw [hhd] at htop
          rcases hd with ⟨r, args⟩
          cases r with
          | inl i =>
            simp only [List.mem_singleton] at htop; subst htop; subst hCm_eq
            exact .inr ⟨C, hC, l', hl', id, hidLit l'⟩
          | inr s =>
            cases s with
            | inl u => simp at htop
            | inr j =>
              simp only [List.mem_singleton] at htop; subst htop; subst hCm_eq
              exact .inr ⟨C, hC, l', hl', id, hidLit l'⟩
      · simp only [midClauses, List.mem_map] at hCm
        obtain ⟨C, hC, hCm_eq⟩ := hCm
        let P : ∀ {w}, Literal L (Fin free ⊕ Fin w) → Prop := fun {w} l =>
          l.IsEqOrNe ∨ ∃ C₁ ∈ Φ.clauses, ∃ l₁ ∈ C₁.lits, ∃ f : Fin C₁.width → Fin w,
            l = l₁.relabel (Sum.map id f)
        have hPlits : ∀ l ∈ Cm.lits.map
            (Literal.relabel (Sum.map id (Fin.natAdd p))), P l := by
          intro l hl
          subst hCm_eq
          simp only [List.mem_map] at hl
          obtain ⟨l₁, hl₁, rfl⟩ := hl
          exact .inr ⟨C, hC, l₁, hl₁, Fin.natAdd p, rfl⟩
        have hPdisjs : ∀ D ∈ Cm.body.filterMap
            (α := RevisedAtom L arMid (Fin free ⊕ Fin Cm.width))
            (β := List (Literal L (Fin free ⊕ Fin (p + Cm.width)))) (fun α =>
              match α.rel, α.args with
              | .inr (.inl ()), args =>
                if 0 < p then
                  some (neDisjuncts (fun k => (args k).relabel
                    (Sum.map (Sum.map id (Fin.natAdd p)) id))
                    (fun k => .var (.inr (Fin.castAdd Cm.width k))))
                else if α.bound = 0 then some [] else none
              | _, _ => none), ∀ l ∈ D, P l := by
          intro D hD l hl
          simp only [List.mem_filterMap] at hD
          obtain ⟨⟨b, r, args⟩, _, hα⟩ := hD
          cases r with
          | inl _ => simp at hα
          | inr s =>
            cases s with
            | inr _ => simp at hα
            | inl u =>
              simp only at hα
              split_ifs at hα
              · simp only [Option.some.injEq] at hα; subst hα
                exact .inl (neDisjuncts_isEqOrNe _ _ hl)
              · simp only [Option.some.injEq] at hα; subst hα; simp at hl
        dsimp only [coatomClauses] at hco
        rcases hhd : Cm.head with _ | ⟨r, args⟩
        · rw [hhd] at hco; exact expandDisjs_lits_mem (P := P) hPlits hPdisjs hco l' hl'
        · rw [hhd] at hco
          cases r with
          | inl i => exact expandDisjs_lits_mem (P := P) hPlits hPdisjs hco l' hl'
          | inr s =>
            cases s with
            | inr j => exact expandDisjs_lits_mem (P := P) hPlits hPdisjs hco l' hl'
            | inl u =>
              refine expandDisjs_lits_mem (P := P) ?_ hPdisjs hco l' hl'
              intro l hl
              simp only [List.mem_append] at hl
              rcases hl with hl | hl
              · obtain ⟨k, _, hkl⟩ := List.mem_map.mp hl
                subst hkl; exact .inl ⟨_, _, rfl⟩
              · exact hPlits l hl
  -- 3. Show `Φ.IsAtomicBody → Ψ.IsAtomicBody`.
  have hAtomic : Φ.IsAtomicBody → Ψ.IsAtomicBody := by
    intro hAt C' hC' α' hα'
    simp only [Ψ, List.mem_map] at hC'
    obtain ⟨C₀, hC₀, rfl⟩ := hC'
    simp only [List.mem_map] at hα'
    obtain ⟨α₀, hα₀, rfl⟩ := hα'
    change α₀.bound = 0
    simp only [newClausesV, List.mem_cons, List.mem_append, List.mem_flatMap] at hC₀
    rcases hC₀ with rfl | ⟨Cm, hCm, htop⟩ | ⟨Cm, hCm, hco⟩
    · simp only [emptyClause, List.mem_singleton] at hα₀; subst hα₀; rfl
    · simp only [midClauses, List.mem_map] at hCm
      obtain ⟨C, hC, hCm_eq⟩ := hCm
      have hCAt : ∀ α ∈ Cm.body, α.IsAtomic := by
        intro α hα; subst hCm_eq; simp only [List.mem_map] at hα
        obtain ⟨β, hβ, rfl⟩ := hα; exact hAt C hC β hβ
      have htopBody : ∀ α ∈ Cm.body.filterMap
          (α := RevisedAtom L arMid (Fin free ⊕ Fin Cm.width))
          (β := RevisedAtom L arNew (Fin free ⊕ Fin Cm.width)) (fun α =>
            match α.rel, α.args with
            | .inl i, args => some ⟨α.bound, .inl i, args⟩
            | .inr (.inl ()), _ => none
            | .inr (.inr j), args => some ⟨α.bound, .inr (.inr (.inl j)), args⟩),
          α.IsAtomic := by
        intro α hα
        simp only [List.mem_filterMap] at hα
        obtain ⟨⟨b, r, args⟩, hβ, hβ'⟩ := hα
        have hβ0 : b = 0 := hCAt ⟨b, r, args⟩ hβ
        cases r with
        | inl i => simp only [Option.some.injEq] at hβ'; subst hβ'; exact hβ0
        | inr s =>
          cases s with
          | inl u => simp at hβ'
          | inr j => simp only [Option.some.injEq] at hβ'; subst hβ'; exact hβ0
      dsimp only [topClause] at htop
      rcases hhd : Cm.head with _ | ⟨r, args⟩
      · rw [hhd] at htop; simp only [List.mem_singleton] at htop; subst htop; exact htopBody α₀ hα₀
      · rw [hhd] at htop
        cases r with
        | inl i => simp only [List.mem_singleton] at htop; subst htop; exact htopBody α₀ hα₀
        | inr s =>
          cases s with
          | inl u => simp at htop
          | inr j => simp only [List.mem_singleton] at htop; subst htop; exact htopBody α₀ hα₀
    · simp only [midClauses, List.mem_map] at hCm
      obtain ⟨C, hC, hCm_eq⟩ := hCm
      have hCAt : ∀ α ∈ Cm.body, α.IsAtomic := by
        intro α hα; subst hCm_eq; simp only [List.mem_map] at hα
        obtain ⟨β, hβ, rfl⟩ := hα; exact hAt C hC β hβ
      have hcoBody : ∀ α ∈ Cm.body.filterMap
          (α := RevisedAtom L arMid (Fin free ⊕ Fin Cm.width))
          (β := RevisedAtom L arNew (Fin free ⊕ Fin (p + Cm.width))) (fun α =>
            match α.rel, α.args with
            | .inl i, args =>
              some ⟨α.bound, .inl i,
                fun k => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id)⟩
            | .inr (.inr j), args =>
              some ⟨α.bound, .inr (.inl j),
                Fin.append
                  (fun k => (.var (.inr (Fin.castAdd Cm.width k)) : L.Term _).relabel Sum.inl)
                  (fun k => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id))⟩
            | .inr (.inl ()), _ =>
              if p = 0 ∧ 0 < α.bound then some ⟨1, .inr (.inr (.inr ())), ![.var (.inr 0)]⟩
              else none),
          α.IsAtomic := by
        intro α hα
        simp only [List.mem_filterMap] at hα
        obtain ⟨⟨b, r, args⟩, hβ, hβ'⟩ := hα
        have hβ0 : b = 0 := hCAt ⟨b, r, args⟩ hβ
        cases r with
        | inl i => simp only [Option.some.injEq] at hβ'; subst hβ'; exact hβ0
        | inr s =>
          cases s with
          | inr j => simp only [Option.some.injEq] at hβ'; subst hβ'; exact hβ0
          | inl u =>
            simp only [hβ0, lt_self_iff_false, and_false, ↓reduceIte] at hβ'
            cases hβ'
      dsimp only [coatomClauses] at hco
      rcases hhd : Cm.head with _ | ⟨r, args⟩
      · rw [hhd] at hco; exact expandDisjs_isAtomicBody hcoBody hco α₀ hα₀
      · rw [hhd] at hco
        cases r with
        | inl i => exact expandDisjs_isAtomicBody hcoBody hco α₀ hα₀
        | inr s =>
          cases s with
          | inl u => exact expandDisjs_isAtomicBody hcoBody hco α₀ hα₀
          | inr j => exact expandDisjs_isAtomicBody hcoBody hco α₀ hα₀
  -- 4. Semantic equivalence `Ψ.Realize a ↔ Φ.Realize a`.
  refine ⟨Ψ, hcount, hGuards, hAtomic, fun M _ a => ?_⟩
  have hΨ_split : Ψ.Realize a ↔
      evalPrefix (fun i : Fin d =>
          Φ.quant (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) i))))
        arU fun U =>
        ∃ (R' : RelInterp (fun j => p + arR j) M) (R'' : RelInterp arR M)
          (E : Set (Fin 1 → M)),
          ∀ C ∈ newClausesV, C.Holds (relElim U (relElim R' (relElim R'' (fun _ => E)))) a := by
    rw [GenHornFormula.realize_def]
    have hassoc : d + (m + m + 1) = d + m + m + 1 := by omega
    let eqv : Fin (d + (m + m + 1)) ≃ Fin Ψ.numRel := finCongr hassoc
    rw [evalPrefix_finCongr hassoc Ψ.quant Ψ.arity]
    rw [evalPrefix_split_ex d (m + m + 1) (Ψ.quant ∘ eqv) (Ψ.arity ∘ eqv) (fun j => by
      simp only [Function.comp_apply, Ψ, qFin]
      have hnot : ∀ k : Fin d, eqv (Fin.natAdd d j) ≠ eNew (.inl k) := by
        intro k hk; rw [heNew_inl] at hk
        have hval := congrArg Fin.val hk
        simp only [eqv, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      cases hs : eNew.symm (eqv (Fin.natAdd d j)) with
      | inr _ => rfl
      | inl k => exact absurd ((Equiv.symm_apply_eq eNew).mp hs) (hnot k))]
    have hOuterQ : (fun i : Fin d => (Ψ.quant ∘ eqv) (Fin.castAdd (m + m + 1) i)) =
        (fun i : Fin d =>
          Φ.quant (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) i)))) := by
      funext i; simp only [Function.comp_apply, Ψ, qFin]
      have : eqv (Fin.castAdd (m + m + 1) i) = eNew (.inl i) := by
        rw [heNew_inl]; apply Fin.ext; simp [eqv]
      rw [this, Equiv.symm_apply_apply]
    have hOuterAr : (fun i : Fin d => (Ψ.arity ∘ eqv) (Fin.castAdd (m + m + 1) i)) = arU := by
      funext i; simp only [Function.comp_apply, Ψ, arFin]
      have : eqv (Fin.castAdd (m + m + 1) i) = eNew (.inl i) := by
        rw [heNew_inl]; apply Fin.ext; simp [eqv]
      rw [this, Equiv.symm_apply_apply]; rfl
    have hevalCast : ∀ {q₁ q₂ : Fin d → SOQuantifier} {ar₁ ar₂ : Fin d → ℕ}
        (hq : q₁ = q₂) (har : ar₁ = ar₂)
        {P₁ : RelInterp ar₁ M → Prop} {P₂ : RelInterp ar₂ M → Prop},
        (∀ U, P₁ U ↔ P₂ (har ▸ U)) → (evalPrefix q₁ ar₁ P₁ ↔ evalPrefix q₂ ar₂ P₂) := by
      intro q₁ q₂ ar₁ ar₂ hq har P₁ P₂ hP
      subst hq; subst har; exact evalPrefix_congr hP
    refine hevalCast hOuterQ hOuterAr fun U => ?_
    have heqv_inl : ∀ k : Fin d, eqv.symm (eNew (.inl k)) = Fin.castAdd (m + m + 1) k := by
      intro k; rw [heNew_inl]; apply Fin.ext; simp [eqv]
    constructor
    · rintro ⟨Rest, hRest⟩
      let Rfull : RelInterp Ψ.arity M := fun i =>
        let j := eqv.symm i
        if h : j.val < d then
          cast (congrArg (fun n => Set (Fin n → M)) (by
            have hi : eqv (Fin.castAdd (m + m + 1) ⟨j.val, h⟩) = i := by
              apply Fin.ext; simp [eqv, j]
            change (Ψ.arity ∘ eqv) (Fin.castAdd (m + m + 1) ⟨j.val, h⟩) = Ψ.arity i
            rw [Function.comp_apply, hi])) (U ⟨j.val, h⟩)
        else
          cast (congrArg (fun n => Set (Fin n → M)) (by
            have hjlt : j.val < d + (m + m + 1) := j.isLt
            have hjge : d ≤ j.val := not_lt.mp h
            have hbound : j.val - d < m + m + 1 := Nat.sub_lt_left_of_lt_add hjge hjlt
            have hi : eqv (Fin.natAdd d ⟨j.val - d, hbound⟩) = i := by
              apply Fin.ext
              simp only [eqv, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd, j]
              exact Nat.add_sub_of_le (Nat.le_of_not_lt h)
            change (Ψ.arity ∘ eqv) (Fin.natAdd d ⟨j.val - d, hbound⟩) = Ψ.arity i
            rw [Function.comp_apply, hi]))
            (Rest ⟨j.val - d, Nat.sub_lt_left_of_lt_add (not_lt.mp h) j.isLt⟩)
      let R' : RelInterp (fun j => p + arR j) M := fun j =>
        cast (congrArg (fun n => Set (Fin n → M)) (by simp [Ψ, arFin, arNew]))
          (Rfull (eNew (.inr (.inl j))))
      let R'' : RelInterp arR M := fun j =>
        cast (congrArg (fun n => Set (Fin n → M)) (by simp [Ψ, arFin, arNew]))
          (Rfull (eNew (.inr (.inr (.inl j)))))
      let E : Set (Fin 1 → M) :=
        cast (congrArg (fun n => Set (Fin n → M)) (by simp [Ψ, arFin, arNew]))
          (Rfull (eNew (.inr (.inr (.inr ())))))
      refine ⟨R', R'', E, fun C hC => ?_⟩
      have hCΨ := hRest _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
      rw [holds_mapClauseRel] at hCΨ
      refine (iff_of_eq (congrArg (fun ρ => C.Holds ρ a) ?_)).mp hCΨ
      funext v; apply eq_of_heq; refine (set_comp_finCast_heq _ _).trans ?_
      dsimp only; split_ifs with hlt
      · refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        cases v with
        | inl k =>
          have hk : (⟨(eqv.symm (eNew (.inl k))).val, hlt⟩ : Fin d) = k :=
            Fin.ext (by simp [heqv_inl])
          rw [hk, relElim_inl]
          exact (relInterp_cast_heq hOuterAr U k).symm
        | inr s =>
          exfalso
          have hEq : eNew (.inr s) = eNew (.inl ⟨(eqv.symm (eNew (.inr s))).val, hlt⟩) := by
            rw [heNew_inl]; apply Fin.ext; simp [eqv]
          have hsum := congrArg (fun x : V_new => match x with | .inl _ => true | .inr _ => false)
            (eNew.injective hEq)
          exact Bool.noConfusion hsum
      · refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        have hRfull_ge : ∀ (w : V_new) (hw : ¬ (eqv.symm (eNew w)).val < d),
            HEq (Rest ⟨(eqv.symm (eNew w)).val - d,
                Nat.sub_lt_left_of_lt_add (not_lt.mp hw) (eqv.symm (eNew w)).isLt⟩)
              (Rfull (eNew w)) := by
          intro w hw; dsimp only [Rfull]; rw [dite_eq_right_of_eq_false (eq_false hw)]
          exact (cast_heq _ _).symm
        cases v with
        | inl k => exfalso; apply hlt; rw [heqv_inl]; exact k.isLt
        | inr s =>
          cases s with
          | inl j =>
            refine (hRfull_ge _ hlt).trans ?_
            dsimp only [relElim_inr, relElim_inl, R']; exact (cast_heq _ _).symm
          | inr s' =>
            cases s' with
            | inl j =>
              refine (hRfull_ge _ hlt).trans ?_
              dsimp only [relElim_inr, relElim_inl, R'']; exact (cast_heq _ _).symm
            | inr u =>
              refine (hRfull_ge _ hlt).trans ?_
              dsimp only [relElim_inr, E]; exact (cast_heq _ _).symm
    · rintro ⟨R', R'', E, hAll⟩
      let Rvec : RelInterp arNew M :=
        relElim (hOuterAr ▸ U) (relElim R' (relElim R'' (fun _ => E)))
      let Rest : RelInterp (fun j : Fin (m + m + 1) => (Ψ.arity ∘ eqv) (Fin.natAdd d j)) M :=
        fun j => Rvec (eNew.symm (eqv (Fin.natAdd d j)))
      refine ⟨Rest, fun CΨ hCΨ => ?_⟩
      simp only [Ψ, List.mem_map] at hCΨ
      obtain ⟨C, hC, rfl⟩ := hCΨ
      rw [holds_mapClauseRel]
      refine (iff_of_eq (congrArg (fun ρ => C.Holds ρ a) ?_)).mpr (hAll C hC)
      funext v; apply eq_of_heq; refine (set_comp_finCast_heq _ _).trans ?_
      dsimp only; split_ifs with hlt
      · refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        cases v with
        | inl k =>
          have hk : (⟨(eqv.symm (eNew (.inl k))).val, hlt⟩ : Fin d) = k :=
            Fin.ext (by simp [heqv_inl])
          rw [hk]; dsimp only [Rvec, relElim_inl]
          exact (relInterp_cast_heq hOuterAr U k).symm
        | inr s =>
          exfalso
          have hEq : eNew (.inr s) = eNew (.inl ⟨(eqv.symm (eNew (.inr s))).val, hlt⟩) := by
            rw [heNew_inl]; apply Fin.ext; simp [eqv]
          have hsum := congrArg (fun x : V_new => match x with | .inl _ => true | .inr _ => false)
            (eNew.injective hEq)
          exact Bool.noConfusion hsum
      · refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        dsimp only [Rest]
        have hi : eNew.symm (eqv (Fin.natAdd d ⟨(eqv.symm (eNew v)).val - d,
            Nat.sub_lt_left_of_lt_add (not_lt.mp hlt) (eqv.symm (eNew v)).isLt⟩)) = v := by
          have he : eqv (Fin.natAdd d ⟨(eqv.symm (eNew v)).val - d,
              Nat.sub_lt_left_of_lt_add (not_lt.mp hlt) (eqv.symm (eNew v)).isLt⟩) = eNew v := by
            apply Fin.ext
            simp only [eqv, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            exact Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
          rw [he, Equiv.symm_apply_apply]
        exact congr_arg_heq Rvec hi
  have hΦ_split : Φ.Realize a ↔
      evalPrefix (fun i : Fin d =>
          Φ.quant (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) i))))
        arU fun U =>
        ∀ P : Set (Fin p → M), ∃ R : RelInterp arR M,
          ∀ C ∈ midClauses, C.Holds (relElim U (relElim (fun _ => P) R)) a := by
    rw [GenHornFormula.realize_def]
    rw [evalPrefix_finCongr hnum Φ.quant Φ.arity, evalPrefix_split]
    refine evalPrefix_congr fun U => ?_
    rw [evalPrefix_finCongr (Nat.add_comm 1 m).symm]
    rw [evalPrefix_succ]
    have hqd : Φ.quant (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm
        (Fin.natAdd d (finCongr (Nat.add_comm 1 m).symm (0 : Fin (m + 1)))))) = .all := by
      convert hdAll using 2; apply Fin.ext; simp [castIdx, d]
    simp only [Function.comp_apply] at ⊢
    rw [hqd]; dsimp only
    refine forall_congr' fun P => ?_
    rw [evalPrefix_ex_iff (fun j => by
      apply hdMax
      change dFin.val <
        (castIdx (Fin.cast (Nat.add_assoc d 1 m).symm
          (Fin.natAdd d (finCongr (Nat.add_comm 1 m).symm j.succ)))).val
      simp [castIdx, d])]
    refine exists_congr fun R => ?_
    simp only [midClauses, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun C _ => ?_
    rw [holds_mapClauseRel]
    refine iff_of_eq (congrArg (fun ρ => C.Holds ρ a) ?_)
    funext i; apply eq_of_heq
    refine (cast_heq _ _).trans (HEq.trans ?_ (set_comp_finCast_heq _ _).symm)
    dsimp only [toMid]
    by_cases h1 : i.val < d
    · have hlt : (castIdx.symm i).val < d := by simpa [castIdx] using h1
      rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true h1)]
      refine (cast_heq _ _).trans ?_
      have hk : (⟨(castIdx.symm i).val, hlt⟩ : Fin d) = ⟨i.val, h1⟩ :=
        Fin.ext (by simp [castIdx])
      rw [hk]; exact HEq.rfl
    · have hnlt : ¬ (castIdx.symm i).val < d := by simpa [castIdx] using h1
      rw [dite_eq_right_of_eq_false (eq_false hnlt), dite_eq_right_of_eq_false (eq_false h1)]
      refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
      by_cases h2 : i.val = d
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        have hzero : (finCongr (Nat.add_comm 1 m).symm).symm ⟨(castIdx.symm i).val - d,
            by have := (castIdx.symm i).isLt; omega⟩ = 0 :=
          Fin.ext (by simp [castIdx, h2])
        rw [hzero, Fin.cons_zero]; exact HEq.rfl
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        have hsucc : (finCongr (Nat.add_comm 1 m).symm).symm ⟨(castIdx.symm i).val - d,
            by have := (castIdx.symm i).isLt; omega⟩ = Fin.succ ⟨i.val - d - 1, by omega⟩ :=
          Fin.ext (by simp [castIdx]; omega)
        rw [hsucc, Fin.cons_succ]; exact HEq.rfl
  rw [hΨ_split, hΦ_split]
  refine evalPrefix_congr fun U => ?_
  rw [forall_exists_horn_iff_coatom_and_univ]
  have hTopEquiv : ∀ (R' : RelInterp (fun j => p + arR j) M) (R'' : RelInterp arR M)
      (E : Set (Fin 1 → M)) (C : GenHornClause L arMid free),
      (∀ C' ∈ topClause C,
        C'.Holds (relElim U (relElim R' (relElim R'' (fun _ => E)))) a) ↔
        C.Holds (relElim U (relElim (fun _ => Set.univ) R'')) a := by
    intro R' R'' E C
    have hbodyEquiv : ∀ (x : Fin C.width → M),
        (∀ α ∈ C.body.filterMap
            (α := RevisedAtom L arMid (Fin free ⊕ Fin C.width))
            (β := RevisedAtom L arNew (Fin free ⊕ Fin C.width)) (fun α =>
          match α.rel, α.args with
          | .inl i, args => some ⟨α.bound, .inl i, args⟩
          | .inr (.inl ()), _ => none
          | .inr (.inr j), args => some ⟨α.bound, .inr (.inr (.inl j)), args⟩),
          α.Holds (relElim U (relElim R' (relElim R'' (fun _ => E)))) (Sum.elim a x)) ↔
        (∀ α ∈ C.body,
          α.Holds (relElim U (relElim (fun _ => Set.univ) R'')) (Sum.elim a x)) := by
      intro x
      simp only [List.mem_filterMap, forall_exists_index, and_imp]
      constructor
      · intro h ⟨b, r, args⟩ hα
        cases r with
        | inl i => exact h ⟨b, .inl i, args⟩ ⟨b, .inl i, args⟩ hα rfl
        | inr s =>
          cases s with
          | inl u => intro _; trivial
          | inr j => exact h ⟨b, .inr (.inr (.inl j)), args⟩ ⟨b, .inr (.inr j), args⟩ hα rfl
      · intro h α' α hα hmap
        have hα' := h α hα
        cases α with
        | mk b r args =>
          cases r with
          | inl i => simp only [Option.some.injEq] at hmap; subst hmap; exact hα'
          | inr s =>
            cases s with
            | inl u => simp at hmap
            | inr j => simp only [Option.some.injEq] at hmap; subst hmap; exact hα'
    dsimp only [topClause]
    cases hhd : C.head with
    | none =>
      simp only [List.mem_singleton, forall_eq, GenHornClause.holds_def, hhd]
      exact forall_congr' fun x => imp_congr (hbodyEquiv x) Iff.rfl
    | some hd =>
      cases hd with
      | mk r args =>
        cases r with
        | inl i =>
          simp only [List.mem_singleton, forall_eq, GenHornClause.holds_def, hhd]
          exact forall_congr' fun x => imp_congr (hbodyEquiv x) Iff.rfl
        | inr s =>
          cases s with
          | inl u =>
            simp only [List.not_mem_nil, false_implies, implies_true, true_iff,
              GenHornClause.holds_def, hhd, Option.elim_some, RelAtom.holds_def, relElim_inr,
              relElim_inl]
            intro _ _ _ _; trivial
          | inr j =>
            simp only [List.mem_singleton, forall_eq, GenHornClause.holds_def, hhd]
            exact forall_congr' fun x => imp_congr (hbodyEquiv x) Iff.rfl
  have hCoatomEquiv : ∀ (R' : RelInterp (fun j => p + arR j) M) (R'' : RelInterp arR M)
      (C : GenHornClause L arMid free),
      (∀ C' ∈ coatomClauses C,
        C'.Holds (relElim U (relElim R' (relElim R'' (fun _ => ∅)))) a) ↔
        ∀ y : Fin p → M,
          C.Holds (relElim U (relElim (fun _ => {z | z ≠ y})
            (fun j => {xs | Fin.append y xs ∈ R' j}))) a := by
    intro R' R'' C
    let Rslice (y : Fin p → M) : RelInterp arR M := fun j => {xs | Fin.append y xs ∈ R' j}
    let Rnew : RelInterp arNew M := relElim U (relElim R' (relElim R'' (fun _ => ∅)))
    have hsplit_x : ∀ (P : (Fin (p + C.width) → M) → Prop),
        (∀ z : Fin (p + C.width) → M, P z) ↔
          ∀ (y : Fin p → M) (x : Fin C.width → M), P (Fin.append y x) := fun P =>
      ⟨fun h y x => h (Fin.append y x), fun h z => by
        have hz : z = Fin.append (z ∘ Fin.castAdd C.width) (z ∘ Fin.natAdd p) := by
          funext i; exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
        rw [hz]; exact h _ _⟩
    have hElimComp : ∀ (y : Fin p → M) (x : Fin C.width → M),
        Sum.elim a (Fin.append y x) ∘ Sum.map id (Fin.natAdd p) = Sum.elim a x := by
      intro y x; funext s; cases s <;> simp
    have hElimComp2 : ∀ {b : ℕ} (y : Fin p → M) (x : Fin C.width → M) (u : Fin b → M),
        Sum.elim (Sum.elim a (Fin.append y x)) u ∘ Sum.map (Sum.map id (Fin.natAdd p)) id =
          Sum.elim (Sum.elim a x) u := by
      intro b y x u; funext s; cases s with
      | inl s' => cases s' <;> simp
      | inr _ => rfl
    have hbodyAndDisj : ∀ (y : Fin p → M) (x : Fin C.width → M),
        ((∀ α ∈ C.body.filterMap
            (α := RevisedAtom L arMid (Fin free ⊕ Fin C.width))
            (β := RevisedAtom L arNew (Fin free ⊕ Fin (p + C.width))) (fun α =>
            match α.rel, α.args with
            | .inl i, args =>
              some ⟨α.bound, .inl i,
                fun k => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id)⟩
            | .inr (.inr j), args =>
              some ⟨α.bound, .inr (.inl j),
                Fin.append
                  (fun k => (.var (.inr (Fin.castAdd C.width k)) : L.Term _).relabel Sum.inl)
                  (fun k => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id))⟩
            | .inr (.inl ()), _ =>
              if p = 0 ∧ 0 < α.bound then some ⟨1, .inr (.inr (.inr ())), ![.var (.inr 0)]⟩
              else none),
            α.Holds Rnew (Sum.elim a (Fin.append y x))) ∧
          (∀ D ∈ C.body.filterMap
            (α := RevisedAtom L arMid (Fin free ⊕ Fin C.width))
            (β := List (Literal L (Fin free ⊕ Fin (p + C.width)))) (fun α =>
            match α.rel, α.args with
            | .inr (.inl ()), args =>
              if 0 < p then
                some (neDisjuncts (fun k => (args k).relabel
                  (Sum.map (Sum.map id (Fin.natAdd p)) id))
                  (fun k => .var (.inr (Fin.castAdd C.width k))))
              else if α.bound = 0 then some [] else none
            | _, _ => none),
            ∃ l ∈ D, l.Realize (Sum.elim a (Fin.append y x)))) ↔
        (∀ α ∈ C.body, α.Holds (relElim U (relElim (fun _ => {z | z ≠ y}) (Rslice y)))
          (Sum.elim a x)) := by
      intro y x
      simp only [List.mem_filterMap, forall_exists_index, and_imp]
      constructor
      · rintro ⟨hb, hd⟩ α hα
        cases α with
        | mk b r args =>
          cases r with
          | inl i =>
            intro u
            have h1 := hb ⟨b, .inl i,
                fun k => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id)⟩
              ⟨b, .inl i, args⟩ hα rfl u
            dsimp only [Rnew] at h1 ⊢
            rw [relElim_inl] at h1 ⊢
            exact (iff_of_eq (congrArg (· ∈ U i) (funext fun k => by
              simp [Term.realize_relabel, hElimComp2]))).mp h1
          | inr s =>
            cases s with
            | inr j =>
              intro u
              have h1 := hb ⟨b, .inr (.inl j),
                Fin.append
                  (fun k => (.var (.inr (Fin.castAdd C.width k)) : L.Term _).relabel Sum.inl)
                  (fun k => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id))⟩
                ⟨b, .inr (.inr j), args⟩ hα rfl u
              dsimp only [Rnew] at h1 ⊢
              rw [relElim_inr, relElim_inl] at h1
              rw [relElim_inr, relElim_inr]
              change Fin.append y (fun k => (args k).realize (Sum.elim (Sum.elim a x) u)) ∈ R' j
              exact Set.mem_of_eq_of_mem (congrArg₂ Fin.append (funext fun k => by simp)
                (funext fun k => by simp [Term.realize_relabel, hElimComp2]))
                (Set.mem_of_eq_of_mem (realize_finAppend _ _ _).symm h1)
            | inl u0 =>
              by_cases hp : 0 < p
              · have h1 := hd (neDisjuncts (fun k => (args k).relabel
                    (Sum.map (Sum.map id (Fin.natAdd p)) id))
                    (fun k => .var (.inr (Fin.castAdd C.width k))))
                  ⟨b, .inr (.inl u0), args⟩ hα (by simp [hp])
                have h1' := (realize_neDisjuncts (M := M) hp
                  (fun k : Fin p => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id))
                  (fun k : Fin p => .var (.inr (Fin.castAdd C.width k)))
                  (Sum.elim a (Fin.append y x))).mp h1
                intro u; have hu := h1' u
                change (fun k => (args k).realize (Sum.elim (Sum.elim a x) u)) ≠ y
                refine fun heq => hu ?_
                funext (k : Fin p)
                have hfk := congrFun heq k
                simpa [Term.realize_relabel, hElimComp2, Fin.append_left] using hfk
              · have hp0 : p = 0 := by omega
                by_cases hb0 : b = 0
                · have h1 := hd [] ⟨b, .inr (.inl u0), args⟩ hα (by simp [hp, hb0]); simp at h1
                · have hbp : 0 < b := by omega
                  have h1 := hb ⟨1, .inr (.inr (.inr ())), ![.var (.inr 0)]⟩
                    ⟨b, .inr (.inl u0), args⟩ hα (by simp [hp0, hbp])
                  intro u; exact (h1 (fun _ => u ⟨0, hbp⟩)).elim
      · intro h
        refine ⟨fun α' α hα hmap => ?_, fun D α hα hmap => ?_⟩
        · have hα' := h α hα
          cases α with
          | mk b r args =>
            cases r with
            | inl i =>
              simp only [Option.some.injEq] at hmap; subst hmap; intro u
              have hu := hα' u
              dsimp only [Rnew] at hu ⊢
              rw [relElim_inl] at hu ⊢
              exact (iff_of_eq (congrArg (· ∈ U i) (funext fun k => by
                simp [Term.realize_relabel, hElimComp2]))).mpr hu
            | inr s =>
              cases s with
              | inr j =>
                simp only [Option.some.injEq] at hmap; subst hmap; intro u
                have hu := hα' u
                dsimp only [Rnew, Rslice] at hu ⊢
                rw [relElim_inr, relElim_inr] at hu
                rw [relElim_inr, relElim_inl]
                exact Set.mem_of_eq_of_mem ((realize_finAppend _ _ _).trans
                  (congrArg₂ Fin.append (funext fun k => by simp)
                    (funext fun k => by simp [Term.realize_relabel, hElimComp2]))) hu
              | inl u0 =>
                simp only at hmap; split_ifs at hmap with hcond
                simp only [Option.some.injEq] at hmap; subst hmap; intro u
                have hp0 : p = 0 := hcond.1
                have hu := hα' (fun _ => u 0)
                change (fun k => (args k).realize _) ≠ y at hu
                exfalso; apply hu; funext k
                have hk := k.isLt; change k.val < p at hk; omega
        · have hα' := h α hα
          cases α with
          | mk b r args =>
            cases r with
            | inl _ => simp at hmap
            | inr s =>
              cases s with
              | inr _ => simp at hmap
              | inl u0 =>
                simp only at hmap
                split_ifs at hmap with hp hb0
                · simp only [Option.some.injEq] at hmap; subst hmap
                  refine (realize_neDisjuncts (M := M) hp
                    (fun k : Fin p => (args k).relabel (Sum.map (Sum.map id (Fin.natAdd p)) id))
                    (fun k : Fin p => .var (.inr (Fin.castAdd C.width k)))
                    (Sum.elim a (Fin.append y x))).mpr ?_
                  intro u; have hu := hα' u
                  change (fun k => (args k).realize (Sum.elim (Sum.elim a x) u)) ≠ y at hu
                  refine fun heq => hu ?_
                  funext (k : Fin p)
                  have hfk := congrFun heq k
                  change Term.realize _ (args k) = y k
                  rw [← Fin.append_left y x k]
                  simpa [Term.realize_relabel, hElimComp2] using hfk
                · simp only [Option.some.injEq] at hmap; subst hmap
                  have hp0 : p = 0 := by omega
                  subst hb0
                  have hu := hα' Fin.elim0
                  change _ ≠ y at hu
                  exfalso; apply hu; funext k
                  have hk := k.isLt; change k.val < p at hk; omega
    dsimp only [coatomClauses]
    have hLitsBase : ∀ y x, (∀ l ∈ C.lits.map (Literal.relabel (Sum.map id (Fin.natAdd p))),
        l.Realize (Sum.elim a (Fin.append y x))) ↔ (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) := by
      intro y x; simp [hElimComp]
    have hSOBase : ∀ y x,
        (∀ β ∈ C.soGuards.map (SOFormula.relabel (Sum.map id (Fin.natAdd p))),
          β.Realize Operator.RelEnv.empty (Sum.elim a (Fin.append y x))) ↔
        (∀ β ∈ C.soGuards, β.Realize Operator.RelEnv.empty (Sum.elim a x)) := by
      intro y x; simp [hElimComp]
    have hPerm : ∀ {A B C' D E : Prop},
        (A → B → C' → D → E) ↔ ((A ∧ C') → B → D → E) :=
      fun {_ _ _ _ _} => ⟨fun h ⟨ha, hc⟩ hb hd => h ha hb hc hd,
        fun h ha hb hc hd => h ⟨ha, hc⟩ hb hd⟩
    cases hhd : C.head with
    | none =>
      rw [holds_expandDisjs, hsplit_x]
      refine forall_congr' fun y => forall_congr' fun x => ?_
      rw [hhd, hLitsBase y x, hSOBase y x, hPerm]
      simp only [Option.elim_none]
      have hbd := hbodyAndDisj y x
      dsimp only [Rnew, Rslice] at hbd
      exact imp_congr hbd Iff.rfl
    | some hd =>
      cases hd with
      | mk r args =>
        cases r with
        | inl i =>
          rw [holds_expandDisjs, hsplit_x]
          refine forall_congr' fun y => forall_congr' fun x => ?_
          have hhd' : (RelAtom.Holds (⟨.inl i, fun k => (args k).relabel
              (Sum.map id (Fin.natAdd p))⟩ : RelAtom L arNew _)
              Rnew (Sum.elim a (Fin.append y x))) ↔
              (RelAtom.Holds (⟨.inl i, args⟩ : RelAtom L arMid _)
                (relElim U (relElim (fun _ => {z | z ≠ y}) (Rslice y))) (Sum.elim a x)) := by
            rw [RelAtom.holds_def, RelAtom.holds_def]
            dsimp only [Rnew]
            rw [relElim_inl, relElim_inl]
            refine iff_of_eq (congrArg (· ∈ U i) (funext fun k => ?_))
            simp [Term.realize_relabel, hElimComp]
          rw [hhd, hLitsBase y x, hSOBase y x, hPerm]
          simp only [Option.elim_some]
          have hbd := hbodyAndDisj y x
          dsimp only [Rnew, Rslice] at hbd hhd'
          exact imp_congr hbd (imp_congr Iff.rfl (imp_congr Iff.rfl hhd'))
        | inr s =>
          cases s with
          | inr j =>
            rw [holds_expandDisjs, hsplit_x]
            refine forall_congr' fun y => forall_congr' fun x => ?_
            have hhd' : (RelAtom.Holds (⟨.inr (.inl j), Fin.append
                (fun k => .var (.inr (Fin.castAdd C.width k)))
                (fun k => (args k).relabel (Sum.map id (Fin.natAdd p)))⟩ : RelAtom L arNew _)
                Rnew (Sum.elim a (Fin.append y x))) ↔
                (RelAtom.Holds (⟨.inr (.inr j), args⟩ : RelAtom L arMid _)
                  (relElim U (relElim (fun _ => {z | z ≠ y}) (Rslice y))) (Sum.elim a x)) := by
              rw [RelAtom.holds_def, RelAtom.holds_def]
              dsimp only [Rnew, Rslice]
              rw [relElim_inr, relElim_inl, relElim_inr, relElim_inr]
              change _ ∈ R' j ↔ Fin.append y (fun k => (args k).realize (Sum.elim a x)) ∈ R' j
              exact iff_of_eq (congrArg (· ∈ R' j) ((realize_finAppend _ _ _).trans
                (congrArg₂ Fin.append (funext fun k => by simp)
                  (funext fun k => by simp [Term.realize_relabel, hElimComp]))))
            rw [hhd, hLitsBase y x, hSOBase y x, hPerm]
            simp only [Option.elim_some]
            have hbd := hbodyAndDisj y x
            dsimp only [Rnew, Rslice] at hbd hhd'
            exact imp_congr hbd (imp_congr Iff.rfl (imp_congr Iff.rfl hhd'))
          | inl u0 =>
            rw [holds_expandDisjs, hsplit_x]
            refine forall_congr' fun y => forall_congr' fun x => ?_
            have hl : (∀ l ∈ ((List.finRange p).map fun k =>
                Literal.eq ((args k).relabel (Sum.map id (Fin.natAdd p)))
                  (.var (.inr (Fin.castAdd C.width k)))) ++
                C.lits.map (Literal.relabel (Sum.map id (Fin.natAdd p))),
                l.Realize (Sum.elim a (Fin.append y x))) ↔
                ((fun k => (args k).realize (Sum.elim a x)) = y ∧
                  ∀ l ∈ C.lits, l.Realize (Sum.elim a x)) := by
              simp only [List.mem_append]
              constructor
              · intro h
                refine ⟨funext fun (k : Fin p) => ?_, fun l hl => ?_⟩
                · have hk := h _ (.inl (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
                  rw [← Fin.append_left y x k]
                  simpa [Literal.realize_eq, Term.realize_relabel, hElimComp] using hk
                · have hl' := h _ (.inr (List.mem_map.mpr ⟨l, hl, rfl⟩))
                  simpa [Literal.realize_relabel, hElimComp] using hl'
              · rintro ⟨heq, hl⟩ l (hl1 | hl2)
                · obtain ⟨k, _, hkl⟩ := List.mem_map.mp hl1
                  subst hkl
                  have hfk : (args k).realize (Sum.elim a x) = y k := congrFun heq k
                  rw [← Fin.append_left y x k] at hfk
                  simpa [Literal.realize_eq, Term.realize_relabel, hElimComp] using hfk
                · obtain ⟨l', hl', hll⟩ := List.mem_map.mp hl2
                  subst hll
                  simpa [Literal.realize_relabel, hElimComp] using hl l' hl'
            rw [hhd, hl, hSOBase y x, hPerm]
            simp only [Option.elim_none, Option.elim_some, RelAtom.holds_def, relElim_inr,
              relElim_inl, ne_eq]
            have hbd := hbodyAndDisj y x
            dsimp only [Rnew, Rslice] at hbd
            refine imp_congr hbd ⟨fun h hl hs heq => h ⟨heq, hl⟩ hs, fun h p hs => h p.2 hs p.1⟩
  constructor
  · rintro ⟨R', R'', E, hAll⟩
    have hE : E = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ht
      have := hAll emptyClause (by simp [newClausesV]) (fun _ => t 0)
        (by
          intro α hα
          simp only [emptyClause, List.mem_singleton] at hα
          subst hα; rw [RevisedAtom.holds_ofAtom]
          change (fun i : Fin 1 => Term.realize (Sum.elim a fun _ => t 0)
            ((![.var (.inr 0)] : Fin 1 → L.Term (Fin free ⊕ Fin 1)) i)) ∈ E
          exact Set.mem_of_eq_of_mem
            (funext fun (i : Fin 1) => by rw [Subsingleton.elim i 0]; rfl) ht)
        (by simp [emptyClause]) (by simp [emptyClause])
      exact this
    subst hE
    refine ⟨fun y => ⟨fun j => {xs | Fin.append y xs ∈ R' j}, fun C hC => ?_⟩,
      ⟨R'', fun C hC => ?_⟩⟩
    · exact (hCoatomEquiv R' R'' C).1 (fun C' hC' => hAll C' (by
        simp only [newClausesV, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact .inr (.inr ⟨C, hC, hC'⟩))) y
    · exact (hTopEquiv R' R'' ∅ C).1 (fun C' hC' => hAll C' (by
        simp only [newClausesV, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact .inr (.inl ⟨C, hC, hC'⟩)))
  · rintro ⟨hco, ⟨R'', hR''⟩⟩
    choose Rco hRco using hco
    let R' : RelInterp (fun j => p + arR j) M :=
      fun j => {xs | (xs ∘ Fin.natAdd p) ∈ Rco (xs ∘ Fin.castAdd (arR j)) j}
    refine ⟨R', R'', ∅, fun C' hC' => ?_⟩
    simp only [newClausesV, List.mem_cons, List.mem_append, List.mem_flatMap] at hC'
    rcases hC' with rfl | ⟨C, hC, htop⟩ | ⟨C, hC, hco'⟩
    · intro x hbody _ _
      have := hbody (RevisedAtom.ofAtom ⟨.inr (.inr (.inr ())), ![.var (.inr 0)]⟩)
        (by simp [emptyClause])
      rw [RevisedAtom.holds_ofAtom] at this; exact this
    · exact (hTopEquiv R' R'' ∅ C).2 (hR'' C hC) C' htop
    · refine (hCoatomEquiv R' R'' C).2 (fun y => ?_) C' hco'
      have hslice : (fun j => {xs | Fin.append y xs ∈ R' j}) = Rco y := by
        funext j; ext xs; simp only [R', Set.mem_ofPred_eq]
        have h1 : Fin.append y xs ∘ Fin.castAdd (arR j) = y := funext fun k => by simp
        have h2 : Fin.append y xs ∘ Fin.natAdd p = xs := funext fun k => by simp
        rw [h1, h2]
      rw [hslice]; exact hRco y C hC

/-- **Proposition 1 (repaired)** (`revisedhorn.tex:374-477`):
Every generalized second-order revised Horn formula over a relational-and-constant language `L`
is equivalent on all structures to an existential generalized revised Horn formula whose
second-order guards are relabeled from the original guards and whose literal guards are either
relabeled from the original literals or equality/inequality literals. Atomic body structure is
preserved. -/
theorem prop1_existential_collapse [IsRelOrConst L] (Φ : GenHornFormula L free) :
    ∃ Ψ : GenHornFormula L free,
      Ψ.IsExistential ∧
      GuardsFrom Φ Ψ ∧
      (Φ.IsAtomicBody → Ψ.IsAtomicBody) ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
  suffices h : ∀ k : ℕ, ∀ Φ : GenHornFormula L free, countAll Φ ≤ k →
      ∃ Ψ : GenHornFormula L free,
        Ψ.IsExistential ∧
        GuardsFrom Φ Ψ ∧
        (Φ.IsAtomicBody → Ψ.IsAtomicBody) ∧
        ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a from
    h (countAll Φ) Φ le_rfl
  intro k
  induction k with
  | zero =>
    intro Φ h0
    have hEx : Φ.IsExistential := by
      intro i
      have hc0 : countAll Φ = 0 := Nat.eq_zero_of_le_zero h0
      unfold countAll at hc0
      rw [List.countP_eq_zero] at hc0
      have hi := hc0 i (List.mem_finRange i)
      cases hq : Φ.quant i with
      | ex => rfl
      | all => simp [hq] at hi
    exact ⟨Φ, hEx, guardsFrom_refl Φ, id, fun _ _ _ => Iff.rfl⟩
  | succ k ih =>
    intro Φ hk
    by_cases h0 : countAll Φ = 0
    · exact ih Φ (by omega)
    · obtain ⟨Φ₁, hlt, hG₁, hAt₁, hEq₁⟩ := eliminate_one_all.{u, v, w} Φ (by omega)
      obtain ⟨Ψ, hEx, hG₂, hAt₂, hEq₂⟩ := ih Φ₁ (by omega)
      exact ⟨Ψ, hEx, guardsFrom_trans hG₁ hG₂, fun h => hAt₂ (hAt₁ h),
        fun M _ a => (hEq₂ M a).trans (hEq₁ M a)⟩

end EliminateUniversal

/-! ### Corollary 1: Existential collapse of `SO-HORN`, `SO-HORN*`, `SO-HORN^r`, `SO-HORN^{*r}` -/

section Corollary1

variable {L : Language.{u, v}} {free : ℕ}

/-- Embed an `SOHornFormula` into `GenHornFormula` by wrapping `foGuards` via `SOFormula.ofFO`. -/
@[reducible]
private def SOHornFormula.toGen (Φ : SOHornFormula L free) : GenHornFormula L free where
  numRel := Φ.numRel
  arity := Φ.arity
  quant := Φ.quant
  clauses := Φ.clauses.map fun C =>
    ⟨C.width, C.body, C.lits, C.foGuards.map .ofFO, C.head⟩

private theorem SOHornFormula.realize_toGen {M : Type w} [L.Structure M]
    (Φ : SOHornFormula L free) (a : Fin free → M) :
    Φ.toGen.Realize a ↔ Φ.Realize a := by
  rw [GenHornFormula.realize_def, SOHornFormula.realize_def]
  dsimp only [SOHornFormula.toGen]
  refine evalPrefix_congr fun R => ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun C _ => ?_
  rw [GenHornClause.holds_def, HornClause.holds_def]
  refine forall_congr' fun x => imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr ?_ Iff.rfl))
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    SOFormula.realize_ofFO]

/-- Extract an `SOHornFormula` back from a `GenHornFormula` whose `soGuards` are all `.ofFO`. -/
private def extractFOGuard {α : Type} : SOFormula L [] α → Option (L.Formula α)
  | .ofFO φ => some φ
  | _ => none

/-- Helper: collapse any `SOHornFormula` to an existential `SOHornFormula`, preserving `IsHorn`,
`IsHornStar`, `IsHornR`, and `IsHornStarR`. -/
theorem soHorn_existential_collapse [IsRelOrConst L] (Φ : SOHornFormula L free) :
    ∃ Ψ : SOHornFormula L free,
      Ψ.IsExistential ∧
      (Φ.IsHorn → Ψ.IsHorn) ∧
      (Φ.IsHornStar → Ψ.IsHornStar) ∧
      (Φ.IsHornR → Ψ.IsHornR) ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
  obtain ⟨Ψg, hEx, hG, hAt, hReal⟩ := prop1_existential_collapse.{u, v, w} Φ.toGen
  let Ψ : SOHornFormula L free :=
    { numRel := Ψg.numRel
      arity := Ψg.arity
      quant := Ψg.quant
      clauses := Ψg.clauses.map fun C =>
        ⟨C.width, C.body, C.lits, C.soGuards.filterMap extractFOGuard, C.head⟩ }
  have hEveryFO : ∀ C' ∈ Ψg.clauses, ∀ β' ∈ C'.soGuards, ∃ φ, β' = .ofFO φ := by
    intro C' hC' β' hβ'
    obtain ⟨Cg, hCg, β, hβ, f, rfl⟩ := hG.1 C' hC' β' hβ'
    dsimp only [SOHornFormula.toGen] at hCg
    rw [List.mem_map] at hCg
    obtain ⟨C, _, rfl⟩ := hCg
    rw [List.mem_map] at hβ
    obtain ⟨φ, _, rfl⟩ := hβ
    exact ⟨φ.relabel (Sum.map id f), rfl⟩
  have hStar : Φ.IsHornStar → Ψ.IsHornStar := by
    intro h C' hC'
    dsimp only [Ψ] at hC'
    rw [List.mem_map] at hC'
    obtain ⟨Cg, hCg, rfl⟩ := hC'
    refine hAt ?_ Cg hCg
    intro C₀ hC₀
    dsimp only [SOHornFormula.toGen] at hC₀
    rw [List.mem_map] at hC₀
    obtain ⟨C, hC, rfl⟩ := hC₀
    exact h C hC
  have hR : Φ.IsHornR → Ψ.IsHornR := by
    intro h C' hC'
    dsimp only [Ψ] at hC'
    rw [List.mem_map] at hC'
    obtain ⟨Cg, hCg, rfl⟩ := hC'
    change Cg.soGuards.filterMap extractFOGuard = []
    rw [List.filterMap_eq_nil_iff]
    intro β' hβ'
    obtain ⟨C₀, hC₀, β, hβ, _, _⟩ := hG.1 Cg hCg β' hβ'
    dsimp only [SOHornFormula.toGen] at hC₀
    rw [List.mem_map] at hC₀
    obtain ⟨C, hC, rfl⟩ := hC₀
    have hnil : C.foGuards = [] := h C hC
    simp [hnil] at hβ
  have hHorn : Φ.IsHorn → Ψ.IsHorn := fun h C hC =>
    ⟨hStar h.isHornStar C hC, hR h.isHornR C hC⟩
  refine ⟨Ψ, hEx, hHorn, hStar, hR, fun M _ a => ?_⟩
  rw [← SOHornFormula.realize_toGen Φ a, ← hReal M a]
  rw [SOHornFormula.realize_def, GenHornFormula.realize_def]
  refine evalPrefix_congr fun R => ?_
  simp only [Ψ, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun Cg hCg => ?_
  rw [HornClause.holds_def, GenHornClause.holds_def]
  refine forall_congr' fun x => imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr ?_ Iff.rfl))
  simp only [List.mem_filterMap, forall_exists_index, and_imp]
  constructor
  · intro h β' hβ'
    obtain ⟨φ, rfl⟩ := hEveryFO Cg hCg β' hβ'
    exact h φ (.ofFO φ) hβ' rfl
  · intro h φ β' hβ' hext
    obtain ⟨φ', rfl⟩ := hEveryFO Cg hCg β' hβ'
    simp only [extractFOGuard, Option.some.injEq] at hext
    rw [← hext]
    exact h (.ofFO φ') hβ'

/-- **Corollary 1 (part 1)** (`revisedhorn.tex:478-481`):
`SO-HORN^r` collapses to its existential fragment `(SO∃)-HORN^r`. -/
theorem corollary1_soHornR_collapse [IsRelOrConst L] (Φ : SOHornFormula L free) (hΦ : Φ.IsHornR) :
    ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornR ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
  obtain ⟨Ψ, hEx, _, _, hR, hReal⟩ := soHorn_existential_collapse.{u, v, w} Φ
  exact ⟨Ψ, hEx, hR hΦ, hReal⟩

/-- **Corollary 1 (part 2)** (`revisedhorn.tex:478-481`):
`SO-HORN^{*r}` collapses to its existential fragment `(SO∃)-HORN^{*r}`. -/
theorem corollary1_soHornStarR_collapse [IsRelOrConst L] (Φ : SOHornFormula L free) :
    ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornStarR ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
  obtain ⟨Ψ, hEx, _, _, _, hReal⟩ := soHorn_existential_collapse.{u, v, w} Φ
  exact ⟨Ψ, hEx, trivial, hReal⟩

/-- `SO-HORN` collapses to its existential fragment `(SO∃)-HORN`. -/
theorem soHorn_collapse [IsRelOrConst L] (Φ : SOHornFormula L free) (hΦ : Φ.IsHorn) :
    ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHorn ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
  obtain ⟨Ψ, hEx, hH, _, _, hReal⟩ := soHorn_existential_collapse.{u, v, w} Φ
  exact ⟨Ψ, hEx, hH hΦ, hReal⟩

/-- `SO-HORN*` collapses to its existential fragment `(SO∃)-HORN*`. -/
theorem soHornStar_collapse [IsRelOrConst L] (Φ : SOHornFormula L free) (hΦ : Φ.IsHornStar) :
    ∃ Ψ : SOHornFormula L free, Ψ.IsExistential ∧ Ψ.IsHornStar ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Ψ.Realize a ↔ Φ.Realize a := by
  obtain ⟨Ψ, hEx, _, hS, _, hReal⟩ := soHorn_existential_collapse.{u, v, w} Φ
  exact ⟨Ψ, hEx, hS hΦ, hReal⟩

end Corollary1

end Papers.arxiv_2209_04837
