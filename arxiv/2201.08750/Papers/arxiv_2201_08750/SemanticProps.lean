module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.Semantics

/-!
# Semantic Combinators, Selective Implication, Equations (1)–(2), and `LEMINTSIM1`

Provides team-filtration operators `GenCausalTeam.filterCO` and `CausalTeam.filterCO`, semantic
characterizations of derived connectives and finite combinators (`neq`, `bot`, `top`, `selImp`,
`eqSeq`, `bigAnd`, `bigOr`, `bigVvee`), proofs of Equations (1)–(2) for dependence and constancy
atoms (`FormulaCOD.modelsGCT_toCOV`, `FormulaCOD.modelsCT_toCOV`, `FormulaCOD.modelsGCT_dep_iff`),
and preservation of `~` under interventions (`LEMINTSIM1`).

## Main declarations

- `Papers.arxiv_2201_08750.GenCausalTeam.filterCO`,
  `Papers.arxiv_2201_08750.CausalTeam.filterCO`
- `Papers.arxiv_2201_08750.FormulaCO.modelsGCT_selImp_iff_filter`,
  `Papers.arxiv_2201_08750.FormulaCOV.modelsGCT_selImp_iff_filter`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsGCT_selImp_iff_filter`
- `Papers.arxiv_2201_08750.FormulaCO.modelsGCT_bigAnd`,
  `Papers.arxiv_2201_08750.FormulaCO.modelsGCT_bigOr_iff`,
  `Papers.arxiv_2201_08750.FormulaCOV.modelsGCT_bigVvee_iff`
- `Papers.arxiv_2201_08750.FormulaCOD.modelsGCT_conAtom_iff_vvee`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsGCT_toCOV`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsCT_toCOV`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsGCT_dep_iff`,
  `Papers.arxiv_2201_08750.FormulaCOD.modelsCT_dep_iff`
- `Papers.arxiv_2201_08750.CausalEqns.Similar.interveneEqns`,
  `Papers.arxiv_2201_08750.CausalEqns.Similar.interveneAssign_eq`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`):
  - Section , Equations `\eqref{dep_atm_dfnable_vvee}` &
    `\eqref{con_atm_dfnable_vvee}`, selective implication `T^α`.
  - Section , Fact .

## Formalization Notes

None in these semantic combinator equivalences or `LEMINTSIM1`.
-/

@[expose] public section

open Relation

namespace Papers.arxiv_2201_08750

universe u v

section SemanticProps
variable {sig : CausalSignature.{u, v}}

/-! ### Filtered Subteams and Basic Derived Connectives -/

/-- The filtered generalized subteam `T^α = {(s, F) ∈ T | {(s, F)} ⊨^g α}`. -/
def GenCausalTeam.filterCO (T : GenCausalTeam sig) (α : FormulaCO sig) : GenCausalTeam sig :=
  {st ∈ T | α.ModelsGCT {st}}

@[simp] theorem GenCausalTeam.mem_filterCO_iff {T : GenCausalTeam sig} {α : FormulaCO sig}
    {st : RecCausalState sig} :
    st ∈ T.filterCO α ↔ st ∈ T ∧ α.ModelsGCT {st} := .rfl

/-- The filtered causal subteam `T^α` with `(T^α)^- = {s ∈ T^- | ({s}, F) ⊨^c α}`. -/
noncomputable def CausalTeam.filterCO (T : CausalTeam sig) (α : FormulaCO sig) : CausalTeam sig :=
  match T with
  | .empty => .empty
  | .ofNonempty t _ F hrec hcomp =>
    CausalTeam.mk {s ∈ t | ∀ hs : s ∈ t, α.ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs))}
      F hrec fun s hs ↦ hcomp s hs.1

theorem CausalTeam.toGen_filterCO (T : CausalTeam sig) (α : FormulaCO sig) :
    (T.filterCO α).toGen = T.toGen.filterCO α := by
  cases T with
  | empty => simp [filterCO, GenCausalTeam.filterCO]
  | ofNonempty t hne F hrec hcomp =>
    ext st
    simp only [filterCO, CausalTeam.toGen_mk, Set.mem_ofPred_eq, GenCausalTeam.mem_filterCO_iff,
      CausalTeam.mem_toGen_ofNonempty]
    constructor
    · rintro ⟨⟨hst, hmod⟩, rfl⟩
      refine ⟨⟨hst, rfl⟩, ?_⟩
      rw [← CausalTeam.toGen_singleton, ← FormulaCO.modelsCT_iff_modelsGCT_toGen]
      exact hmod hst
    · rintro ⟨⟨hst, rfl⟩, hmod⟩
      refine ⟨⟨hst, fun hs ↦ ?_⟩, rfl⟩
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton]
      exact hmod

theorem FormulaCO.modelsGCT_neq (T : GenCausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCO.neq w x).ModelsGCT T ↔ ∀ st ∈ T, st.assign w ≠ x := by
  simp [neq]

theorem FormulaCO.modelsCT_neq (T : CausalTeam sig) (w : sig.Dom) (x : sig.Ran w) :
    (FormulaCO.neq w x).ModelsCT T ↔ ∀ s ∈ T.teamComp, s w ≠ x := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsGCT_neq]
  cases T with
  | empty => simp
  | ofNonempty t _ F hrec hcomp =>
    exact ⟨fun h s hs ↦ h ⟨s, F, hrec, hcomp s hs⟩ ⟨hs, rfl⟩, fun h st hst ↦ h st.assign hst.1⟩

@[simp] theorem FormulaCO.modelsGCT_bot (T : GenCausalTeam sig) :
    (FormulaCO.bot sig).ModelsGCT T ↔ T = ∅ := by
  constructor
  · intro h
    ext st
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hst
    have h2 := h.2 st hst
    simp only [modelsGCT_eq, Set.mem_singleton_iff, forall_eq] at h2
    exact h2 (h.1 st hst)
  · rintro rfl
    exact modelsGCT_empty _

@[simp] theorem FormulaCO.modelsCT_bot (T : CausalTeam sig) :
    (FormulaCO.bot sig).ModelsCT T ↔ T = .empty := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsGCT_bot]
  cases T with
  | empty => simp
  | ofNonempty t hne F hrec hcomp =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have ⟨s, hs⟩ := hne
    have hmem : (⟨s, F, hrec, hcomp s hs⟩ : RecCausalState sig) ∈
        (CausalTeam.ofNonempty t hne F hrec hcomp).toGen := ⟨hs, rfl⟩
    rw [h] at hmem
    simp at hmem

@[simp] theorem FormulaCO.modelsGCT_top (T : GenCausalTeam sig) :
    (FormulaCO.top sig).ModelsGCT T := by
  intro st _
  simp [modelsGCT_bot]

@[simp] theorem FormulaCO.modelsCT_top (T : CausalTeam sig) :
    (FormulaCO.top sig).ModelsCT T := by
  rw [modelsCT_iff_modelsGCT_toGen]
  exact modelsGCT_top _

theorem FormulaCO.modelsGCT_selImp_iff_filter (T : GenCausalTeam sig) (α β : FormulaCO sig) :
    (FormulaCO.selImp α β).ModelsGCT T ↔ β.ModelsGCT (T.filterCO α) := by
  constructor
  · rintro ⟨T₁, T₂, hU, h1, h2⟩
    refine β.modelsGCT_mono (fun st hst ↦ ?_) h2
    have hmem : st ∈ T₁ ∪ T₂ := hU.symm ▸ hst.1
    exact hmem.elim (fun h ↦ absurd hst.2 (h1 st h)) id
  · intro h
    refine ⟨{st ∈ T | ¬ α.ModelsGCT {st}}, T.filterCO α, ?_, fun _ hst ↦ hst.2, h⟩
    ext st
    simp only [Set.mem_union, Set.mem_sep_iff, GenCausalTeam.mem_filterCO_iff]
    tauto

theorem FormulaCOV.modelsGCT_selImp_iff_filter (T : GenCausalTeam sig) (α : FormulaCO sig)
    (φ : FormulaCOV sig) :
    (FormulaCOV.selImp α φ).ModelsGCT T ↔ φ.ModelsGCT (T.filterCO α) := by
  constructor
  · rintro ⟨T₁, T₂, hU, h1, h2⟩
    refine φ.modelsGCT_mono (fun st hst ↦ ?_) h2
    have hmem : st ∈ T₁ ∪ T₂ := hU.symm ▸ hst.1
    exact hmem.elim (fun h ↦ absurd hst.2 (h1 st h)) id
  · intro h
    refine ⟨{st ∈ T | ¬ α.ModelsGCT {st}}, T.filterCO α, ?_, fun _ hst ↦ hst.2, h⟩
    ext st
    simp only [Set.mem_union, Set.mem_sep_iff, GenCausalTeam.mem_filterCO_iff]
    tauto

theorem FormulaCOD.modelsGCT_selImp_iff_filter (T : GenCausalTeam sig) (α : FormulaCO sig)
    (φ : FormulaCOD sig) :
    (FormulaCOD.selImp α φ).ModelsGCT T ↔ φ.ModelsGCT (T.filterCO α) := by
  constructor
  · rintro ⟨T₁, T₂, hU, h1, h2⟩
    refine φ.modelsGCT_mono (fun st hst ↦ ?_) h2
    have hmem : st ∈ T₁ ∪ T₂ := hU.symm ▸ hst.1
    exact hmem.elim (fun h ↦ absurd hst.2 (h1 st h)) id
  · intro h
    refine ⟨{st ∈ T | ¬ α.ModelsGCT {st}}, T.filterCO α, ?_, fun _ hst ↦ hst.2, h⟩
    ext st
    simp only [Set.mem_union, Set.mem_sep_iff, GenCausalTeam.mem_filterCO_iff]
    tauto

theorem FormulaCOV.modelsCT_selImp_iff_filter (T : CausalTeam sig) (α : FormulaCO sig)
    (φ : FormulaCOV sig) :
    (FormulaCOV.selImp α φ).ModelsCT T ↔ φ.ModelsCT (T.filterCO α) := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_filterCO]
  exact modelsGCT_selImp_iff_filter T.toGen α φ

theorem FormulaCOD.modelsCT_selImp_iff_filter (T : CausalTeam sig) (α : FormulaCO sig)
    (φ : FormulaCOD sig) :
    (FormulaCOD.selImp α φ).ModelsCT T ↔ φ.ModelsCT (T.filterCO α) := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_filterCO]
  exact modelsGCT_selImp_iff_filter T.toGen α φ

/-! ### Finite Conjunctions, Disjunctions, and Equality Sequences -/

@[simp] theorem FormulaCO.modelsGCT_eqSeq (T : GenCausalTeam sig)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    (FormulaCO.eqSeq sig ant).ModelsGCT T ↔ ∀ st ∈ T, ∀ p ∈ ant, st.assign p.1 = p.2 := by
  match ant with
  | [] => simp
  | [p] => simp
  | p :: q :: ps =>
    have ih := modelsGCT_eqSeq T (q :: ps)
    simp only [eqSeq_cons_cons, modelsGCT_and, modelsGCT_eq, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩ st hst
      exact ⟨h1 st hst, h2 st hst⟩
    · intro h
      exact ⟨fun st hst ↦ (h st hst).1, fun st hst ↦ (h st hst).2⟩

@[simp] theorem FormulaCO.modelsGCT_bigAnd (T : GenCausalTeam sig) (l : List (FormulaCO sig)) :
    (FormulaCO.bigAnd sig l).ModelsGCT T ↔ ∀ α ∈ l, α.ModelsGCT T := by
  match l with
  | [] => simp
  | [α] => simp
  | α :: β :: rest =>
    have ih := modelsGCT_bigAnd T (β :: rest)
    simp only [bigAnd_cons_cons, modelsGCT_and, ih, List.mem_cons, forall_eq_or_imp]

@[simp] theorem FormulaCOV.modelsGCT_bigAnd (T : GenCausalTeam sig) (l : List (FormulaCOV sig)) :
    (FormulaCOV.bigAnd sig l).ModelsGCT T ↔ ∀ φ ∈ l, φ.ModelsGCT T := by
  match l with
  | [] => simp
  | [φ] => simp
  | φ :: ψ :: rest =>
    have ih := modelsGCT_bigAnd T (ψ :: rest)
    simp only [bigAnd_cons_cons, modelsGCT_and, ih, List.mem_cons, forall_eq_or_imp]

@[simp] theorem FormulaCOD.modelsGCT_bigAnd (T : GenCausalTeam sig) (l : List (FormulaCOD sig)) :
    (FormulaCOD.bigAnd sig l).ModelsGCT T ↔ ∀ φ ∈ l, φ.ModelsGCT T := by
  match l with
  | [] => simp
  | [φ] => simp
  | φ :: ψ :: rest =>
    have ih := modelsGCT_bigAnd T (ψ :: rest)
    simp only [bigAnd_cons_cons, modelsGCT_and, ih, List.mem_cons, forall_eq_or_imp]

@[simp] theorem FormulaCO.modelsGCT_eqAssign (T : GenCausalTeam sig) (s : Assignment sig) :
    (FormulaCO.eqAssign s).ModelsGCT T ↔ ∀ st ∈ T, st.assign = s := by
  rw [eqAssign_def, modelsGCT_bigAnd]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, modelsGCT_eq]
  exact ⟨fun h st hst ↦ funext fun w ↦ h w st hst, fun h w st hst ↦ congrFun (h st hst) w⟩

@[simp] theorem FormulaCO.modelsCT_eqAssign (T : CausalTeam sig) (s : Assignment sig) :
    (FormulaCO.eqAssign s).ModelsCT T ↔ ∀ a ∈ T.teamComp, a = s := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsGCT_eqAssign]
  cases T with
  | empty => simp
  | ofNonempty t hne F hrec hcomp =>
    simp only [CausalTeam.mem_toGen_ofNonempty, CausalTeam.teamComp_ofNonempty]
    exact ⟨fun h a ha ↦ h ⟨a, F, hrec, hcomp a ha⟩ ⟨ha, rfl⟩, fun h st hst ↦ h st.assign hst.1⟩

private theorem modelsGCT_bigOr_gen {α : Type (max u v)}
    (models : GenCausalTeam sig → α → Prop)
    (bigOr : List α → α)
    (h_nil : ∀ T, models T (bigOr []) ↔ T = ∅)
    (h_single : ∀ T a, models T (bigOr [a]) ↔ models T a)
    (h_cons : ∀ T a b rest, models T (bigOr (a :: b :: rest)) ↔
      ∃ T₁ T₂ : GenCausalTeam sig, T₁ ∪ T₂ = T ∧ models T₁ a ∧ models T₂ (bigOr (b :: rest)))
    (T : GenCausalTeam sig) (l : List α) :
    models T (bigOr l) ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, models (S i) (l[i]) := by
  match l with
  | [] =>
    rw [h_nil]
    simp only [List.length_nil]
    constructor
    · rintro rfl
      refine ⟨fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩
    · rintro ⟨S, hU, _⟩
      simpa using hU.symm
  | [a] =>
    rw [h_single]
    simp only [List.length_singleton]
    constructor
    · intro h
      refine ⟨fun _ ↦ T, ?_, fun i ↦ by simpa [Fin.fin_one_eq_zero i] using h⟩
      ext st; simp
    · rintro ⟨S, hU, hm⟩
      have h0 := hm 0
      have hU' : S 0 = T := by
        rw [← hU]
        ext st
        simp [Fin.fin_one_eq_zero]
      simpa [hU'] using h0
  | a :: b :: rest =>
    rw [h_cons]
    constructor
    · rintro ⟨T₁, T₂, hU, h1, h2⟩
      obtain ⟨S₂, hU₂, hm₂⟩ :=
        (modelsGCT_bigOr_gen models bigOr h_nil h_single h_cons T₂ (b :: rest)).mp h2
      refine ⟨Fin.cons T₁ S₂, ?_, ?_⟩
      · ext st
        simp only [Set.mem_iUnion]
        rw [← hU, ← hU₂]
        simp [Fin.exists_fin_succ]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa using h1
        · intro j; simpa using hm₂ j
    · rintro ⟨S, hU, hm⟩
      refine ⟨S 0, ⋃ j : Fin (b :: rest).length, S j.succ, ?_, by simpa using hm 0,
        (modelsGCT_bigOr_gen models bigOr h_nil h_single h_cons _ (b :: rest)).mpr
          ⟨fun j ↦ S j.succ, rfl, fun j ↦ by simpa using hm j.succ⟩⟩
      ext st
      rw [← hU]
      simp [Fin.exists_fin_succ]
termination_by l.length

theorem FormulaCO.modelsGCT_bigOr_iff (T : GenCausalTeam sig) (l : List (FormulaCO sig)) :
    (FormulaCO.bigOr sig l).ModelsGCT T ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, (l[i]).ModelsGCT (S i) :=
  modelsGCT_bigOr_gen FormulaCO.ModelsGCT (FormulaCO.bigOr sig)
    (fun T ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by rfl) T l

theorem FormulaCOV.modelsGCT_bigOr_iff (T : GenCausalTeam sig) (l : List (FormulaCOV sig)) :
    (FormulaCOV.bigOr sig l).ModelsGCT T ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, (l[i]).ModelsGCT (S i) :=
  modelsGCT_bigOr_gen FormulaCOV.ModelsGCT (FormulaCOV.bigOr sig)
    (fun T ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by rfl) T l

theorem FormulaCOD.modelsGCT_bigOr_iff (T : GenCausalTeam sig) (l : List (FormulaCOD sig)) :
    (FormulaCOD.bigOr sig l).ModelsGCT T ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, (l[i]).ModelsGCT (S i) :=
  modelsGCT_bigOr_gen FormulaCOD.ModelsGCT (FormulaCOD.bigOr sig)
    (fun T ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by rfl) T l

private theorem modelsGCT_bigOr_map_gen {ι : Type*} {α : Type (max u v)}
    (models : GenCausalTeam sig → α → Prop) (bigOr : List α → α)
    (hiff : ∀ T l, models T (bigOr l) ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, models (S i) (l[i]))
    (T : GenCausalTeam sig) (l : List ι) (f : ι → α) :
    models T (bigOr (l.map f)) ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, models (S i) (f l[i]) := by
  rw [hiff]
  have hlen : (l.map f).length = l.length := List.length_map f
  constructor
  · rintro ⟨S, hU, hm⟩
    refine ⟨fun i ↦ S (i.cast hlen.symm), ?_, fun i ↦ by simpa using hm (i.cast hlen.symm)⟩
    rw [← hU]
    ext st
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast hlen.symm, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨j.cast hlen, by simpa using hj⟩⟩
  · rintro ⟨S, hU, hm⟩
    refine ⟨fun i ↦ S (i.cast hlen), ?_, fun i ↦ by simpa using hm (i.cast hlen)⟩
    rw [← hU]
    ext st
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast hlen, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨j.cast hlen.symm, by simpa using hj⟩⟩

theorem FormulaCO.modelsGCT_bigOr_map {ι : Type*} (T : GenCausalTeam sig) (l : List ι)
    (f : ι → FormulaCO sig) :
    (FormulaCO.bigOr sig (l.map f)).ModelsGCT T ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, (f l[i]).ModelsGCT (S i) :=
  modelsGCT_bigOr_map_gen FormulaCO.ModelsGCT (FormulaCO.bigOr sig) modelsGCT_bigOr_iff T l f

theorem FormulaCOV.modelsGCT_bigOr_map {ι : Type*} (T : GenCausalTeam sig) (l : List ι)
    (f : ι → FormulaCOV sig) :
    (FormulaCOV.bigOr sig (l.map f)).ModelsGCT T ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, (f l[i]).ModelsGCT (S i) :=
  modelsGCT_bigOr_map_gen FormulaCOV.ModelsGCT (FormulaCOV.bigOr sig) modelsGCT_bigOr_iff T l f

theorem FormulaCOD.modelsGCT_bigOr_map {ι : Type*} (T : GenCausalTeam sig) (l : List ι)
    (f : ι → FormulaCOD sig) :
    (FormulaCOD.bigOr sig (l.map f)).ModelsGCT T ↔
      ∃ S : Fin l.length → GenCausalTeam sig,
        (⋃ i, S i) = T ∧ ∀ i : Fin l.length, (f l[i]).ModelsGCT (S i) :=
  modelsGCT_bigOr_map_gen FormulaCOD.ModelsGCT (FormulaCOD.bigOr sig) modelsGCT_bigOr_iff T l f

theorem FormulaCOV.modelsGCT_bigVvee_iff (T : GenCausalTeam sig) (l : List (FormulaCOV sig)) :
    (FormulaCOV.bigVvee sig l).ModelsGCT T ↔ T = ∅ ∨ ∃ φ ∈ l, φ.ModelsGCT T := by
  match l with
  | [] => simp
  | [φ] =>
    simp only [bigVvee_singleton, List.mem_singleton, exists_eq_left]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hE ↦ hE ▸ φ.modelsGCT_empty) id⟩
  | φ :: ψ :: rest =>
    have ih := modelsGCT_bigVvee_iff T (ψ :: rest)
    simp only [bigVvee_cons_cons, modelsGCT_vvee, ih, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h1 | hE | h2)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl hE
      · exact Or.inr (Or.inr h2)
    · rintro (hE | h1 | h2)
      · exact Or.inl (hE ▸ φ.modelsGCT_empty)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)

theorem FormulaCOV.modelsGCT_bigVvee_of_ne_nil (T : GenCausalTeam sig) {l : List (FormulaCOV sig)}
    (hl : l ≠ []) :
    (FormulaCOV.bigVvee sig l).ModelsGCT T ↔ ∃ φ ∈ l, φ.ModelsGCT T := by
  rw [modelsGCT_bigVvee_iff]
  refine ⟨fun h ↦ h.elim (fun hE ↦ ?_) id, Or.inr⟩
  obtain ⟨φ, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ⟨φ, List.mem_cons_self, hE ▸ φ.modelsGCT_empty⟩

theorem FormulaCOD.modelsGCT_conAtom (T : GenCausalTeam sig) (y : sig.Dom) :
    (FormulaCOD.conAtom y).ModelsGCT T ↔ ∀ st₁ ∈ T, ∀ st₂ ∈ T, st₁.assign y = st₂.assign y := by
  simp [conAtom]

theorem FormulaCOD.modelsCT_conAtom (T : CausalTeam sig) (y : sig.Dom) :
    (FormulaCOD.conAtom y).ModelsCT T ↔ ∀ s₁ ∈ T.teamComp, ∀ s₂ ∈ T.teamComp, s₁ y = s₂ y := by
  simp [conAtom]

/-! ### Equations (1)–(2): Constancy and Dependence Translations -/

private theorem allAntsForVars_nodup (ws : List sig.Dom) : (allAntsForVars ws).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [allAntsForVars_cons, List.nodup_flatMap]
    refine ⟨fun val _ ↦ ih.map (List.cons_injective), ?_⟩
    refine (Finset.nodup_toList (s := (Finset.univ : Finset (sig.Ran w)))).imp ?_
    intro v₁ v₂ hne a ha1 ha2
    simp only [List.mem_map] at ha1 ha2
    obtain ⟨r₁, _, rfl⟩ := ha1
    obtain ⟨r₂, _, hcons⟩ := ha2
    injection hcons with hhead _
    have heq : v₂ = v₁ := eq_of_heq (Sigma.ext_iff.mp hhead).2
    exact hne heq.symm

/-- Equation (2): `=(Y) ≡ bigVvee_{y ∈ Ran Y} Y = y` over generalized causal teams. -/
theorem FormulaCOD.modelsGCT_conAtom_iff_vvee (T : GenCausalTeam sig) (y : sig.Dom) :
    (FormulaCOD.conAtom y).ModelsGCT T ↔
      (FormulaCOV.bigVvee sig
        ((Finset.univ : Finset (sig.Ran y)).toList.map fun val ↦ .eq y val)).ModelsGCT T := by
  have hl : ((Finset.univ : Finset (sig.Ran y)).toList.map fun val ↦
      FormulaCOV.eq y val) ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil]
    exact Finset.univ_nonempty.ne_empty
  rw [FormulaCOV.modelsGCT_bigVvee_of_ne_nil T hl]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    exists_exists_eq_and, FormulaCOV.modelsGCT_eq, modelsGCT_conAtom]
  constructor
  · intro h
    by_cases hne : T.Nonempty
    · obtain ⟨st₀, hst₀⟩ := hne
      exact ⟨st₀.assign y, fun st hst ↦ h st hst st₀ hst₀⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨Classical.arbitrary (sig.Ran y), fun _ hmem ↦ (Set.notMem_empty _ hmem).elim⟩
  · rintro ⟨val, hval⟩ st₁ hst₁ st₂ hst₂
    exact (hval st₁ hst₁).trans (hval st₂ hst₂).symm

private theorem eq_of_mem_allAntsForVars_agree {ws : List sig.Dom}
    {vals₁ vals₂ : List (Σ w : sig.Dom, sig.Ran w)}
    (h1 : vals₁ ∈ allAntsForVars ws) (h2 : vals₂ ∈ allAntsForVars ws)
    {s : Assignment sig} (hs1 : ∀ p ∈ vals₁, s p.1 = p.2) (hs2 : ∀ p ∈ vals₂, s p.1 = p.2) :
    vals₁ = vals₂ := by
  induction ws generalizing vals₁ vals₂ with
  | nil =>
    simp only [allAntsForVars_nil, List.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  | cons w ws ih =>
    simp only [allAntsForVars_cons, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      List.mem_map, true_and] at h1 h2
    obtain ⟨v₁, r₁, hr1, rfl⟩ := h1
    obtain ⟨v₂, r₂, hr2, rfl⟩ := h2
    have hv1 : s w = v₁ := hs1 ⟨w, v₁⟩ List.mem_cons_self
    have hv2 : s w = v₂ := hs2 ⟨w, v₂⟩ List.mem_cons_self
    have hv : v₁ = v₂ := hv1.symm.trans hv2
    subst hv
    have hr : r₁ = r₂ := ih hr1 hr2 (fun p hp ↦ hs1 p (List.mem_cons_of_mem _ hp))
      (fun p hp ↦ hs2 p (List.mem_cons_of_mem _ hp))
    subst hr
    rfl

/-- Equation (1)/(2) translation: `(FormulaCOD.toCOV φ).ModelsGCT T ↔ φ.ModelsGCT T`. -/
theorem FormulaCOD.modelsGCT_toCOV (T : GenCausalTeam sig) (φ : FormulaCOD sig) :
    φ.toCOV.ModelsGCT T ↔ φ.ModelsGCT T := by
  induction φ generalizing T with
  | eq | neg => rfl
  | dep xs y =>
    simp only [toCOV_dep, FormulaCOV.modelsGCT_bigOr_map, FormulaCOV.modelsGCT_and,
      FormulaCO.modelsGCT_toCOV, FormulaCO.modelsGCT_eqSeq, ← modelsGCT_conAtom_iff_vvee,
      modelsGCT_conAtom]
    constructor
    · rintro ⟨S, hU, hm⟩ st₁ hst₁ st₂ hst₂ hagree
      have hs1 : st₁ ∈ ⋃ i, S i := hU.symm ▸ hst₁
      have hs2 : st₂ ∈ ⋃ i, S i := hU.symm ▸ hst₂
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs1
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs2
      have hmi := (hm i).1 st₁ hi
      have hmj := (hm j).1 st₂ hj
      have hmi' : ∀ p ∈ (allAntsForVars xs)[i], st₂.assign p.1 = p.2 :=
        mem_allAntsForVars_agree_of_vars_eq (List.getElem_mem i.isLt) hmi hagree
      have heq_list : (allAntsForVars xs)[i] = (allAntsForVars xs)[j] :=
        eq_of_mem_allAntsForVars_agree (List.getElem_mem i.isLt) (List.getElem_mem j.isLt)
          hmi' hmj
      have hij : i = j := Fin.ext ((allAntsForVars_nodup xs).getElem_inj_iff.mp heq_list)
      subst hij
      exact (hm i).2 st₁ hi st₂ hj
    · intro h
      refine ⟨fun i ↦ {st | st ∈ T ∧ ∀ p ∈ (allAntsForVars xs)[i], st.assign p.1 = p.2}, ?_, ?_⟩
      · ext st
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hst, _⟩; exact hst
        · intro hst
          obtain ⟨vals, hmem, hag⟩ := exists_mem_allAntsForVars_agree xs st.assign
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
          exact ⟨⟨k, hk⟩, hst, hag⟩
      · intro i
        refine ⟨fun _ hst ↦ hst.2, fun st₁ h1 st₂ h2 ↦ h st₁ h1.1 st₂ h2.1 ?_⟩
        exact vars_agree_of_mem_allAntsForVars (List.getElem_mem i.isLt) h1.2 h2.2
  | and _ _ ih1 ih2 => simp [ih1, ih2]
  | or _ _ ih1 ih2 => simp [ih1, ih2]
  | cf _ _ ih => simp [ih]

/-- Equation (1)/(2) translation over causal teams:
`(FormulaCOD.toCOV φ).ModelsCT T ↔ φ.ModelsCT T`. -/
theorem FormulaCOD.modelsCT_toCOV (T : CausalTeam sig) (φ : FormulaCOD sig) :
    φ.toCOV.ModelsCT T ↔ φ.ModelsCT T := by
  rw [FormulaCOV.modelsCT_iff_modelsGCT_toGen, modelsCT_iff_modelsGCT_toGen]
  exact modelsGCT_toCOV T.toGen φ

/-- Equation (1) over generalized causal teams:
`=(xs; y) ≡^g bigOr_{vals} (eqSeq vals ∧ conAtom y)`. -/
theorem FormulaCOD.modelsGCT_dep_iff (T : GenCausalTeam sig) (xs : List sig.Dom) (y : sig.Dom) :
    (FormulaCOD.dep xs y).ModelsGCT T ↔
      (FormulaCOD.bigOr sig ((allAntsForVars xs).map fun vals ↦
        .and (FormulaCO.eqSeq sig vals).toCOD (FormulaCOD.conAtom y))).ModelsGCT T := by
  rw [← FormulaCOD.modelsGCT_toCOV]
  simp only [toCOV_dep, FormulaCOV.modelsGCT_bigOr_map, modelsGCT_bigOr_map,
    FormulaCOV.modelsGCT_and, modelsGCT_and, FormulaCO.modelsGCT_toCOV, FormulaCO.modelsGCT_toCOD,
    ← modelsGCT_conAtom_iff_vvee]

/-- Equation (1) over causal teams. -/
theorem FormulaCOD.modelsCT_dep_iff (T : CausalTeam sig) (xs : List sig.Dom) (y : sig.Dom) :
    (FormulaCOD.dep xs y).ModelsCT T ↔
      (FormulaCOD.bigOr sig ((allAntsForVars xs).map fun vals ↦
        .and (FormulaCO.eqSeq sig vals).toCOD (FormulaCOD.conAtom y))).ModelsCT T := by
  rw [modelsCT_iff_modelsGCT_toGen, modelsCT_iff_modelsGCT_toGen]
  exact modelsGCT_dep_iff T.toGen xs y

/-! ### Preservation of `~` under Interventions (`LEMINTSIM1`) -/

/-- Fact `LEMINTSIM1` (function-component part): `F ~ G` implies `F_{ant} ~ G_{ant}`. -/
theorem CausalEqns.Similar.interveneEqns {F G : CausalEqns sig} (hsim : F.Similar G)
    (ant : List (Σ w : sig.Dom, sig.Ran w)) :
    (interveneEqns F ant).Similar (interveneEqns G ant) := by
  refine ⟨?_, fun w hw s ↦ ?_⟩
  · simp only [interveneEqns_endo, interveneEqns_conVars]
    have hdiff : ∀ A B C : Set sig.Dom, (A \ C) \ (B \ C) = (A \ B) \ C := by
      intro A B C; ext x; simp only [Set.mem_sdiff]; tauto
    rw [hdiff, hdiff, hsim.1]
  · simp only [interveneEqns_endo, interveneEqns_conVars, Set.mem_sdiff] at hw
    have hwF : w ∈ F.endo \ F.conVars := ⟨hw.1.1, fun hc ↦ hw.2 ⟨hc, hw.1.2⟩⟩
    have hwG : w ∈ G.endo \ G.conVars := hsim.1 ▸ hwF
    rw [interveneEqns_fn_of_mem ⟨hwF.1, hw.1.2⟩, interveneEqns_fn_of_mem ⟨hwG.1, hw.1.2⟩]
    exact hsim.2 w hwF s

/-- Fact `LEMINTSIM1` (assignment part): compatible assignments with `F ~ G` yield identical
intervened assignments. -/
theorem CausalEqns.Similar.interveneAssign_eq {F G : CausalEqns sig} (hsim : F.Similar G)
    (hFr : F.IsRecursive) (hGr : G.IsRecursive) (intMap : ∀ w : sig.Dom, Option (sig.Ran w))
    {s : Assignment sig} (hFc : F.Compatible s) (hGc : G.Compatible s) :
    interveneAssign F hFr intMap s = interveneAssign G hGr intMap s := by
  classical
  funext w
  refine (wellFounded_transGen_of_isRecursive hFr).induction (C := fun w ↦
    interveneAssign F hFr intMap s w = interveneAssign G hGr intMap s w) w fun w ih ↦ ?_
  rw [Papers.arxiv_2201_08750.interveneAssign_eq F hFr,
    Papers.arxiv_2201_08750.interveneAssign_eq G hGr]
  cases hmap : intMap w with
  | some x => rfl
  | none =>
    dsimp only
    by_cases hwF : w ∈ F.endo \ F.conVars
    · have hwG : w ∈ G.endo \ G.conVars := hsim.1 ▸ hwF
      simp only [hwF.1, ↓reduceIte, hwG.1]
      refine (CausalEqns.simFun_iff_dummy F G w).mp (hsim.2 w hwF) _ _ fun p hp ↦ ?_
      exact ih p (TransGen.single hp.1)
    · have hwG : w ∉ G.endo \ G.conVars := by rwa [← hsim.1]
      have hLHS : (if w ∈ F.endo then F.fn w (interveneAssign F hFr intMap s) else s w) = s w := by
        by_cases hwe : w ∈ F.endo
        · have hcon : w ∈ F.conVars := by
            by_contra hc
            exact hwF ⟨hwe, hc⟩
          obtain ⟨_, c, hc⟩ := hcon
          simp only [hwe, ↓reduceIte, hc]
          exact (hc s).symm.trans (hFc w hwe).symm
        · simp [hwe]
      have hRHS : (if w ∈ G.endo then G.fn w (interveneAssign G hGr intMap s) else s w) = s w := by
        by_cases hwe : w ∈ G.endo
        · have hcon : w ∈ G.conVars := by
            by_contra hc
            exact hwG ⟨hwe, hc⟩
          obtain ⟨_, c, hc⟩ := hcon
          simp only [hwe, ↓reduceIte, hc]
          exact (hc s).symm.trans (hGc w hwe).symm
        · simp [hwe]
      exact hLHS.trans hRHS.symm

end SemanticProps

end Papers.arxiv_2201_08750
